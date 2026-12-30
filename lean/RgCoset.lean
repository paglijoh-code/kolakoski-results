import RgBase

/-!
# structure/decoding-group-random-elements, §2: the facts (II) and (III)

𝓔_{n+1} is the set of the elements of L_{n+1} with both sections in L_n: they keep the first two digits.
When m runs through N_{n+1}, its first section runs evenly through L_n. This is the independence that
the note takes from the dihedral coordinate.
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open DZ.Ray (R tl Agr cons)
open Kol.Ca (eg)
open scoped Kol.Ca

variable {n : ℕ}

/-! ### The first two digits -/

lemma act_one (c : Bool) (z : St (n+2)) : act (n+2) (eA c) z 1 = (z 1 ^^ !c) := by
  rw [← rs_ex z,act_rs]
  exact eg_one c (ex z)

/-- The two parts of a pair in Λ and the first two digits. -/
lemma lam_two {p : Pn (n+2)×Pn (n+2)} (h : p ∈ La (n+2)) : ∃ e f : Bool,
    (∀ z, p.1 z 0 = (z 0 ^^ e) ∧ p.1 z 1 = (z 1 ^^ f)) ∧
    ∀ z, p.2 z 0 = (z 0 ^^ e) ∧ p.2 z 1 = (z 1 ^^ (e ^^ f)) := by
  induction h using Subgroup.closure_induction with
  | mem p hp =>
    have a0 := fun c (z : St (n+2)) => act_zero (n := n+1) c z
    have a1 := fun c (z : St (n+2)) => act_one (n := n) c z
    rcases hp with rfl | rfl
    · refine ⟨true,true,fun z => ⟨?_,?_⟩,fun z => ⟨?_,?_⟩⟩
      · rw [Bool.xor_true]; exact a0 _ z
      · exact a1 false z
      · rw [Bool.xor_true]; exact a0 _ z
      · exact a1 true z
    · refine ⟨true,false,fun z => ⟨?_,?_⟩,fun z => ⟨?_,?_⟩⟩
      · rw [Bool.xor_true]; exact a0 _ z
      · exact a1 true z
      · rw [Bool.xor_true]; exact a0 _ z
      · exact a1 false z
  | one => exact ⟨false,false,fun z => by simp,fun z => by simp⟩
  | mul p q _ _ hp hq =>
    obtain ⟨e,f,h1,h2⟩ := hp
    obtain ⟨e',f',h1',h2'⟩ := hq
    refine ⟨e' ^^ e,f' ^^ f,fun z => ⟨?_,?_⟩,fun z => ⟨?_,?_⟩⟩
    · exact (h1 (q.1 z)).1.trans (by rw [(h1' z).1,Bool.xor_assoc])
    · exact (h1 (q.1 z)).2.trans (by rw [(h1' z).2,Bool.xor_assoc])
    · exact (h2 (q.2 z)).1.trans (by rw [(h2' z).1,Bool.xor_assoc])
    · exact (h2 (q.2 z)).2.trans (by
        rw [(h2' z).2]; cases e <;> cases f <;> cases e' <;> cases f' <;> cases z 1 <;> rfl)
  | inv p _ hp =>
    obtain ⟨e,f,h1,h2⟩ := hp
    have key : ∀ (g : Pn (n+2)) (i : Fin (n+2)) (e : Bool), (∀ z, g z i = (z i ^^ e)) →
        ∀ z, g⁻¹ z i = (z i ^^ e) := fun g i e he z => by
      have := he (g⁻¹ z)
      rw [show g (g⁻¹ z) = z from g.apply_symm_apply z] at this
      rw [this,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    exact ⟨e,f,fun z => ⟨key p.1 0 e (fun z => (h1 z).1) z,key p.1 1 f (fun z => (h1 z).2) z⟩,
      fun z => ⟨key p.2 0 e (fun z => (h2 z).1) z,key p.2 1 _ (fun z => (h2 z).2) z⟩⟩

/-- N_{n+1} is in L_{n+1}. -/
lemma Nk_Lk {m : Pn (n+1)} (h : m ∈ Nk (n+1)) : m ∈ Lk (n+1) := by
  obtain ⟨e,he⟩ := lam_zero (mem_Nk.1 h)
  have a : false = (false ^^ e) := (he fun _ => false).1
  have b := (he fun _ => false).2
  refine Lg_of_fix (Nk_Ga h) (z := fun _ => false) (b.trans ?_)
  rw [← a]

/-- If (u,v) is in Λ and u is in L, then v is in L. -/
lemma La_Lk {u v : Pn (n+1)} (h : (u,v) ∈ La (n+1)) (hu : u ∈ Lk (n+1)) : v ∈ Lk (n+1) := by
  obtain ⟨e,he⟩ := lam_zero h
  have a := (he fun _ => false).1
  rw [Lg_zero hu] at a
  have b := (he fun _ => false).2
  rw [← a] at b
  exact Lg_of_fix (Gp.lam_fst (Gp.lam_swap h)) b

/-- The sections of an element of N_{n+2} are in L_{n+1}. -/
lemma Nk_sec {u v : Pn (n+1)} (h : (u,v) ∈ La (n+1)) (hm : Jn (n+1) (u,v) ∈ Nk (n+2)) :
    u ∈ Lk (n+1) := by
  obtain ⟨e,f,h1,h2⟩ := lam_two (mem_Nk.1 hm)
  have a : false = (false ^^ e) := (h1 fun _ => false).1
  have b : false = (false ^^ f) := (h1 fun _ => false).2
  rw [Bool.false_xor] at a b
  subst a; subst b
  have c := (h2 (Fin.cons false fun _ => false)).2
  rw [show ((false ^^ false) : Bool) = false from rfl,Bool.xor_false] at c
  have d : (Jn (n+1) (u,v) (Fin.cons false fun _ => false)) = Fin.cons false (u fun _ => false) :=
    Jn_cons _ _ _
  change Jn (n+1) (u,v) (Fin.cons false fun _ => false) 1 = _ at c
  rw [d] at c
  exact Lg_of_fix (Gp.lam_fst h) (z := fun _ => false) c

/-! ### The first sections of N -/

/-- The first sections of the elements of N_{n+1}. -/
def Qk (n : ℕ) : Subgroup (Pn n) := ((Nk (n+1)).comap (Jn n) ⊓ La n).map (MonoidHom.fst _ _)
lemma mem_Qk {u : Pn n} : u ∈ Qk n ↔ ∃ v, (u,v) ∈ La n ∧ Jn n (u,v) ∈ Nk (n+1) := by
  constructor
  · rintro ⟨⟨u',v⟩,h,rfl⟩; exact ⟨v,h.2,h.1⟩
  · rintro ⟨v,h,k⟩; exact ⟨(u,v),⟨k,h⟩,rfl⟩

lemma Qk_conj {g u : Pn n} (hg : g ∈ Ga n) (hu : u ∈ Qk n) : g*u*g⁻¹ ∈ Qk n := by
  obtain ⟨w,hw⟩ := Gp.lam_onto hg
  obtain ⟨v,h,k⟩ := mem_Qk.1 hu
  refine mem_Qk.2 ⟨w*v*w⁻¹,mul_mem (mul_mem hw h) (inv_mem hw),?_⟩
  have := Nk_conj (Gp.Lg_le (mem_Lg.2 ⟨_,hw,rfl⟩)) k
  rwa [← map_mul,← map_inv,← map_mul] at this

lemma sq_cube {H : Type*} [Group H] {a b : H} (h : (a*b⁻¹*a)^2 = 1) :
    (b*a⁻¹*b)^2 = (b*a⁻¹)^3*(a⁻¹*b)^3 := by
  have k : (a*b⁻¹*a)*(a*b⁻¹*a) = 1 := by rw [← sq,h]
  have e : b*a⁻¹*b = (a*b⁻¹*a)*(a⁻¹*b)^3 := by
    have : b*a⁻¹*b = b*a⁻¹*(a*b⁻¹*a)*(a⁻¹*b)^2 := by rw [sq]; group
    rw [this,Gp.y_conj h]
    calc _ = (a*b⁻¹*a)*(a⁻¹*b)*((a*b⁻¹*a)*(a*b⁻¹*a))*(a⁻¹*b)^2 := by group
      _ = _ := by rw [k]; simp only [pow_succ,pow_zero]; group
  have c : (b*a⁻¹)^3 = (a*b⁻¹*a)*(a⁻¹*b)^3*(a*b⁻¹*a) := by
    rw [Gp.y_conj h]
    generalize a*b⁻¹*a = s at k
    generalize a⁻¹*b = x
    calc (s*x*s)^3 = s*x*(s*s)*x*(s*s)*x*s := by simp only [pow_succ,pow_zero]; group
      _ = _ := by rw [k]; simp only [pow_succ,pow_zero]; group
  rw [c,e,sq]; group

lemma one_cube {H : Type*} [Group H] {a b : H} (h : (a*b⁻¹*a)^2 = 1) :
    ((1:H),(b*a⁻¹)^3*(a⁻¹*b)^3) ∈ Gp.Lam a b := by
  have p := pow_mem (mul_mem (mul_mem (Gp.ab_mem (a := a) (b := b)) (inv_mem Gp.ba_mem)) Gp.ab_mem) 2
  rwa [show ((a,b)*(b,a)⁻¹*(a,b))^2 = ((a*b⁻¹*a)^2,(b*a⁻¹*b)^2) from rfl,h,sq_cube h] at p

lemma cubes {H : Type*} [Group H] {a b : H} : (b^3*a^3,a^3*b^3) ∈ Gp.Lam a b := by
  have := mul_mem (pow_mem (Gp.ba_mem (a := a) (b := b)) 3) (pow_mem Gp.ab_mem 3)
  rwa [Prod.pow_mk,Prod.pow_mk,Prod.mk_mul_mk] at this

/-- b³a³ is a first section of an element of N. -/
lemma cube_Qk (n : ℕ) : (bb n)^3*(aa n)^3 ∈ Qk n := by
  refine mem_Qk.2 ⟨(aa n)^3*(bb n)^3,cubes,?_⟩
  have e : Jn n ((bb n)^3*(aa n)^3,(aa n)^3*(bb n)^3) =
      (bb (n+1)*(aa (n+1))⁻¹)^3*((aa (n+1))⁻¹*bb (n+1))^3 := by
    have h1 := map_pow (Jn n) (bb n,aa n) 3
    have h2 := map_pow (Jn n) (aa n,bb n) 3
    have h3 := map_mul (Jn n) ((bb n,aa n)^3) ((aa n,bb n)^3)
    rw [Jy] at h1
    rw [Jx] at h2
    rw [h1,h2,Prod.pow_mk,Prod.pow_mk,Prod.mk_mul_mk] at h3
    exact h3
  rw [e]; exact one_cube (ss_one (n+1))

/-- In a group with b³a³ = 1 and (ab⁻¹a)² = 1, elements of 2-power order a and b are equal. -/
lemma eq_of_cube {H : Type*} [Group H] {a b : H} {n : ℕ} (h : b^3*a^3 = 1) (s : (a*b⁻¹*a)^2 = 1)
    (ha : a^(2^n) = 1) (hb : b^(2^n) = 1) : a = b := by
  have co : Nat.Coprime 3 (2^n) := Nat.Coprime.pow_right _ (by norm_num)
  obtain ⟨m,k,e⟩ : ∃ m k : ℤ, m*3+k*(2^n:ℕ) = 1 := Nat.isCoprime_iff_coprime.2 co
  have r : ∀ g : H, g^(2^n) = 1 → (g^3)^m = g := fun g hg => by
    have : g^(m*3+k*(2^n:ℕ)) = g := by rw [e,zpow_one]
    rwa [zpow_add,mul_comm k,zpow_mul g (2^n:ℕ),zpow_natCast,hg,one_zpow,mul_one,mul_comm m,
      zpow_mul,show g^(3:ℤ) = g^3 from zpow_natCast g 3] at this
  have hb' : b = a⁻¹ := by
    rw [← r b hb,eq_inv_of_mul_eq_one_left h,inv_zpow,r a ha]
  subst hb'
  have t : (a^2)^3 = 1 := by rw [← s,inv_inv]; simp only [pow_succ,pow_zero]; group
  have u : a^2 = 1 := by
    have := r (a^2) (by rw [← pow_mul,mul_comm,pow_mul,ha,one_pow])
    rwa [t,one_zpow,eq_comm] at this
  exact eq_inv_of_mul_eq_one_left (by rw [← sq,u])

/-- L_n is in Q_n. -/
lemma Lk_Qk {u : Pn n} (hu : u ∈ Lk n) : u ∈ Qk n := by
  let Q := (Qk n).subgroupOf (Ga n)
  have : Q.Normal := ⟨fun q hq g => Subgroup.mem_subgroupOf.2
    (Qk_conj g.2 (Subgroup.mem_subgroupOf.1 hq))⟩
  let A : Ga n := ⟨aa n,Gp.a_mem⟩
  let B : Ga n := ⟨bb n,Gp.b_mem⟩
  let f := QuotientGroup.mk' Q
  have E : f A = f B := by
    refine eq_of_cube (n := n) ?_ ?_ ?_ ?_
    · rw [← map_pow,← map_pow,← map_mul]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (cube_Qk n))
    · rw [← map_inv,← map_mul,← map_mul,← map_pow,
        show (A*B⁻¹*A)^2 = 1 from Subtype.ext (ss_one n),map_one]
    · rw [← map_pow,show A^(2^n) = 1 from Subtype.ext (expo n _ A.2),map_one]
    · rw [← map_pow,show B^(2^n) = 1 from Subtype.ext (expo n _ B.2),map_one]
  have hx : (aa n)⁻¹*bb n ∈ Qk n := by
    have : f (A⁻¹*B) = 1 := by rw [map_mul,map_inv,E,inv_mul_cancel]
    exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 this)
  have hy : bb n*(aa n)⁻¹ ∈ Qk n := by
    have : f (B*A⁻¹) = 1 := by rw [map_mul,map_inv,E,mul_inv_cancel]
    exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 this)
  refine (Subgroup.closure_le _).2 ?_ hu
  rintro _ (rfl | rfl)
  · exact hx
  · exact hy

/-- **The first sections of N_{n+2} are the elements of L_{n+1}.** -/
theorem Qk_eq : Qk (n+1) = Lk (n+1) := le_antisymm (fun u hu => by
  obtain ⟨v,h,k⟩ := mem_Qk.1 hu
  exact Nk_sec h k) fun _ => Lk_Qk

/-! ### The conjugate by s -/

/-- s on n digits. -/
def sg (n : ℕ) : Pn n := aa n*(bb n)⁻¹*aa n
lemma sg_mem (n : ℕ) : sg n ∈ Ga n := mul_mem (mul_mem Gp.a_mem (inv_mem Gp.b_mem)) Gp.a_mem
lemma sg_sq (n : ℕ) : sg n*sg n = 1 := by rw [← sq]; exact ss_one n
lemma sg_inv (n : ℕ) : (sg n)⁻¹ = sg n := inv_eq_of_mul_eq_one_left (sg_sq n)

/-- (g,sgs) is in Λ for g in L. -/
lemma conj_La {g : Pn n} (hg : g ∈ Lk n) : (g,sg n*g*sg n) ∈ La n := by
  have k := sg_sq n
  have y : bb n*(aa n)⁻¹ = sg n*((aa n)⁻¹*bb n)*sg n := Gp.y_conj (ss_one n)
  have p := Gp.yx_mem (ss_one n) (expo n)
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [← y]; exact Gp.lam_swap p
    · have : sg n*(bb n*(aa n)⁻¹)*sg n = (aa n)⁻¹*bb n := by
        rw [y]
        calc _ = (sg n*sg n)*((aa n)⁻¹*bb n)*(sg n*sg n) := by group
          _ = _ := by rw [k]; group
      rw [this]; exact p
  | one => rw [mul_one,k]; exact one_mem _
  | mul g h _ _ hg hh =>
    have := mul_mem hg hh
    rwa [show (g,sg n*g*sg n)*(h,sg n*h*sg n) = (g*h,sg n*(g*h)*sg n) from Prod.ext rfl (by
      show sg n*g*sg n*(sg n*h*sg n) = _
      calc _ = sg n*g*(sg n*sg n)*h*sg n := by group
        _ = _ := by rw [k]; group)] at this
  | inv g _ hg =>
    have := inv_mem hg
    rwa [show (g,sg n*g*sg n)⁻¹ = (g⁻¹,sg n*g⁻¹*sg n) from Prod.ext rfl (by
      show (sg n*g*sg n)⁻¹ = _
      rw [mul_inv_rev,mul_inv_rev,sg_inv,mul_assoc])] at this

/-- **For a symmetric function the conditional means at g and g⁻¹ are equal** (g in L). -/
theorem hat_sym (f : Pn n → ℝ) (hf : ∀ g, f (sg n*g*sg n) = f g) {g : Pn n} (hg : g ∈ Lk n) :
    hat n (fun g => f g⁻¹) g = hat n f g := by
  have hG := Gp.Lg_le hg
  rw [← hat_inv f hG]
  have a : hat n f (sg n*g*sg n) = hat n f g⁻¹ := by
    have := hat_coset f g⁻¹ ((pair_iff hg).1 (conj_La hg))
    rwa [inv_mul_cancel_left] at this
  rw [← a]
  unfold hat
  congr 1
  refine sum_nbij' (fun k => sg n*k*sg n) (fun k => sg n*k*sg n) (fun m hm => ?_) (fun m hm => ?_)
    (fun m _ => ?_) (fun m _ => ?_) (fun m _ => ?_)
  · have := Nk_conj (sg_mem n) (mem_Nf.1 hm); rw [sg_inv] at this; exact mem_Nf.2 this
  · have := Nk_conj (sg_mem n) (mem_Nf.1 hm); rw [sg_inv] at this; exact mem_Nf.2 this
  · calc _ = (sg n*sg n)*m*(sg n*sg n) := by group
      _ = m := by rw [sg_sq]; group
  · calc _ = (sg n*sg n)*m*(sg n*sg n) := by group
      _ = m := by rw [sg_sq]; group
  · rw [← hf (g*(sg n*m*sg n))]
    congr 1
    calc sg n*g*sg n*m = sg n*g*sg n*m*1 := (mul_one _).symm
      _ = _ := by rw [← sg_sq n]; group

/-! ### The conditional mean of a one-sided join -/

open Classical in
/-- **The indicator of 𝓔_{n+1}**: an element of L_{n+1} with sections in L_n. -/
noncomputable def Ei (n : ℕ) (w : Pn (n+1)) : ℝ :=
  if ∃ u v, u ∈ Lk n ∧ (u,v) ∈ La n ∧ Jn n (u,v) = w then 1 else 0
lemma Ei_nonneg (w : Pn (n+1)) : 0 ≤ Ei n w := by unfold Ei; split_ifs <;> norm_num
lemma Ei_sq (w : Pn (n+1)) : Ei n w*Ei n w = Ei n w := by unfold Ei; split_ifs <;> norm_num
lemma Ei_J {u v : Pn n} (h : (u,v) ∈ La n) (hu : u ∈ Lk n) : Ei n (Jn n (u,v)) = 1 :=
  ite_eq_left ⟨u,v,hu,h,rfl⟩
lemma Ei_J' {u v : Pn n} (hu : u ∉ Lk n) : Ei n (Jn n (u,v)) = 0 :=
  ite_eq_right fun ⟨u',v',a,_,e⟩ => by
    have c : u' = u := (Prod.ext_iff.1 (Jn_inj n e)).1
    exact hu (c ▸ a)
lemma Ei_off {w : Pn (n+1)} (h : w ∉ Lk (n+1)) : Ei n w = 0 :=
  ite_eq_right fun ⟨_,_,_,b,e⟩ => h (mem_Lg.2 ⟨_,b,e⟩)

/-- The mean over Γ of a function that vanishes off L is half of the mean over L. -/
lemma mean_L (R : Pn (n+1) → ℝ) (hR : ∀ g ∉ Lk (n+1), R g = 0) :
    (∑ l ∈ Fx.Hn (n+1), R l)/#(Fx.Hn (n+1)) = 2*Ex (n+1) R := by
  classical
  have c : (#(Fx.Hn (n+1)):ℝ) = #(Lf n) := by
    have : Fx.Hn (n+1) = (Lf n).image (Jn n) := by
      ext g; rw [mem_Hn,mem_Lg,mem_image]
      exact exists_congr fun p => and_congr_left fun _ => mem_Lf.symm
    rw [this,card_image_of_injective _ (Jn_inj n)]
  have L0 := Hn_pos (n+1)
  unfold Ex
  rw [card_Gf,← c,sum_subset (f := R) (s₁ := Fx.Hn (n+1)) (s₂ := Gf (n+1))
    (fun g hg => mem_Gf.2 (Gp.Lg_le (mem_Hn.1 hg))) fun g _ hg => hR g fun q => hg (mem_Hn.2 q)]
  field_simp

/-- **(III)**: the conditional mean of R(u) is 2·E R on 𝓔 and 0 elsewhere, when R vanishes off L. -/
theorem hat_left (R : Pn (n+1) → ℝ) (hR : ∀ g ∉ Lk (n+1), R g = 0) (w : Pn (n+2)) :
    hat (n+2) (jo R fun _ => 1) w = 2*Ex (n+1) R*Ei (n+1) w := by
  by_cases hw : w ∈ Lk (n+2)
  swap
  · rw [Ei_off hw,mul_zero]
    unfold hat
    rw [sum_eq_zero,zero_div]
    intro m hm
    exact jo_off _ _ fun q => hw ((Subgroup.mul_mem_cancel_right _ (Nk_Lk (mem_Nf.1 hm))).1 q)
  obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_Lg.1 hw
  by_cases hu : u ∈ Lk (n+1)
  swap
  · rw [Ei_J' hu,mul_zero]
    unfold hat
    rw [sum_eq_zero,zero_div]
    intro m hm
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_Lg.1 (Nk_Lk (mem_Nf.1 hm))
    rw [← map_mul,jo_J _ _ (mul_mem h hp)]
    show R (u*p)*1 = 0
    rw [mul_one]
    exact hR _ fun r => hu ((Subgroup.mul_mem_cancel_right _ (Nk_sec hp (mem_Nf.1 hm))).1 r)
  rw [Ei_J h hu,mul_one]
  -- the mean does not change under a shift by l in L
  have key : ∀ l ∈ Fx.Hn (n+1), hat (n+2) (jo R fun _ => 1) (Jn (n+1) (u,v)) =
      hat (n+2) (jo (fun g => R (u*l*g)) fun _ => 1) 1 := fun l hl => by
    obtain ⟨r,h1,h2⟩ := mem_Qk.1 (Lk_Qk (mem_Hn.1 hl))
    rw [← hat_coset _ _ h2,← map_mul]
    unfold hat
    congr 1
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_Lg.1 (Nk_Lk (mem_Nf.1 hm))
    rw [one_mul,← map_mul,jo_J _ _ (mul_mem (mul_mem h h1) hp),jo_J _ _ hp]
    rfl
  have L0 := Hn_pos (n+1)
  have a : hat (n+2) (jo R fun _ => 1) (Jn (n+1) (u,v)) =
      (∑ l ∈ Fx.Hn (n+1), hat (n+2) (jo (fun g => R (u*l*g)) fun _ => 1) 1)/#(Fx.Hn (n+1)) := by
    rw [← sum_congr rfl key,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ L0.ne']
  have b : ∀ p ∈ Lk (n+1), ∑ l ∈ Fx.Hn (n+1), R (u*l*p) = ∑ l ∈ Fx.Hn (n+1), R l := fun p hp => by
    refine sum_nbij' (fun l => u*l*p) (fun l => u⁻¹*l*p⁻¹) (fun l hl => ?_) (fun l hl => ?_)
      (fun l _ => by group) (fun l _ => by group) (fun l _ => rfl)
    · exact mem_Hn.2 (mul_mem (mul_mem hu (mem_Hn.1 hl)) hp)
    · exact mem_Hn.2 (mul_mem (mul_mem (inv_mem hu) (mem_Hn.1 hl)) (inv_mem hp))
  have N0 := Nf_pos (n+2)
  rw [a,← mean_L R hR]
  congr 1
  unfold hat
  rw [← sum_div,sum_comm,div_eq_iff N0.ne']
  have c : ∀ m ∈ Nf (n+2), ∑ l ∈ Fx.Hn (n+1), jo (fun g => R (u*l*g)) (fun _ => 1) (1*m) =
      ∑ l ∈ Fx.Hn (n+1), R l := fun m hm => by
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_Lg.1 (Nk_Lk (mem_Nf.1 hm))
    rw [← b p (Nk_sec hp (mem_Nf.1 hm))]
    exact sum_congr rfl fun l _ => by rw [one_mul,jo_J _ _ hp]; exact mul_one _
  rw [sum_congr rfl c,sum_const,nsmul_eq_mul,mul_comm]

/-- The join with the sections exchanged. -/
lemma jo_sg (R S : Pn (n+1) → ℝ) (w : Pn (n+2)) : jo S R w = jo R S (sg (n+2)*w*sg (n+2)) := by
  have k := sg_sq (n+2)
  have e : ∀ p : Pn (n+1)×Pn (n+1), p ∈ La (n+1) →
      sg (n+2)*Jn (n+1) p*sg (n+2) = Jn (n+1) p.swap := fun p hp => by
    have y : bb (n+2)*(aa (n+2))⁻¹ = sg (n+2)*((aa (n+2))⁻¹*bb (n+2))*sg (n+2) :=
      Gp.y_conj (ss_one (n+2))
    induction hp using Subgroup.closure_induction with
    | mem p hp =>
      rcases hp with rfl | rfl
      · rw [Prod.swap_prod_mk,Jx,Jy,y]
      · rw [Prod.swap_prod_mk,Jx,Jy,y]
        calc _ = (sg (n+2)*sg (n+2))*((aa (n+2))⁻¹*bb (n+2))*(sg (n+2)*sg (n+2)) := by group
          _ = _ := by rw [k]; group
    | one => rw [map_one,mul_one,k]; exact (map_one _).symm
    | mul p q _ _ hp hq =>
      rw [map_mul,Prod.swap_mul,map_mul,← hp,← hq]
      calc _ = sg (n+2)*Jn (n+1) p*1*Jn (n+1) q*sg (n+2) := by group
        _ = _ := by rw [← k]; group
    | inv p _ hp =>
      rw [map_inv,Prod.swap_inv,map_inv,← hp,mul_inv_rev,mul_inv_rev,sg_inv,mul_assoc]
  by_cases hw : w ∈ Lk (n+2)
  · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 hw
    rw [e p hp,jo_J _ _ hp,jo_J _ _ (Gp.lam_swap hp),mul_comm]; rfl
  · rw [jo_off _ _ hw,jo_off]
    intro q
    obtain ⟨p,hp,h⟩ := mem_Lg.1 q
    refine hw (mem_Lg.2 ⟨p.swap,Gp.lam_swap hp,?_⟩)
    rw [← e p hp,h]
    calc _ = (sg (n+2)*sg (n+2))*w*(sg (n+2)*sg (n+2)) := by group
      _ = w := by rw [k]; group

#print axioms hat_left
#print axioms hat_sym
end Kol.Rg
