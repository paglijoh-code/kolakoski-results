import FxSign
import FxGrp
import FxGap

/-!
# structure/fixed-columns, §3: the finite groups, Lemma 4 and Theorem A(a)

G acts on the strings of n digits through a finite group. Lemma 4: the law of g_V for a fair word V of
even length tends to the uniform law on the elements that keep the first digit. The share p_n of these
elements that fix a string of n digits is at most 2/(n+1).
-/

namespace Kol.Fx
open Finset
open DZ.Ray (R tl Agr cons)
open Kol.Ca (eg)
open scoped Kol.Ca

/-- Strings of n digits. -/
abbrev St (n : ℕ) := Fin n → Bool
/-- The first n digits. -/
def rs (n : ℕ) (u : R) : St n := fun i => u i
/-- A column with given first digits. -/
def ex {n : ℕ} (v : St n) : R := fun k => if h : k < n then v ⟨k,h⟩ else false

lemma rs_ex {n : ℕ} (v : St n) : rs n (ex v) = v := by
  funext i; show (if h : (i:ℕ) < n then v ⟨i,h⟩ else false) = _; rw [dite_eq_left i.2]
lemma rs_agr {n : ℕ} {u w : R} : rs n u = rs n w ↔ Agr n u w :=
  ⟨fun h k hk => congrFun h ⟨k,hk⟩,fun h => funext fun i => h i i.2⟩

/-- The action on strings. -/
def act (n : ℕ) : Au →* Equiv.Perm (St n) := MonoidHom.toHomPerm
  { toFun := fun e v => rs n (e.1 (ex v))
    map_one' := funext fun v => rs_ex v
    map_mul' := fun e f => funext fun v => rs_agr.2 ((e.2 n _ _).2
      (rs_agr.1 (rs_ex (rs n (f.1 (ex v)))).symm)) }

lemma act_rs {n : ℕ} (e : Au) (u : R) : act n e (rs n u) = rs n (e.1 u) :=
  rs_agr.2 ((e.2 n _ _).2 (rs_agr.1 (rs_ex (rs n u))))

/-- g_c as an element of the group of tree maps. -/
def eA (c : Bool) : Au := ⟨eg c,eg_Au c⟩
/-- g_V as an element of the group of tree maps. -/
def gA (V : List Bool) : Au := ⟨gw V,GG_le (gw_GG V)⟩
lemma gA_cons (c : Bool) (V : List Bool) : gA (c::V) = gA V*eA c := Subtype.ext (gw_cons' c V)

/-- g₁ on n digits. -/
def aa (n : ℕ) : Equiv.Perm (St n) := act n (eA false)
/-- g₂ on n digits. -/
def bb (n : ℕ) : Equiv.Perm (St n) := act n (eA true)

lemma ss_one (n : ℕ) : (aa n*(bb n)⁻¹*aa n)^2 = 1 := by
  have : (eA false*(eA true)⁻¹*eA false)^2 = 1 := Subtype.ext ((sq _).trans s_sq)
  rw [aa,bb,← map_inv,← map_mul,← map_mul,← map_pow,this,map_one]

lemma gam_word {n : ℕ} {g : Equiv.Perm (St n)} (hg : g ∈ Gp.Gam (aa n) (bb n)) :
    ∃ V, act n (gA V) = g := by
  have : ∃ e : Au, e.1 ∈ GG ∧ act n e = g := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨_,eg_GG _,rfl⟩
      · exact ⟨_,eg_GG _,rfl⟩
    | one => exact ⟨1,one_mem _,map_one _⟩
    | mul g h _ _ hg hh =>
      obtain ⟨e,m,rfl⟩ := hg
      obtain ⟨f,l,rfl⟩ := hh
      exact ⟨e*f,mul_mem m l,map_mul _ _ _⟩
    | inv g _ hg =>
      obtain ⟨e,m,rfl⟩ := hg
      exact ⟨e⁻¹,inv_mem m,map_inv _ _⟩
  obtain ⟨e,m,rfl⟩ := this
  obtain ⟨T,hT⟩ := GG_sw m
  refine ⟨wk' n T,Equiv.ext fun v => ?_⟩
  rw [← rs_ex v,act_rs,act_rs,← hT]
  have := sw_word n T (ex v)
  rw [← pre_gw] at this
  exact rs_agr.2 ((Ca.pre_agr.1 this.symm).mono (by omega))

lemma expo (n : ℕ) : ∀ g ∈ Gp.Gam (aa n) (bb n), g^(2^n) = 1 := fun g hg => by
  obtain ⟨V,rfl⟩ := gam_word hg
  refine Equiv.ext fun v => ?_
  rw [← map_pow,← rs_ex v,act_rs]
  exact rs_agr.2 ((Ca.pre_agr.1 (pow_fix n V (ex v))).mono (by omega))

/-! ### Sections -/

/-- The permutation with sections p₁ and p₂. -/
def Jn (n : ℕ) : Equiv.Perm (St n)×Equiv.Perm (St n) →* Equiv.Perm (St (n+1)) :=
  MonoidHom.toHomPerm
  { toFun := fun p z => Fin.cons (z 0) ((if z 0 then p.2 else p.1) (Fin.tail z))
    map_one' := funext fun z => by
      show Fin.cons (z 0) ((if z 0 then (1 : Equiv.Perm (St n)) else 1) (Fin.tail z)) = z
      rw [ite_self]; exact Fin.cons_self_tail z
    map_mul' := fun p q => funext fun z => by
      show Fin.cons (z 0) ((if z 0 then p.2*q.2 else p.1*q.1) (Fin.tail z)) =
        Fin.cons (α := fun _ : Fin (n+1) => Bool) (z 0) ((if z 0 then p.2 else p.1)
          (Fin.tail (Fin.cons (z 0) ((if z 0 then q.2 else q.1) (Fin.tail z)) : St (n+1))))
      rw [Fin.tail_cons]
      cases z 0 <;> rfl }

lemma Jn_cons {n : ℕ} (p : Equiv.Perm (St n)×Equiv.Perm (St n)) (c : Bool) (w : St n) :
    Jn n p (Fin.cons c w) = Fin.cons c ((if c then p.2 else p.1) w) := rfl

lemma Jn_inj (n : ℕ) : Function.Injective (Jn n) := fun p q h => by
  refine Prod.ext (Equiv.ext fun w => ?_) (Equiv.ext fun w => ?_)
  · have := congrFun (congrArg DFunLike.coe h) (Fin.cons false w)
    rw [Jn_cons,Jn_cons] at this
    exact (Fin.cons_injective2 this).2
  · have := congrFun (congrArg DFunLike.coe h) (Fin.cons true w)
    rw [Jn_cons,Jn_cons] at this
    exact (Fin.cons_injective2 this).2

lemma rs_cons (n : ℕ) (c : Bool) (u : R) : rs (n+1) (cons c u) = Fin.cons c (rs n u) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · rfl

lemma st_ind {n : ℕ} {P : St (n+1) → Prop} (h : ∀ c u, P (rs (n+1) (cons c u))) : ∀ z, P z :=
  fun z => by
    have := h (z 0) (ex (Fin.tail z))
    rwa [rs_cons,rs_ex,Fin.cons_self_tail] at this

lemma Jx (n : ℕ) : Jn n (aa n,bb n) = (aa (n+1))⁻¹*bb (n+1) := by
  have e : (aa (n+1))⁻¹*bb (n+1) = act (n+1) ((eA false)⁻¹*eA true) := by
    rw [map_mul,map_inv]; rfl
  rw [e]
  refine Equiv.ext (st_ind fun c u => ?_)
  rw [act_rs]
  show _ = rs (n+1) (xK (cons c u))
  rw [x_app,rs_cons,rs_cons,Jn_cons]
  cases c
  · exact congrArg (Fin.cons (α := fun _ : Fin (n+1) => Bool) false) (act_rs (eA false) u)
  · exact congrArg (Fin.cons (α := fun _ : Fin (n+1) => Bool) true) (act_rs (eA true) u)
lemma Jy (n : ℕ) : Jn n (bb n,aa n) = bb (n+1)*(aa (n+1))⁻¹ := by
  have e : bb (n+1)*(aa (n+1))⁻¹ = act (n+1) (eA true*(eA false)⁻¹) := by
    rw [map_mul,map_inv]; rfl
  rw [e]
  refine Equiv.ext (st_ind fun c u => ?_)
  rw [act_rs]
  show _ = rs (n+1) (yK (cons c u))
  rw [y_app,rs_cons,rs_cons,Jn_cons]
  cases c
  · exact congrArg (Fin.cons (α := fun _ : Fin (n+1) => Bool) false) (act_rs (eA true) u)
  · exact congrArg (Fin.cons (α := fun _ : Fin (n+1) => Bool) true) (act_rs (eA false) u)

lemma J_map (n : ℕ) : (Gp.Lam (aa n) (bb n)).map (Jn n) = Gp.Lg (aa (n+1)) (bb (n+1)) := by
  rw [Gp.Lam,MonoidHom.map_closure,Set.image_pair,Jx,Jy]; rfl

lemma mem_Lg {n : ℕ} {g : Equiv.Perm (St (n+1))} : g ∈ Gp.Lg (aa (n+1)) (bb (n+1)) ↔
    ∃ p ∈ Gp.Lam (aa n) (bb n), Jn n p = g := by rw [← J_map]; exact Subgroup.mem_map

/-- The elements of L keep the first digit. -/
lemma Lg_zero {n : ℕ} {g : Equiv.Perm (St (n+1))} (h : g ∈ Gp.Lg (aa (n+1)) (bb (n+1)))
    (z : St (n+1)) : g z 0 = z 0 := by
  obtain ⟨p,_,rfl⟩ := mem_Lg.1 h
  rfl

lemma act_zero {n : ℕ} (c : Bool) (z : St (n+1)) : act (n+1) (eA c) z 0 = !z 0 := by
  revert z
  refine st_ind fun d u => ?_
  rw [act_rs]
  exact eg_zero c (cons d u)

/-- An element of Γ that keeps the first digit of one string is in L. -/
lemma Lg_of_fix {n : ℕ} {g : Equiv.Perm (St (n+1))} (h : g ∈ Gp.Gam (aa (n+1)) (bb (n+1)))
    {z : St (n+1)} (hz : g z 0 = z 0) : g ∈ Gp.Lg (aa (n+1)) (bb (n+1)) := by
  rcases Gp.dich (ss_one _) h with r | r
  · exact r
  · have := act_zero false (((aa (n+1))⁻¹*g) z)
    rw [Lg_zero r] at this
    have e : act (n+1) (eA false) (((aa (n+1))⁻¹*g) z) = g z := (aa (n+1)).apply_symm_apply (g z)
    rw [e,hz] at this
    cases q : z 0 <;> simp [q] at this

lemma aa_not {n : ℕ} : aa (n+1) ∉ Gp.Lg (aa (n+1)) (bb (n+1)) := fun h => by
  have a := Lg_zero h (fun _ => false)
  have b := act_zero (n := n) false (fun _ => false)
  exact Bool.false_ne_true (a.symm.trans b)

lemma lam_zero {n : ℕ} {p : Equiv.Perm (St (n+1))×Equiv.Perm (St (n+1))}
    (h : p ∈ Gp.Lam (aa (n+1)) (bb (n+1))) :
    ∃ e : Bool, ∀ z, p.1 z 0 = (z 0 ^^ e) ∧ p.2 z 0 = (z 0 ^^ e) := by
  induction h using Subgroup.closure_induction with
  | mem p hp =>
    refine ⟨true,fun z => ?_⟩
    rw [Bool.xor_true]
    rcases hp with rfl | rfl
    · exact ⟨act_zero _ z,act_zero _ z⟩
    · exact ⟨act_zero _ z,act_zero _ z⟩
  | one => exact ⟨false,fun z => by rw [Bool.xor_false]; exact ⟨rfl,rfl⟩⟩
  | mul p q _ _ hp hq =>
    obtain ⟨e,he⟩ := hp
    obtain ⟨f,hf⟩ := hq
    refine ⟨f ^^ e,fun z => ⟨?_,?_⟩⟩
    · exact (he (q.1 z)).1.trans (by rw [(hf z).1,Bool.xor_assoc])
    · exact (he (q.2 z)).2.trans (by rw [(hf z).2,Bool.xor_assoc])
  | inv p _ hp =>
    obtain ⟨e,he⟩ := hp
    refine ⟨e,fun z => ⟨?_,?_⟩⟩
    · have := (he (p.1⁻¹ z)).1
      rw [show p.1 (p.1⁻¹ z) = z from p.1.apply_symm_apply z] at this
      show p.1⁻¹ z 0 = _
      rw [this,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    · have := (he (p.2⁻¹ z)).2
      rw [show p.2 (p.2⁻¹ z) = z from p.2.apply_symm_apply z] at this
      show p.2⁻¹ z 0 = _
      rw [this,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

/-! ### The shares p_n -/

open Classical in
/-- H_n: the elements that keep the first digit. -/
noncomputable def Hn (n : ℕ) : Finset (Equiv.Perm (St n)) := univ.filter (· ∈ Gp.Lg (aa n) (bb n))
open Classical in
/-- The elements of H_n that fix a string. -/
noncomputable def Sn (n : ℕ) : Finset (Equiv.Perm (St n)) :=
  univ.filter fun g => g ∈ Gp.Lg (aa n) (bb n) ∧ ∃ z, g z = z
/-- **p_n**: the share of the elements of H_n that fix a string of n digits. -/
noncomputable def pn (n : ℕ) : ℝ := (#(Sn n):ℝ)/#(Hn n)

lemma mem_Hn {n : ℕ} {g : Equiv.Perm (St n)} : g ∈ Hn n ↔ g ∈ Gp.Lg (aa n) (bb n) := by
  classical
  rw [Hn,mem_filter]; exact and_iff_right (mem_univ _)
lemma mem_Sn {n : ℕ} {g : Equiv.Perm (St n)} :
    g ∈ Sn n ↔ g ∈ Gp.Lg (aa n) (bb n) ∧ ∃ z, g z = z := by
  classical
  rw [Sn,mem_filter]; exact and_iff_right (mem_univ _)
lemma Sn_sub (n : ℕ) : Sn n ⊆ Hn n := fun _ h => mem_Hn.2 (mem_Sn.1 h).1
lemma Hn_pos (n : ℕ) : (0:ℝ) < #(Hn n) := by
  have : 0 < #(Hn n) := card_pos.2 ⟨1,mem_Hn.2 (one_mem _)⟩
  exact_mod_cast this
lemma pn_nonneg (n : ℕ) : 0 ≤ pn n := by unfold pn; positivity
lemma pn_le_one (n : ℕ) : pn n ≤ 1 := by
  rw [pn,div_le_one (Hn_pos n)]; exact_mod_cast card_le_card (Sn_sub n)

lemma Jn_fix {n : ℕ} (p : Equiv.Perm (St n)×Equiv.Perm (St n)) :
    (∃ z, Jn n p z = z) ↔ (∃ w, p.1 w = w) ∨ ∃ w, p.2 w = w := by
  constructor
  · rintro ⟨z,hz⟩
    rw [← Fin.cons_self_tail z,Jn_cons] at hz
    have := (Fin.cons_injective2 hz).2
    cases q : z 0
    · rw [q] at this; exact Or.inl ⟨_,this⟩
    · rw [q] at this; exact Or.inr ⟨_,this⟩
  · rintro (⟨w,h⟩ | ⟨w,h⟩)
    · exact ⟨Fin.cons false w,(Jn_cons p false w).trans (congrArg _ h)⟩
    · exact ⟨Fin.cons true w,(Jn_cons p true w).trans (congrArg _ h)⟩

/-- **p_{n+1} ≤ p_n − p_n²/2.** -/
theorem pn_step (n : ℕ) : pn (n+2) ≤ pn (n+1)-pn (n+1)^2/2 := by
  classical
  have d := Gp.drop (ss_one (n+1)) (expo (n+1)) (Sn (n+1)) (Hn (n+1))
    (univ.filter (· ∈ Gp.Gam (aa (n+1)) (bb (n+1)))) (fun g => mem_Hn) (fun g => by simp)
    (Sn_sub _) (fun g hg => by
      obtain ⟨h,z,hz⟩ := mem_Sn.1 hg
      exact mem_Sn.2 ⟨inv_mem h,z,by rw [Equiv.Perm.inv_eq_iff_eq]; exact hz.symm⟩)
    (fun u v h hu => by
      obtain ⟨e,he⟩ := lam_zero h
      have a := (he fun _ => false).1
      rw [Lg_zero hu] at a
      have b := (he fun _ => false).2
      rw [← a] at b
      exact Lg_of_fix (Gp.lam_fst (Gp.lam_swap h)) b) aa_not
  refine le_trans (le_of_eq ?_) d
  let P : Finset (Equiv.Perm (St (n+1))×Equiv.Perm (St (n+1))) :=
    univ.filter (· ∈ Gp.Lam (aa (n+1)) (bb (n+1)))
  have h1 : Hn (n+2) = P.image (Jn (n+1)) := by
    ext g
    rw [mem_Hn,mem_Lg,mem_image]
    exact exists_congr fun p => and_congr_left fun _ => by simp [P]
  have h2 : Sn (n+2) = (P.filter fun p => p.1 ∈ Sn (n+1) ∨ p.2 ∈ Sn (n+1)).image (Jn (n+1)) := by
    ext g
    rw [mem_Sn,mem_Lg,mem_image]
    have key : ∀ p ∈ Gp.Lam (aa (n+1)) (bb (n+1)), ((∃ z, Jn (n+1) p z = z) ↔
        p.1 ∈ Sn (n+1) ∨ p.2 ∈ Sn (n+1)) := fun p hp => by
      rw [Jn_fix,mem_Sn,mem_Sn]
      have a : (∃ w, p.1 w = w) → p.1 ∈ Gp.Lg (aa (n+1)) (bb (n+1)) := fun ⟨w,hw⟩ =>
        Lg_of_fix (Gp.lam_fst hp) (congrFun hw 0)
      have b : (∃ w, p.2 w = w) → p.2 ∈ Gp.Lg (aa (n+1)) (bb (n+1)) := fun ⟨w,hw⟩ =>
        Lg_of_fix (Gp.lam_fst (Gp.lam_swap hp)) (congrFun hw 0)
      rw [and_iff_right_of_imp a,and_iff_right_of_imp b]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      exact ⟨p,by simp only [P,mem_filter,mem_univ,true_and]; exact ⟨hp,(key p hp).1 h⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      simp only [P,mem_filter,mem_univ,true_and] at hp
      exact ⟨⟨p,hp.1,rfl⟩,(key p hp.1).2 hp.2⟩
  rw [pn,h1,h2,card_image_of_injective _ (Jn_inj _),card_image_of_injective _ (Jn_inj _)]
  congr 1
  · rw [← Fintype.sum_prod_type' fun u v => Gp.ii (aa (n+1)) (bb (n+1)) u v*
      (if u ∈ Sn (n+1) ∨ v ∈ Sn (n+1) then (1:ℝ) else 0)]
    rw [filter_filter,card_filter]
    push_cast
    refine sum_congr rfl fun p _ => ?_
    unfold Gp.ii
    by_cases q : p ∈ Gp.Lam (aa (n+1)) (bb (n+1)) <;>
      by_cases r : p.1 ∈ Sn (n+1) ∨ p.2 ∈ Sn (n+1) <;> simp [q,r]
  · rw [← Fintype.sum_prod_type' fun u v => Gp.ii (aa (n+1)) (bb (n+1)) u v,card_filter]
    push_cast
    exact sum_congr rfl fun p _ => rfl

/-- **p_n ≤ 2/(n+1)** for n ≥ 1. -/
theorem pn_le (n : ℕ) : pn (n+1) ≤ 2/((n:ℝ)+2) := by
  induction n with
  | zero => exact (pn_le_one 1).trans (by norm_num)
  | succ n ih =>
    have a := pn_step n
    have b := pn_nonneg (n+1)
    have c : (2:ℝ)/((n:ℝ)+2) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have m : pn (n+1)-pn (n+1)^2/2 ≤ 2/((n:ℝ)+2)-(2/((n:ℝ)+2))^2/2 := by nlinarith
    refine (a.trans m).trans ?_
    push_cast
    rw [show 2/((n:ℝ)+2)-(2/((n:ℝ)+2))^2/2 = 2*((n:ℝ)+1)/((n:ℝ)+2)^2 by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
end Kol.Fx
#print axioms Kol.Fx.pn_le
