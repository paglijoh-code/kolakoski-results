import RgNext

/-!
# structure/decoding-group-random-elements, §7: Theorem I for the group

The law of the number of fixed vertices at level h+3, given the action on level h+2.
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open GS (sc0 sc1)

/-- The action at level n+1 in terms of the action at level n. -/
lemma lev_sn {n : ℕ} (g : GS.G) (u : St n) (c : Bool) :
    ∃ d, lev (n+1) g (sn u c) = sn (lev n g u) d := by
  obtain ⟨z,hz⟩ : ∃ z, rs (n+1) z = sn u c := ⟨ex (sn u c),rs_ex _⟩
  have hu : rs n z = u := (sn_inj ((sn_rs z).symm.trans hz)).1
  exact ⟨ac g z n,by rw [← hz,lev_rs,sn_rs,← lev_rs,hu]⟩

lemma sn_co {n : ℕ} (a : Bool) (z : St n) (c : Bool) : sn (co a z) c = co a (sn z c) := (co_sn a z c).symm

/-- Fact (II): a fixed string of h+2 digits has its quartet fixed, and the four swap bits agree. -/
lemma quart : ∀ (h : ℕ) (g : GS.G) (z : St (h+2)), lev (h+2) g z = z →
    ∃ e, ∀ y, ini y = ini z → ∀ c, lev (h+3) g (sn y c) = sn y (c ^^ e) := by
  intro h
  have first : ∀ n (g : GS.G) (a : Bool) (z : St n), lev (n+1) g (co a z) = co a z → g ∈ GS.H ∧
      lev n (if a then sc1 g else sc0 g) z = z := fun n g a z hz => by
    have gH : g ∈ GS.H := mem_H_lev.1 (Lg_of_fix (lev_Ga _ g) (congrFun hz 0))
    refine ⟨gH,?_⟩
    rw [lev_sec _ gH] at hz
    have := (Fin.cons_injective2 ((Jn_cons _ a z).symm.trans hz)).2
    cases a
    · exact this
    · exact this
  induction h with
  | zero =>
    intro g z hz
    obtain ⟨a,y,rfl⟩ := co_eta z
    obtain ⟨gH,k⟩ := first 1 g a y hz
    obtain ⟨b,x,rfl⟩ := co_eta y
    obtain ⟨sH,_⟩ := first 0 _ b x k
    obtain ⟨e,he⟩ := lam_zero (lev_La 1 gH)
    have fl : ∀ i : Bool, (if i then sc1 g else sc0 g) ∈ GS.H := by
      have e0 : e = false := by
        have k0 := congrFun k 0
        cases a
        · have := (he (co b x)).1
          rw [show lev (0+1) (sc0 g) (co b x) 0 = _ from k0] at this
          exact (by decide : ∀ t e : Bool, t = (t ^^ e) → e = false) _ _ this
        · have := (he (co b x)).2
          rw [show lev (0+1) (sc1 g) (co b x) 0 = _ from k0] at this
          exact (by decide : ∀ t e : Bool, t = (t ^^ e) → e = false) _ _ this
      rw [e0] at he
      intro i
      cases i
      · exact mem_H_lev.1 (Lg_of_fix (lev_Ga _ (sc0 g)) (z := co b x)
          ((he _).1.trans (Bool.xor_false _)))
      · exact mem_H_lev.1 (Lg_of_fix (lev_Ga _ (sc1 g)) (z := co b x)
          ((he _).2.trans (Bool.xor_false _)))
    have z0 : ∀ g' : GS.G, g' ∈ Stb 0 := fun g' =>
      mem_Stb.2 (Equiv.ext fun u => funext fun i => i.elim0)
    have st : g ∈ Stb 2 := (Stb_succ gH).2 ⟨(Stb_succ (fl false)).2 ⟨z0 _,z0 _⟩,
      (Stb_succ (fl true)).2 ⟨z0 _,z0 _⟩⟩
    obtain ⟨v,hv⟩ := pat_stb.1 st
    obtain ⟨w,_,rfl⟩ := (Vk_ok 0 v).1 (mem_Vk.2 ⟨g,st,hv⟩)
    exact ⟨w fun _ => false,fun y _ c => (hv y c).trans (by
      rw [show lq w y = w (fun _ => false) from congrArg w (funext fun i => i.elim0)])⟩
  | succ h ih =>
    intro g z hz
    obtain ⟨a,y,rfl⟩ := co_eta z
    obtain ⟨gH,k⟩ := first _ g a y hz
    obtain ⟨e,he⟩ := ih _ y k
    refine ⟨e,fun x hx c => ?_⟩
    obtain ⟨b,x,rfl⟩ := co_eta x
    have q := (ini_co b x).symm.trans (hx.trans (ini_co a y))
    obtain ⟨rfl,q2⟩ := Fin.cons_injective2 q
    have r := he x q2 c
    rw [sn_co,sn_co,lev_sec _ gH]
    refine (Jn_cons _ b (sn x c)).trans ?_
    cases b
    · exact congrArg (co false) r
    · exact congrArg (co true) r

/-- A string with given first h digits. -/
def rp {h : ℕ} (u : St h) : St (h+2) := Fin.append (α := Bool) u fun _ : Fin 2 => false
lemma ini_rp {h : ℕ} (u : St h) : ini (rp u) = u := by funext i; simp [ini,rp]

/-- The fixed quartets of g at level h+2. -/
def Sf (h : ℕ) (g : GS.G) (u : St h) : Bool := decide (lev (h+2) g (rp u) = rp u)
/-- The swap bit of g on a fixed quartet. -/
def cf (h : ℕ) (g : GS.G) (u : St h) : Bool := swp (lev (h+3) g) (rp u)

lemma quart_fix {h : ℕ} {g : GS.G} {y z : St (h+2)} (hz : lev (h+2) g z = z) (e : ini y = ini z) :
    lev (h+2) g y = y := by
  obtain ⟨c,hc⟩ := quart h g z hz
  obtain ⟨d,hd⟩ := lev_sn (n := h+2) g y false
  exact (sn_inj (hd.symm.trans (hc y e false))).1
lemma Sf_iff {h : ℕ} {g : GS.G} (z : St (h+2)) : lev (h+2) g z = z ↔ Sf h g (ini z) = true := by
  rw [Sf,decide_eq_true_eq]
  exact ⟨fun k => quart_fix k (ini_rp _),fun k => quart_fix k (ini_rp _).symm⟩
lemma cf_eq {h : ℕ} {g : GS.G} {z : St (h+2)} (k : Sf h g (ini z) = true) (c : Bool) :
    lev (h+3) g (sn z c) = sn z (c ^^ cf h g (ini z)) := by
  obtain ⟨e,he⟩ := quart h g z ((Sf_iff z).2 k)
  have : cf h g (ini z) = e := by
    rw [cf,swp,he _ (ini_rp _),sn,Fin.snoc_last,Bool.false_xor]
  rw [this]; exact he z rfl c

lemma sum_sn {n : ℕ} (f : St (n+1) → ℕ) : ∑ z, f z = ∑ u, ∑ c, f (sn u c) := by
  let e : St (n+1) ≃ St n×Bool := ⟨fun z => (fun i => z i.castSucc,z (Fin.last n)),fun t => sn t.1 t.2,
    fun z => Fin.snoc_init_self (α := fun _ => Bool) z,fun t => Prod.ext
      (funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) _ _ _) (Fin.snoc_last (α := fun _ => Bool) _ _)⟩
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]; rfl
lemma sum_ini {h : ℕ} (f : St h → ℕ) : ∑ z : St (h+2), f (ini z) = 4*∑ u, f u := by
  have i2 : ∀ (u : St h) a b, ini (sn (sn u a) b) = u := fun u a b => by
    funext i
    show Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) u a) b (i.castSucc.castSucc) = _
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
  rw [sum_sn,sum_sn,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [i2,sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
  ring

/-- F_{h+2} = 4·(number of fixed quartets). -/
lemma fx_quart (h : ℕ) (g : GS.G) : fx (h+2) (lev (h+2) g) = 4*nm (Sf h g) := by
  classical
  rw [nm,card_filter,← sum_ini,fx]
  exact sum_congr rfl fun z _ => if_congr (Sf_iff z) rfl rfl

/-- F_{h+3} of g·k for k with pattern w. -/
lemma fx_next {h : ℕ} (g : GS.G) {k : Pn (h+3)} {w : St h → Bool} (hk : Pat k (lq w)) :
    fx (h+3) (lev (h+3) g*k) = 8*#{u | Sf h g u = true ∧ (cf h g u ^^ w u) = false} := by
  classical
  rw [card_filter,fx,sum_sn]
  have : ∀ z : St (h+2), (∑ c, if (lev (h+3) g*k) (sn z c) = sn z c then 1 else 0) =
      2*if Sf h g (ini z) = true ∧ (cf h g (ini z) ^^ w (ini z)) = false then 1 else 0 := fun z => by
    have a : ∀ c, (lev (h+3) g*k) (sn z c) = sn z c ↔
        Sf h g (ini z) = true ∧ (cf h g (ini z) ^^ w (ini z)) = false := fun c => by
      rw [show (lev (h+3) g*k) (sn z c) = lev (h+3) g (sn z (c ^^ w (ini z))) from
        congrArg (lev (h+3) g) (hk z c)]
      by_cases s : Sf h g (ini z) = true
      · rw [cf_eq s,and_iff_right s]
        constructor
        · intro q
          exact (by decide : ∀ c x y : Bool, ((c ^^ x) ^^ y) = c → (y ^^ x) = false) _ _ _ (sn_inj q).2
        · intro q
          congr 1
          revert q
          generalize w (ini z) = x
          generalize cf h g (ini z) = y
          revert c x y; decide
      · refine iff_of_false (fun q => ?_) fun q => s q.1
        obtain ⟨d,hd⟩ := lev_sn (n := h+2) g z (c ^^ w (ini z))
        exact s ((Sf_iff z).1 (sn_inj (hd.symm.trans q)).1)
    rw [Fintype.sum_bool,if_congr (a true) rfl rfl,if_congr (a false) rfl rfl,two_mul]
  rw [sum_congr rfl fun z _ => this z,← mul_sum,
    sum_ini fun u => if Sf h g u = true ∧ (cf h g u ^^ w u) = false then 1 else 0]
  ring

/-- Z_{h+3} − Z_{h+2} is the sum of the signs s_Q. -/
lemma X_fx {h : ℕ} (g : GS.G) {k : Pn (h+3)} {w : St h → Bool} (hk : Pat k (lq w)) :
    ((fx (h+3) (lev (h+3) g*k) : ℝ)-fx (h+2) (lev (h+2) g))/4 = Xs (Sf h g) (cf h g) w := by
  classical
  have a : ∀ u, (if Sf h g u = true then si (cf h g u)*si (w u) else 0) =
      2*(if Sf h g u = true ∧ (cf h g u ^^ w u) = false then (1:ℝ) else 0)-
        if Sf h g u = true then 1 else 0 := fun u => by
    rw [← si_xor]
    cases Sf h g u <;> cases (cf h g u ^^ w u) <;> norm_num [si]
  rw [fx_next g hk,fx_quart,Xs,sum_filter,sum_congr rfl fun u _ => a u,sum_sub_distrib,← mul_sum,
    nm,card_filter,card_filter]
  push_cast
  ring

/-- The elements of Γ_{n+1} with the same action as q on the first n digits. -/
def Same {n : ℕ} (q p : Pn (n+1)) : Prop :=
  p ∈ Ga (n+1) ∧ ∀ z, (fun i : Fin n => p z i.castSucc) = fun i => q z i.castSucc
open Classical in
/-- These elements as a finite set. -/
noncomputable def Fib {n : ℕ} (q : Pn (n+1)) : Finset (Pn (n+1)) := univ.filter (Same q)

/-- **The coset law**: given the action on level n, the elements are q·k with k in S_n/S_{n+1}. -/
lemma fib_sum {n : ℕ} {q : Pn (n+1)} (hq : q ∈ Ga (n+1)) (f : Pn (n+1) → ℝ) :
    ∑ p ∈ Fib q, f p = ∑ k ∈ Ker n, f (q*k) := by
  classical
  obtain ⟨g,rfl⟩ : q ∈ (lev (n+1)).range := lev_range (n+1) ▸ hq
  have key : ∀ k : Pn (n+1), k ∈ Ker n ↔ lev (n+1) g*k ∈ Fib (lev (n+1) g) := fun k => by
    rw [Fib,mem_filter,and_iff_right (mem_univ _),Ker,mem_filter,and_iff_right (mem_univ _)]
    refine and_congr ⟨fun h => mul_mem hq h,fun h => (Subgroup.mul_mem_cancel_left _ hq).1 h⟩ ?_
    refine forall_congr' fun z => ?_
    obtain ⟨u,c,rfl⟩ := sn_eta z
    obtain ⟨v,d,e⟩ := sn_eta (k (sn u c))
    have i : ∀ (u : St n) c, (fun i : Fin n => sn u c i.castSucc) = u := fun u c =>
      funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) _ _ _
    obtain ⟨x,hx⟩ := lev_sn g v d
    obtain ⟨y,hy⟩ := lev_sn g u c
    rw [show (lev (n+1) g*k) (sn u c) = lev (n+1) g (k (sn u c)) from rfl,e,hx,hy,i,i,i,i]
    exact (lev n g).injective.eq_iff.symm
  refine (sum_bij (fun k _ => lev (n+1) g*k) (fun k hk => (key k).1 hk) (fun a _ b _ h => mul_left_cancel h)
    (fun p hp => ⟨(lev (n+1) g)⁻¹*p,(key _).2 (by rwa [mul_inv_cancel_left]),mul_inv_cancel_left _ _⟩)
    fun _ _ => rfl).symm

/-- **The mean given g_{h+2}**, for the uniform law. -/
noncomputable def Cm (h : ℕ) (g : GS.G) (f : Pn (h+3) → ℝ) : ℝ :=
  (∑ p ∈ Fib (lev (h+3) g), f p)/#(Fib (lev (h+3) g))

lemma Cm_eq (h : ℕ) (g : GS.G) (φ : ℝ → ℝ) :
    Cm h g (fun p => φ (((fx (h+3) p : ℝ)-fx (h+2) (lev (h+2) g))/4)) =
      Em h fun w => φ (Xs (Sf h g) (cf h g) w) := by
  classical
  have key : ∀ ψ : ℝ → ℝ, ∑ p ∈ Fib (lev (h+3) g), ψ (((fx (h+3) p : ℝ)-fx (h+2) (lev (h+2) g))/4) =
      Sm h fun w => ψ (Xs (Sf h g) (cf h g) w) := fun ψ => by
    rw [fib_sum (lev_Ga _ g),Sm,← sum_filter]
    have ex : ∀ w, okq h w → ∃ k ∈ Ker (h+2), Pat k (lq w) := fun w ho => by
      obtain ⟨k,a,b⟩ := (Vk_ok h _).2 ⟨w,ho,rfl⟩
      exact ⟨k,mem_Ker.2 ⟨a,_,b⟩,b⟩
    choose κ hκ pκ using ex
    refine (sum_bij (fun w hw => κ w (mem_filter.1 hw).2) (fun w hw => hκ w _)
      (fun a ha b hb e => ?_) (fun k hk => ?_) fun w hw => ?_).symm
    · have q := pκ a (mem_filter.1 ha).2
      rw [e] at q
      exact lq_inj (pat_fun q (pκ b _))
    · obtain ⟨a,v,hv⟩ := mem_Ker.1 hk
      obtain ⟨w,ho,rfl⟩ := (Vk_ok h v).1 ⟨k,a,hv⟩
      exact ⟨w,mem_filter.2 ⟨mem_univ _,ho⟩,pat_inj (pκ w ho) hv⟩
    · exact congrArg ψ (X_fx g (pκ w _)).symm
  have c := key fun _ => 1
  rw [sum_const,nsmul_eq_mul,mul_one] at c
  rw [Cm,key φ,c]; rfl

/-- **Theorem I, formula (6).** -/
theorem theorem_I (h : ℕ) (g : GS.G) (t : ℝ) :
    Cm h g (fun p => Real.exp (-t*(((fx (h+3) p : ℝ)-fx (h+2) (lev (h+2) g))/4))) =
      Real.cosh t^(fx (h+2) (lev (h+2) g)/4)*Cp t h (Sf h g) (cf h g) := by
  rw [Cm_eq h g fun x => Real.exp (-t*x),X_exp,fx_quart,Nat.mul_div_cancel_left _ (by norm_num)]
/-- **Theorem I, the moments**: given g_j, the increment Z_{j+1} − Z_j has mean 0, second moment Z_j and
third moment 0. -/
theorem theorem_I_moments (h : ℕ) (g : GS.G) :
    Cm h g (fun p => ((fx (h+3) p : ℝ)-fx (h+2) (lev (h+2) g))/4) = 0 ∧
    Cm h g (fun p => (((fx (h+3) p : ℝ)-fx (h+2) (lev (h+2) g))/4)^2) = (fx (h+2) (lev (h+2) g) : ℝ)/4 ∧
    Cm h g (fun p => (((fx (h+3) p : ℝ)-fx (h+2) (lev (h+2) g))/4)^3) = 0 := by
  refine ⟨(Cm_eq h g fun x => x).trans (X_one _ _),?_,(Cm_eq h g fun x => x^3).trans (X_three _ _)⟩
  rw [Cm_eq h g fun x => x^2,X_two,fx_quart]
  push_cast; ring

lemma even_four (w : St 2 → Bool) (z : St 0) (e : (w (co false (co false z)) ^^ w (co false (co true z))) =
    (w (co true (co false z)) ^^ w (co true (co true z)))) :
    #{u | w u = false} = 0 ∨ #{u | w u = false} = 2 ∨ #{u | w u = false} = 4 := by
  classical
  have s : ∀ {h : ℕ} (F : St (h+1) → ℕ), ∑ u, F u = ∑ u, F (co true u)+∑ u, F (co false u) := fun F => by
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]; rfl
  have o : ∀ F : St 0 → ℕ, ∑ u, F u = F z := fun F =>
    Fintype.sum_eq_single z fun u hu => absurd (funext fun i => i.elim0) hu
  rw [card_filter,s,s,s,o,o,o,o]
  revert e
  generalize w (co false (co false z)) = p
  generalize w (co false (co true z)) = q
  generalize w (co true (co false z)) = r
  generalize w (co true (co true z)) = s
  revert p q r s; decide

/-- F₅ takes only the values 0, 8, 16, 32. -/
theorem F_five {p : Pn 5} (hp : p ∈ Ga 5) : fx 5 p = 0 ∨ fx 5 p = 8 ∨ fx 5 p = 16 ∨ fx 5 p = 32 := by
  classical
  obtain ⟨g,rfl⟩ : p ∈ (lev 5).range := lev_range 5 ▸ hp
  have one : ∀ (h : ℕ) (g : GS.G), fx (h+3) (lev (h+3) g) =
      8*#{u | Sf h g u = true ∧ cf h g u = false} := fun h g => by
    have := fx_next (h := h) g (k := 1) (w := fun _ => false) pat_one
    simpa using this
  have le : ∀ (h : ℕ) (g : GS.G), #{u | Sf h g u = true ∧ cf h g u = false} ≤ nm (Sf h g) := fun h g =>
    card_le_card fun u hu => by
      rw [mem_filter] at hu ⊢; exact ⟨hu.1,hu.2.1⟩
  have a5 := one 2 g
  have a4 := one 1 g
  have b4 := fx_quart 2 g
  have l5 := le 2 g
  have l4 := le 1 g
  have m4 : nm (Sf 1 g) ≤ 2 := (card_le_univ _).trans (le_of_eq (by decide))
  change fx 5 (lev 5 g) = _ at a5
  change fx 4 (lev 4 g) = _ at a4
  change fx 4 (lev 4 g) = _ at b4
  by_cases f : nm (Sf 2 g) = 4
  · have all : ∀ u, Sf 2 g u = true := fun u => by
      have : univ.filter (fun u => Sf 2 g u = true) = univ :=
        eq_univ_of_card _ (f.trans (by decide))
      have q := mem_univ u
      rw [← this] at q
      exact (mem_filter.1 q).2
    have st : g ∈ Stb 4 := mem_Stb.2 (Equiv.ext fun z => (Sf_iff z).2 (all _))
    obtain ⟨v,hv⟩ := pat_stb.1 st
    obtain ⟨w,ho,rfl⟩ := (Vk_ok 2 v).1 (mem_Vk.2 ⟨g,st,hv⟩)
    have cw : ∀ u, cf 2 g u = w u := fun u => by
      have := congrFun (pat_swp hv) (rp u)
      refine this.trans (congrArg w (ini_rp u))
    have n : #{u | Sf 2 g u = true ∧ cf 2 g u = false} = #{u | w u = false} :=
      congrArg card (filter_congr fun u _ => by rw [all,cw]; exact and_iff_right rfl)
    have := even_four w (fun _ => false) (ho.2.2 rfl)
    rw [a5,n]
    omega
  · omega

#print axioms theorem_I
#print axioms theorem_I_moments
#print axioms F_five
end Kol.Rg
