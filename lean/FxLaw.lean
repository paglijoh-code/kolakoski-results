import FxRand

/-!
# structure/fixed-columns, §3: Theorem A

* `lemma_four`: the law of g_V on n digits tends to the uniform law on H_n, at an explicit rate.
* `theorem_A_a`: the probability that a fair word fixes a string of n digits tends to p_n, and the
  probability that it fixes a column tends to 0.
* `five`: the mean of fix_n(V).
* `theorem_A_b`: the mean of f(V), and the share of words with f(V) ≥ δ.
-/

namespace Kol.Fx
open Finset
open DZ.Ray (R tl Agr cons)
open Kol.Ca (eg)
open scoped Kol.Ca Topology

/-! ### Means over words -/

/-- The mean of Φ over the 2^N words of length N. -/
noncomputable def mn (N : ℕ) (Φ : List Bool → ℝ) : ℝ := (∑ v : Fin N → Bool, Φ (List.ofFn v))/2^N

lemma mn_zero (Φ : List Bool → ℝ) : mn 0 Φ = Φ [] := by
  simp [mn]
lemma mn_succ (N : ℕ) (Φ : List Bool → ℝ) :
    mn (N+1) Φ = (mn N (fun V => Φ (false::V))+mn N (fun V => Φ (true::V)))/2 := by
  have e : ∑ v : Fin (N+1) → Bool, Φ (List.ofFn v) =
      ∑ v : Fin N → Bool, Φ (false::List.ofFn v)+∑ v : Fin N → Bool, Φ (true::List.ofFn v) := by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (N+1) => Bool),Fintype.sum_prod_type,
      Fintype.sum_bool,add_comm]
    congr 1 <;> refine sum_congr rfl fun v _ => ?_ <;> rw [List.ofFn_succ] <;> rfl
  rw [mn,mn,mn,e,pow_succ]; field_simp
lemma mn_mono (N : ℕ) {Φ Ψ : List Bool → ℝ} (h : ∀ V, V.length = N → Φ V ≤ Ψ V) :
    mn N Φ ≤ mn N Ψ :=
  div_le_div_of_nonneg_right (sum_le_sum fun v _ => h _ List.length_ofFn) (by positivity)
lemma mn_congr (N : ℕ) {Φ Ψ : List Bool → ℝ} (h : ∀ V, V.length = N → Φ V = Ψ V) :
    mn N Φ = mn N Ψ :=
  le_antisymm (mn_mono N fun V hV => (h V hV).le) (mn_mono N fun V hV => (h V hV).ge)
lemma mn_sum {ι : Type*} (N : ℕ) (s : Finset ι) (Φ : ι → List Bool → ℝ) :
    mn N (fun V => ∑ i ∈ s, Φ i V) = ∑ i ∈ s, mn N (Φ i) := by
  simp only [mn]; rw [sum_comm,sum_div]
lemma mn_mul (N : ℕ) (c : ℝ) (Φ : List Bool → ℝ) : mn N (fun V => c*Φ V) = c*mn N Φ := by
  simp only [mn]; rw [← mul_sum,mul_div_assoc]
open Classical in
lemma pr_mn (N : ℕ) (E : List Bool → Prop) : Sr.pr N E = mn N fun V => if E V then 1 else 0 := by
  rw [Sr.pr,mn,card_filter]; push_cast; rfl

/-- The product of the letters A, B along a word, first letter first applied. -/
def wA {Ω : Type*} (A B : Equiv.Perm Ω) : List Bool → Equiv.Perm Ω
  | [] => 1
  | c::V => wA A B V*(if c then B else A)

lemma TT_mean {Ω : Type*} (A B : Equiv.Perm Ω) (N : ℕ) (φ : Ω → ℝ) (z : Ω) :
    (TT A B)^[N] φ z = mn N fun V => φ (wA A B V z) := by
  induction N generalizing z with
  | zero => rw [mn_zero]; rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',TT,ih,ih,mn_succ]; rfl

lemma wA_ac (n : ℕ) (V : List Bool) : wA (aa n) (bb n) V = act n (gA V) := by
  induction V with
  | nil => exact (map_one (act n)).symm
  | cons c V ih =>
    rw [gA_cons,map_mul,← ih,wA]
    cases c <;> rfl

/-! ### Lemma 4 -/

section law
variable (n : ℕ)
/-- The group G_n for n+1 digits. -/
abbrev Gn := ↥(Gp.Gam (aa (n+1)) (bb (n+1)))
/-- g₁ in G_n. -/
def ga : Gn n := ⟨aa (n+1),Gp.a_mem⟩
/-- g₂ in G_n. -/
def gb : Gn n := ⟨bb (n+1),Gp.b_mem⟩
open Classical in
/-- The class of an element: does it change the first digit? -/
noncomputable def cl (g : Gn n) : Bool := decide (g.1 ∉ Gp.Lg (aa (n+1)) (bb (n+1)))

variable {n}
lemma mem_dig {g : Equiv.Perm (St (n+1))} (h : g ∈ Gp.Gam (aa (n+1)) (bb (n+1))) (z : St (n+1)) :
    g ∈ Gp.Lg (aa (n+1)) (bb (n+1)) ↔ g z 0 = z 0 := ⟨fun q => Lg_zero q z,Lg_of_fix h⟩
lemma cl_dig (g : Gn n) (z : St (n+1)) : (g.1 z 0) = (z 0 ^^ cl n g) := by
  classical
  by_cases q : g.1 ∈ Gp.Lg (aa (n+1)) (bb (n+1))
  · rw [show cl n g = false from decide_eq_false (not_not.2 q),Bool.xor_false]
    exact Lg_zero q z
  · rw [show cl n g = true from decide_eq_true q,Bool.xor_true]
    have := (mem_dig g.2 z).not.1 q
    revert this; cases g.1 z 0 <;> cases z 0 <;> simp
lemma cl_step (c : Bool) (g h : Gn n) (e : g.1 = act (n+1) (eA c)*h.1) : cl n g = !cl n h := by
  have a := cl_dig g fun _ => false
  have b := cl_dig h fun _ => false
  rw [e] at a
  have d := act_zero c (h.1 fun _ => false)
  rw [b] at d
  have := a.symm.trans d
  revert this; cases cl n g <;> cases cl n h <;> simp

lemma Lg_two : Gp.Lg (aa (n+1)) (bb (n+1)) ≤ Subgroup.closure
    {bb (n+1)*(aa (n+1))⁻¹,aa (n+1)*(bb (n+1)*(aa (n+1))⁻¹)*(aa (n+1))⁻¹} := by
  refine (Subgroup.closure_le _).2 ?_
  have y : bb (n+1)*(aa (n+1))⁻¹ ∈ Subgroup.closure
      {bb (n+1)*(aa (n+1))⁻¹,aa (n+1)*(bb (n+1)*(aa (n+1))⁻¹)*(aa (n+1))⁻¹} :=
    Subgroup.subset_closure (Or.inl rfl)
  rintro _ (rfl | rfl)
  · have y' : aa (n+1)*(bb (n+1)*(aa (n+1))⁻¹)*(aa (n+1))⁻¹ ∈ Subgroup.closure
        {bb (n+1)*(aa (n+1))⁻¹,aa (n+1)*(bb (n+1)*(aa (n+1))⁻¹)*(aa (n+1))⁻¹} :=
      Subgroup.subset_closure (Or.inr rfl)
    have := mul_mem (mul_mem (inv_mem y) y') y
    have e := Gp.a_sq (ss_one (n+1))
    rwa [show (bb (n+1)*(aa (n+1))⁻¹)⁻¹*(aa (n+1)*(bb (n+1)*(aa (n+1))⁻¹)*(aa (n+1))⁻¹)*
        (bb (n+1)*(aa (n+1))⁻¹) = (aa (n+1))⁻¹*bb (n+1) by
      have f : aa (n+1)*(bb (n+1)*(aa (n+1))⁻¹)*(aa (n+1))⁻¹ =
          (aa (n+1)*aa (n+1))*((aa (n+1))⁻¹*bb (n+1))*(aa (n+1)*aa (n+1))⁻¹ := by group
      rw [f,e]; group] at this
  · exact y

/-- The hypotheses of the gap for left multiplication on G_n. -/
lemma ok_law : Ok (Equiv.mulLeft (ga n)) (Equiv.mulLeft (gb n)) (cl n) where
  hA := fun z => cl_step false _ z rfl
  hB := fun z => cl_step true _ z rfl
  conn := fun z w h => by
    have m : (w*z⁻¹).1 ∈ Gp.Lg (aa (n+1)) (bb (n+1)) := by
      refine (mem_dig (w*z⁻¹).2 fun _ => false).2 ?_
      have a := cl_dig w (z⁻¹.1 fun _ => false)
      have b := cl_dig z (z⁻¹.1 fun _ => false)
      rw [show z.1 (z⁻¹.1 fun _ => false) = (fun _ => false : St (n+1)) from
        z.1.apply_symm_apply _,h] at b
      exact a.trans b.symm
    have m := Lg_two m
    have : ∀ g ∈ Subgroup.closure
        {bb (n+1)*(aa (n+1))⁻¹,aa (n+1)*(bb (n+1)*(aa (n+1))⁻¹)*(aa (n+1))⁻¹},
        ∃ e ∈ Subgroup.closure {Equiv.mulLeft (gb n)*(Equiv.mulLeft (ga n))⁻¹,
          Equiv.mulLeft (ga n)*(Equiv.mulLeft (gb n)*(Equiv.mulLeft (ga n))⁻¹)*
          (Equiv.mulLeft (ga n))⁻¹}, ∀ z : Gn n, (e z).1 = g*z.1 := fun g hg => by
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with rfl | rfl
        · exact ⟨_,Subgroup.subset_closure (Or.inl rfl),fun z => (mul_assoc _ _ _).symm⟩
        · refine ⟨_,Subgroup.subset_closure (Or.inr rfl),fun z => ?_⟩
          show aa (n+1)*(bb (n+1)*((aa (n+1))⁻¹*((aa (n+1))⁻¹*z.1))) = _
          group
      | one => exact ⟨1,one_mem _,fun z => (one_mul _).symm⟩
      | mul g h _ _ hg hh =>
        obtain ⟨e,m,he⟩ := hg
        obtain ⟨f,l,hf⟩ := hh
        exact ⟨e*f,mul_mem m l,fun z => by
          show (e (f z)).1 = _; rw [he,hf,mul_assoc]⟩
      | inv g _ hg =>
        obtain ⟨e,m,he⟩ := hg
        refine ⟨e⁻¹,inv_mem m,fun z => ?_⟩
        have := he (e⁻¹ z)
        rw [show e (e⁻¹ z) = z from e.apply_symm_apply z] at this
        rw [this,inv_mul_cancel_left]
    obtain ⟨e,he,h⟩ := this _ m
    exact ⟨e,he,Subtype.ext ((h z).trans (by
      show w.1*z.1⁻¹*z.1 = _; rw [inv_mul_cancel_right]))⟩

noncomputable instance : Fintype (Gn n) := Fintype.ofFinite _

lemma cd_law : cd (cl n) false = #(Hn (n+1)) := by
  classical
  refine card_nbij' (fun g => g.1) (fun g => if h : g ∈ Gp.Gam (aa (n+1)) (bb (n+1)) then ⟨g,h⟩
    else 1) (fun g hg => ?_) (fun g hg => ?_) (fun g _ => ?_) fun g hg => ?_
  · have := (mem_filter.1 hg).2
    exact mem_Hn.2 (not_not.1 (of_decide_eq_false this))
  · have := mem_Hn.1 hg
    beta_reduce
    rw [dite_eq_left (Gp.Lg_le this)]
    exact mem_filter.2 ⟨mem_univ _,decide_eq_false (not_not.2 this)⟩
  · beta_reduce; rw [dite_eq_left g.2]
  · beta_reduce; rw [dite_eq_left (Gp.Lg_le (mem_Hn.1 hg))]

lemma wA_law (V : List Bool) (z : Gn n) :
    (wA (Equiv.mulLeft (ga n)) (Equiv.mulLeft (gb n)) V z).1 = act (n+1) (gA V)*z.1 := by
  induction V generalizing z with
  | nil => show z.1 = act (n+1) 1*z.1; rw [map_one,one_mul]
  | cons c V ih =>
    rw [gA_cons,map_mul,mul_assoc]
    refine (ih _).trans ?_
    cases c <;> rfl

open Classical in
/-- **Lemma 4**, with a rate: for a fair word V of length 2k and w in H_n,
Pr(g_V = w on n digits) = 1/|H_n| up to exp(−k/(16|H_n|²)). -/
theorem lemma_four (k : ℕ) {w : Equiv.Perm (St (n+1))} (hw : w ∈ Hn (n+1)) :
    |Sr.pr (2*k) (fun V => act (n+1) (gA V) = w)-1/#(Hn (n+1))| ≤
      Real.exp (-(k/(16*(#(Hn (n+1)):ℝ)^2))) := by
  have m := mem_Hn.1 hw
  have := mixing (ok_law (n := n)) k ⟨w,Gp.Lg_le m⟩ 1
  rw [cd_law,TT_mean] at this
  have c : cl n 1 = cl n ⟨w,Gp.Lg_le m⟩ :=
    (decide_eq_false (not_not.2 (one_mem _))).trans (decide_eq_false (not_not.2 m)).symm
  rw [ite_eq_left c] at this
  rw [pr_mn]
  refine (le_of_eq ?_).trans this
  congr 2
  refine mn_congr _ fun V _ => ?_
  have e : (act (n+1) (gA V) = w) ↔
      wA (Equiv.mulLeft (ga n)) (Equiv.mulLeft (gb n)) V 1 = ⟨w,Gp.Lg_le m⟩ := by
    rw [Subtype.ext_iff,wA_law]
    show _ ↔ _*1 = w
    rw [mul_one]
  simp only [dl]
  by_cases q : act (n+1) (gA V) = w
  · rw [ite_eq_left q,ite_eq_left (e.1 q)]
  · rw [ite_eq_right q,ite_eq_right fun r => q (e.2 r)]
end law

/-! ### Theorem A(a) -/

/-- V fixes a string of n digits. -/
lemma fix_ac (n : ℕ) (V : List Bool) (v : St n) :
    Bf V (List.ofFn v) = List.ofFn v ↔ act n (gA V) v = v := by
  have e : List.ofFn v = ρ n (ex v) := congrArg List.ofFn (rs_ex v).symm
  rw [e,← pre_gw]
  have : act n (gA V) v = rs n (gw V (ex v)) := rfl
  rw [this,Ca.pre_agr]
  refine Iff.trans rs_agr.symm ?_
  rw [rs_ex]
lemma fix_iff (n : ℕ) (V : List Bool) :
    (∃ s : List Bool, s.length = n ∧ Bf V s = s) ↔ ∃ v, act n (gA V) v = v := by
  constructor
  · rintro ⟨s,rfl,h⟩
    refine ⟨fun i => s[i],(fix_ac _ V _).1 ?_⟩
    have e : (List.ofFn fun i : Fin s.length => s[i]) = s := by simp
    rw [e]; exact h
  · rintro ⟨v,h⟩
    exact ⟨_,List.length_ofFn,(fix_ac n V v).2 h⟩

open Filter in
/-- **Theorem A(a), strings**: for fair words V of even length N → ∞ and n ≥ 1, the probability that V
fixes a string of n digits tends to p_n. -/
theorem theorem_A_a (n : ℕ) : Tendsto
    (fun k => Sr.pr (2*k) fun V => ∃ s : List Bool, s.length = n+1 ∧ Bf V s = s) atTop
    (𝓝 (pn (n+1))) := by
  classical
  have e : ∀ k, (Sr.pr (2*k) fun V => ∃ s : List Bool, s.length = n+1 ∧ Bf V s = s) =
      ∑ w ∈ Sn (n+1), Sr.pr (2*k) fun V => act (n+1) (gA V) = w := fun k => by
    simp only [pr_mn]
    rw [← mn_sum]
    refine mn_congr _ fun V _ => ?_
    have g : act (n+1) (gA V) ∈ Gp.Gam (aa (n+1)) (bb (n+1)) := by
      rw [← wA_ac]
      clear * -
      induction V with
      | nil => exact one_mem _
      | cons c V ih => exact mul_mem ih (by cases c; exacts [Gp.a_mem,Gp.b_mem])
    have : (∃ s : List Bool, s.length = n+1 ∧ Bf V s = s) ↔ act (n+1) (gA V) ∈ Sn (n+1) := by
      rw [fix_iff,mem_Sn]
      exact ⟨fun ⟨v,h⟩ => ⟨Lg_of_fix g (congrFun h 0),v,h⟩,fun h => h.2⟩
    by_cases q : act (n+1) (gA V) ∈ Sn (n+1)
    · rw [ite_eq_left (this.2 q)]
      refine ((sum_eq_single_of_mem _ q fun b _ hb => ?_).trans ?_).symm
      · exact ite_eq_right (Ne.symm hb)
      · exact ite_eq_left rfl
    · rw [ite_eq_right fun r => q (this.1 r)]
      refine (sum_eq_zero fun w hw => ?_).symm
      refine ite_eq_right fun (e : act (n+1) (gA V) = w) => q ?_
      rw [e]; exact hw
  simp only [e]
  have : pn (n+1) = ∑ _w ∈ Sn (n+1), 1/(#(Hn (n+1)):ℝ) := by
    rw [sum_const,nsmul_eq_mul,pn]; ring
  rw [this]
  refine tendsto_finsetSum _ fun w hw => ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => lemma_four k (Sn_sub _ hw)) ?_
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  have H := Hn_pos (n+1)
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)

open Filter in
/-- **Theorem A(a), columns**: the probability that a fair word of length N fixes a column tends
to 0. -/
theorem theorem_A_a' : Tendsto (fun N => Sr.pr N fun V => ∃ u : R, gw V u = u) atTop (𝓝 0) := by
  have ev : Tendsto (fun k => Sr.pr (2*k) fun V => ∃ u : R, gw V u = u) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
    have b : pn (n+1) < ε := (pn_le n).trans_lt (by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hn; nlinarith)
    obtain ⟨K,hK⟩ := ((theorem_A_a n).eventually_lt_const b).exists_forall_of_atTop
    refine ⟨K,fun k hk => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Sr.pr_nonneg _ _)]
    refine (Sr.pr_mono _ fun V _ ⟨u,hu⟩ => ?_).trans_lt (hK k hk)
    exact ⟨ρ (n+1) u,List.length_ofFn,by rw [← pre_gw,hu]⟩
  rw [Metric.tendsto_atTop] at ev ⊢
  intro ε hε
  obtain ⟨K,hK⟩ := ev ε hε
  refine ⟨2*K,fun N hN => ?_⟩
  rcases Nat.even_or_odd N with ⟨k,rfl⟩ | h
  · rw [← two_mul]; exact hK k (by omega)
  · have : (Sr.pr N fun V => ∃ u : R, gw V u = u) = 0 := by
      rw [Sr.pr_congr N (F := fun _ => False) fun V hV =>
        iff_of_false (fun ⟨u,hu⟩ => odd_none (hV ▸ h) u hu) id]
      exact Sr.pr_false N fun _ => id
    rw [this,dist_self]; exact hε

/-! ### Theorem A(b) -/

section mean
/-- The class of a string: its first digit. -/
def c0 (n : ℕ) (z : St (n+1)) : Bool := z 0

lemma tran (n : ℕ) : ∀ u v : R, u 0 = v 0 →
    ∃ h ∈ Subgroup.closure {xK,yK}, Agr (n+1) (h u) v := by
  have lift : ∀ (a : Bool), ∀ g ∈ GG, ∃ h ∈ Subgroup.closure {xK,yK},
      ∀ u, h (cons a u) = cons a (g u) := fun a g hg => by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨c,rfl⟩ := hg
      by_cases q : c = a
      · subst q; exact ⟨xK,Subgroup.subset_closure (Or.inl rfl),x_app c⟩
      · have : c = !a := by revert q; cases c <;> cases a <;> simp
        subst this; exact ⟨yK,Subgroup.subset_closure (Or.inr rfl),y_app a⟩
    | one => exact ⟨1,one_mem _,fun _ => rfl⟩
    | mul g h _ _ hg hh =>
      obtain ⟨e,m,he⟩ := hg
      obtain ⟨f,l,hf⟩ := hh
      exact ⟨e*f,mul_mem m l,fun u => by show e (f _) = _; rw [hf,he]; rfl⟩
    | inv g _ hg =>
      obtain ⟨e,m,he⟩ := hg
      refine ⟨e⁻¹,inv_mem m,fun u => ?_⟩
      have := he (g⁻¹ u)
      rw [show g (g⁻¹ u) = u from g.apply_symm_apply u] at this
      rw [← this]; exact e.symm_apply_apply _
  have le : Subgroup.closure {xK,yK} ≤ GG := (Subgroup.closure_le _).2 (by
    rintro _ (rfl | rfl)
    · exact mul_mem (inv_mem (eg_GG _)) (eg_GG _)
    · exact mul_mem (eg_GG _) (inv_mem (eg_GG _)))
  induction n with
  | zero =>
    exact fun u v h => ⟨1,one_mem _,fun k hk => by
      obtain rfl : k = 0 := by omega
      exact h⟩
  | succ n ih =>
    intro u v h
    obtain ⟨g,hg,a⟩ : ∃ g ∈ GG, Agr (n+1) (g (tl u)) (tl v) := by
      by_cases q : tl u 0 = tl v 0
      · obtain ⟨g,hg,a⟩ := ih _ _ q
        exact ⟨g,le hg,a⟩
      · obtain ⟨g,hg,a⟩ := ih (eg false (tl u)) (tl v) (by
          rw [eg_zero]; revert q; cases tl u 0 <;> cases tl v 0 <;> simp)
        exact ⟨g*eg false,mul_mem (le hg) (eg_GG _),a⟩
    obtain ⟨e,he,f⟩ := lift (u 0) g hg
    refine ⟨e,he,?_⟩
    have := f (tl u)
    rw [DZ.Ray.cons_tl] at this
    rw [this,DZ.Ray.agr_succ]
    exact ⟨h,a⟩

/-- **Step 1**: the hypotheses of the gap for the strings of n + 1 digits. -/
lemma ok_str (n : ℕ) : Ok (aa (n+1)) (bb (n+1)) (c0 n) where
  hA := act_zero false
  hB := act_zero true
  conn := fun z w h => by
    obtain ⟨g,hg,a⟩ := tran n (ex z) (ex w) (by
      have r : ∀ z : St (n+1), ex z 0 = z 0 := fun z => dite_eq_left (Nat.succ_pos n)
      rw [r,r]; exact h)
    have key : ∃ e : Au, e.1 = g ∧ act (n+1) e ∈ Gp.Lg (aa (n+1)) (bb (n+1)) := by
      clear a
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with rfl | rfl
        · refine ⟨(eA false)⁻¹*eA true,rfl,?_⟩
          rw [map_mul,map_inv]; exact Gp.x_mem
        · refine ⟨eA true*(eA false)⁻¹,rfl,?_⟩
          rw [map_mul,map_inv]; exact Gp.y_mem
      | one => exact ⟨1,rfl,by rw [map_one]; exact one_mem _⟩
      | mul g h _ _ hg hh =>
        obtain ⟨e,rfl,m⟩ := hg
        obtain ⟨f,rfl,l⟩ := hh
        exact ⟨e*f,rfl,by rw [map_mul]; exact mul_mem m l⟩
      | inv g _ hg =>
        obtain ⟨e,rfl,m⟩ := hg
        exact ⟨e⁻¹,rfl,by rw [map_inv]; exact inv_mem m⟩
    obtain ⟨e,rfl,m⟩ := key
    refine ⟨_,Lg_two m,?_⟩
    rw [← rs_ex z,act_rs,← rs_ex w]
    exact rs_agr.2 a

lemma cd_str (n : ℕ) : cd (c0 n) false = 2^n := by
  have e : #(univ.filter fun z : St (n+1) => c0 n z = false) = Fintype.card (St n) :=
    card_nbij' (fun z => Fin.tail z) (fun v => Fin.cons (α := fun _ => Bool) false v)
      (fun _ _ => mem_coe.2 (mem_univ _)) (fun v _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _,rfl⟩))
      (fun z hz => by
        have : z 0 = false := (mem_filter.1 hz).2
        beta_reduce
        rw [← this]; exact Fin.cons_self_tail z)
      fun v _ => Fin.tail_cons _ _
  rw [cd,e]; simp

/-- **(5)**, for n + 1 digits and words of length N = 2k:
mean of fix_{n+1}(V) ≤ 2^{−n} + exp(−N·4^{−(n+1)}/8). -/
theorem five (n k : ℕ) :
    mn (2*k) (fixn (n+1)) ≤ 1/2^n+Real.exp (-(2*k:ℕ)/(4^(n+1)*8)) := by
  classical
  have e : ∀ V, fixn (n+1) V = 1/2^(n+1)*∑ z : St (n+1), dl z (wA (aa (n+1)) (bb (n+1)) V z) :=
    fun V => by
    rw [fixn,Sr.pr,card_filter]
    push_cast
    rw [div_eq_inv_mul,one_div]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    simp only [dl,wA_ac]
    by_cases q : act (n+1) (gA V) z = z
    · rw [ite_eq_left q,ite_eq_left ((fix_ac _ V z).2 q)]
    · rw [ite_eq_right q,ite_eq_right fun r => q ((fix_ac _ V z).1 r)]
  rw [mn_congr _ fun V _ => e V,mn_mul,mn_sum]
  have b : ∀ z : St (n+1), mn (2*k) (fun V => dl z (wA (aa (n+1)) (bb (n+1)) V z)) ≤
      1/2^n+Real.exp (-(2*k:ℕ)/(4^(n+1)*8)) := fun z => by
    have := (abs_le.1 (mixing (ok_str n) k z z)).2
    rw [TT_mean,ite_eq_left rfl,cd_str] at this
    have q : Real.exp (-(k/(16*((2^n:ℕ):ℝ)^2))) = Real.exp (-(2*k:ℕ)/(4^(n+1)*8)) := by
      congr 1
      push_cast
      rw [← pow_mul,mul_comm n 2,pow_mul,pow_succ]
      norm_num; field_simp; norm_num; ring
    rw [q] at this
    push_cast at this ⊢
    linarith
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => b z) (by positivity)).trans
    (le_of_eq ?_)
  rw [sum_const,card_univ]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  push_cast; field_simp

/-- **Theorem A(b)**: the mean of f(V) over the words of length N ≥ 2 is at most
10(log N/N)^{1/2}. -/
theorem theorem_A_b {N : ℕ} (hN : 2 ≤ N) : mn N ff ≤ 10*√(Real.log N/N) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have N2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have l0 : 0 < Real.log N := Real.log_pos (by linarith)
  have l2 : 1/2 < Real.log N := by
    have := Real.log_le_log (by norm_num) N2
    linarith [Real.log_two_gt_d9]
  rcases Nat.even_or_odd N with ⟨k,hk⟩ | h
  swap
  · rw [mn_congr N (Ψ := fun _ => 0*0) fun V hV => (ff_odd (hV ▸ h)).trans (by ring),mn_mul,zero_mul]
    positivity
  have one : mn N ff ≤ 1 := by
    refine (mn_mono N fun V _ => ff_le_one V).trans (le_of_eq ?_)
    simp [mn]
  set r := √(Real.log N/N) with hr
  have r2 : r^2 = Real.log N/N := Real.sq_sqrt (by positivity)
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  by_cases big : (N:ℝ) < 16*Real.log N
  · have : 1/16 < r^2 := by rw [r2,lt_div_iff₀ N0]; linarith
    refine one.trans ?_
    nlinarith
  push Not at big
  -- the largest n with 4^(n+1) ≤ N/(4 log N)
  have ex : ∃ m : ℕ, N/(4*Real.log N) < 4^m := pow_unbounded_of_one_lt _ (by norm_num)
  classical
  obtain ⟨m,hm,hmin⟩ : ∃ m : ℕ, N/(4*Real.log N) < 4^m ∧ ∀ j < m, ¬N/(4*Real.log N) < 4^j :=
    ⟨Nat.find ex,Nat.find_spec ex,fun j hj => Nat.find_min ex hj⟩
  have q4 : 4 ≤ N/(4*Real.log N) := by rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := by
    rcases m with _ | _ | n
    · exact absurd hm (by rw [pow_zero]; linarith)
    · exact absurd hm (by rw [zero_add,pow_one]; linarith)
    · exact ⟨n,rfl⟩
  have lo := not_lt.1 (hmin (n+1) (by omega))
  have a1 : (1:ℝ)/2^n ≤ 8*r := by
    have : (1/2^n:ℝ)^2 ≤ (8*r)^2 := by
      rw [mul_pow,r2,div_pow,one_pow,← pow_mul,mul_comm n 2,pow_mul,div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity),pow_add] at hm
      rw [show (8:ℝ)^2*(Real.log N/N)*(2^2)^n = 64*Real.log N*4^n/N by norm_num; ring,
        le_div_iff₀ N0]
      nlinarith
    exact le_of_sq_le_sq this (by positivity) |> fun h => h
  have a2 : Real.exp (-(N:ℝ)/(4^(n+1)*8)) ≤ 2*r := by
    have h1 : -(N:ℝ)/(4^(n+1)*8) ≤ -(Real.log N)/2 := by
      rw [le_div_iff₀ (by positivity)] at lo
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : Real.exp (-(Real.log N)/2)^2 = 1/N := by
      rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-(Real.log N)/2) = -Real.log N by push_cast; ring,
        Real.exp_neg,Real.exp_log N0,one_div]
    refine (Real.exp_le_exp.2 h1).trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [h2,mul_pow,r2,div_le_iff₀ N0]
    have : 2^2*(Real.log N/N)*N = 4*Real.log N := by field_simp; norm_num
    rw [this]; linarith
  have f := five n k
  rw [← two_mul] at hk
  rw [← hk] at f
  have := (mn_mono N fun V _ => ff_le_fixn (n+1) V).trans f
  linarith

/-- **Theorem A(b), second part**: the share of the words of length N ≥ 2 with f(V) ≥ δ is at most
10δ⁻¹(log N/N)^{1/2}. -/
theorem theorem_A_b' {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    Sr.pr N (fun V => δ ≤ ff V) ≤ 10*δ⁻¹*√(Real.log N/N) := by
  classical
  have : δ*Sr.pr N (fun V => δ ≤ ff V) ≤ mn N ff := by
    rw [pr_mn,← mn_mul]
    refine mn_mono N fun V _ => ?_
    split_ifs with h
    · rwa [mul_one]
    · rw [mul_zero]; exact ff_nonneg V
  have := this.trans (theorem_A_b hN)
  rw [show 10*δ⁻¹*√(Real.log N/N) = 10*√(Real.log N/N)/δ by ring,le_div_iff₀ hδ]
  linarith
end mean
end Kol.Fx
#print axioms Kol.Fx.theorem_A_a'
#print axioms Kol.Fx.theorem_A_b'
