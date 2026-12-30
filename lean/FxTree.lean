import FxBase

/-!
# structure/fixed-columns, §2: Lemmas 1, 2 and 3 with their consequences
-/

namespace Kol.Fx
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl cp Agr Cy fm cons)
open scoped Kol.Ca
open Kol.Ca (eg cy)

/-! ### Lemma 1: the survival tree -/

/-- L₀, …, L_m are all even for the string t of m digits. -/
def Sv (V t : List Bool) : Prop := ∀ i ≤ t.length, Even (Wf V (t.take i)).length

/-- **Z_m**: the number of strings s₁…s_m for which L₀, …, L_m are all even. -/
noncomputable def Zm (V : List Bool) (m : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter fun s : Fin m → Bool => Sv V (ofFn s)).card

lemma Bf_fix (V s : List Bool) : Bf V s = s ↔ ∀ i < s.length, Even (Wf V (s.take i)).length := by
  induction s generalizing V with
  | nil => simp [Bf]
  | cons c s ih =>
    rw [Bf,List.cons.injEq,ih,List.length_cons,Nat.forall_lt_succ_left]
    refine and_congr ?_ Iff.rfl
    show _ ↔ Even V.length
    rw [← bodd_even]
    cases c <;> cases V.length.bodd <;> simp

lemma Bf_fix_take (V s : List Bool) (n : ℕ) (h : s.length = n+1) :
    Bf V s = s ↔ Sv V (s.take n) := by
  rw [Bf_fix,Sv,h,length_take,h,min_eq_left (by omega)]
  constructor
  · intro k i hi
    rw [take_take,min_eq_left hi]; exact k i (by omega)
  · intro k i hi
    have := k i (by omega)
    rwa [take_take,min_eq_left (by omega)] at this

lemma pr_Zm (V : List Bool) (m : ℕ) : Sr.pr m (Sv V) = Zm V m/2^m := rfl

/-- **Lemma 1**: Z₀ = 1 for |V| even. -/
theorem Zm_zero {V : List Bool} (h : Even V.length) : Zm V 0 = 1 := by
  classical
  have : ∀ s : Fin 0 → Bool, Sv V (ofFn s) := fun s i hi => by
    have : i = 0 := by simpa using hi
    subst this; exact h
  rw [Zm,Finset.filter_true_of_mem fun s _ => this s]; rfl

/-- **Lemma 1**: whether ta survives does not depend on a. So a surviving string has two or no
surviving extensions. -/
theorem Sv_snoc (V t : List Bool) (a : Bool) :
    Sv V (t++[a]) ↔ Sv V t ∧ Even (valsum (Wf V t)) := by
  have e : Wf V (t++[a]) = E a (Wf V t) := by rw [Wf_ap]; rfl
  constructor
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · have := h i (by simp; omega)
      rwa [take_append_of_le_length hi] at this
    · have := h (t.length+1) (by simp)
      rwa [take_of_length_le (by simp),e,len_E] at this
  · rintro ⟨h,k⟩ i hi
    rw [length_append,length_singleton] at hi
    rcases Nat.lt_or_ge i (t.length+1) with q | q
    · rw [take_append_of_le_length (by omega)]; exact h i (by omega)
    · rw [take_of_length_le (by simp; omega),e,len_E]; exact k

/-- **Lemma 1**: fix_n(V) = Z_{n−1}/2^{n−1}. -/
theorem fixn_Zm (V : List Bool) (n : ℕ) : fixn (n+1) V = Zm V n/2^n := by
  rw [← pr_Zm,← Sr.pr_take,fixn]
  exact Sr.pr_congr _ fun s hs => Bf_fix_take V s n hs

lemma Zm_pos {V : List Bool} {m : ℕ} : Zm V m ≠ 0 ↔ ∃ s : R, Sv V (ρ m s) := by
  classical
  rw [Zm,Finset.card_ne_zero]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨x,hx⟩ := DZ.Ray.exists_ray (ofFn s)
    refine ⟨x,?_⟩
    rw [length_ofFn] at hx
    rw [hx]; exact (Finset.mem_filter.1 hs).2
  · rintro ⟨s,hs⟩
    exact ⟨fun i => s i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hs⟩⟩

lemma Sv_fix (V : List Bool) (n : ℕ) (s : R) : Sv V (ρ n s) ↔ ρ (n+1) (gw V s) = ρ (n+1) s := by
  rw [pre_gw,Bf_fix_take V _ n (DZ.Ray.length_pre _ _)]
  have : (ρ (n+1) s).take n = ρ n s := by
    rw [DZ.Ray.pre_succ,take_append_of_le_length (DZ.Ray.length_pre _ _).ge,
      take_of_length_le (DZ.Ray.length_pre _ _).le]
  rw [this]

lemma closed_pre (n : ℕ) (V : List Bool) : IsClosed {s : R | ρ n (gw V s) = ρ n s} := by
  have : {s : R | ρ n (gw V s) = ρ n s} = ⋂ k ∈ Finset.range n, {s : R | gw V s k = s k} := by
    ext s; rw [mem_ofPred_eq,Ca.pre_agr]; simp [DZ.Ray.Agr]
  rw [this]
  refine isClosed_biInter fun k _ => isClosed_eq ?_ (continuous_apply k)
  exact (continuous_apply k).comp (Au_cont (gw_Au V))

/-- **Lemma 1**: V fixes no column if and only if Z_m = 0 for some m. -/
theorem lemma_one (V : List Bool) : (∀ s, gw V s ≠ s) ↔ ∃ m, Zm V m = 0 := by
  constructor
  · intro h
    by_contra q
    push Not at q
    have a := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => {s : R | ρ n (gw V s) = ρ n s})
      (fun n s hs => Ca.pre_agr.2 ((Ca.pre_agr.1 hs).mono (by omega)))
      (fun n => by
        obtain ⟨s,hs⟩ := Zm_pos.1 (q n)
        exact ⟨s,Ca.pre_agr.2 ((Ca.pre_agr.1 ((Sv_fix V n s).1 hs)).mono (by omega))⟩)
      (closed_pre 0 V).isCompact (fun n => closed_pre n V)
    obtain ⟨s,hs⟩ := a
    exact h s (ext_pre fun n => mem_iInter.1 hs n)
  · rintro ⟨m,h⟩ s hs
    exact (Zm_pos.2 ⟨s,(Sv_fix V m s).2 (by rw [hs])⟩) h

/-- In the form of §7: V fixes no string of n+1 digits if and only if Z_n = 0. -/
theorem none_iff (V : List Bool) (n : ℕ) :
    Zm V n = 0 ↔ ∀ s : List Bool, s.length = n+1 → Bf V s ≠ s := by
  rw [← not_iff_not,← ne_eq,Zm_pos]; push Not
  constructor
  · rintro ⟨s,h⟩
    refine ⟨ρ (n+1) s,DZ.Ray.length_pre _ _,?_⟩
    rw [← pre_gw]; exact (Sv_fix V n s).1 h
  · rintro ⟨s,h,k⟩
    obtain ⟨x,hx⟩ := DZ.Ray.exists_ray s
    rw [h] at hx
    exact ⟨x,(Sv_fix V n x).2 (by rw [pre_gw,hx,k])⟩

/-! ### Lemma 2: symmetries -/

/-- The share of the columns whose first n digits a map fixes. -/
noncomputable def fn (n : ℕ) (e : Equiv.Perm R) : ℝ := fm.real {u : R | Agr n (e u) u}
lemma fixn_fn (n : ℕ) (V : List Bool) : fixn n V = fn n (gw V) := by
  rw [fixn_fm,fn]; simp only [Ca.pre_agr]
lemma meas_fn (n : ℕ) {e : Equiv.Perm R} (h : e ∈ Au) : MeasurableSet {u : R | Agr n (e u) u} := by
  have : {u : R | Agr n (e u) u} = ⋂ k ∈ Finset.range n, {s : R | e s k = s k} := by
    ext s; simp [DZ.Ray.Agr]
  rw [this]
  refine Finset.measurableSet_biInter _ fun k _ => IsClosed.measurableSet ?_
  exact isClosed_eq ((continuous_apply k).comp (Au_cont h)) (continuous_apply k)

/-- Conjugate maps fix equal shares. -/
lemma fn_conj {k e : Equiv.Perm R} (hk : k ∈ Au) (he : e ∈ Au) (n : ℕ) :
    fn n (k*e*k⁻¹) = fn n e := by
  rw [fn,fn,← (Au_mp (inv_mem hk)).measureReal_preimage (meas_fn n he).nullMeasurableSet]
  congr 1; ext u
  show Agr n (k (e (k⁻¹ u))) u ↔ Agr n (e (k⁻¹ u)) (k⁻¹ u)
  rw [← hk n (e (k⁻¹ u))]; simp
lemma Fz_conj {k e : Equiv.Perm R} (hk : k ∈ Au) (he : e ∈ Au) :
    fm.real (Fz (k*e*k⁻¹)) = fm.real (Fz e) := by
  rw [← (Au_mp (inv_mem hk)).measureReal_preimage (Fz_meas he).nullMeasurableSet]
  congr 1; ext u
  show k (e (k⁻¹ u)) = u ↔ e (k⁻¹ u) = k⁻¹ u
  rw [Equiv.Perm.eq_inv_iff_eq]

lemma gw_rot (U V : List Bool) : gw (V++U) = gw U*gw (U++V)*(gw U)⁻¹ := by
  rw [gw_app,gw_app]; group

/-- **Lemma 2(a)**: a word and its cyclic rotations. -/
theorem lemma_two_a (U V : List Bool) : (∀ n, fixn n (V++U) = fixn n (U++V)) ∧ ff (V++U) = ff (U++V) :=
  ⟨fun n => by rw [fixn_fn,gw_rot,fn_conj (gw_Au _) (gw_Au _),fixn_fn],by
    rw [ff,gw_rot,Fz_conj (gw_Au _) (gw_Au _),ff]⟩

lemma JJ_sq : JJ*JJ = 1 := Equiv.ext fun x => DZ.Ray.cp_cp x
lemma JJ_inv : JJ⁻¹ = JJ := inv_eq_of_mul_eq_one_left JJ_sq
lemma JJ_eg (c : Bool) : JJ*eg c*JJ = (eg c)⁻¹ := Equiv.ext fun x => DZ.Ray.cp_g_cp c x

/-- **g_{rev(V)} = J g_V⁻¹ J.** -/
theorem gw_rev (V : List Bool) : gw V.reverse = JJ*(gw V)⁻¹*JJ := by
  induction V with
  | nil => rw [reverse_nil,gw_nil,inv_one,mul_one,JJ_sq]
  | cons c V ih =>
    rw [reverse_cons,gw_app,ih,gw_one,gw_cons',mul_inv_rev,← JJ_eg]
    have := JJ_sq
    calc eg c*(JJ*(gw V)⁻¹*JJ) = (JJ*JJ)*eg c*(JJ*(gw V)⁻¹*JJ) := by rw [this,one_mul]
      _ = _ := by group

lemma Fz_inv (e : Equiv.Perm R) : Fz e⁻¹ = Fz e := by
  ext u; rw [mem_Fz,mem_Fz,Equiv.Perm.inv_eq_iff_eq]; exact eq_comm
lemma fn_inv {e : Equiv.Perm R} (h : e ∈ Au) (n : ℕ) : fn n e⁻¹ = fn n e := by
  rw [fn,fn]; congr 1; ext u
  show Agr n (e⁻¹ u) u ↔ Agr n (e u) u
  rw [← h n,show e (e⁻¹ u) = u from e.apply_symm_apply u]
  exact ⟨DZ.Ray.Agr.symm,DZ.Ray.Agr.symm⟩

/-- **Lemma 2(b)**: a word and its reversal. -/
theorem lemma_two_b (V : List Bool) :
    (∀ n, fixn n V.reverse = fixn n V) ∧ ff V.reverse = ff V ∧ Fz (gw V.reverse) = JJ '' Fz (gw V) := by
  have e : gw V.reverse = JJ*(gw V)⁻¹*JJ⁻¹ := by rw [gw_rev,JJ_inv]
  refine ⟨fun n => ?_,?_,?_⟩
  · rw [fixn_fn,e,fn_conj JJ_Au (inv_mem (gw_Au V)),fn_inv (gw_Au V),fixn_fn]
  · rw [ff,e,Fz_conj JJ_Au (inv_mem (gw_Au V)),Fz_inv,ff]
  · rw [← Fz_inv (gw V)]
    ext u
    rw [mem_Fz,e]
    show JJ ((gw V)⁻¹ (JJ⁻¹ u)) = u ↔ _
    rw [← Equiv.Perm.eq_inv_iff_eq]
    exact ⟨fun h => ⟨JJ⁻¹ u,h,by simp⟩,by
      rintro ⟨x,h,rfl⟩
      rwa [show JJ⁻¹ (JJ x) = x from JJ.symm_apply_apply x]⟩

/-! ### Lemma 3: halving -/

lemma X_val (c : Bool) (w : List Bool) : Od.X val c w = E c w := by
  induction w generalizing c with
  | nil => rfl
  | cons x w ih => rw [Od.X,ih]; rfl
lemma S_val (w : List Bool) : Od.S val w = valsum w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [Od.S_cons,ih,valsum_cons]

/-- **(4)**: L_{i+2} + L′_{i+2} = 9L_i/2, where U = W_{i−1} and L_i = χ(U) is even. -/
theorem four (U : List Bool) (c b : Bool) (h : Even (valsum U)) :
    2*(valsum (E b (E c U))+valsum (E b (E (!c) U))) = 9*valsum U := by
  have := Sr.two_up (v := val) c b U (by rw [S_val]; exact h.two_dvd)
  simp only [X_val,S_val,show val false = 1 from rfl,show val true = 2 from rfl] at this
  omega

/-- The exponent falls for at least one of the two values of the digit. -/
lemma fall {U : List Bool} {k : ℕ} (h : ¬ 2^(k+2) ∣ valsum U) (e : Even (valsum U)) (b : Bool) :
    ∃ a, ¬ 2^(k+1) ∣ valsum (E b (E a U)) := by
  by_contra q
  push Not at q
  have f := four U false b e
  refine h ((Nat.Coprime.dvd_mul_left (m := 9) ?_).1 ?_)
  · exact Nat.Coprime.pow_left _ (by norm_num)
  · rw [← f,pow_succ' 2 (k+1)]
    exact mul_dvd_mul_left 2 (dvd_add (q false) (q true))

lemma ff_four {V : List Bool} (h : Even V.length) (e : Even (valsum V)) :
    ff V = ((ff (E false (E false V))+ff (E false (E true V)))/2+
      (ff (E true (E false V))+ff (E true (E true V)))/2)/2 := by
  rw [ff_mean h,ff_mean (V := E false V) (by rw [len_E]; exact e),
    ff_mean (V := E true V) (by rw [len_E]; exact e)]; ring

/-- **Lemma 3**, k = 0. -/
theorem lemma_three_zero {V : List Bool} (h : Odd (valsum V)) (s : R) : gw V s ≠ s := fun q => by
  have := (fixes_iff V s).1 q 1
  rw [Le_succ,Wr_zero] at this
  exact (Nat.not_even_iff_odd.2 h) this

lemma ff_sum_odd {V : List Bool} (h : Odd (valsum V)) : ff V = 0 := by
  rw [ff,eq_empty_of_forall_notMem (s := Fz (gw V)) fun s hs => lemma_three_zero h s hs,
    measureReal_empty]

lemma half_bound (k : ℕ) : ∀ V : List Bool, ¬ 2^(k+1) ∣ valsum V → ff V ≤ 1-(1/2)^k := by
  induction k with
  | zero =>
    intro V h
    rw [ff_sum_odd (by rw [← Nat.not_even_iff_odd,even_iff_two_dvd]; simpa using h)]; norm_num
  | succ k ih =>
    intro V h
    have p1 : (1/2:ℝ)^(k+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rcases Nat.even_or_odd V.length with a | a
    · rcases Nat.even_or_odd (valsum V) with e | e
      · rw [ff_four a e]
        have key : ∀ b, (ff (E b (E false V))+ff (E b (E true V)))/2 ≤ 1-(1/2)^(k+1) := fun b => by
          obtain ⟨c,hc⟩ := fall h e b
          have i := ih _ hc
          have u := ff_le_one (E b (E (!c) V))
          rw [pow_succ]
          cases c <;> simp only [Bool.not_false,Bool.not_true] at u <;> linarith
        linarith [key false,key true]
      · rw [ff_sum_odd e]; linarith
    · rw [ff_odd a]; linarith

/-- **f(V) < 1 for every (nonempty) word V.** -/
theorem ff_lt_one {V : List Bool} (h : V ≠ []) : ff V < 1 := by
  have q : 0 < valsum V := lt_of_lt_of_le (length_pos_iff.2 h) (length_le_valsum V)
  have := half_bound (valsum V) V fun k => by
    have := Nat.le_of_dvd q k
    exact absurd this (by have := Nat.lt_two_pow_self (n := valsum V+1); omega)
  have : (0:ℝ) < (1/2)^(valsum V) := by positivity
  linarith

lemma E_ne' (a : Bool) {V : List Bool} (h : V ≠ []) : E a V ≠ [] := fun q => by
  have := len_E a V
  rw [q,List.length_nil] at this
  have := length_le_valsum V
  exact h (length_eq_zero_iff.1 (by omega))

lemma half_strict (k : ℕ) : ∀ V : List Bool, ¬ 2^(k+2) ∣ valsum V → ff V < 1-(1/2)^(k+1) := by
  induction k with
  | zero =>
    intro V h
    have hV : V ≠ [] := by rintro rfl; exact h (dvd_zero _)
    rcases Nat.even_or_odd V.length with a | a
    · rcases Nat.even_or_odd (valsum V) with e | e
      · rw [ff_four a e]
        have key : ∀ b, (ff (E b (E false V))+ff (E b (E true V)))/2 < 1/2 := fun b => by
          obtain ⟨c,hc⟩ := fall h e b
          have i := half_bound 0 _ hc
          have u := ff_lt_one (E_ne' b (E_ne' (!c) hV))
          rw [pow_zero] at i
          cases c <;> simp only [Bool.not_false,Bool.not_true] at u <;> linarith
        linarith [key false,key true]
      · rw [ff_sum_odd e]; norm_num
    · rw [ff_odd a]; norm_num
  | succ k ih =>
    intro V h
    have p1 : (1/2:ℝ)^(k+1+1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    rcases Nat.even_or_odd V.length with a | a
    · rcases Nat.even_or_odd (valsum V) with e | e
      · rw [ff_four a e]
        have key : ∀ b, (ff (E b (E false V))+ff (E b (E true V)))/2 < 1-(1/2)^(k+1+1) := fun b => by
          obtain ⟨c,hc⟩ := fall h e b
          have i := ih _ hc
          have u := ff_le_one (E b (E (!c) V))
          rw [pow_succ]
          cases c <;> simp only [Bool.not_false,Bool.not_true] at u <;> linarith
        linarith [key false,key true]
      · rw [ff_sum_odd e]; linarith
    · rw [ff_odd a]; linarith

/-- **Lemma 3**: if k = v₂(χ(V)) ≥ 1, then f(V) < 1 − 2^{−k}. -/
theorem lemma_three {V : List Bool} (h : V ≠ []) (hk : 1 ≤ multiplicity 2 (valsum V)) :
    ff V < 1-(1/2)^(multiplicity 2 (valsum V)) := by
  have q : valsum V ≠ 0 :=
    (lt_of_lt_of_le (length_pos_iff.2 h) (length_le_valsum V)).ne'
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le' hk
  have := half_strict k V (by
    rw [show k+2 = multiplicity 2 (valsum V)+1 by omega]; exact pow_succ_multiplicity_not_dvd q)
  rwa [e]

/-! ### Consequences of Lemma 3 -/

lemma Wr_ne {V : List Bool} (h : V ≠ []) (s : R) (m : ℕ) : Wr V s m ≠ [] := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Wr_succ]; exact E_ne' _ ih

/-- **No word fixes all columns that begin with a given string.** -/
theorem no_cylinder {V : List Bool} (h : V ≠ []) (m : ℕ) (v : R) : ¬ Cy m v ⊆ Fz (gw V) := by
  intro q
  have ev : ∀ i, Even (Le V v i) := (fixes_iff V v).1 (q (DZ.Ray.mem_Cy.2 DZ.Ray.Agr.rfl'))
  have all : ∀ u, gw (Wr V v m) u = u := fun u => by
    let s : R := fun k => if k < m then v k else u (k-m)
    have a : Agr m s v := fun k hk => ite_eq_left hk
    have b := q (DZ.Ray.mem_Cy.2 a)
    have w : Wr V s m = Wr V v m := by rw [Wr,Wr,Ca.pre_agr.2 a]
    have t : (fun k => s (m+k)) = u := funext fun k => by
      show (if m+k < m then _ else _) = _
      rw [ite_eq_right (by omega)]; congr 1; omega
    funext n
    have c := below V m s (fun i _ => (fixes_iff V s).1 b i) n
    rw [w,t,b] at c
    rw [← c,← congrFun t n]
  have : ff (Wr V v m) = 1 := by
    rw [ff,show Fz (gw (Wr V v m)) = univ from eq_univ_of_forall all,probReal_univ]
  exact absurd this (ff_lt_one (Wr_ne h v m)).ne

/-- **Fix(g_V) is a closed set without interior points.** -/
theorem fix_thin {V : List Bool} (h : V ≠ []) : IsClosed (Fz (gw V)) ∧ interior (Fz (gw V)) = ∅ := by
  refine ⟨Fz_closed (gw_Au V),?_⟩
  by_contra q
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.2 q
  obtain ⟨n,hn⟩ : ∃ n, Cy n x ⊆ Fz (gw V) := by
    by_contra k
    push Not at k
    choose y hy hy' using fun n => not_subset.1 (k n)
    have l : Tendsto y atTop (𝓝 x) := tendsto_pi_nhds.2 fun i =>
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop i] with n hn
        exact ((DZ.Ray.mem_Cy.1 (hy n)) i hn).symm)
    obtain ⟨n,hn⟩ := (l.eventually (isOpen_interior.mem_nhds hx)).exists
    exact hy' n (interior_subset hn)
  exact no_cylinder h n x hn

lemma sum_eq_len {w : List Bool} (h : valsum w = w.length) : w = replicate w.length false := by
  rw [valsum_eq] at h
  refine eq_replicate_iff.2 ⟨rfl,fun b hb => ?_⟩
  cases b
  · rfl
  · have := count_pos_iff.2 hb; omega

/-- **Along a fixed column L_m → ∞.** -/
theorem Le_top {V : List Bool} (h : V ≠ []) {s : R} (hs : gw V s = s) :
    Tendsto (Le V s) atTop atTop := by
  have ev := (fixes_iff V s).1 hs
  have mono : ∀ m, Le V s m ≤ Le V s (m+1) := fun m => by
    rw [Le_succ]; exact length_le_valsum _
  have two : ∀ m, Le V s m < Le V s (m+2) := fun m => by
    by_contra q
    have a := mono m
    have b : Le V s (m+1) ≤ Le V s (m+2) := mono (m+1)
    have e1 : Le V s (m+1) = Le V s m := by omega
    have e2 : Le V s (m+1+1) = Le V s (m+1) := (by omega : Le V s (m+2) = _)
    rw [Le_succ] at e1 e2
    have p1 := sum_eq_len e1
    have p2 := sum_eq_len e2
    have l : 2 ≤ (Wr V s m).length := by
      have := ev m
      have := length_pos_iff.2 (Wr_ne h s m)
      rw [Le] at *
      obtain ⟨r,hr⟩ := ‹Even (Wr V s m).length›
      omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' l
    rw [Wr_succ,p1,hr] at p2
    have : true ∈ E (s m) (replicate (r+2) false) := by
      rw [replicate_succ,replicate_succ,E,E]
      cases s m <;> simp [val]
    rw [p2] at this
    exact absurd (eq_of_mem_replicate this) (by simp)
  refine tendsto_atTop.2 fun b => ?_
  have g : ∀ j, j ≤ Le V s (2*j) := fun j => by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := two (2*j); rw [show 2*(j+1) = 2*j+2 by ring]; omega
  filter_upwards [eventually_ge_atTop (2*b)] with m hm
  exact (g b).trans (monotone_nat_of_le_succ mono hm)
end Kol.Fx
#print axioms Kol.Fx.Le_top
#print axioms Kol.Fx.lemma_three
