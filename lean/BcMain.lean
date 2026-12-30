import BcFork
import BcAsym
import ColGrowth
import MorIff

/-!
# structure/balanced-columns: Theorem 1(a), 1(c) and Corollary 1

Public note `results/structure/balanced-columns/NOTE.md`. `Strips.count k` is v(k) of the note,
`(Strips.allAt k).card` is V(k), `Strips.branches k` is the set of forks of length k. A statement
liminf a_k/log k ≥ C is written as: for each c < C, c·log k ≤ a_k for all large k.

* `one_a`, `one_a_sum`: **Theorem 1(a)**; `one_a_all`: the same for V.
* `one_c`: **Theorem 1(c)**.
* `corollary_one`: **Corollary 1**.
-/

namespace Kol.Bc
open Finset Filter Topology
open Kol.Strips Kol.Columns Kol.OM Kol.DZ Kol.TT Kol.TZ
open Kol.FS (UFreq Ms Meet flip separate)

/-- The constant 1/log(log 3). -/
noncomputable def cA : ℝ := 1/Real.logb 2 (Real.logb 2 3)

lemma log3 : 3/2 < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  have : ((2 : ℝ)^(3/2 : ℝ))^2 < 3^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this

lemma cA_pos : 0 < cA := one_div_pos.mpr (Real.logb_pos (by norm_num) (by linarith [log3]))

/-- **The bound (4) and its consequence, for sets that contain the phases of long stretches.** -/
theorem runs_log (h : UFreq (1/2)) {c : ℝ} (hc : c < cA) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ V : Finset (List Bool), (∀ w ∈ V, w.length = k) → RunsIn k V →
      c*Real.logb 2 k ≤ V.card := by
  have l0 := Real.logb_pos (b := 2) (by norm_num) (show 1 < Real.logb 2 3 by linarith [log3])
  have ct : ContinuousAt (fun ε : ℝ => c*Real.logb 2 (1+Real.logb 2 (3/2+ε))) 0 := by
    have a1 : ContinuousAt (fun ε : ℝ => 1+Real.logb 2 (3/2+ε)) 0 :=
      continuousAt_const.add ((Real.continuousAt_logb (by norm_num)).comp
        (continuousAt_const.add continuousAt_id))
    refine continuousAt_const.mul (ContinuousAt.comp (g := Real.logb 2) ?_ a1)
    refine Real.continuousAt_logb ?_
    have := Real.logb_pos (b := 2) (by norm_num) (show (1 : ℝ) < 3/2+0 by norm_num)
    positivity
  have v0 : c*Real.logb 2 (1+Real.logb 2 (3/2+0)) < 1 := by
    have e : 1+Real.logb 2 (3/2+0) = Real.logb 2 3 := by
      rw [add_zero,Real.logb_div (by norm_num) (by norm_num),Real.logb_self_eq_one (by norm_num)]
      ring
    rw [e]
    rwa [cA,lt_div_iff₀ l0] at hc
  obtain ⟨δ,d0,hd⟩ := Metric.eventually_nhds_iff.mp (ct.eventually_lt_const v0)
  have g := hd (y := δ/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  obtain ⟨B,B1,hB⟩ := four_K h (ε := δ/2) (by positivity)
  obtain ⟨k₀,h0⟩ := asym (Real.logb_pos (by norm_num) (by linarith)) B1 g
  exact ⟨k₀,fun k hk V hV r => h0 k hk V.card (hB k V hV r)⟩

lemma condI_of (h : UFreq (1/2)) : CondI := condI_iff.mpr (FS.theorem_eight_b h).1

lemma count_up (k : ℕ) : count k ≤ count (k+1) := by
  classical
  obtain ⟨B,hB⟩ := cutoff (k+1)
  have s : V k ⊆ (V (k+1)).image List.dropLast := by
    intro w hw
    obtain ⟨x,hx,e⟩ := recurring.mp hw B
    refine mem_image.mpr ⟨_,hB x hx,?_⟩
    rw [snoc,child,List.dropLast_concat,e]
  exact (card_le_card s).trans card_image_le

lemma count_real (k : ℕ) : (count (k+1) : ℝ)-count k = (branches k).card := by
  have a := count_step k
  have b : count k ≤ count (k+1) := count_up k
  rw [← a,Nat.cast_sub b]

/-- **Theorem 1(a)**, the increments. -/
theorem one_a (h : UFreq (1/2)) {c : ℝ} (hc : c < cA) :
    ∀ᶠ k : ℕ in atTop, c*Real.logb 2 k ≤ (count (k+1) : ℝ)-count k := by
  obtain ⟨k₀,h0⟩ := runs_log h hc
  filter_upwards [eventually_ge_atTop k₀] with k hk
  rw [count_real]
  exact h0 k hk _ (fun _ => branches_length) (forks_runs (condI_of h) k)

lemma all_step (k : ℕ) : (count (k+1) : ℝ)-count k ≤ ((allAt (k+1)).card : ℝ)-(allAt k).card := by
  have a := all_count k; have b := all_count (k+1); have c := extraMono k
  rw [a,b]; push_cast
  have : ((extra k).card : ℝ) ≤ (extra (k+1)).card := by exact_mod_cast c
  linarith

/-- The same bound for V. -/
theorem one_a_all (h : UFreq (1/2)) {c : ℝ} (hc : c < cA) :
    ∀ᶠ k : ℕ in atTop, c*Real.logb 2 k ≤ ((allAt (k+1)).card : ℝ)-(allAt k).card :=
  (one_a h hc).mono fun k hk => hk.trans (all_step k)

/-- A bound for the increments gives a bound for the sums. -/
lemma to_sum {v : ℕ → ℝ} {C : ℝ} (C0 : 0 < C)
    (h : ∀ c < C, ∀ᶠ k : ℕ in atTop, c*Real.logb 2 k ≤ v (k+1)-v k) {c : ℝ} (hc : c < C) :
    ∀ᶠ n : ℕ in atTop, c*(n*Real.logb 2 n) ≤ v n := by
  have m : max c 0 < C := max_lt hc C0
  have a : max c 0 < (max c 0+C)/2 := by linarith
  exact sum_log ((le_max_left _ _).trans_lt a) ((le_max_right c 0).trans a.le) (h _ (by linarith))

/-- **Theorem 1(a)**, the growth of v. -/
theorem one_a_sum (h : UFreq (1/2)) {c : ℝ} (hc : c < cA) :
    ∀ᶠ n : ℕ in atTop, c*(n*Real.logb 2 n) ≤ (count n : ℝ) :=
  to_sum cA_pos (fun _ => one_a h) hc

/-! ### Exchange pairs -/

lemma Yh_word {A : Set (ℤ → Bool)} (hA : A ⊆ FC.Yh) {w : List Bool} (hw : w ∈ Lg A) :
    ∃ p, seg p (p+w.length) = w := by
  obtain ⟨x,hx,a,ha⟩ := hw
  obtain ⟨p,hp⟩ := hA hx a w.length
  exact ⟨p,by rw [← hp,ha]⟩

/-- One row above an exchange pair each block stands at places of both parities. -/
lemma both_parities {A : Set (ℤ → Bool)} (hA : A ⊆ FC.Yh) (hC : flip A ⊆ FC.Yh)
    (iA : ∀ x, zsh 1 x ∈ A ↔ x ∈ A) {v : List Bool} (hv : v ∈ Lg (DD '' A)) :
    ∃ i j, i.bodd ≠ j.bodd ∧ seg i (i+v.length) = v ∧ seg j (j+v.length) = v := by
  obtain ⟨c,hc⟩ := (Lg_DD (fun x hx => FS.DC.noTri (FS.dc_base BY) x (hA hx)) iA).1 hv
  have hf : Fr (!c) v ∈ Lg (flip A) := by
    rw [FS.Lg_flip,cw_Fr,Bool.not_not]; exact hc
  have one : ∀ c, (∃ p, seg p (p+(Fr c v).length) = Fr c v) → ∃ x : ℕ, x.bodd = c ∧
      seg x (x+v.length) = v := by
    rintro c ⟨p,hp⟩
    have e : Fr c v = Breaks.pad c v := by simp [Fr,Fx,Breaks.pad]
    rw [e] at hp
    have l : (Breaks.pad c v).length = (E c v).length+2 := by simp [Breaks.pad]
    obtain ⟨x,-,h1,h2⟩ := Breaks.decode (a := p) (b := p+(E c v).length+1) (by omega)
      (by rw [← hp,l]; rfl)
    exact ⟨x,h1,h2⟩
  obtain ⟨i,hi,ei⟩ := one c (Yh_word hA hc)
  obtain ⟨j,hj,ej⟩ := one (!c) (Yh_word hC hf)
  exact ⟨i,j,by rw [hi,hj]; cases c <;> simp,ei,ej⟩

lemma seg_inner {i n a b : ℕ} (l : i ≤ a) (h : a ≤ b) (r : b ≤ i+n) : seg a b <:+: seg i (i+n) :=
  ⟨seg i a,seg b (i+n),by rw [seg_append l h,seg_append (l.trans h) r]⟩

open Classical in
/-- The forks with an h-start in front of a block of h letters over Z. -/
noncomputable def forksOver (h : ℕ) (Z : Set (ℤ → Bool)) : Finset (List Bool) :=
  (branches h).filter fun t => ∃ x, phs h x = t ∧ seg (P^[h] x) (P^[h] x+h) ∈ Lg Z

/-- Long stretches of forks over one row above an exchange pair. -/
lemma runs_over {A : Set (ℤ → Bool)} (ne : A.Nonempty) (hA : A ⊆ FC.Yh) (hC : flip A ⊆ FC.Yh)
    (iA : ∀ x, zsh 1 x ∈ A ↔ x ∈ A) (h : ℕ) : RunsIn h (forksOver h (DD '' A)) := by
  classical
  intro M
  obtain ⟨N,hN⟩ := forks_in h (M+h)
  obtain ⟨v,hv,l⟩ := FS.some_word (ne.image DD) N
  obtain ⟨i,j,p,ei,ej⟩ := both_parities hA hC iA hv
  obtain ⟨a,h1,h2⟩ := hN i j v.length l.ge (ei.trans ej.symm) p
  refine ⟨a,fun t ht => mem_filter.mpr ⟨h1 t (by omega),a+t,rfl,?_⟩⟩
  have g1 : P^[h] a ≤ P^[h] (a+t) := P_iter_mono h (by omega)
  have g2 : P^[h] (a+t)+h ≤ P^[h] (a+(M+h)) := by
    have := (RO.P_strictMono.iterate h).add_le_nat h (a+t)
    rw [Nat.add_comm (P^[h] (a+t))]
    exact this.trans (P_iter_mono h (by omega))
  rcases h2 with ⟨l1,l2⟩ | ⟨l1,l2⟩
  · exact Lg_infix (ei ▸ seg_inner (l1.trans g1) (Nat.le_add_right _ _) (g2.trans l2)) hv
  · exact Lg_infix (ej ▸ seg_inner (l1.trans g1) (Nat.le_add_right _ _) (g2.trans l2)) hv

/-- **Theorem 1(c)**, the increments: N different exchange pairs {A_i, CA_i} give the factor N. -/
theorem one_c (h : UFreq (1/2)) {N : ℕ} (A : Fin N → Ms FC.Yh)
    (hC : ∀ i, flip (A i).1 ⊆ FC.Yh)
    (inj : ∀ i j, (A i).1 = (A j).1 ∨ (A i).1 = flip (A j).1 → i = j) {c : ℝ} (hc : c < N*cA) :
    ∀ᶠ k : ℕ in atTop, c*Real.logb 2 k ≤ (count (k+1) : ℝ)-count k := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | N0
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [count_real]
    have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    have c0 : c ≤ 0 := by simpa using hc.le
    exact (mul_nonpos_of_nonpos_of_nonneg c0 this).trans (Nat.cast_nonneg _)
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  obtain ⟨k₀,h0⟩ := runs_log h (c := c/N) (by rwa [div_lt_iff₀' N0'])
  let F : Fin N → Ms FC.Yh := fun i => ⟨flip (A i).1,hC i,(A i).2.2.cpl⟩
  obtain ⟨m,hm⟩ := separate (Set.range A ∪ Set.range F)
    ((Set.finite_range A).union (Set.finite_range F))
  have nt : ∀ i, ∀ x ∈ (A i).1, TT.NoTri x := fun i x hx =>
    FS.DC.noTri (FS.dc_base BY) x ((A i).2.1 hx)
  have sep : ∀ i j n, m ≤ n → Meet n (DD '' (A i).1) (DD '' (A j).1) → i = j := by
    rintro i j n hn ⟨w,a,b,l⟩
    obtain ⟨e,he⟩ := (Lg_DD (nt i) (A i).2.2.inv).1 a
    obtain ⟨f,hf⟩ := (Lg_DD (nt j) (A j).2.2.inv).1 b
    have len : m ≤ (Fr e w).length := by
      have := DZ.length_E' e w
      have q : w.length ≤ (E e w).length := by
        rw [length_E]; have := valsum_eq w; omega
      simp only [Fr,Fx,List.length_cons,List.length_append,List.length_nil]
      omega
    by_cases q : e = f
    · refine inj i j (Or.inl (congrArg Subtype.val
        (hm (A i) (Or.inl ⟨i,rfl⟩) (A j) (Or.inl ⟨j,rfl⟩) ⟨_,he,q ▸ hf,len⟩)))
    · have r : cw (Fr e w) = Fr f w := by
        rw [cw_Fr]; congr 1; revert q; cases e <;> cases f <;> simp
      refine inj i j (Or.inr (congrArg Subtype.val
        (hm (A i) (Or.inl ⟨i,rfl⟩) (F j) (Or.inr ⟨j,rfl⟩) ⟨_,he,?_,len⟩)))
      exact FS.Lg_flip.2 (r ▸ hf)
  filter_upwards [eventually_ge_atTop k₀,eventually_ge_atTop m] with k hk km
  let V : Fin N → Finset (List Bool) := fun i => forksOver k (DD '' (A i).1)
  have dis : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → Disjoint (V i) (V j) := by
    intro i _ j _ ne
    rw [Finset.disjoint_left]
    intro t ht hs
    obtain ⟨x,hx,a⟩ := (mem_filter.mp ht).2
    obtain ⟨y,hy,b⟩ := (mem_filter.mp hs).2
    rw [← phase_word k (hx.trans hy.symm)] at b
    exact ne (sep i j k km ⟨_,a,b,by rw [length_seg]; omega⟩)
  have sub : univ.biUnion V ⊆ branches k := biUnion_subset.mpr fun i _ => filter_subset _ _
  have cd := card_le_card sub
  rw [card_biUnion dis] at cd
  rw [count_real]
  have each : ∀ i, c/N*Real.logb 2 k ≤ (V i).card := fun i =>
    h0 k hk (V i) (fun w hw => branches_length (mem_filter.mp hw).1)
      (runs_over (A i).2.2.ne (A i).2.1 (hC i) (A i).2.2.inv k)
  calc c*Real.logb 2 k = ∑ _i : Fin N, c/N*Real.logb 2 k := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
    _ ≤ ∑ i, ((V i).card : ℝ) := sum_le_sum fun i _ => each i
    _ ≤ (branches k).card := by exact_mod_cast cd

/-- **Corollary 1.** -/
theorem corollary_one {φ : ℝ} (h : UFreq φ) :
    (φ ≠ 1/2 ∧ PL.Morphic k) ∨
      (φ = 1/2 ∧ ¬ PL.Morphic k ∧ ∀ c < cA, ∀ᶠ n : ℕ in atTop,
        c*Real.logb 2 n ≤ (count (n+1) : ℝ)-count n) := by
  by_cases e : φ = 1/2
  · right
    subst e
    exact ⟨rfl,fun m => (FS.theorem_eight_b h).1 (Mor.morphic_iff.mp m),fun c hc => one_a h hc⟩
  · exact Or.inl ⟨e,Mor.morphic_iff.mpr (FS.theorem_eight_a h e).2.1⟩

end Kol.Bc
#print axioms Kol.Bc.one_a
#print axioms Kol.Bc.one_a_sum
#print axioms Kol.Bc.one_c
#print axioms Kol.Bc.corollary_one
