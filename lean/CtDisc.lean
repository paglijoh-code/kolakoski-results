import CtFair

/-!
# The contact set: antichains and discounted contacts

Public note: `results/returns/contact-set`, the description of `l` by double antichains, Theorem 6.1
and Corollaries 6.2–6.4. The note's `β` enters through `c = 1/β`; `β > q = 3/2` is `c < 2/3`, and
`θ = 1 - q/β` is `th c = 1 - (3/2) c`.
-/

namespace Kol
namespace Ct
open DZ DZ.Ray Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Double antichains -/

/-- The node of the tree of the type `(s, v)` that the path `p` reaches; `false` is the first
child, `true` the second child, which only a double (`s = 2`) has. -/
def nd : List Bool → Bool → R → Option (Bool × R)
  | [], s, v => some (s, v)
  | false :: p, _, v => nd p (v 0) (tl v)
  | true :: p, s, v => if s then nd p (v 0) (Ray.g (v 0) (tl v)) else none

/-- A finite antichain of nodes with the letter 2. -/
def DA (A : Finset (List Bool)) (s : Bool) (v : R) : Prop :=
  (∀ p ∈ A, ∃ w, nd p s v = some (true, w)) ∧ ∀ p ∈ A, ∀ q ∈ A, p <+: q → p = q

/-- The weight `Σ c^|x|`. -/
noncomputable def wt (c : ℝ≥0∞) (A : Finset (List Bool)) : ℝ≥0∞ := ∑ p ∈ A, c^p.length

lemma cons_inj' (b : Bool) : Function.Injective (List.cons b) := fun _ _ h => (List.cons.inj h).2

lemma wt_cons (c : ℝ≥0∞) (b : Bool) (A : Finset (List Bool)) :
    wt c (A.image (List.cons b)) = c * wt c A := by
  rw [wt, Finset.sum_image (cons_inj' b).injOn, wt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [List.length_cons, pow_succ']

/-- The part of `A` below one child. -/
noncomputable def below (b : Bool) (A : Finset (List Bool)) : Finset (List Bool) :=
  A.preimage (List.cons b) (cons_inj' b).injOn

lemma mem_below {b : Bool} {A : Finset (List Bool)} {p : List Bool} :
    p ∈ below b A ↔ b :: p ∈ A := Finset.mem_preimage

lemma split_A {A : Finset (List Bool)} (h : [] ∉ A) :
    A = (below false A).image (List.cons false) ∪ (below true A).image (List.cons true) := by
  ext p
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · intro hp
    rcases p with _ | ⟨b, p⟩
    · exact absurd hp h
    · cases b
      · exact Or.inl ⟨p, mem_below.2 hp, rfl⟩
      · exact Or.inr ⟨p, mem_below.2 hp, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> exact mem_below.1 hp

lemma disj_A (A B : Finset (List Bool)) :
    Disjoint (A.image (List.cons false)) (B.image (List.cons true)) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨r, _, h⟩ := Finset.mem_image.1 h2
  simp at h

lemma wt_union (c : ℝ≥0∞) (A B : Finset (List Bool)) :
    wt c (A.image (List.cons false) ∪ B.image (List.cons true)) = c * (wt c A + wt c B) := by
  have h : wt c (A.image (List.cons false) ∪ B.image (List.cons true)) =
      wt c (A.image (List.cons false)) + wt c (B.image (List.cons true)) :=
    Finset.sum_union (disj_A A B)
  rw [h, wt_cons, wt_cons, mul_add]

lemma DA_below {A : Finset (List Bool)} {s : Bool} {v : R} (h : DA A s v) :
    DA (below false A) (v 0) (tl v) ∧
      (if s then DA (below true A) (v 0) (Ray.g (v 0) (tl v)) else below true A = ∅) := by
  have hp : ∀ b, ∀ p ∈ below b A, ∀ q ∈ below b A, p <+: q → p = q := fun b p hp q hq e =>
    cons_inj' b (h.2 _ (mem_below.1 hp) _ (mem_below.1 hq) (List.cons_prefix_cons.2 ⟨rfl, e⟩))
  refine ⟨⟨fun p hq => h.1 _ (mem_below.1 hq), hp false⟩, ?_⟩
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    refine Finset.eq_empty_of_forall_notMem fun p hq => ?_
    obtain ⟨w, hw⟩ := h.1 _ (mem_below.1 hq)
    simp [nd] at hw
  · simp only [ite_true]
    refine ⟨fun p hq => ?_, hp true⟩
    obtain ⟨w, hw⟩ := h.1 _ (mem_below.1 hq)
    exact ⟨w, by simpa [nd] using hw⟩

/-- Every double antichain of depth at most `h` has weight at most `l_h`. -/
lemma wt_le (c : ℝ≥0∞) (h : ℕ) : ∀ (A : Finset (List Bool)) (s : Bool) (v : R), DA A s v →
    (∀ p ∈ A, p.length ≤ h) → wt c A ≤ lh c h s v := by
  have root : ∀ (A : Finset (List Bool)) (s : Bool) (v : R), DA A s v → [] ∈ A →
      wt c A ≤ Ib s v := by
    intro A s v hA h0
    have e : A = {[]} := Finset.eq_singleton_iff_unique_mem.2
      ⟨h0, fun p hp => (hA.2 _ h0 _ hp List.nil_prefix).symm⟩
    obtain ⟨w, hw⟩ := hA.1 _ h0
    have hs : s = true := by simpa [nd] using congrArg (Option.map Prod.fst) hw
    subst hs
    rw [e]; simp [wt, Ib]
  induction h with
  | zero =>
    intro A s v hA hl
    by_cases h0 : [] ∈ A
    · exact root A s v hA h0
    · have : A = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
        have := List.length_eq_zero_iff.1 (Nat.le_zero.1 (hl p hp))
        exact h0 (this ▸ hp)
      rw [this]; simp [wt]
  | succ h ih =>
    intro A s v hA hl
    by_cases h0 : [] ∈ A
    · exact (root A s v hA h0).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      obtain ⟨h1, h2⟩ := DA_below hA
      have hb : ∀ b, ∀ p ∈ below b A, p.length ≤ h := fun b p hp => by
        have := hl _ (mem_below.1 hp); rw [List.length_cons] at this; omega
      rw [split_A h0, wt_union]
      refine mul_le_mul' le_rfl (add_le_add (ih _ _ _ h1 (hb false)) ?_)
      cases s
      · simp only [Bool.false_eq_true, ite_false] at h2 ⊢
        rw [h2]; simp [wt]
      · simp only [ite_true] at h2 ⊢
        exact ih _ _ _ h2 (hb true)

lemma DA_union {A B : Finset (List Bool)} {s : Bool} {v : R} (h1 : DA A (v 0) (tl v))
    (h2 : if s then DA B (v 0) (Ray.g (v 0) (tl v)) else B = ∅) :
    DA (A.image (List.cons false) ∪ B.image (List.cons true)) s v := by
  constructor
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact h1.1 q hq
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      cases s
      · simp only [Bool.false_eq_true, ite_false] at h2
        rw [h2] at hq; simp at hq
      · simp only [ite_true] at h2
        obtain ⟨w, hw⟩ := h2.1 q hq
        exact ⟨w, by simpa [nd] using hw⟩
  · intro p hp q hq e
    rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq <;>
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp <;>
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    · rw [h1.2 p' hp' q' hq' (List.cons_prefix_cons.1 e).2]
    · exact absurd (List.cons_prefix_cons.1 e).1 (by decide)
    · exact absurd (List.cons_prefix_cons.1 e).1 (by decide)
    · cases s
      · simp only [Bool.false_eq_true, ite_false] at h2
        rw [h2] at hq'; simp at hq'
      · simp only [ite_true] at h2
        rw [h2.2 p' hp' q' hq' (List.cons_prefix_cons.1 e).2]

/-- Some double antichain of depth at most `h` has weight `l_h`. -/
lemma wt_mem (c : ℝ≥0∞) (h : ℕ) : ∀ (s : Bool) (v : R), ∃ A, DA A s v ∧
    (∀ p ∈ A, p.length ≤ h) ∧ wt c A = lh c h s v := by
  have root : ∀ (s : Bool) (v : R), ∃ A, DA A s v ∧ (∀ p ∈ A, p.length = 0) ∧
      wt c A = Ib s v := by
    intro s v
    cases s
    · exact ⟨∅, by simp [DA], by simp, by simp [wt, Ib]⟩
    · exact ⟨{[]}, by simp [DA, nd], by simp, by simp [wt, Ib]⟩
  induction h with
  | zero => intro s v; obtain ⟨A, h1, h2, h3⟩ := root s v; exact ⟨A, h1, fun p hp => (h2 p hp).le, h3⟩
  | succ h ih =>
    intro s v
    change ∃ A, _ ∧ _ ∧ _ = max (Ib s v) (Tc c (lh c h) s v)
    rcases le_total (Tc c (lh c h) s v) (Ib s v) with e | e
    · rw [max_eq_left e]
      obtain ⟨A, h1, h2, h3⟩ := root s v
      exact ⟨A, h1, fun p hp => by rw [h2 p hp]; omega, h3⟩
    · rw [max_eq_right e]
      obtain ⟨A, a1, a2, a3⟩ := ih (v 0) (tl v)
      obtain ⟨B, b1, b2, b3⟩ : ∃ B, (if s then DA B (v 0) (Ray.g (v 0) (tl v)) else B = ∅) ∧
          (∀ p ∈ B, p.length ≤ h) ∧
          wt c B = if s then lh c h (v 0) (Ray.g (v 0) (tl v)) else 0 := by
        cases s
        · exact ⟨∅, by simp, by simp, by simp [wt]⟩
        · simpa using ih (v 0) (Ray.g (v 0) (tl v))
      refine ⟨_, DA_union a1 b1, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        · exact Nat.succ_le_succ (a2 q hq)
        · exact Nat.succ_le_succ (b2 q hq)
      · rw [wt_union, a3, b3, Tc]

/-- `l_h` is the greatest weight of a double antichain of depth at most `h`. -/
theorem antichain_h (c : ℝ≥0∞) (h : ℕ) (s : Bool) (v : R) :
    IsGreatest {x | ∃ A, DA A s v ∧ (∀ p ∈ A, p.length ≤ h) ∧ wt c A = x} (lh c h s v) :=
  ⟨wt_mem c h s v, by rintro x ⟨A, h1, h2, rfl⟩; exact wt_le c h A s v h1 h2⟩

/-- **Theorem 6.1(1)**, first part (for `c = 2/3` it is the note's description of `l`): `l` is the
supremum of the weights of the finite double antichains. -/
theorem antichain (c : ℝ≥0∞) (s : Bool) (v : R) :
    IsLUB {x | ∃ A, DA A s v ∧ wt c A = x} (ll c s v) := by
  constructor
  · rintro x ⟨A, h1, rfl⟩
    exact (wt_le c (A.sup List.length) A s v h1 fun p hp => Finset.le_sup (f := List.length) hp).trans
      (lh_le_ll _ _ _ _)
  · intro b hb
    refine iSup_le fun h => ?_
    obtain ⟨A, h1, _, h3⟩ := wt_mem c h s v
    exact h3 ▸ hb ⟨A, h1, rfl⟩

/-! ### Theorem 6.1 -/

/-- `θ = 1 - q/β`. -/
noncomputable def th (c : ℝ≥0∞) : ℝ≥0∞ := 1 - 2⁻¹ * (3 * c)

/-- The set `F_β` of `β`-contacts. -/
def FF (c : ℝ≥0∞) : Set R := {v | ll c true v = 1}

/-- `d^β = (I - T l^β)_+`. -/
noncomputable def dd (c : ℝ≥0∞) (s : Bool) (v : R) : ℝ≥0∞ := Ib s v - Tc c (ll c) s v

lemma two_inv : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma EU_Tc' (c : ℝ≥0∞) {f : Bool → R → ℝ≥0∞} (hf : ∀ s, Measurable (f s)) :
    EU (Tc c f) = 2⁻¹ * (3 * c) * EU f := by
  rw [mul_assoc 2⁻¹, ← EU_Tc hf, ← mul_assoc, two_inv, one_mul]

variable {c : ℝ≥0∞}

lemma half_qa : (2⁻¹ : ℝ≥0∞) * (3 * qa) = 1 := by rw [qa_three, two_inv]

lemma om_lt (hc : c < qa) : 2⁻¹ * (3 * c) < 1 := by
  rw [← half_qa]
  exact ENNReal.mul_lt_mul_right (by simp) (by simp)
    (ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hc)

lemma th_pos (hc : c < qa) : th c ≠ 0 := (tsub_pos_of_lt (om_lt hc)).ne'
lemma th_top (c : ℝ≥0∞) : th c ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top

/-- **Theorem 6.1(1)**, the bound on the mean (here even with `1/2` in front). -/
theorem six_one_mean (hc : c < qa) : EU (ll c) ≤ 2⁻¹ * (th c)⁻¹ := by
  rw [EU_ll]
  set r := 2⁻¹ * (3 * c) with hr
  have h1 : r + th c = 1 := add_tsub_cancel_of_le (om_lt hc).le
  have h2 : (th c)⁻¹ = 1 + r * (th c)⁻¹ := by
    have : (r + th c) * (th c)⁻¹ = (th c)⁻¹ := by rw [h1, one_mul]
    rw [add_mul, ENNReal.mul_inv_cancel (th_pos hc) (th_top c)] at this
    rw [add_comm, this]
  refine iSup_le fun h => ?_
  induction h with
  | zero =>
    change EU Ib ≤ _
    rw [EU_Ib]
    nth_rw 1 [← mul_one (2⁻¹ : ℝ≥0∞)]
    exact mul_le_mul' le_rfl (by rw [h2]; exact le_self_add)
  | succ h ih =>
    have h3 : EU (lh c (h+1)) ≤ EU fun s v => Ib s v + Tc c (lh c h) s v :=
      EU_mono fun s v => max_le le_self_add le_add_self
    have hI : ∀ s, Measurable (Ib s : R → ℝ≥0∞) := fun s => (lh_cont c 0 s).measurable
    rw [EU_add hI, EU_Ib, EU_Tc' c (meas_lh h), ← hr] at h3
    refine h3.trans ?_
    calc 2⁻¹ + r * EU (lh c h) ≤ 2⁻¹ + r * (2⁻¹ * (th c)⁻¹) := by gcongr
      _ = 2⁻¹ * (1 + r * (th c)⁻¹) := by ring
      _ = _ := by rw [← h2]

lemma mean_ne_top (hc : c < qa) : EU (ll c) ≠ ∞ :=
  ((six_one_mean hc).trans_lt (ENNReal.mul_lt_top (by simp)
    (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (th_pos hc))))).ne

/-- **Theorem 6.1(1)**. -/
theorem six_one_a (hc : c < qa) : (∀ s v, ll c s v ≤ ll qa s v) ∧
    (∀ s v, ll c s v = max (Ib s v) (Tc c (ll c) s v)) ∧ EU (ll c) ≤ (th c)⁻¹ :=
  ⟨fun s v => ll_c_mono hc.le s v, fun s v => ll_eq c s v, (six_one_mean hc).trans
    (by nth_rw 2 [← one_mul (th c)⁻¹]; exact mul_le_mul' (by norm_num) le_rfl)⟩

/-- **Theorem 6.1(2)**, the decomposition. -/
theorem six_one_b (c : ℝ≥0∞) (s : Bool) (v : R) : ll c s v = Tc c (ll c) s v + dd c s v := by
  rw [ll_eq, dd, max_comm, add_tsub_eq_max]

/-- **Theorem 6.1(2)**, the mean of the defect. -/
theorem six_one_b' (hc : c < qa) : EU (dd c) = th c * EU (ll c) := by
  have h1 : EU (ll c) = EU (Tc c (ll c)) + EU (dd c) := by
    rw [← EU_add (meas_Tc meas_ll)]
    exact congrArg EU (funext fun s => funext fun v => six_one_b c s v)
  rw [EU_Tc' c meas_ll] at h1
  have hf := mean_ne_top hc
  rw [th, ENNReal.sub_mul (fun _ _ => hf), one_mul]
  refine (ENNReal.sub_eq_of_eq_add_rev ?_ h1).symm
  exact ENNReal.mul_ne_top (om_lt hc).ne_top hf

/-- **Theorem 6.1(3)**, the defect lives on the doubles with `l = 1`. -/
theorem six_one_c (c : ℝ≥0∞) (s : Bool) (v : R) :
    dd c s v ≤ if s then (FF c).indicator 1 v else 0 := by
  cases s
  · simp [dd, Ib]
  · simp only [ite_true]
    by_cases h : v ∈ FF c
    · rw [Set.indicator_of_mem h]; simp [dd, Ib]
    · rw [Set.indicator_of_notMem h, nonpos_iff_eq_zero, dd, tsub_eq_zero_iff_le]
      by_contra h1
      refine h ?_
      change ll c true v = 1
      rw [ll_eq, max_eq_left (not_le.1 h1).le]; simp [Ib]

lemma FF_closed (c : ℝ≥0∞) : IsClosed (FF c) := closed_level c

/-- **Theorem 6.1(3)**: `P(F_β) ≥ 2θ E l^β ≥ θ`. -/
theorem six_one_c' (hc : c < qa) : 2 * th c * EU (ll c) ≤ fm (FF c) ∧ th c ≤ 2 * th c * EU (ll c) := by
  constructor
  · have h1 : EU (dd c) ≤ 2⁻¹ * fm (FF c) := by
      refine (EU_mono (six_one_c c)).trans ?_
      rw [EU]
      simp only [Bool.false_eq_true, ite_false, ite_true, lintegral_zero, zero_add]
      rw [lintegral_indicator_one (FF_closed c).measurableSet]
    rw [six_one_b' hc] at h1
    calc 2 * th c * EU (ll c) = 2 * (th c * EU (ll c)) := by ring
      _ ≤ 2 * (2⁻¹ * fm (FF c)) := mul_le_mul' le_rfl h1
      _ = _ := by rw [← mul_assoc, mul_comm 2, two_inv, one_mul]
  · have h1 : 2⁻¹ ≤ EU (ll c) := by
      rw [← EU_Ib]; exact EU_mono fun s v => lh_le_ll c 0 s v
    calc th c = 2 * th c * 2⁻¹ := by rw [mul_right_comm, mul_comm 2, two_inv, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h1

/-- Raising the weight by a factor `r ≥ 1` raises `l_h` by at most `r^h`. -/
lemma lh_scale {r : ℝ≥0∞} (hr : 1 ≤ r) (c : ℝ≥0∞) (h : ℕ) :
    ∀ s v, lh (r * c) h s v ≤ r^h * lh c h s v := by
  have root : ∀ h s (v : R), Ib s v ≤ r^h * Ib s v := fun h s v => by
    nth_rw 1 [← one_mul (Ib s v)]; exact mul_le_mul' (one_le_pow₀ hr) le_rfl
  induction h with
  | zero => intro s v; simp [lh]
  | succ h ih =>
    intro s v
    change max _ _ ≤ r^(h+1) * max _ _
    rw [mul_max]
    refine max_le_max (root _ _ _) ?_
    refine (Tc_mono le_rfl ih s v).trans (le_of_eq ?_)
    unfold Tc; split_ifs <;> ring

/-- **Theorem 6.1(4)**: `l_h(2, v) ≤ (β/q)^h` on `F_β`; `β/q = r` when `r c = 2/3`. -/
theorem six_one_d {r : ℝ≥0∞} (hr : 1 ≤ r) (hc : r * c = qa) {v : R} (hv : v ∈ FF c) (h : ℕ) :
    lh qa h true v ≤ r^h := by
  have h1 := lh_scale hr c h true v
  rw [hc] at h1
  have h2 : lh c h true v ≤ 1 := (le_one_iff c v).1 hv h
  exact h1.trans ((mul_le_mul' le_rfl h2).trans (mul_one _).le)

/-- **Theorem 6.1(4)**: `F_β` shrinks as `β` decreases. -/
theorem FF_anti {c c' : ℝ≥0∞} (h : c ≤ c') : FF c' ⊆ FF c := fun v hv =>
  le_antisymm ((ll_c_mono h true v).trans (le_of_eq hv)) (one_le_ll c v)

lemma scale_c {r : ℝ≥0∞} (hr : 1 < r) (ht : r ≠ ∞) : r⁻¹ * qa < qa ∧ r * (r⁻¹ * qa) = qa := by
  have h0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  constructor
  · nth_rw 2 [← one_mul qa]
    exact (ENNReal.mul_lt_mul_iff_left qa_ne_zero qa_ne_top).2 (ENNReal.inv_lt_one.2 hr)
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- A bound with a factor `r^h` for every `r > 1` holds without it. -/
lemma limit_r {x y : ℝ≥0∞} (h : ℕ) (H : ∀ r : ℝ≥0∞, 1 < r → r ≠ ∞ → x ≤ r^h * y) : x ≤ y := by
  have h1 : Tendsto (fun r : ℝ≥0∞ => r^h * y) (𝓝[>] 1) (𝓝 (1^h * y)) :=
    (ENNReal.Tendsto.mul_const ((ENNReal.continuous_pow h).tendsto 1)
      (Or.inl (by simp))).mono_left nhdsWithin_le_nhds
  rw [one_pow, one_mul] at h1
  have : (𝓝[>] (1 : ℝ≥0∞)).NeBot := nhdsGT_neBot_of_exists_gt ⟨2, by norm_num⟩
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (show (1 : ℝ≥0∞) < 2 by norm_num))] with r hr hr'
  exact H r hr (ne_top_of_lt hr')

/-- **Theorem 6.1(4)**: `F_β` is closed and the intersection over `β > q` is the contact set. -/
theorem six_one_d' : (∀ c, IsClosed (FF c)) ∧ ⋂ c < qa, FF c = Con := by
  refine ⟨FF_closed, Set.Subset.antisymm (fun v hv => ?_) fun v hv => ?_⟩
  · rw [Set.mem_iInter₂] at hv
    refine (le_one_iff qa v).2 fun h => limit_r h fun r hr ht => ?_
    obtain ⟨h1, h2⟩ := scale_c hr ht
    rw [mul_one]
    exact six_one_d hr.le h2 (hv _ h1) h
  · exact Set.mem_iInter₂.2 fun c hc => FF_anti hc.le hv

/-! ### Corollary 6.2 -/

/-- The contact defect `δ(v) = sup_{h ≥ 1} (1 - l_h(2,v)^(-1/h))`. -/
noncomputable def dl (v : R) : ℝ≥0∞ :=
  ⨆ h : ℕ, (1 - ((lh qa (h+1) true v)^(((h+1 : ℕ) : ℝ)⁻¹))⁻¹)

lemma dl_le_iff {v : R} {t : ℝ≥0∞} :
    dl v ≤ t ↔ ∀ h, lh qa h true v ≤ ((1 - t)⁻¹)^h := by
  have key : ∀ h : ℕ, 1 - ((lh qa (h+1) true v)^(((h+1 : ℕ) : ℝ)⁻¹))⁻¹ ≤ t ↔
      lh qa (h+1) true v ≤ ((1 - t)⁻¹)^(h+1) := fun h => by
    rw [tsub_le_iff_tsub_le, ENNReal.le_inv_iff_le_inv,
      ENNReal.rpow_inv_le_iff (by positivity), ENNReal.rpow_natCast]
  rw [dl, iSup_le_iff]
  constructor
  · intro H h
    rcases h with _ | h
    · simp [lh, Ib]
    · exact (key h).1 (H h)
  · exact fun H h => (key h).2 (H (h+1))

/-- **Corollary 6.2**: `δ < 1`, in fact `δ ≤ 1/4`. -/
theorem dl_lt (v : R) : dl v ≤ 4⁻¹ := by
  have e : (1 - 4⁻¹ : ℝ≥0∞)⁻¹ = 2 * qa := by
    have h1 : (1 - 4⁻¹ : ℝ≥0∞) = ((3/4 : ℝ≥0) : ℝ≥0∞) := by
      refine ENNReal.sub_eq_of_eq_add (by simp) ?_
      rw [show (4⁻¹ : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_inv (by norm_num)]; norm_num]
      norm_cast; ext; push_cast; norm_num
    rw [h1, ← ENNReal.coe_inv (by norm_num), qa]
    norm_cast; ext; push_cast; norm_num
  rw [dl_le_iff, e]
  have h1 : (1 : ℝ≥0∞) ≤ 2 * qa := by
    rw [qa]; norm_cast; rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have : ∀ (h : ℕ) (s : Bool) (v : R), lh qa h s v ≤ (2 * qa)^h := by
    intro h
    induction h with
    | zero => intro s v; cases s <;> simp [lh, Ib]
    | succ h ih =>
      intro s v
      refine max_le ?_ ?_
      · cases s
        · simp [Ib]
        · simpa [Ib] using one_le_pow₀ (n := h+1) h1
      · calc Tc qa (lh qa h) s v ≤ qa * ((2*qa)^h + (2*qa)^h) := by
              refine mul_le_mul' le_rfl (add_le_add (ih _ _) ?_)
              split_ifs
              · exact ih _ _
              · exact zero_le
          _ = _ := by ring
  exact fun h => this h true v

/-- **Corollary 6.2**: `δ` is lower semicontinuous. -/
theorem dl_lsc : LowerSemicontinuous dl :=
  lowerSemicontinuous_iSup fun h => ((lh_loc qa (h+1) true).comp fun x : ℝ≥0∞ =>
    1 - (x^(((h+1 : ℕ) : ℝ)⁻¹))⁻¹).continuous.lowerSemicontinuous

/-- **Corollary 6.2**: `{δ = 0}` is the contact set. -/
theorem dl_zero : {v | dl v = 0} = Con := by
  ext v
  change dl v = 0 ↔ ll qa true v = 1
  rw [← nonpos_iff_eq_zero, dl_le_iff, le_one_iff]
  simp

/-- **Corollary 6.2**: `P(δ ≤ t) ≥ 2t E l^{q/(1-t)} ≥ t`. -/
theorem six_two {t : ℝ≥0∞} (h0 : 0 < t) (h1 : t < 1) :
    2 * t * EU (ll ((1 - t) * qa)) ≤ fm {v | dl v ≤ t} ∧ t ≤ 2 * t * EU (ll ((1 - t) * qa)) := by
  have p : 1 - t ≠ 0 := (tsub_pos_of_lt h1).ne'
  have p' : 1 - t ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have p1 : 1 - t < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0.ne'
  have hc : (1 - t) * qa < qa := by
    nth_rw 2 [← one_mul qa]
    exact (ENNReal.mul_lt_mul_iff_left qa_ne_zero qa_ne_top).2 p1
  have e : th ((1 - t) * qa) = t := by
    have : 2⁻¹ * (3 * ((1 - t) * qa)) = (1 - t) * (2⁻¹ * (3 * qa)) := by ring
    rw [th, this, half_qa, mul_one, ENNReal.sub_sub_cancel ENNReal.one_ne_top h1.le]
  have h2 := six_one_c' hc
  rw [e] at h2
  refine ⟨h2.1.trans (measure_mono fun v hv => ?_), h2.2⟩
  refine dl_le_iff.2 fun h => six_one_d (ENNReal.one_le_inv.2 p1.le) ?_ hv h
  rw [← mul_assoc, ENNReal.inv_mul_cancel p p', one_mul]

/-- **Corollary 6.2**: `E l^β` increases to `b` as `β` decreases to `q`. -/
theorem six_two_limit : Monotone (fun c => EU (ll c)) ∧
    Tendsto (fun c => EU (ll c)) (𝓝[<] qa) (𝓝 bb) := by
  have hm : Monotone fun c => EU (ll c) := fun c c' h => EU_mono fun s v => ll_c_mono h s v
  refine ⟨hm, ?_⟩
  have h1 := hm.tendsto_nhdsLT qa
  suffices h : sSup ((fun c => EU (ll c)) '' Set.Iio qa) = bb by rwa [h] at h1
  refine le_antisymm (sSup_le ?_) ?_
  · rintro x ⟨c, hc, rfl⟩
    exact hm (le_of_lt hc)
  · rw [bb, EU_ll]
    refine iSup_le fun h => limit_r h fun r hr ht => ?_
    obtain ⟨h2, h3⟩ := scale_c hr ht
    have h4 : EU (lh qa h) ≤ r^h * EU (lh (r⁻¹ * qa) h) := by
      rw [← EU_mul _ (meas_lh h)]
      refine EU_mono fun s v => ?_
      have := lh_scale hr.le (r⁻¹ * qa) h s v
      rwa [h3] at this
    refine h4.trans (mul_le_mul' le_rfl ?_)
    exact (EU_mono fun s v => lh_le_ll _ h s v).trans (le_sSup ⟨_, h2, rfl⟩)

/-! ### Corollary 6.3 -/

/-- The union of the `k`-letter cylinders of the contacts. -/
def Nk (k : ℕ) : Set R := ⋃ v ∈ Con, Cy k v

/-- `m 2^(-k)`. -/
noncomputable def xk (k : ℕ) : ℝ≥0∞ := Con.ncard * ENNReal.ofReal ((1/2)^k)

lemma Nk_open (k : ℕ) : IsOpen (Nk k) := by
  have h : ∀ v : R, IsOpen (Cy k v) := fun v => by
    have : Cy k v = ⋂ i : Fin k, (fun w : R => w i) ⁻¹' {v i} := by
      ext w
      simp only [mem_Cy, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun e i => e i i.2, fun e i hi => e ⟨i, hi⟩⟩
    rw [this]
    exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply _)
  exact isOpen_biUnion fun v _ => h v

lemma Nk_meas (hf : Con.Finite) (k : ℕ) : fm (Nk k) ≤ xk k := by
  have h1 : Nk k = ⋃ v ∈ hf.toFinset, Cy k v := by simp [Nk]
  rw [h1]
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [fm_Cy, Finset.sum_const, nsmul_eq_mul]
  rw [xk, Set.ncard_eq_toFinset_card _ hf]

/-- **Corollary 6.3**, first part: if the contact set is finite, some ray outside the `k`-letter
cylinders of the contacts has small values `l_h`. -/
theorem six_three_a (hf : Con.Finite) {k : ℕ} (hx : xk k < 1) :
    ∃ v ∉ Nk k, ∀ h, lh qa h true v ≤ ((1 - xk k)⁻¹)^h := by
  have key : ∀ t, xk k < t → t < 1 → ∃ v ∈ (Nk k)ᶜ, dl v ≤ t := by
    intro t h1 h2
    by_contra hn
    push Not at hn
    have h3 : {v | dl v ≤ t} ⊆ Nk k := fun v hv => by
      by_contra h
      exact absurd (hn v h) (not_lt.2 hv)
    have h4 := (six_two (bot_le.trans_lt h1) h2)
    exact absurd ((h4.2.trans h4.1).trans ((measure_mono h3).trans (Nk_meas hf k))) (not_le.2 h1)
  obtain ⟨t, h1, h2⟩ := exists_between hx
  obtain ⟨v, hv, _⟩ := key t h1 h2
  obtain ⟨w, hw, hm⟩ := (dl_lsc.lowerSemicontinuousOn (Nk k)ᶜ).exists_isMinOn ⟨v, hv⟩
    (Nk_open k).isClosed_compl.isCompact
  refine ⟨w, hw, dl_le_iff.1 (le_of_forall_gt_imp_ge_of_dense fun t ht => ?_)⟩
  rcases lt_or_ge t 1 with h | h
  · obtain ⟨u, hu, hu'⟩ := key t ht h
    exact (hm hu).trans hu'
  · exact ((dl_lt w).trans (by norm_num)).trans h

/-- **Corollary 6.3**, second part: a certificate `l_H ≥ 1 + e` outside the cylinders needs a large
depth `H`. Here `m = |ℳ|`. -/
theorem six_three_b (hf : Con.Finite) {k H : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hx : (Con.ncard : ℝ) * (1/2)^k < 1)
    (hc : ∀ v ∉ Nk k, ENNReal.ofReal (1 + e) ≤ lh qa H true v) :
    Real.log (1 + e) / (-Real.log (1 - Con.ncard * (1/2)^k)) ≤ H ∧
    (1 - Con.ncard * (1/2)^k) * 2^k * Real.log (1 + e) / Con.ncard ≤
      Real.log (1 + e) / (-Real.log (1 - Con.ncard * (1/2)^k)) := by
  have hm : 0 < Con.ncard := (Set.ncard_pos hf).2 con_nonempty
  have hm' : (0 : ℝ) < Con.ncard := by exact_mod_cast hm
  set x : ℝ := Con.ncard * (1/2)^k with hxd
  have hx0 : 0 < x := by positivity
  have ex : xk k = ENNReal.ofReal x := by
    rw [hxd, xk, ENNReal.ofReal_mul hm'.le, ENNReal.ofReal_natCast]
  have hx1 : xk k < 1 := by rw [ex, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hx
  obtain ⟨v, hv, h1⟩ := six_three_a hf hx1
  have h2 := (hc v hv).trans (h1 H)
  have p : 0 < 1 - x := by linarith
  have h3 : ((1 - xk k)⁻¹)^H = ENNReal.ofReal (((1 - x)⁻¹)^H) := by
    rw [ex, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx0.le, ← ENNReal.ofReal_inv_of_pos p,
      ENNReal.ofReal_pow (by positivity)]
  rw [h3, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h4 := Real.log_le_log (by linarith) h2
  rw [Real.log_pow, Real.log_inv] at h4
  have h5 : 0 < -Real.log (1 - x) := neg_pos.2 (Real.log_neg p (by linarith))
  have h6 : 0 ≤ Real.log (1 + e) := Real.log_nonneg (by linarith)
  refine ⟨(div_le_iff₀ h5).2 h4, ?_⟩
  have h7 : -Real.log (1 - x) ≤ x / (1 - x) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 p)
    rw [Real.log_inv] at this
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have h8 : (1 - x) * 2^k * Real.log (1 + e) / Con.ncard = Real.log (1 + e) / (x / (1 - x)) := by
    rw [hxd, one_div, inv_pow]; field_simp
  rw [h8]
  exact div_le_div_of_nonneg_left h6 h5 h7

/-! ### Corollary 6.4 -/

/-- **Corollary 6.4**: `b ≤ liminf P(F_β) / (2(1 - q/β))` as `β` decreases to `q`. -/
theorem six_four_a : bb ≤ liminf (fun c => fm (FF c) / (2 * th c)) (𝓝[<] qa) := by
  have : (𝓝[<] qa).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 qa_ne_zero⟩
  rw [← six_two_limit.2.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero (by norm_num) (th_pos hc)))
    (Or.inl (ENNReal.mul_ne_top (by norm_num) (th_top c))), mul_comm]
  exact (six_one_c' hc).1

/-- **Corollary 6.4**: if `P(F_β) = O(1 - q/β)` along some sequence `β ↓ q`, then `b < ∞` and
`c_* ≥ 1/b > 0`. -/
theorem six_four_b {c : ℕ → ℝ≥0∞} (hc : ∀ n, c n < qa) (hl : Tendsto c atTop (𝓝 qa)) {K : ℝ≥0∞}
    (hK : K ≠ ∞) (h : ∀ n, fm (FF (c n)) ≤ K * th (c n)) :
    bb < ∞ ∧ bb⁻¹ ≤ cs ∧ 0 < cs := by
  have h1 : Tendsto c atTop (𝓝[<] qa) :=
    tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall hc⟩
  have h2 : bb ≤ K := by
    refine le_of_tendsto (six_two_limit.2.comp h1) (Eventually.of_forall fun n => ?_)
    have h3 := (six_one_c' (hc n)).1.trans (h n)
    have h4 : EU (ll (c n)) * th (c n) ≤ K * th (c n) := by
      refine le_trans ?_ h3
      rw [mul_comm]; exact mul_le_mul' (le_mul_of_one_le_left (zero_le) (by norm_num)) le_rfl
    exact (ENNReal.mul_le_mul_iff_left (th_pos (hc n)) (th_top _)).1 h4
  have h3 : bb < ∞ := h2.trans_lt hK.lt_top
  have h4 : bb⁻¹ ≤ cs := ENNReal.inv_le_iff_inv_le.1 one_three
  exact ⟨h3, h4, (ENNReal.inv_pos.2 h3.ne).trans_le h4⟩

end Ct
end Kol
#print axioms Kol.Ct.antichain
#print axioms Kol.Ct.six_three_b
#print axioms Kol.Ct.six_four_b
