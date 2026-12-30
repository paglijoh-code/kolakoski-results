import TowOne

/-! # One ray of the Kolakoski recursion: entropies of the label law

The finite form of (9) in the proof of Lemma 4.1 of `results/measures/one-ray`. A type cut at depth `n`
is a letter `c` with a list of `n` phases; under the label law its weight is proportional to the length of
its row. All means are finite sums over types. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology

/-- x log x. -/
noncomputable def ps (x : ℝ) : ℝ := x * Real.log x

lemma ps_ge {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) : x * Real.log c + x - c ≤ ps x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [ps]; exact hc.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hc h)
    rw [Real.log_div hc.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : x * (c / x - 1) = c - x := by field_simp
    rw [h3] at h2; unfold ps; linarith

/-- The entropy of a list of lengths is at most the logarithm of their number. -/
lemma sum_ps (l : List ℝ) (h0 : ∀ x ∈ l, 0 ≤ x) {N : ℝ} (hN : (l.length : ℝ) ≤ N) (h1 : 0 < N) :
    ps l.sum - l.sum * Real.log N ≤ (l.map ps).sum := by
  rcases (List.sum_nonneg h0).eq_or_lt with h | h
  · have : ∀ x ∈ l, x = 0 := fun x hx =>
      le_antisymm (by rw [h]; exact List.single_le_sum h0 x hx) (h0 x hx)
    have e : (l.map ps).sum = 0 := List.sum_eq_zero fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [this x hx, ps, zero_mul]
    rw [e, ← h]; simp [ps]
  · have hc : 0 < l.sum / N := div_pos h h1
    have key : ∀ m : List ℝ, (∀ x ∈ m, 0 ≤ x) →
        m.sum * Real.log (l.sum / N) + m.sum - m.length * (l.sum / N) ≤ (m.map ps).sum := by
      intro m hm
      induction m with
      | nil => simp
      | cons a m ih =>
        have := ih fun x hx => hm x (List.mem_cons_of_mem _ hx)
        have h2 := ps_ge (hm a List.mem_cons_self) hc
        rw [List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast; linarith
    have h3 := key l h0
    rw [Real.log_div h.ne' h1.ne'] at h3
    have h4 : (l.length : ℝ) * (l.sum / N) ≤ l.sum := by
      calc _ ≤ N * (l.sum / N) := mul_le_mul_of_nonneg_right hN hc.le
        _ = _ := by field_simp
    unfold ps at h3 ⊢; linarith

/-- One large part makes the entropy small. -/
lemma sum_ps_part (l : List ℝ) (h0 : ∀ x ∈ l, 0 ≤ x) {a : ℝ} (ha : a ∈ l) :
    a * Real.log l.length - l.sum * Real.log 2 ≤
      l.sum * Real.log l.length - ps l.sum + (l.map ps).sum := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
  have hN : (0 : ℝ) < ((u ++ a :: v).length : ℝ) := by
    rw [List.length_append, List.length_cons]; positivity
  have h1 := sum_ps (u ++ v) (fun x hx => h0 x (by
    rcases List.mem_append.1 hx with h | h <;> simp [h])) (N := (u ++ a :: v).length)
      (by simp only [List.length_append, List.length_cons]; push_cast; linarith) hN
  have h2 := sum_ps [a, (u ++ v).sum] (by
    intro x hx
    rcases List.mem_pair.1 hx with rfl | rfl
    · exact h0 _ ha
    · exact List.sum_nonneg fun x hx => h0 x (by
        rcases List.mem_append.1 hx with h | h <;> simp [h])) (N := 2) (by norm_num) (by norm_num)
  have e1 : (u ++ a :: v).sum = a + (u ++ v).sum := by simp; ring
  have e2 : ((u ++ a :: v).map ps).sum = ps a + ((u ++ v).map ps).sum := by simp; ring
  have e3 : [a, (u ++ v).sum].sum = a + (u ++ v).sum := by simp
  have e4 : ([a, (u ++ v).sum].map ps).sum = ps a + ps (u ++ v).sum := by simp
  rw [e3, e4] at h2
  rw [e1, e2]; linarith

/-! ### Entropy of one split -/

/-- (a+b) times the entropy of the division of a+b sites into a and b. -/
noncomputable def Hh (a b : ℝ) : ℝ := ps (a + b) - ps a - ps b

lemma Hh_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ Hh a b := by
  unfold Hh ps
  have h1 := Real.log_le_log ha (by linarith : a ≤ a + b)
  have h2 := Real.log_le_log hb (by linarith : b ≤ a + b)
  nlinarith

lemma Hh_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Hh (3 * a) (3 * b) = 3 * Hh a b := by
  unfold Hh ps
  rw [show 3 * a + 3 * b = 3 * (a + b) by ring, Real.log_mul (by norm_num) (by linarith),
    Real.log_mul (by norm_num) ha.ne', Real.log_mul (by norm_num) hb.ne']
  ring

lemma log_sum {a s p t : ℝ} (ha : 0 < a) (hs : 0 < s) (hp : 0 < p) (ht : 0 < t) :
    a * (Real.log s - Real.log a) ≤ a * (Real.log t - Real.log p) + p * s / t - a := by
  have h := Real.log_le_sub_one_of_pos (show 0 < p * s / (t * a) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hp.ne' hs.ne',
    Real.log_mul ht.ne' ha.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have h3 : a * (p * s / (t * a) - 1) = p * s / t - a := by field_simp
  rw [h3] at h2; linarith

lemma Hh_eq (a b : ℝ) : Hh a b =
    a * (Real.log (a + b) - Real.log a) + b * (Real.log (a + b) - Real.log b) := by
  unfold Hh ps; ring

/-- The entropy of a mixture is at least the mean entropy. -/
lemma Hh_add {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') :
    Hh a b + Hh a' b' ≤ Hh (a + a') (b + b') := by
  set t := a + a' + (b + b') with ht
  have t0 : 0 < t := by positivity
  have h1 := log_sum ha (add_pos ha hb) (add_pos ha ha') t0
  have h2 := log_sum ha' (add_pos ha' hb') (add_pos ha ha') t0
  have h3 := log_sum hb (add_pos ha hb) (add_pos hb hb') t0
  have h4 := log_sum hb' (add_pos ha' hb') (add_pos hb hb') t0
  have h5 : (a + a') * (a + b) / t + (a + a') * (a' + b') / t = a + a' := by
    rw [← add_div, div_eq_iff t0.ne', ht]; ring
  have h6 : (b + b') * (a + b) / t + (b + b') * (a' + b') / t = b + b' := by
    rw [← add_div, div_eq_iff t0.ne', ht]; ring
  rw [Hh_eq, Hh_eq, Hh_eq, ← ht]
  linarith

/-! ### Sums over types -/

lemma Sg_append (a b : ℕ) (F : List Bool → ℝ) :
    Sg (a + b) F = Sg a fun ts => Sg b fun zs => F (ts ++ zs) := by
  induction a generalizing F with
  | zero => simp [Sg]
  | succ a ih => rw [Nat.add_right_comm, Sg, ih, ih, Sg]; rfl

lemma len_pos (c : Bool) (ts : List Bool) : 0 < ((W c ts).length : ℝ) := by
  exact_mod_cast W_pos c ts

/-- Two letters `x` before an expansion: the lengths add up to three times the length. -/
lemma two_E (b b' x : Bool) (u : List Bool) :
    ((E b (E x u)).length : ℝ) + (E b' (E (!x) u)).length = 3 * (E x u).length := by
  rw [lenE_real b, lenE_real b', DZ.Ray.E_not', DZ.Ray.d_not, List.length_map]; push_cast; ring

lemma lenE_same (b b' : Bool) (u : List Bool) : (E b u).length = (E b' u).length := by
  rw [length_E', length_E']

/-- The mean of L log L under the label law. -/
noncomputable def Ph (n : ℕ) : ℝ := ES n (fun w => ps w.length) / (2 * 3 ^ n)

/-- The sum of the split entropies of the doubles with n further rows. -/
noncomputable def Ss (n : ℕ) : ℝ := Sg n (fun zs => Hh (W true zs).length (W true (Bf [true] zs)).length) +
  Sg n (fun zs => Hh (W false zs).length (W false (Bf [false] zs)).length)

lemma W_true (t : Bool) (ts : List Bool) : W true (t :: ts) = W t ts ++ W t (Bf [t] ts) := by
  rw [W, Wf, show E t [true] = [t] ++ [t] by cases t <;> rfl, Wf_append]; rfl

lemma W_false (t : Bool) (ts : List Bool) : W false (t :: ts) = W t ts := by
  rw [W, Wf, show E t [false] = [t] by cases t <;> rfl]; rfl

lemma ps_split (n : ℕ) : ES (n + 1) (fun w => ps w.length) =
    Ss n + 3 * ES n fun w => ps w.length := by
  have h : ∀ t : Bool, Sg n (fun zs => ps (W true (t :: zs)).length) =
      Sg n (fun zs => Hh (W t zs).length (W t (Bf [t] zs)).length) +
        2 * Sg n (fun zs => ps (W t zs).length) := by
    intro t
    have e := Sg_Bf n [t] fun zs => ps (W t zs).length
    rw [two_mul]; nth_rw 2 [← e]
    rw [← Sg_add, ← Sg_add]
    refine Sg_congr fun zs _ => ?_
    rw [W_true, List.length_append]; push_cast; unfold Hh; ring
  rw [ES, Sg, Sg]
  simp only [W_false]
  rw [h, h, Ss, ES]; ring

lemma Ph_succ (n : ℕ) : Ph (n + 1) = Ph n + Ss n / (2 * 3 ^ (n + 1)) := by
  rw [Ph, Ph, ps_split, pow_succ]; field_simp; ring

lemma Ph_zero : Ph 0 = 0 := by simp [Ph, ES, Sg, ps, W, Wf]

lemma Ss_nonneg (n : ℕ) : 0 ≤ Ss n := by
  refine add_nonneg ?_ ?_ <;>
  · refine le_of_eq_of_le ((Sg_const n 0).trans (mul_zero _)).symm (Sg_mono fun zs _ => ?_)
    exact Hh_nonneg (len_pos _ _) (len_pos _ _)

lemma Ss_step (n : ℕ) : Ss (n + 2) ≤ 3 * Ss (n + 1) := by
  have h : ∀ t : Bool, Sg (n + 2) (fun zs => Hh (W t zs).length (W t (Bf [t] zs)).length) ≤
      3 * Sg (n + 1) (fun zs => Hh (W t zs).length (W t (Bf [t] zs)).length) := by
    intro t
    rw [Sg_snoc, Sg_snoc, Sg_snoc, ← Sg_mul]
    refine Sg_mono fun zs _ => ?_
    simp only [W_snoc, Bf_snoc]
    set w := W t zs
    set w' := W t (Bf [t] zs)
    have q : ∀ (b x : Bool) (u : List Bool), 0 < ((E b (E x (W t u))).length : ℝ) := fun b x u => by
      rw [← W_snoc, ← W_snoc]; exact len_pos _ _
    have q1 : ∀ (x : Bool) (u : List Bool), 0 < ((E x (W t u)).length : ℝ) := fun x u => by
      rw [← W_snoc]; exact len_pos _ _
    have key : ∀ b1 b2 c1 c2 x : Bool,
        Hh (E b1 (E true w)).length (E b2 (E x w')).length +
          Hh (E c1 (E false w)).length (E c2 (E (!x) w')).length ≤
        3 * Hh (E true w).length (E x w').length := by
      intro b1 b2 c1 c2 x
      rw [← Hh_three (q1 _ _) (q1 _ _), ← two_E b1 c1 true w, ← two_E b2 c2 x w']
      exact Hh_add (q _ _ _) (q _ _ _) (q _ _ _) (q _ _ _)
    set β := (Wf [t] zs).length.bodd
    have e : (false ^^ β) = !(true ^^ β) := by cases β <;> rfl
    have h1 := key true (true ^^ (Wf [t] (zs ++ [true])).length.bodd) true
      (true ^^ (Wf [t] (zs ++ [false])).length.bodd) (true ^^ β)
    have h2 := key false (false ^^ (Wf [t] (zs ++ [true])).length.bodd) false
      (false ^^ (Wf [t] (zs ++ [false])).length.bodd) (true ^^ β)
    have h3 : Hh (E false w).length (E (false ^^ β) w').length =
        Hh (E true w).length (E (true ^^ β) w').length := by
      rw [lenE_same false true, lenE_same (false ^^ β) (true ^^ β)]
    rw [h3, e]; linarith
  unfold Ss; linarith [h true, h false]

/-- The increment of the mean entropy: the entropy of the first offset, given `n+1` symbols. -/
noncomputable def gg (n : ℕ) : ℝ := Ss n / (2 * 3 ^ (n + 1))

lemma gg_nonneg (n : ℕ) : 0 ≤ gg n := div_nonneg (Ss_nonneg n) (by positivity)

lemma gg_anti (n : ℕ) : gg (n + 2) ≤ gg (n + 1) := by
  have e : (2 : ℝ) * 3 ^ (n + 2 + 1) = 3 * (2 * 3 ^ (n + 1 + 1)) := by ring
  rw [gg, gg, e, ← div_div]
  exact div_le_div_of_nonneg_right (by linarith [Ss_step n]) (by positivity)

lemma Ph_sum (n m : ℕ) : Ph (n + m) - Ph m = ∑ j ∈ Finset.range n, gg (m + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.add_right_comm, Ph_succ, add_comm m n]; unfold gg; ring

/-- The increments converge. -/
theorem gg_lim : ∃ g : ℝ, Tendsto gg atTop (𝓝 g) ∧ ∀ n, g ≤ gg (n + 1) := by
  have h : Antitone fun n => gg (n + 1) := antitone_nat_of_succ_le gg_anti
  have h1 := tendsto_atTop_ciInf h ⟨0, by rintro _ ⟨n, rfl⟩; exact gg_nonneg _⟩
  refine ⟨_, (tendsto_add_atTop_iff_nat 1).1 h1, fun n => ciInf_le ⟨0, ?_⟩ n⟩
  rintro _ ⟨n, rfl⟩; exact gg_nonneg _

/-- The mean relative entropy at depth h is o(h), uniformly in the later rows. -/
theorem defect : ∃ e : ℕ → ℝ, Tendsto (fun h : ℕ => e h / h) atTop (𝓝 0) ∧
    ∀ h m, Ph h - (Ph (h + (m + 1)) - Ph (m + 1)) ≤ e h := by
  obtain ⟨g, h1, h2⟩ := gg_lim
  refine ⟨fun h => ∑ j ∈ Finset.range h, (gg j - g), ?_, fun h m => ?_⟩
  · have := (h1.sub_const g).cesaro
    rw [sub_self] at this
    exact this.congr fun n => by rw [div_eq_inv_mul]
  · rw [Ph_sum]
    have := Ph_sum h 0
    rw [Ph_zero, sub_zero, add_zero] at this
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := h2 (m + j)
    rw [show m + 1 + j = m + j + 1 by ring, zero_add]; linarith

end Kol.Tow
