import KolakoskiCore.DZFair
import KolakoskiCore.DZOrbit

/-!
# dekking-zero-one §10.1, §10.7: the two-edge graph

* `rho`: reflection of the expansion of a `2`; `rho_rho`, `rho_congr`, `rho_zero`, `rho_one`.
* `Wt_succ_split`, `LL_succ`, `SS_beg`, `SS_none`: the recursion (10.10).
* `Tm`, `Ac`: the operator `𝒜_t` of (10.5).
* `lamP_le_of`, `le_lamM_of`: a function `f` with `𝒜_t f ≤ f` (`≥ f`) bounds `λ₊` (`λ₋`) by `t`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- `C`: exchange the letters. -/
def cp (r : R) : R := fun n => !r n

@[simp] lemma cp_cp (r : R) : cp (cp r) = r := funext fun n => Bool.not_not _
@[simp] lemma cp_zero (r : R) : cp r 0 = !r 0 := rfl
@[simp] lemma tl_cp (r : R) : tl (cp r) = cp (tl r) := rfl
lemma cp_congr {n : ℕ} {r s : R} (h : Agr n r s) : Agr n (cp r) (cp s) :=
  fun k hk => congrArg (!·) (h k hk)

lemma Agr.symm {n : ℕ} {r s : R} (h : Agr n r s) : Agr n s r := fun k hk => (h k hk).symm
lemma Agr.trans {n : ℕ} {r s u : R} (h : Agr n r s) (h' : Agr n s u) : Agr n r u :=
  fun k hk => (h k hk).trans (h' k hk)
lemma Agr.rfl' {n : ℕ} {r : R} : Agr n r r := fun _ _ => rfl
lemma eq_of_agr {r s : R} (h : ∀ n, Agr n r s) : r = s := funext fun n => h (n + 1) n (by omega)

lemma agr_cp_g (n : ℕ) : ∀ a r, Agr n (cp (g a (cp r))) (gi a r) := by
  induction n with
  | zero => exact fun _ _ k hk => absurd hk (by omega)
  | succ n ih =>
    intro a r
    refine agr_succ.2 ⟨by simp, ?_⟩
    rw [tl_cp, tl_g, tl_gi, cp_zero, tl_cp]
    split_ifs
    · refine Agr.trans ?_ (gi_congr (ih (!r 0) (tl r)))
      have := ih (!r 0) (cp (g (!r 0) (cp (tl r))))
      rwa [cp_cp] at this
    · exact ih _ _

/-- `C g_a C = g_a⁻¹`. -/
lemma cp_g_cp (a : Bool) (r : R) : cp (g a (cp r)) = gi a r := eq_of_agr fun n => agr_cp_g n a r

/-- `ρ(iu) = i·C·g_i²(u)`. -/
def rho (v : R) : R := cons (v 0) (cp (g (v 0) (g (v 0) (tl v))))

@[simp] lemma rho_zero (v : R) : rho v 0 = v 0 := rfl
@[simp] lemma rho_one (v : R) : rho v 1 = !v 1 := by
  change (!(g (v 0) (g (v 0) (tl v)) 0)) = !v 1
  rw [g_zero, g_zero, Bool.not_not]; rfl

@[simp] lemma rho_rho (v : R) : rho (rho v) = v := by
  have h : ∀ a u, cp (g a (g a (cp (g a (g a u))))) = u := fun a u => by
    have h1 : cp (g a (g a (cp (g a (g a u))))) = gi a (cp (g a (cp (g a (g a u))))) := by
      rw [← cp_g_cp, cp_cp]
    rw [h1, cp_g_cp, gi_g, gi_g]
  conv_rhs => rw [← cons_tl v]
  rw [rho, rho_zero]; congr 1
  exact h (v 0) (tl v)

lemma rho_congr {n : ℕ} {v w : R} (h : Agr n v w) : Agr n (rho v) (rho w) := by
  cases n with
  | zero => exact fun k hk => absurd hk (by omega)
  | succ n =>
    obtain ⟨h0, h1⟩ := agr_succ.1 h
    refine agr_succ.2 ⟨h0, ?_⟩
    rw [rho, rho, tl_cons, tl_cons, h0]
    exact cp_congr (g_congr (g_congr h1))

lemma rho_agr_iff {n : ℕ} {v w : R} : Agr n (rho v) (rho w) ↔ Agr n v w :=
  ⟨fun h => by simpa using rho_congr h, rho_congr⟩

lemma rho_ne (v : R) : rho v ≠ v := fun h => by
  have := rho_one v; rw [h] at this; cases h : v 1 <;> simp [h] at this

/-! ### The recursion (10.10) -/

lemma pre_cons (n : ℕ) (v : R) : pre (n + 1) v = v 0 :: pre n (tl v) := by
  rw [pre, List.ofFn_succ]; rfl

@[simp] lemma length_pre (n : ℕ) (v : R) : (pre n v).length = n := by simp [pre]

lemma exists_ray (ts : List Bool) : ∃ v : R, pre ts.length v = ts :=
  ⟨fun i => ts.getD i false, by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [pre]⟩

lemma pre_g (n : ℕ) : ∀ (c : Bool) (u : R), pre n (g c u) = Bf [c] (pre n u) := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro c u
    rw [pre_cons, pre_cons, tl_g, Bf_cons]
    cases c
    · simp only [Bool.false_eq_true, ite_false, ih, g_zero]; cases u 0 <;> rfl
    · have : E (u 0) [true] = [u 0] ++ [u 0] := rfl
      rw [this, Bf_append]
      simp only [ite_true, ih, g_zero]; cases u 0 <;> rfl

lemma pre_cp (n : ℕ) (u : R) : pre n (cp u) = J (pre n u) := by
  simp only [pre, J, List.map_ofFn]; rfl

/-- The expansion of a `2` is the expansion below the first child followed by the reflection of
that of the reflected tower. -/
theorem Wt_succ_split (n : ℕ) (v : R) :
    Wt v (n + 1) = W false (pre (n + 1) v) ++ (W false (pre (n + 1) (rho v))).reverse := by
  have e1 : ∀ w : R, W false (pre (n + 1) w) = W (w 0) (pre n (tl w)) := fun w => by
    rw [pre_cons]; rfl
  have e2 : Wt v (n + 1) = W (v 0) (pre n (tl v)) ++ W (v 0) (Bf [v 0] (pre n (tl v))) := by
    have : Wt v (n + 1) = W true (pre (n + 1) v) := Wt_eq_W v (n + 1)
    rw [this, pre_cons, W, W, W, ← Wf_append]; rfl
  rw [e2, e1, e1]
  congr 1
  rw [rho_zero]
  have h3 : pre n (tl (rho v)) = J (Bf [v 0] (Bf [v 0] (pre n (tl v)))) := by
    rw [rho, tl_cons, pre_cp, pre_g, pre_g]
  rw [h3]
  have := Wf_reverse [v 0] (Bf [v 0] (pre n (tl v)))
  rw [reverse_singleton] at this
  rw [W, W, this, reverse_reverse]

/-- `L_n(v)`. -/
def LL (n : ℕ) (v : R) : ℕ := (Wt v n).length
/-- The number of `2`s at depth `n`. -/
def NN (n : ℕ) (v : R) : ℕ := (Wt v n).count true
/-- The length below the child described by `w`. -/
def SS (n : ℕ) (w : R) : ℕ := (W false (pre n w)).length
/-- The number of `2`s below the child described by `w`. -/
def MM (n : ℕ) (w : R) : ℕ := (W false (pre n w)).count true

lemma LL_zero (v : R) : LL 0 v = 1 := rfl
lemma NN_zero (v : R) : NN 0 v = 1 := rfl
lemma LL_succ (n : ℕ) (v : R) : LL (n + 1) v = SS (n + 1) v + SS (n + 1) (rho v) := by
  rw [LL, Wt_succ_split, length_append, length_reverse]; rfl
lemma NN_succ (n : ℕ) (v : R) : NN (n + 1) v = MM (n + 1) v + MM (n + 1) (rho v) := by
  rw [NN, Wt_succ_split, count_append, count_reverse]; rfl

lemma SS_none {n : ℕ} : ∀ {w : R}, (∀ i < n, w i = false) → SS n w = 1 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro w h
    rw [SS, pre_cons, h 0 (by omega)]
    exact ih fun i hi => h (i + 1) (by omega)

lemma MM_none {n : ℕ} : ∀ {w : R}, (∀ i < n, w i = false) → MM n w = 0 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro w h
    rw [MM, pre_cons, h 0 (by omega)]
    exact ih fun i hi => h (i + 1) (by omega)

lemma W_beg (j : ℕ) : ∀ {n : ℕ} {w : R}, Beg j w → j + 1 ≤ n →
    W false (pre n w) = Wt (tl^[j + 1] w) (n - (j + 1)) := by
  induction j with
  | zero =>
    intro n w h hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pre_cons, h.2, Wt_eq_W]; rfl
  | succ j ih =>
    intro n w h hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pre_cons, h.1 0 (by omega), Function.iterate_succ_apply,
      show n + 1 - (j + 1 + 1) = n - (j + 1) by omega]
    exact ih ⟨fun i hi => h.1 (i + 1) (by omega), h.2⟩ (by omega)

lemma SS_beg {j n : ℕ} {w : R} (h : Beg j w) (hn : j + 1 ≤ n) :
    SS n w = LL (n - (j + 1)) (tl^[j + 1] w) := by rw [SS, W_beg j h hn]; rfl
lemma MM_beg {j n : ℕ} {w : R} (h : Beg j w) (hn : j + 1 ≤ n) :
    MM n w = NN (n - (j + 1)) (tl^[j + 1] w) := by rw [MM, W_beg j h hn]; rfl

lemma beg_cases (w : R) : (∃ j, Beg j w) ∨ ∀ j, w j = false := by
  classical
  by_cases h : ∃ j, w j = true
  · exact .inl ⟨Nat.find h, fun i hi => by simpa using Nat.find_min h hi, Nat.find_spec h⟩
  · exact .inr fun j => by simpa using fun e => h ⟨j, e⟩

lemma Beg.unique {i j : ℕ} {w : R} (h : Beg i w) (h' : Beg j w) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := h'.1 i h1; rw [h.2] at this; cases this
  · exact h1
  · have := h.1 j h1; rw [h'.2] at this; cases this

/-! ### The operator `𝒜_t` -/

open scoped Classical in
/-- The term of the member `w` in `𝒜_t f`: `t^{-k(w)} f(σ^{k(w)} w)`, zero if `k(w) = ∞`. -/
noncomputable def Tm (t : ℝ) (f : R → ℝ) (w : R) : ℝ :=
  if h : ∃ j, Beg j w then f (tl^[h.choose + 1] w) / t ^ (h.choose + 1) else 0

/-- **(10.5)** `𝒜_t f`; functions on states are the `ρ`-invariant functions on rays. -/
noncomputable def Ac (t : ℝ) (f : R → ℝ) (v : R) : ℝ := Tm t f v + Tm t f (rho v)

lemma Tm_beg {t : ℝ} {f : R → ℝ} {w : R} {j : ℕ} (h : Beg j w) :
    Tm t f w = f (tl^[j + 1] w) / t ^ (j + 1) := by
  have h' : ∃ j, Beg j w := ⟨j, h⟩
  rw [Tm, dite_eq_left h', h'.choose_spec.unique h]

lemma Tm_none {t : ℝ} {f : R → ℝ} {w : R} (h : ∀ j, w j = false) : Tm t f w = 0 := by
  rw [Tm, dite_eq_right]
  rintro ⟨j, hj⟩; have := hj.2; rw [h] at this; cases this

lemma Ac_rho (t : ℝ) (f : R → ℝ) (v : R) : Ac t f (rho v) = Ac t f v := by
  rw [Ac, Ac, rho_rho, add_comm]

lemma Tm_nonneg {t : ℝ} (ht : 0 ≤ t) {f : R → ℝ} (hf : ∀ v, 0 ≤ f v) (w : R) : 0 ≤ Tm t f w := by
  rcases beg_cases w with ⟨j, h⟩ | h
  · rw [Tm_beg h]; exact div_nonneg (hf _) (by positivity)
  · rw [Tm_none h]

/-- **Counting, upper bound.** -/
lemma NN_le {t c : ℝ} (ht : 0 < t) (hc : 0 < c) {f : R → ℝ} (hf : ∀ v, c ≤ f v)
    (hA : ∀ v, Ac t f v ≤ f v) (n : ℕ) : ∀ v, (NN n v : ℝ) ≤ t ^ n / c * f v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v
    cases n with
    | zero => rw [NN_zero, pow_zero, Nat.cast_one, one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
              simpa using hf v
    | succ n =>
      have key : ∀ w, (MM (n + 1) w : ℝ) ≤ t ^ (n + 1) / c * Tm t f w := fun w => by
        have h0 : 0 ≤ t ^ (n + 1) / c * Tm t f w :=
          mul_nonneg (by positivity) (Tm_nonneg ht.le (fun v => hc.le.trans (hf v)) w)
        rcases beg_cases w with ⟨j, h⟩ | h
        · by_cases hj : j + 1 ≤ n + 1
          · rw [MM_beg h hj, Tm_beg h]
            refine (ih _ (by omega) _).trans_eq ?_
            have : t ^ (n + 1) = t ^ (n + 1 - (j + 1)) * t ^ (j + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [this]; field_simp
          · rw [MM_none fun i hi => h.1 i (by omega)]; exact_mod_cast h0
        · rw [MM_none fun i _ => h i]; exact_mod_cast h0
      rw [NN_succ, Nat.cast_add]
      calc _ ≤ t ^ (n + 1) / c * Tm t f v + t ^ (n + 1) / c * Tm t f (rho v) :=
            add_le_add (key v) (key _)
        _ = t ^ (n + 1) / c * Ac t f v := by rw [Ac]; ring
        _ ≤ _ := by gcongr; exact hA v

/-- **Counting, lower bound.** -/
lemma le_LL {t C : ℝ} (ht : 1 ≤ t) {f : R → ℝ} (h0 : ∀ v, 0 ≤ f v) (hf : ∀ v, f v ≤ C)
    (hA : ∀ v, f v ≤ Ac t f v) (n : ℕ) : ∀ v, t ^ n * f v ≤ C * LL n v := by
  have ht0 : 0 < t := by linarith
  have hC : 0 ≤ C := (h0 (fun _ => true)).trans (hf _)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v
    cases n with
    | zero => simpa [LL_zero] using hf v
    | succ n =>
      have key : ∀ w, t ^ (n + 1) * Tm t f w ≤ C * SS (n + 1) w := fun w => by
        rcases beg_cases w with ⟨j, h⟩ | h
        · rw [Tm_beg h]
          by_cases hj : j + 1 ≤ n + 1
          · rw [SS_beg h hj]
            refine le_trans (le_of_eq ?_) (ih _ (by omega) _)
            have : t ^ (n + 1) = t ^ (n + 1 - (j + 1)) * t ^ (j + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [this]; field_simp
          · rw [SS_none fun i hi => h.1 i (by omega), Nat.cast_one, mul_one]
            refine le_trans ?_ (hf (tl^[j + 1] w))
            rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (h0 _)
        · rw [Tm_none h, mul_zero]; positivity
      rw [LL_succ, Nat.cast_add]
      calc _ ≤ t ^ (n + 1) * Ac t f v := by gcongr; exact hA v
        _ = t ^ (n + 1) * Tm t f v + t ^ (n + 1) * Tm t f (rho v) := by rw [Ac]; ring
        _ ≤ _ := by rw [mul_add]; exact add_le_add (key v) (key _)

lemma LL_le_lp (n : ℕ) (v : R) : LL n v ≤ lp n := by
  rw [LL, Wt_eq_W]; simpa using le_lp (List.ofFn fun i : Fin n => v i)
lemma lm_le_LL (n : ℕ) (v : R) : lm n ≤ LL n v := by
  rw [LL, Wt_eq_W]; simpa using lm_le (List.ofFn fun i : Fin n => v i)
lemma exists_LL_lp (n : ℕ) : ∃ v, LL n v = lp n := by
  obtain ⟨ts, rfl, h⟩ := lp_mem n
  obtain ⟨v, hv⟩ := exists_ray ts
  exact ⟨v, by rw [LL, Wt_eq_W, ← h]; exact congrArg (fun l => (W true l).length) hv⟩
lemma exists_LL_lm (n : ℕ) : ∃ v, LL n v = lm n := by
  obtain ⟨ts, rfl, h⟩ := lm_mem n
  obtain ⟨v, hv⟩ := exists_ray ts
  exact ⟨v, by rw [LL, Wt_eq_W, ← h]; exact congrArg (fun l => (W true l).length) hv⟩

lemma LL_le_NN (n : ℕ) (v : R) : LL n v ≤ 3 * NN n v + 2 := by
  rw [LL, NN, Wt_eq_W]; exact count_ge (smooth_W true _)

lemma le_of_pow_le {a b K : ℝ} (hb : 0 < b) (h : ∀ n : ℕ, a ^ n ≤ K * b ^ n) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < a / b := (one_lt_div hb).2 hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K h1
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn
  linarith [h n]

lemma lp_le_of {t c C : ℝ} (ht : 0 < t) (hc : 0 < c) {f : R → ℝ} (hf : ∀ v, c ≤ f v)
    (hC : ∀ v, f v ≤ C) (hA : ∀ v, Ac t f v ≤ f v) (n : ℕ) : (lp n : ℝ) ≤ 3 * (C / c) * t ^ n + 2 := by
  obtain ⟨v, hv⟩ := exists_LL_lp n
  have h1 : (LL n v : ℝ) ≤ 3 * NN n v + 2 := by exact_mod_cast LL_le_NN n v
  have h2 := NN_le ht hc hf hA n v
  have h3 : t ^ n / c * f v ≤ t ^ n / c * C := by gcongr; exact hC v
  rw [hv] at h1
  calc (lp n : ℝ) ≤ 3 * (t ^ n / c * C) + 2 := by linarith
    _ = _ := by ring

/-- A positive bounded `f` with `𝒜_t f ≤ f` gives `λ₊ ≤ t`. -/
theorem lamP_le_of {t c C : ℝ} (ht : 1 ≤ t) (hc : 0 < c) {f : R → ℝ} (hf : ∀ v, c ≤ f v)
    (hC : ∀ v, f v ≤ C) (hA : ∀ v, Ac t f v ≤ f v) : lamP ≤ t := by
  refine le_of_pow_le (K := 3 * (C / c) + 2) (by linarith) fun n => ?_
  have := lp_le_of (by linarith) hc hf hC hA n
  have h1 : 1 ≤ t ^ n := one_le_pow₀ ht
  linarith [lamP_pow_le n]

lemma le_lm_of {t c C : ℝ} (ht : 1 ≤ t) (hc : 0 < c) {f : R → ℝ} (hf : ∀ v, c ≤ f v)
    (hC : ∀ v, f v ≤ C) (hA : ∀ v, f v ≤ Ac t f v) (n : ℕ) : c * t ^ n ≤ C * lm n := by
  obtain ⟨v, hv⟩ := exists_LL_lm n
  have h1 := le_LL ht (fun v => hc.le.trans (hf v)) hC hA n v
  rw [hv] at h1
  refine le_trans ?_ h1
  rw [mul_comm]; gcongr; exact hf v

/-- A positive bounded `f` with `𝒜_t f ≥ f` gives `t ≤ λ₋`. -/
theorem le_lamM_of {t c C : ℝ} (ht : 1 ≤ t) (hc : 0 < c) {f : R → ℝ} (hf : ∀ v, c ≤ f v)
    (hC : ∀ v, f v ≤ C) (hA : ∀ v, f v ≤ Ac t f v) : t ≤ lamM := by
  have hb := rate_bounds
  have hC0 : 0 < C := hc.trans_le ((hf (fun _ => true)).trans (hC _))
  refine le_of_pow_le (K := C / c * 5) (by linarith [hb.1]) fun n => ?_
  have h1 := le_lm_of ht hc hf hC hA n
  have h2 : C * (lm n : ℝ) ≤ C * (5 * lamM ^ n) := by gcongr; exact le_lamM_pow n
  rw [show C / c * 5 * lamM ^ n = C * (5 * lamM ^ n) / c by ring, le_div_iff₀ hc]
  linarith

end Ray
end DZ
end Kol
