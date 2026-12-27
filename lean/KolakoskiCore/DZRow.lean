/-
dekking-zero-one, §4.4: rows as windows of points, and alternative II of Theorem 1.
-/
import KolakoskiCore.DZScore

/-!
* `Em t x`: `x_{j+1}` is the lift of `x_j` with first letter `t_j`, so that `W_j(t)` is the window
  `[0, |W_j|)` of `x_j`.
* `forces`: equal neighbourhoods at sites of opposite parity expand to complementary
  neighbourhoods.
* `MinLaw.string`: alternative II, the string with (1.1).
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-! ### Points of `Q` -/

lemma st_of_isRS {y : ℤ → Bool} (h : IsRS y 0) : st y = 0 := by
  rcases st_cases y with ⟨-, h'⟩ | ⟨h', -⟩
  · exact absurd (by simpa using h') (by simpa [IsRS] using h)
  · exact h'

lemma inRun_iff {y : ℤ → Bool} (h : IsRS y 0) {z k : ℤ} :
    InRun y z k ↔ rs y k ≤ z ∧ z < rs y (k + 1) := by
  rw [InRun, st_of_isRS h, hd_of_isRS h, zero_add, zero_add]

lemma rs_ge {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) {a b : ℤ} (h : a ≤ b) :
    b - a ≤ rs y b - rs y a := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  obtain rfl : b = a + n := by omega
  clear hn h
  induction n with
  | zero => simp
  | succ n ih =>
    have := rs_lt_succ hN h0 (a + n)
    push_cast at *
    rw [← add_assoc]; omega

/-- Two points with equal derivatives near `0` agree near the first run, up to a global flip. -/
lemma twin {y y' : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (hN' : NoTri y') (h0' : IsRS y' 0)
    {M : ℕ} (h : ∀ k : ℤ, -M ≤ k → k ≤ M → Dz y k = Dz y' k) {e : ℤ} (he : 0 ≤ e)
    (he' : e < rs y 1) :
    e < rs y' 1 ∧ ∀ k : ℤ, -M ≤ k → k ≤ M → y (e + k) = (y' (e + k) ^^ (y 0 ^^ y' 0)) := by
  have hr : ∀ k : ℤ, -M ≤ k → k ≤ M + 1 → rs y k = rs y' k := fun k h1 h2 =>
    rs_congr hN h0 hN' h0' (a := -M) (b := M + 1) (fun k h1 h2 => h k h1 (by omega)) (by omega)
      (by omega) h1 h2
  refine ⟨hr 1 (by omega) (by omega) ▸ he', fun k h1 h2 => ?_⟩
  obtain ⟨q, hq1, hq2⟩ := exists_idx (rs_lt_succ hN h0) (e + k)
  have hm := (strictMono_rs hN h0).monotone
  have a1 := rs_ge hN h0 (show (1 : ℤ) ≤ M + 1 by omega)
  have a2 := rs_ge hN h0 (show -(M : ℤ) ≤ 0 by omega)
  rw [rs_zero] at a2
  have b1 : q ≤ M := by
    by_contra hc
    have := hm (show (M : ℤ) + 1 ≤ q by omega); omega
  have b2 : -(M : ℤ) ≤ q := by
    by_contra hc
    have := hm (show q + 1 ≤ -(M : ℤ) by omega); omega
  have c1 : InRun y (e + k) q := (inRun_iff h0).2 ⟨hq1, hq2⟩
  have c2 : InRun y' (e + k) q := (inRun_iff h0').2
    ⟨hr q b2 (by omega) ▸ hq1, hr (q + 1) (by omega) (by omega) ▸ hq2⟩
  rw [c1.letter hN, c2.letter hN']
  cases y 0 <;> cases y' 0 <;> cases q.bodd <;> rfl

/-- Equal neighbourhoods of radius `M` at `c` and `p` in `Δy` expand, around corresponding children,
to neighbourhoods which are equal or complementary according to the parity of `c - p`. -/
lemma forces {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) {M : ℕ} {c p e : ℤ}
    (h : ∀ k : ℤ, -M ≤ k → k ≤ M → Dz y (c + k) = Dz y (p + k)) (he : rs y c ≤ e)
    (he' : e < rs y (c + 1)) :
    rs y p + (e - rs y c) < rs y (p + 1) ∧ ∀ k : ℤ, -M ≤ k → k ≤ M →
      y (e + k) = (y (rs y p + (e - rs y c) + k) ^^ (c.bodd ^^ p.bodd)) := by
  have key := twin (y := zsh (rs y c) y) (y' := zsh (rs y p) y) (hN.zsh _)
    (isRS_zsh.2 (by simpa using isRS_rs hN h0 c)) (hN.zsh _)
    (isRS_zsh.2 (by simpa using isRS_rs hN h0 p)) (M := M) (e := e - rs y c)
    (fun k h1 h2 => by
      rw [Dz_shift hN h0, Dz_shift hN h0, zsh_apply, zsh_apply, add_comm k, add_comm k]
      exact h k h1 h2)
    (by omega) (by rw [rs_shift hN h0]; omega)
  rw [rs_shift hN h0] at key
  refine ⟨by omega, fun k h1 h2 => ?_⟩
  have := key.2 k h1 h2
  simp only [zsh_apply, zero_add, letter_rsZ hN h0] at this
  rw [show e - rs y c + k + rs y c = e + k by ring,
    show e - rs y c + k + rs y p = rs y p + (e - rs y c) + k by ring] at this
  rw [this]
  cases y 0 <;> cases c.bodd <;> cases p.bodd <;> simp

/-! ### Rows as windows -/

/-- `x_{j+1}` is the lift of `x_j` with first letter `t_j`; the marked letter `2` is at `0`. -/
structure Em (t : ℕ → Bool) (x : ℕ → ℤ → Bool) : Prop where
  zero : x 0 0 = true
  mem : ∀ j, x (j + 1) ∈ Q (t j)
  der : ∀ j, Dz (x (j + 1)) = x j

lemma exists_em (t : ℕ → Bool) {z : ℤ → Bool} (hz : z ∈ Xs) (h0 : z 0 = true) :
    ∃ x, x 0 = z ∧ Em t x := by
  let x : ℕ → ℤ → Bool := fun j => Nat.rec z (fun j y => lf (t j) y) j
  have hx : ∀ j, x j ∈ Xs := by
    intro j
    induction j with
    | zero => exact hz
    | succ j ih => exact (lf_mem ih (t j)).1
  exact ⟨x, rfl, h0, fun j => lf_mem (hx j) _, fun j => Dz_lf (hx j) _⟩

lemma getElem?_wd (x : ℤ → Bool) (a : ℤ) {n i : ℕ} (h : i < n) : (wd x a n)[i]? = some (x (a + i)) := by
  simp [wd, h]

lemma rs_eq_Ps {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (n : ℕ) {i : ℕ} (hi : i ≤ n) :
    rs y i = Ps (wd (Dz y) 0 n) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hl : i < (wd (Dz y) 0 n).length := by rw [length_wd]; exact hi
    have h1 := getElem?_wd (Dz y) 0 (show i < n from hi)
    rw [getElem?_eq_getElem hl, Option.some_inj, zero_add] at h1
    rw [Ps_succ hl, h1]
    push_cast
    rw [rs_succ_eq hN h0, ih (by omega)]

variable {t : ℕ → Bool} {x : ℕ → ℤ → Bool}

lemma Em.noTri (h : Em t x) (j : ℕ) : NoTri (x (j + 1)) := noTri_of_mem_Xs (h.mem j).1
lemma Em.rs0 (h : Em t x) (j : ℕ) : IsRS (x (j + 1)) 0 := (h.mem j).2.1

lemma Em.mem_Xs (h : Em t x) (j : ℕ) : x j ∈ Xs := by
  rw [← h.der j]; exact Dz_mem_Xs (h.mem j).1 (h.rs0 j)

lemma Em.wd (h : Em t x) (j : ℕ) : TT.wd (x j) 0 (Wt t j).length = Wt t j := by
  induction j with
  | zero => simp [Wt, h.zero, wd_one]
  | succ j ih =>
    have h1 := wd_rs (h.noTri j) (h.rs0 j) (Wt t j).length
    rw [rs_eq_Ps (h.noTri j) (h.rs0 j) _ le_rfl, h.der, ih, (h.mem j).2.2, Int.toNat_natCast,
      ← len_E (t j)] at h1
    exact h1

lemma Em.rs (h : Em t x) (j : ℕ) {i : ℕ} (hi : i ≤ (Wt t j).length) :
    TT.rs (x (j + 1)) i = Ps (Wt t j) i := by
  rw [rs_eq_Ps (h.noTri j) (h.rs0 j) _ hi, h.der, h.wd]

lemma Em.get (h : Em t x) (j : ℕ) {i : ℕ} (hi : i < (Wt t j).length) :
    (Wt t j)[i]? = some (x j i) := by
  have := getElem?_wd (x j) 0 hi
  rwa [h.wd, zero_add] at this

/-- The sites of a path are nested. -/
lemma Em.path (h : Em t x) {n : ℕ} {i : ℕ → ℕ} (hi : IsPt t n i) {j : ℕ} (hj : j < n) :
    TT.rs (x (j + 1)) (i j) ≤ i (j + 1) ∧ (i (j + 1) : ℤ) < TT.rs (x (j + 1)) (i j + 1) := by
  have h1 := hi.2 j hj
  have h2 := hi.lt j hj.le
  rw [h.rs j h2.le]
  have := h.rs j (show i j + 1 ≤ _ from h2)
  push_cast at this
  rw [this]; omega

lemma Em.DD (h : Em t x) {n : ℕ} {i : ℕ → ℕ} (hi : IsPt t n i) {j : ℕ} (hj : j < n) :
    TZ.DD (zsh (i (j + 1)) (x (j + 1))) = zsh (i j) (x j) := by
  rw [((inRun_iff (h.rs0 j)).2 (h.path hi hj)).DD_eq (h.noTri j), DD_of_isRS (h.rs0 j), h.der]

lemma Em.hit_iff (h : Em t x) (j : ℕ) {M c : ℕ} : Hit (Wt t j) M c ↔
    M ≤ c ∧ c + M < (Wt t j).length ∧ ∃ p : ℕ, M ≤ p ∧ p + M < (Wt t j).length ∧
      p.bodd ≠ c.bodd ∧ ∀ k : ℤ, -M ≤ k → k ≤ M → x j (c + k) = x j (p + k) := by
  refine and_congr_right fun a1 => and_congr_right fun a2 => exists_congr fun p =>
    and_congr_right fun b1 => and_congr_right fun b2 => and_congr_right fun _ => ?_
  constructor
  · intro H k h1 h2
    have := H (k + M).toNat (by omega)
    rw [h.get j (by omega), h.get j (by omega), Option.some_inj] at this
    rw [show ((c - M + (k + M).toNat : ℕ) : ℤ) = c + k by omega,
      show ((p - M + (k + M).toNat : ℕ) : ℤ) = p + k by omega] at this
    exact this
  · intro H k hk
    have := H (k - M) (by omega) (by omega)
    rw [h.get j (by omega), h.get j (by omega), Option.some_inj,
      show ((c - M + k : ℕ) : ℤ) = c + (k - M) by omega,
      show ((p - M + k : ℕ) : ℤ) = p + (k - M) by omega]
    exact this

lemma cw_Bl {y : ℤ → Bool} {M : ℕ} {e e' : ℤ}
    (h : ∀ k : ℤ, -M ≤ k → k ≤ M → y (e + k) = !(y (e' + k))) :
    cw (Bl M (zsh e y)) = Bl M (zsh e' y) := by
  refine List.ext_getElem? fun i => ?_
  rcases lt_or_ge i (2 * M + 1) with hi | hi
  · have := h (-M + i) (by omega) (by omega)
    rw [cw, getElem?_map, Bl, Bl, getElem?_wd _ _ hi, getElem?_wd _ _ hi]
    simp only [Option.map_some, zsh_apply, Option.some_inj]
    rw [add_comm _ e, add_comm _ e', this, Bool.not_not]
  · rw [getElem?_eq_none (by simp [Bl]; omega), getElem?_eq_none (by simp [Bl]; omega)]

/-- **§4.4**: a hit at `W_j` puts the complement of the child's neighbourhood in the next level. -/
lemma Em.hit_cw (h : Em t x) {n M : ℕ} {i : ℕ → ℕ} (hi : IsPt t n i) {j : ℕ} (hj : j < n)
    (hh : Hit (Wt t j) M (i j)) {Y : Set (ℤ → Bool)}
    (hx : x (j + 1) ∈ Y) : cw (Bl M (zsh (i (j + 1)) (x (j + 1)))) ∈ Lg Y := by
  obtain ⟨-, -, p, -, -, hp, H⟩ := (h.hit_iff j).1 hh
  obtain ⟨h1, h2⟩ := h.path hi hj
  have := (forces (h.noTri j) (h.rs0 j) (M := M) (c := i j) (p := p)
    (by rw [h.der]; exact H) h1 h2).2
  rw [cw_Bl (e' := TT.rs (x (j + 1)) p + (i (j + 1) - TT.rs (x (j + 1)) (i j))) fun k h1 h2 => ?_]
  · exact Lg_infix (by rfl) ⟨x (j + 1), hx, _, by rw [Bl, wd_zsh, length_wd]⟩
  · rw [this k h1 h2, Int.bodd_coe, Int.bodd_coe]
    revert hp; cases p.bodd <;> cases (i j).bodd <;> simp

/-! ### Alternative II -/

lemma exists_two {Y : Sh BX} : ∃ z ∈ Y.1, z 0 = true := by
  obtain ⟨z, hz⟩ := Y.2.ne
  have hT := Y.2.noTri z hz 0
  have : ∃ a : ℤ, z a = true := by
    by_contra hc; push Not at hc; simp only [ne_eq, Bool.not_eq_true] at hc
    simp [hc] at hT
  obtain ⟨a, ha⟩ := this
  exact ⟨zsh a z, (inv_all Y.2.inv a z).2 hz, by simpa using ha⟩

/-- An infinite sequence of lifts inside a history. -/
lemma exists_em_hist (h : Hi BX) : ∃ t x, Em t x ∧ ∀ j, x j ∈ (h.1 j).1 := by
  obtain ⟨z, hz, hz0⟩ := exists_two (Y := h.1 0)
  have key : ∀ i, ∀ y ∈ (h.1 i).1, ∃ c, lf c y ∈ (h.1 (i + 1)).1 := fun i y hy =>
    lift_or _ (by rw [h.2]; exact hy)
  choose! g hg using key
  let x : ℕ → ℤ → Bool := fun j => Nat.rec z (fun j y => lf (g j y) y) j
  have hx : ∀ j, x j ∈ (h.1 j).1 := by
    intro j
    induction j with
    | zero => exact hz
    | succ j ih => exact hg j _ ih
  have hX : ∀ j, x j ∈ Xs := fun j => (h.1 j).2.sub (hx j)
  exact ⟨fun j => g j (x j), x, ⟨hz0, fun j => lf_mem (hX j) _, fun j => Dz_lf (hX j) _⟩, hx⟩

/-- (1.1) with uniform quantifiers. -/
def Null (t : ℕ → Bool) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ M n₀ : ℕ, ∀ n ≥ n₀, ∀ i, IsPt t n i → (Sm t M n i : ℝ) ≤ ε * n

/-- **Theorem 1, alternative II.** -/
theorem MinLaw.string {μ : Measure (Hi BX)} (hμ : MinLaw μ) (hX : ∀ᵐ h ∂μ, (h.1 0).1 ≠ Xs) :
    ∃ t, Null t := by
  have := hμ.prob
  obtain ⟨h, hg, hf⟩ := (hμ.ae_good.and (hμ.ae_no_two_free (hμ.ae_rank_lt hX))).exists
  obtain ⟨t, x, hE, hx⟩ := exists_em_hist h
  refine ⟨t, fun ε hε => ?_⟩
  obtain ⟨M, n₀, H⟩ := hμ.local_forcing hg (half_pos hε)
  refine ⟨M, n₀, fun n hn i hi => ?_⟩
  let z : ℕ → ℤ → Bool := fun j => zsh (i j) (x j)
  have hz : IsPath h n z := ⟨fun j _ => (inv_all (h.1 j).2.inv _ _).2 (hx j), fun j hj => hE.DD hi hj⟩
  have hV := H n hn z hz
  classical
  have hv : ∀ j < n, Hit (Wt t j) M (i j) → ¬ Sym (h.1 (j + 1)).1 → Viol h z M j :=
    fun j hj hh hs => ⟨hs, hE.hit_cw hi hj hh (hx _)⟩
  have h1 : Sm t M n i ≤ ∑ j ∈ Finset.range (n - 1),
      ((if Viol h z M j then 1 else 0) + if Viol h z M (j + 1) then 1 else 0) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    by_cases a : Hit (Wt t j) M (i j)
    · by_cases b : Hit (Wt t (j + 1)) M (i (j + 1))
      · have c := hf j
        have a' := hv j (by omega) a
        have b' := hv (j + 1) (by omega) b
        refine (Nat.mul_le_mul (ej_le _ _ _) (ej_le _ _ _)).trans ?_
        by_cases s : Sym (h.1 (j + 1)).1
        · rw [ite_eq_left (b' fun s' => c ⟨s, s'⟩)]; omega
        · rw [ite_eq_left (a' s)]; omega
      · simp [ej, b]
    · simp [ej, a]
  have h2 : ∑ j ∈ Finset.range (n - 1), (if Viol h z M j then 1 else 0) ≤
      ((Finset.range n).filter (Viol h z M)).card := by
    rw [Finset.card_filter]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have h3 : ∑ j ∈ Finset.range (n - 1), (if Viol h z M (j + 1) then 1 else 0) ≤
      ((Finset.range n).filter (Viol h z M)).card := by
    rw [Finset.card_filter]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · conv_rhs => rw [show n = n - 1 + 1 by omega, Finset.sum_range_succ']
      omega
  rw [Finset.sum_add_distrib] at h1
  have h4 : (Sm t M n i : ℝ) ≤ 2 * ((Finset.range n).filter (Viol h z M)).card := by
    have : Sm t M n i ≤ 2 * ((Finset.range n).filter (Viol h z M)).card := by omega
    exact_mod_cast this
  convert h4.trans (mul_le_mul_of_nonneg_left hV zero_le_two) using 1; ring

/-- **(1.1).** -/
theorem Null.limit {t : ℕ → Bool} (h : Null t) :
    Tendsto (fun M : ℕ => limsup (fun n : ℕ => ((sSup (Sc t M n) : ℕ) : ℝ) / n) atTop) atTop
      (𝓝 0) := by
  have hb : ∀ M n, ((sSup (Sc t M n) : ℕ) : ℝ) / n ≤ 1 := fun M n => by
    refine div_le_one_of_le₀ ?_ (by positivity)
    have : sSup (Sc t M n) ≤ n := csSup_le (Sc_ne t M n) (by
      rintro _ ⟨i, -, rfl⟩; exact (Sm_le _ _ _ _).trans (by omega))
    exact_mod_cast this
  have hb1 : ∀ M, IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => ((sSup (Sc t M n) : ℕ) : ℝ) / n :=
    fun M => isBoundedUnder_of ⟨1, hb M⟩
  have hb2 : ∀ M, IsBoundedUnder (· ≥ ·) atTop fun n : ℕ => ((sSup (Sc t M n) : ℕ) : ℝ) / n :=
    fun M => isBoundedUnder_of ⟨0, fun n => by positivity⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, n₀, H⟩ := h (ε / 2) (by positivity)
  refine ⟨M₀, fun M hM => ?_⟩
  have h1 : limsup (fun n : ℕ => ((sSup (Sc t M n) : ℕ) : ℝ) / n) atTop ≤ ε / 2 := by
    refine limsup_le_of_le (hb2 M).isCoboundedUnder_le ?_
    filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hn0]
    obtain ⟨i, hi, he⟩ := Nat.sSup_mem (Sc_ne t M n)
      ⟨n - 1, by rintro _ ⟨i, -, rfl⟩; exact Sm_le _ _ _ _⟩
    rw [he]
    exact (Nat.cast_le.2 (Sm_anti hM _ _ _)).trans (H n (by omega) i hi)
  have h2 : 0 ≤ limsup (fun n : ℕ => ((sSup (Sc t M n) : ℕ) : ℝ) / n) atTop :=
    le_limsup_of_frequently_le (.of_forall fun n => by positivity) (hb1 M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith

/-- (1.1) gives `Γ = 0`. -/
theorem Null.gam {t : ℕ → Bool} (h : Null t) : Gam = 0 := by
  refine le_antisymm (le_of_tendsto_of_tendsto' prop21c.2.1 h.limit fun M => ?_) Gam_nonneg
  refine limsup_le_limsup (.of_forall fun n => ?_)
    (isBoundedUnder_of ⟨0, fun n => by positivity⟩ :
      IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
    (isBoundedUnder_of ⟨1, fun n => ?_⟩)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sInf_le (Set.mem_range_self t)) (by positivity)
  · refine div_le_one_of_le₀ ?_ (by positivity)
    have : sSup (Sc t M n) ≤ n := csSup_le (Sc_ne t M n) (by
      rintro _ ⟨i, -, rfl⟩; exact (Sm_le _ _ _ _).trans (by omega))
    exact_mod_cast this

end DZ
end Kol
