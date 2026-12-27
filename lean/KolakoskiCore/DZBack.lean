/-
dekking-zero-one, §9.4: counting from the past to the present (Lemmas 9.5, 9.6) and Theorem 5 (b).
-/
import KolakoskiCore.DZMark
import KolakoskiCore.DZPhase
import KolakoskiCore.DZPast

/-!
* `dn`: the inverse of the level shift `sg`; `MinLaw.ae_back`: almost every history is generic
  backward in time.
* `cover`: a factor of length `s` of the top row of a first-child path is determined by a depth
  `j = O(log s)`, at most six letters at depth `j`, a phase string and a position (Lemma 9.6).
* `MinLaw.eUp_le`, `theorem5b`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-! ### Backward genericity -/

/-- The shift down one level. -/
def dn (h : Hi B) : Hi B := ⟨fun i => Nat.casesOn i (T (h.1 0)) h.1, fun i => by
  cases i with
  | zero => rfl
  | succ i => exact h.2 i⟩

lemma sg_dn (h : Hi B) : sg (dn h) = h := rfl

lemma dn_sg (h : Hi B) : dn (sg h) = h := by
  refine Subtype.ext (funext fun i => ?_)
  cases i with
  | zero => exact h.2 0
  | succ i => rfl

lemma continuous_dn : Continuous (dn : Hi B → Hi B) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  cases i with
  | zero => exact continuous_T.comp (continuous_ev 0)
  | succ i => exact continuous_ev i

/-- The level shift as a measurable equivalence. -/
def sgE : Hi B ≃ᵐ Hi B where
  toFun := sg
  invFun := dn
  left_inv := dn_sg
  right_inv := sg_dn
  measurable_toFun := continuous_sg.measurable
  measurable_invFun := continuous_dn.measurable

lemma MinLaw.erg_dn {μ : Measure (Hi B)} (hμ : MinLaw μ) : Ergodic dn μ :=
  Ergodic.symm (e := sgE) hμ.erg

lemma dn_iter (n i : ℕ) (h : Hi B) : (dn^[n] h).1 (n + i) = h.1 i := by
  have : sg^[n] (dn^[n] h) = h := Function.LeftInverse.iterate (g := sg) (f := dn) sg_dn n h
  rw [add_comm, ← sg_iter, this]

lemma dn_iter_level {n j : ℕ} (hj : j ≤ n) (h : Hi B) : (dn^[n] h).1 j = (dn^[n - j] h).1 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Function.iterate_add_apply, Nat.add_sub_cancel_left]
  exact dn_iter j 0 _

lemma dn_iter_zero (n : ℕ) (h : Hi B) : (dn^[n] h).1 0 = T^[n] (h.1 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

lemma sg_dn_iter (i j : ℕ) (h : Hi B) : sg^[i] (dn^[i + j] h) = dn^[j] h := by
  rw [Function.iterate_add_apply]; exact Function.LeftInverse.iterate (g := sg) (f := dn) sg_dn i _

lemma MinLaw.freq_dn {μ : Measure (Hi B)} (hμ : MinLaw μ) {A : Set (Sh B)} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    ∀ᵐ h ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range n, if (dn^[n] h).1 (j + 1) ∈ A then (1 : ℝ) else 0) atTop
        (𝓝 (μ.real {h | ev 0 h ∈ A})) := by
  have := hμ.prob
  have hm : MeasurableSet {h : Hi B | ev 0 h ∈ A} := measurable_ev 0 hA
  have h1 := hμ.erg_dn.ae_tendsto_birkhoffAverage ((integrable_const (1 : ℝ)).indicator hm)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at h1
  filter_upwards [h1] with h hh
  refine hh.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [dn_iter_level (by omega), show n - (j + 1) = n - 1 - j by omega]
  simp only [Set.indicator, Set.mem_ofPred_eq, ev]
  congr

/-- Almost every history, and each of its shifts down, is generic backward in time. -/
theorem MinLaw.ae_back {μ : Measure (Hi B)} (hμ : MinLaw μ) :
    ∀ᵐ h ∂μ, ∀ k, GoodS μ fun n => dn^[n] (dn^[k] h) := by
  classical
  have h0 : ∀ᵐ h ∂μ, GoodS μ fun n => dn^[n] h := by
    refine (ae_all_iff.2 fun F => ?_).and ?_
    · convert hμ.freq_dn (isClopen_cyl F).isOpen.measurableSet
    · convert hμ.freq_dn (measurableSet_sym (B := B)).compl using 1
  exact ae_all_iff.2 fun k =>
    (hμ.erg_dn.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae h0

/-- **Lemma 9.5**, the upper bound: `|Φ⁻_h| ≤ 2^{(q+ε)h}`. -/
theorem MinLaw.lemma95 {μ : Measure (Hi B)} (hμ : MinLaw μ) {h : Hi B}
    (hh : GoodS μ fun n => dn^[n] h) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ((Phi (dn^[n] h) n).ncard : ℝ) ≤ 2 ^ ((qf μ + ε) * n) :=
  hμ.Phi_leS hh hε

/-! ### Tiles along a path -/

lemma Wf_e (ts : List Bool) : Wf [] ts = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [E] using ih

@[simp] lemma len_Bf (w ts : List Bool) : (Bf w ts).length = ts.length := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => rw [Bf_cons, length_cons, ih, length_cons]

/-- The phase string of the levels `i + 1, …, i + j`. -/
def ph (w : ℕ → Bool) (i j : ℕ) : List Bool := (List.range' i j).map w

@[simp] lemma length_ph (w : ℕ → Bool) (i j : ℕ) : (ph w i j).length = j := by simp [ph]

lemma ph_succ (w : ℕ → Bool) (i j : ℕ) : ph w i (j + 1) = w i :: ph w (i + 1) j := by
  simp [ph, List.range'_succ]

/-- The position in the top row of the cut `m` of row `i`. -/
def ell (z : ℕ → ℤ → Bool) (w : ℕ → Bool) (i j m : ℕ) : ℕ :=
  (Wf (wd (z i) 0 m) (ph w i j)).length

lemma ell_succ {G : Hi B} {i j : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool}
    (H : IsFC G (i + (j + 1)) z w) (m : ℕ) :
    Wf (wd (z i) 0 m) (ph w i (j + 1)) =
      Wf (wd (z (i + 1)) 0 (TT.rs (z (i + 1)) m).toNat) (ph w (i + 1) j) := by
  have hq := H.lift i (by omega)
  rw [ph_succ, Wf_cons, wd_rs (noTri_of_mem_Xs hq.1) hq.2.1, H.der i (by omega), hq.2.2]

lemma path_top {G : Hi B} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (j : ℕ) : ∀ i,
    IsFC G (i + j) z w → ∀ m, wd (z (i + j)) 0 (ell z w i j m) = Wf (wd (z i) 0 m) (ph w i j) := by
  induction j with
  | zero => intro i _ m; simp [ell, ph, length_wd]
  | succ j ih =>
    intro i H m
    have := ih (i + 1) (by rwa [add_right_comm, add_assoc]) (TT.rs (z (i + 1)) m).toNat
    rw [ell, ell_succ H, show i + (j + 1) = i + 1 + j by omega]
    exact this

lemma ell_add (z : ℕ → ℤ → Bool) (w : ℕ → Bool) (i j m n : ℕ) :
    ell z w i j (m + n) = ell z w i j m +
      (Wf (wd (z i) m n) (Bf (wd (z i) 0 m) (ph w i j))).length := by
  rw [ell, wd_add, Wf_append, length_append, zero_add]; rfl

lemma length_Wf_ge (u ts : List Bool) : u.length ≤ (Wf u ts).length := by
  induction ts generalizing u with
  | nil => simp
  | cons t ts ih =>
    rw [Wf_cons]; refine le_trans ?_ (ih _)
    rw [length_E']; omega

lemma ell_lt (z : ℕ → ℤ → Bool) (w : ℕ → Bool) (i j : ℕ) : StrictMono (ell z w i j) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [ell_add]
  have := length_Wf_ge (wd (z i) m 1) (Bf (wd (z i) 0 m) (ph w i j))
  rw [length_wd] at this; omega

/-- The site of row `i` whose tile covers the position `e` of the top row. -/
lemma exists_site (z : ℕ → ℤ → Bool) (w : ℕ → Bool) (i j e : ℕ) :
    ∃ m, ell z w i j m ≤ e ∧ e < ell z w i j (m + 1) := by
  classical
  have hex : ∃ m, e < ell z w i j (m + 1) :=
    ⟨e, lt_of_lt_of_le (Nat.lt_succ_self e) ((ell_lt z w i j).le_apply)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | c
  · simp [ell, wd, Wf_e]
  · have := Nat.find_min hex (m := c) (by omega); omega

lemma three_mem {x : ℤ → Bool} (hx : NoTri x) (a : ℤ) {n : ℕ} (hn : 3 ≤ n) : true ∈ wd x a n := by
  by_contra hc
  have h : ∀ i : ℕ, i < n → x (a + i) = false := fun i hi => by
    by_contra h
    refine hc ?_
    rw [wd, List.mem_ofFn]
    exact ⟨⟨i, hi⟩, by simpa using h⟩
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  refine hx a ⟨?_, ?_⟩
  · push_cast at h0 h1; rw [add_zero] at h0; rw [h0, h1]
  · push_cast at h1 h2; rw [h1, h2]

lemma length_Wf_mem {u : List Bool} (hu : true ∈ u) (ts : List Bool) :
    ∃ ts', ts'.length = ts.length ∧ (W true ts').length ≤ (Wf u ts).length := by
  obtain ⟨A, C, rfl⟩ := List.append_of_mem hu
  refine ⟨Bf A ts, len_Bf _ _, ?_⟩
  rw [show A ++ true :: C = A ++ ([true] ++ C) from rfl, Wf_append, Wf_append]
  simp only [length_append, W]; omega

/-- **The covering step of Lemma 9.6.** -/
theorem cover {G : Hi B} {J : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (H : IsFC G J z w)
    {c A : ℝ} (hW : ∀ ts, c * A ^ ts.length ≤ (W true ts).length) {a s : ℕ} (hs : 7 ≤ s)
    (hJ : (s : ℝ) < c * A ^ J) :
    ∃ i j, i + (j + 1) = J ∧ c * A ^ j ≤ s ∧ ∃ V : List Bool, V.length ≤ 6 ∧
      ∃ t ∈ Phi (sg^[i] G) (j + 1), ∃ k ≤ s,
        wd (z J) a s = ((Wf V t).drop ((Wf (V.take 1) t).length - k)).take s := by
  classical
  have hN : ∀ i ≤ J, NoTri (z i) := fun i hi =>
    noTri_of_mem_Xs (B.sub ((G.1 i).2.sub (H.mem i hi)))
  -- few sites at depth `j`
  let P : ℕ → Prop := fun j => ∃ p q, ell z w (J - j) j p ≤ a ∧ a < ell z w (J - j) j (p + 1) ∧
    ell z w (J - j) j q ≤ a + s - 1 ∧ a + s - 1 < ell z w (J - j) j (q + 1) ∧ q - p + 1 ≤ 6
  -- many sites need length
  have hmany : ∀ j ≤ J, ¬ P j → c * A ^ j ≤ s := by
    intro j hj hP
    obtain ⟨p, p1, p2⟩ := exists_site z w (J - j) j a
    obtain ⟨q, q1, q2⟩ := exists_site z w (J - j) j (a + s - 1)
    have h6 : 7 ≤ q - p + 1 := by
      by_contra h; exact hP ⟨p, q, p1, p2, q1, q2, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, q = p + 1 + (d + 3) := ⟨q - p - 4, by omega⟩
    rw [hd, ell_add] at q1
    obtain ⟨ts, h1, h2⟩ := length_Wf_mem (three_mem (hN (J - j) (by omega)) ((p + 1 : ℕ) : ℤ)
      (show 3 ≤ d + 3 by omega)) (Bf (wd (z (J - j)) 0 (p + 1)) (ph w (J - j) j))
    have h3 := hW ts
    rw [h1, len_Bf, length_ph] at h3
    refine h3.trans ?_
    exact_mod_cast (show (W true ts).length ≤ s by omega)
  have hPJ : P J := by
    by_contra h; have := hmany J le_rfl h; linarith
  have hex : ∃ j, P j := ⟨J, hPJ⟩
  have hle : Nat.find hex ≤ J := Nat.find_le hPJ
  obtain ⟨p, q, p1, p2, q1, q2, h6⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  generalize Nat.find hex = j at *
  rcases j with _ | j
  · exfalso
    have e : ∀ m, ell z w (J - 0) 0 m = m := fun m => by simp [ell, ph, length_wd]
    rw [e] at p1 p2 q1 q2; omega
  have hPj := hmin j (Nat.lt_succ_self j)
  obtain ⟨i, rfl⟩ : ∃ i, J = i + (j + 1) := ⟨J - (j + 1), by omega⟩
  rw [Nat.add_sub_cancel] at p1 p2 q1 q2
  -- at least four sites
  have h4 : p + 3 ≤ q := by
    by_contra hc
    refine hPj ?_
    have e : i + (j + 1) - j = i + 1 := by omega
    have hq := H.lift i (by omega)
    have hN' := noTri_of_mem_Xs hq.1
    have e' : ∀ m, ell z w i (j + 1) m = ell z w (i + 1) j (TT.rs (z (i + 1)) m).toNat :=
      fun m => by rw [ell, ell_succ H]; rfl
    obtain ⟨p', p1', p2'⟩ := exists_site z w (i + 1) j a
    obtain ⟨q', q1', q2'⟩ := exists_site z w (i + 1) j (a + s - 1)
    refine ⟨p', q', by rw [e]; exact p1', by rw [e]; exact p2', by rw [e]; exact q1',
      by rw [e]; exact q2', ?_⟩
    rw [e'] at p1 q2
    have h1 := (ell_lt z w (i + 1) j).lt_iff_lt.1 (p1.trans_lt p2')
    have h2 := (ell_lt z w (i + 1) j).lt_iff_lt.1 (q1'.trans_lt q2)
    have hup : ∀ n : ℕ, TT.rs (z (i + 1)) ((p + n : ℕ) : ℤ) ≤ TT.rs (z (i + 1)) p + 2 * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h := rs_succ_eq hN' hq.2.1 ((p + n : ℕ) : ℤ)
        have hv : (val (Dz (z (i + 1)) ((p + n : ℕ) : ℤ)) : ℤ) ≤ 2 := by
          unfold val; split_ifs <;> norm_num
        rw [show ((p + (n + 1) : ℕ) : ℤ) = ((p + n : ℕ) : ℤ) + 1 by push_cast; ring, h]
        push_cast at *; linarith
    have h3 := rs_nat_ge hN' hq.2.1 p
    have h5 := (strictMono_rs hN' hq.2.1).monotone
      (show ((q + 1 : ℕ) : ℤ) ≤ ((p + 3 : ℕ) : ℤ) by omega)
    have h7 := hup 3
    push_cast at h2 h5 h7
    omega
  refine ⟨i, j, rfl, hmany j (by omega) hPj, wd (z i) p (q - p + 1), by rw [length_wd]; omega,
    Bf (wd (z i) 0 p) (ph w i (j + 1)), ?_, ell z w i (j + 1) (p + 1) - a, ?_, ?_⟩
  · have H' : IsFC (sg^[i] G) (j + 1) (fun k => z (i + k)) (fun k => w (i + k)) :=
      ⟨fun k hk => by rw [sg_iter, add_comm k i]; exact H.mem _ (by omega),
        fun k hk => H.lift (i + k) (by omega), fun k hk => H.der (i + k) (by omega)⟩
    obtain ⟨z', w', h1, -, h2⟩ := H'.recentre p
    refine ⟨z', w', h1, ?_⟩
    rw [h2]
    congr 1
    refine List.ext_getElem (by simp [ph]) fun k h1 h2 => ?_
    simp [ph]
  · have := (ell_lt z w i (j + 1)).monotone (show p + 1 ≤ q by omega); omega
  · have e1 : (wd (z i) p (q - p + 1)).take 1 = wd (z i) p 1 := by
      rw [add_comm (q - p) 1, wd_add, take_left' (length_wd _ _ _)]
    have e2 : ell z w i (j + 1) (q + 1) = ell z w i (j + 1) p +
        (Wf (wd (z i) p (q - p + 1)) (Bf (wd (z i) 0 p) (ph w i (j + 1)))).length := by
      rw [← ell_add]; congr 1; omega
    have e3 := path_top (j + 1) i H (q + 1)
    rw [show q + 1 = p + (q - p + 1) by omega, wd_add, Wf_append, zero_add,
      show p + (q - p + 1) = q + 1 by omega] at e3
    rw [e1, ell_add z w i (j + 1) p 1] at *
    set R := ell z w i (j + 1) p
    set X := Wf (wd (z i) 0 p) (ph w i (j + 1))
    have hX : X.length = R := rfl
    set Y := Wf (wd (z i) p (q - p + 1)) (Bf (wd (z i) 0 p) (ph w i (j + 1)))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le p1
    obtain ⟨m, hm⟩ : ∃ m, ell z w i (j + 1) (q + 1) = R + (d + (s + m)) :=
      ⟨ell z w i (j + 1) (q + 1) - (R + d + s), by omega⟩
    rw [hm, wd_add] at e3
    have e4 := (append_inj e3 (by rw [length_wd, hX])).2
    rw [← e4, wd_add, drop_left' (by rw [length_wd]; omega), wd_add,
      take_left' (length_wd _ _ _)]
    push_cast; congr 1; ring

/-- Every point is, up to a shift to the right, the top of a first-child path. -/
lemma exists_root (G : Hi B) (J : ℕ) : ∀ y ∈ (G.1 J).1,
    ∃ z w, ∃ a : ℕ, IsFC G J z w ∧ y = zsh a (z J) := by
  induction J with
  | zero =>
    intro y hy
    exact ⟨fun _ => y, fun _ => true, 0, ⟨fun j hj => by
      obtain rfl : j = 0 := by omega
      exact hy, by simp, by simp⟩, by simp⟩
  | succ J ih =>
    intro y hy
    have hyX := B.sub ((G.1 (J + 1)).2.sub hy)
    -- the run start at or just before `0`
    obtain ⟨e, he⟩ : ∃ e : ℕ, IsRS (zsh (-e) y) 0 := by
      by_cases h0 : IsRS y 0
      · exact ⟨0, by simpa using h0⟩
      · refine ⟨1, isRS_zsh.2 ?_⟩
        intro h1
        have h2 : y (0 - 1) = y 0 := not_not.1 h0
        have hN := noTri_of_mem_Xs hyX (-2)
        push_cast at h1
        norm_num at h1 h2 hN
        exact hN h1 h2
    set y' := zsh (-(e : ℤ)) y with hy'
    have hy1 : y' ∈ (G.1 (J + 1)).1 := (inv_all (G.1 (J + 1)).2.inv _ _).2 hy
    have hy2 : y' ∈ Xs := B.sub ((G.1 (J + 1)).2.sub hy1)
    have hN := noTri_of_mem_Xs hy2
    have hv : Dz y' ∈ (G.1 J).1 := by
      rw [← G.2 J]; exact ⟨y', hy1, DD_of_mem_Q ⟨hy2, he, rfl⟩⟩
    obtain ⟨z, w, a, H, ha⟩ := ih _ hv
    set x := zsh (TT.rs y' (-a)) y' with hx
    have hr : TT.rs y' (-a) ≤ 0 := by
      have := (strictMono_rs hN he).monotone (show (-a : ℤ) ≤ 0 by omega)
      rwa [rs_zero] at this
    have hx1 : x ∈ Q (x 0) :=
      ⟨zsh_mem_Xs hy2 _, isRS_zsh.2 (by rw [zero_add]; exact isRS_rs hN he _), rfl⟩
    have hx2 : Dz x = z J := by
      rw [hx, Dz_shift hN he, ha, zsh_zsh]; simp
    refine ⟨Function.update z (J + 1) x, Function.update w J (x 0),
      e + (-TT.rs y' (-a)).toNat, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
      · rw [Function.update_of_ne (by omega)]; exact H.mem j (by omega)
      · rw [Function.update_self]; exact (inv_all (G.1 (J + 1)).2.inv _ _).2 hy1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact H.lift j hj
      · rw [Function.update_self, Function.update_self]; exact hx1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact H.der j hj
      · rw [Function.update_self, Function.update_of_ne (by omega)]; exact hx2
    · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hr
      rw [Function.update_self, hx, hm, hy', zsh_zsh, zsh_zsh]
      simp

/-! ### Lemma 9.6 -/

/-- The words of at most six letters. -/
lemma finite_six : {V : List Bool | V.length ≤ 6}.Finite := List.finite_length_le Bool 6

/-- **Lemma 9.6**, the count: `p_{Y₀}(s) ≤ K (s + 1) Σ_{j ≤ J} |Φ⁻_j|` once `s < c·A^J`. -/
theorem pc_le_sum (h : Hi B) {c A : ℝ} (hW : ∀ ts, c * A ^ ts.length ≤ (W true ts).length)
    {s J : ℕ} (hs : 7 ≤ s) (hJ : (s : ℝ) < c * A ^ J) :
    pc (h.1 0).1 s ≤ ∑ j ∈ Finset.range J,
      {V : List Bool | V.length ≤ 6}.ncard * (Phi (dn^[j + 1] h) (j + 1)).ncard * (s + 1) := by
  classical
  let f : (List Bool × List Bool) × ℕ → List Bool := fun x =>
    ((Wf x.1.1 x.1.2).drop ((Wf (x.1.1.take 1) x.1.2).length - x.2)).take s
  let D : ℕ → Set ((List Bool × List Bool) × ℕ) := fun j =>
    ({V | V.length ≤ 6} ×ˢ Phi (dn^[j + 1] h) (j + 1)) ×ˢ (Finset.range (s + 1) : Set ℕ)
  have hD : ∀ j, (D j).Finite := fun j =>
    (finite_six.prod (finite_Phi _ _)).prod (Finset.finite_toSet _)
  have hsub : Lw (h.1 0).1 s ⊆ ⋃ j ∈ Finset.range J, f '' D j := by
    rintro u ⟨⟨y, hy, b, hb⟩, hu⟩
    have hy' : zsh b y ∈ ((dn^[J] h).1 J).1 := by
      have := dn_iter J 0 h
      rw [add_zero] at this
      rw [this]; exact (inv_all (h.1 0).2.inv _ _).2 hy
    obtain ⟨z, w, a, H, ha⟩ := exists_root _ J _ hy'
    obtain ⟨i, j, hij, -, V, hV, t, ht, k, hk, e⟩ := cover H hW (a := a) hs hJ
    subst hij
    rw [sg_dn_iter] at ht
    refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), ⟨((V, t), k),
      ⟨⟨hV, ht⟩, by simpa using Nat.lt_succ_of_le hk⟩, ?_⟩⟩
    simp only [f]
    rw [← e, ← hb, hu, ← zero_add b, ← wd_zsh, ha, wd_zsh, zero_add]
  have h1 : pc (h.1 0).1 s ≤ (⋃ j ∈ Finset.range J, f '' D j).ncard :=
    ncard_le_ncard hsub ((Finset.range J).finite_toSet.biUnion fun j _ => (hD j).image f)
  refine h1.trans ((Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  refine (ncard_image_le (hD j)).trans (le_of_eq ?_)
  rw [ncard_prod, ncard_prod, ncard_coe_finset, Finset.card_range]

/-- **Lemma 9.6**: `p_{Y₀}(s) ≤ C s^{1 + (q+ε) log 2 / log A}`. -/
theorem MinLaw.pc_le {μ : Measure (Hi B)} (hμ : MinLaw μ) {h : Hi B}
    (hh : GoodS μ fun n => dn^[n] h) {c A : ℝ} (hc : 0 < c) (hA : 1 < A)
    (hW : ∀ ts, c * A ^ ts.length ≤ (W true ts).length) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℕ, 7 ≤ s →
      (pc (h.1 0).1 s : ℝ) ≤ C * (s : ℝ) ^ (1 + (qf μ + ε) * (Real.log 2 / Real.log A)) := by
  have := hμ.prob
  obtain ⟨n₀, hn₀⟩ := hμ.lemma95 hh hε
  have hlA := Real.log_pos hA
  have hA0 : 0 < A := by linarith
  have hq : 0 < qf μ + ε := by have : 0 ≤ qf μ := measureReal_nonneg; linarith
  set ρ : ℝ := 2 ^ (qf μ + ε)
  have hρ : 1 < ρ := Real.one_lt_rpow (by norm_num) hq
  have hρ0 : 0 < ρ := by linarith
  set K₀ : ℝ := 1 + ∑ n ∈ Finset.range n₀, ((Phi (dn^[n] h) n).ncard : ℝ)
  have hK : 0 < K₀ := by positivity
  have hP : ∀ n, ((Phi (dn^[n] h) n).ncard : ℝ) ≤ K₀ * ρ ^ n := by
    intro n
    rcases lt_or_ge n n₀ with hn | hn
    · have h1 := Finset.single_le_sum (f := fun n => ((Phi (dn^[n] h) n).ncard : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.2 hn)
      have h2 : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ hρ.le
      beta_reduce at h1
      nlinarith
    · have h1 := hn₀ n hn
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) ≤ K₀ := le_add_of_nonneg_right (by positivity)
      refine h1.trans (le_mul_of_one_le_left (by positivity) h2)
  set N : ℝ := ({V : List Bool | V.length ≤ 6}.ncard : ℝ)
  set θ := (qf μ + ε) * (Real.log 2 / Real.log A)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ : 0 < θ := by positivity
  have hAθ : A ^ θ = ρ := by
    rw [← Real.exp_log hA0, ← Real.exp_mul, show Real.log A * θ = Real.log 2 * (qf μ + ε) by
      simp only [θ]; field_simp]
    simp only [ρ]; rw [Real.rpow_def_of_pos (by norm_num)]
  refine ⟨2 * N * K₀ * (ρ / (ρ - 1)) * ((A / c) ^ θ + ρ), fun s hs => ?_⟩
  have hs1 : (7 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  classical
  have hex : ∃ J : ℕ, (s : ℝ) < c * A ^ J := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (s / c) hA
    exact ⟨J, by rwa [div_lt_iff₀' hc] at hJ⟩
  set J := Nat.find hex
  have hJ : (s : ℝ) < c * A ^ J := Nat.find_spec hex
  have h1 := pc_le_sum h hW hs hJ
  have h2 : (pc (h.1 0).1 s : ℝ) ≤ ∑ j ∈ Finset.range J, N * (K₀ * ρ ^ (j + 1)) * (s + 1) := by
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    exact Finset.sum_le_sum fun j _ => by gcongr; exact hP (j + 1)
  have h3 : ∑ j ∈ Finset.range J, N * (K₀ * ρ ^ (j + 1)) * (s + 1) =
      N * K₀ * (s + 1) * ρ * ((ρ ^ J - 1) / (ρ - 1)) := by
    rw [← geom_sum_eq hρ.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ θ := Real.one_le_rpow (by linarith) hθ.le
  have h4 : ρ ^ J ≤ ((A / c) ^ θ + ρ) * (s : ℝ) ^ θ := by
    have hpos : 0 ≤ (A / c) ^ θ := by positivity
    rcases hJ0 : J with _ | j
    · rw [pow_zero]; nlinarith
    · have h5 : c * A ^ j ≤ s := not_lt.1 (Nat.find_min hex (m := j) (by omega))
      have h6 : A ^ (j + 1) ≤ A / c * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, pow_succ]; nlinarith
      calc ρ ^ (j + 1) = (A ^ (j + 1)) ^ θ := by
            rw [← hAθ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le,
              ← Real.rpow_mul hA0.le, mul_comm]
        _ ≤ (A / c * s) ^ θ := by gcongr
        _ = (A / c) ^ θ * (s : ℝ) ^ θ := Real.mul_rpow (by positivity) hs0.le
        _ ≤ _ := by gcongr; linarith
  have h7 : 0 < ρ - 1 := by linarith
  have h8 : 0 ≤ (ρ ^ J - 1) / (ρ - 1) :=
    div_nonneg (sub_nonneg.2 (one_le_pow₀ hρ.le)) h7.le
  calc _ ≤ N * K₀ * (s + 1) * ρ * ((ρ ^ J - 1) / (ρ - 1)) := h2.trans h3.le
    _ ≤ N * K₀ * (2 * s) * ρ * ((((A / c) ^ θ + ρ) * (s : ℝ) ^ θ) / (ρ - 1)) := by
        gcongr <;> linarith
    _ = _ := by rw [Real.rpow_add hs0, Real.rpow_one]; ring

/-- The upper exponent of the bottom level of a backward generic history. -/
theorem MinLaw.eUp_le {μ : Measure (Hi B)} (hμ : MinLaw μ) {h : Hi B}
    (hh : GoodS μ fun n => dn^[n] h) {r : ℝ} (hr : Bnd r) (hr1 : r < 1) :
    eUp (h.1 0).1 ≤ ((1 + qf μ * (Real.log 2 / Real.log (2 - r)) : ℝ) : EReal) := by
  obtain ⟨c, hc, hW⟩ := hr.tile_ge hr1
  have hlim : Tendsto (fun ε : ℝ => ((1 + (qf μ + ε) * (Real.log 2 / Real.log (2 - r)) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((1 + (qf μ + 0) * (Real.log 2 / Real.log (2 - r)) : ℝ) : EReal)) := by
    refine ((continuous_coe_real_ereal.tendsto _).comp ?_)
    exact (Continuous.tendsto (by fun_prop) (0 : ℝ)).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  obtain ⟨C, hC⟩ := hμ.pc_le hh hc (by linarith) hW hε
  exact DZ.eUp_le ((eventually_ge_atTop 7).mono fun s hs => hC s hs) (h.1 0).2.ne

lemma pc_mono_sub {Y Y' : Set (ℤ → Bool)} (h : Y ⊆ Y') (s : ℕ) : pc Y s ≤ pc Y' s :=
  pc_mono_set h s

lemma eUp_mono {Y Y' : Set (ℤ → Bool)} (hne : Y.Nonempty) (h : Y ⊆ Y') : eUp Y ≤ eUp Y' := by
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  rw [EReal.coe_le_coe_iff]
  have h1 : (0 : ℝ) < pc Y s := by exact_mod_cast one_le_pc hne s
  have h2 : (pc Y s : ℝ) ≤ pc Y' s := by exact_mod_cast pc_mono_sub h s
  have : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast hs)
  gcongr

lemma T_iter_mono {Y Y' : Sh B} (h : Y.1 ⊆ Y'.1) (j : ℕ) : (T^[j] Y).1 ⊆ (T^[j] Y').1 := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact T_mono ih

/-- **Theorem 5 (b)** for any admissible letter bound `r`: under II there is a spatially minimal
`Z ⊆ X`, different from `X`, all of whose derived systems have upper exponent at most
`1 + log 2 / (2 log (2 - r))`. -/
theorem Bnd.theorem5b {r : ℝ} (hr : Bnd r) (hr1 : r < 1) (h2 : AltII) :
    ∃ Z : Sh BX, MinSub Z.1 ∧ Z.1 ≠ Xs ∧ ∀ j,
      eUp (T^[j] Z).1 ≤ ((1 + Real.log 2 / (2 * Real.log (2 - r)) : ℝ) : EReal) := by
  obtain ⟨μ, hμ, hX'⟩ := altII_law h2
  have := hμ.prob
  obtain ⟨h, hb, hX⟩ := (hμ.ae_back.and hX').exists
  obtain ⟨A, hA, hAm⟩ := exists_minSub (h.1 0).2.ne (h.1 0).2.closed (h.1 0).2.inv
  let Z : Sh BX := ⟨A, ⟨hAm.ne, hAm.closed, hAm.inv, hA.trans (h.1 0).2.sub⟩⟩
  refine ⟨Z, hAm, fun e => hX (subset_antisymm (h.1 0).2.sub (e ▸ hA)), fun j => ?_⟩
  refine (eUp_mono (T^[j] Z).2.ne (T_iter_mono (Y := Z) (Y' := h.1 0) hA j)).trans ?_
  rw [← dn_iter_zero]
  refine (hμ.eUp_le (hb j) hr hr1).trans (EReal.coe_le_coe_iff.2 ?_)
  have hl : 0 < Real.log (2 - r) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq := (hμ.free_density (hμ.ae_rank_lt hX')).1
  calc _ ≤ 1 + 1 / 2 * (Real.log 2 / Real.log (2 - r)) := by gcongr
    _ = _ := by field_simp

set_option exponentiation.threshold 2000 in
lemma num_5b : 1 + Real.log 2 / (2 * Real.log (71 / 50)) < 1.98836 := by
  have h : 0 < Real.log (71 / 50) := Real.log_pos (by norm_num)
  have h1 : Real.log (2 ^ 730) < Real.log ((71 / 50) ^ 1443) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith

set_option exponentiation.threshold 2000 in
lemma num_5b' : 1 + Real.log 2 / (2 * Real.log 1.49992) < 1.85487 := by
  have h : 0 < Real.log 1.49992 := Real.log_pos (by norm_num)
  have h1 : Real.log (2 ^ 534) < Real.log (1.49992 ^ 913) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith

/-- **Theorem 5 (b)**: under II there is a spatially minimal `Z ⊊ X` with
`ē(T^j Z) ≤ 1 + log 2/(2 log (71/50)) < 1.98836` for all `j`. -/
theorem theorem5b (h2 : AltII) : (∃ Z : Sh BX, MinSub Z.1 ∧ Z.1 ≠ Xs ∧ ∀ j,
      eUp (T^[j] Z).1 ≤ ((1 + Real.log 2 / (2 * Real.log (71 / 50)) : ℝ) : EReal)) ∧
    1 + Real.log 2 / (2 * Real.log (71 / 50)) < 1.98836 := by
  have := fr_29.theorem5b (by norm_num) h2
  rw [show (2 - 29 / 50 : ℝ) = 71 / 50 by norm_num] at this
  exact ⟨this, num_5b⟩

/-- **Theorem 5 (b), with Input (9.0)** (`Bnd 0.50008`, the frequency bound of [CH, Prop. 5.1]). -/
theorem theorem5b' (h90 : Bnd 0.50008) (h2 : AltII) : (∃ Z : Sh BX, MinSub Z.1 ∧ Z.1 ≠ Xs ∧ ∀ j,
      eUp (T^[j] Z).1 ≤ ((1 + Real.log 2 / (2 * Real.log 1.49992) : ℝ) : EReal)) ∧
    1 + Real.log 2 / (2 * Real.log 1.49992) < 1.85487 := by
  have := h90.theorem5b (by norm_num) h2
  rw [show (2 - 0.50008 : ℝ) = 1.49992 by norm_num] at this
  exact ⟨this, num_5b'⟩

end DZ
end Kol
