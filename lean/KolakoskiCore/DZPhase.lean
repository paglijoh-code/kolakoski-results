/-
dekking-zero-one, §8: Theorem 4, the criterion on phase visits.
-/
import KolakoskiCore.DZCor
import KolakoskiCore.DZCount
import KolakoskiCore.DZStack

/-!
* `BY`: the hull `X_K` of `K` as a base (`Δ X_K = X_K`).
* `IsFC.recentre`: the phase at every cut of the bottom point of a first-child path is in `Φ_n`.
* `dekking_of_rank`: if the ranks of the factors of `K` are unbounded, Dekking's conjecture holds.
* `Fn`, `theorem4_bound`, `theorem4`: **Theorem 4**.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-! ### The hull of `K` as a base -/

lemma isFactor_infix {u w : List Bool} (hu : u <:+: w) (hw : Tgt.IsFactor w) : Tgt.IsFactor u := by
  obtain ⟨A, C, rfl⟩ := hu
  obtain ⟨p, hp⟩ := hw
  exact ⟨p + A.length, (FC.seg_split hp).1⟩

lemma mem_Yh_iff {x : ℤ → Bool} : x ∈ FC.Yh ↔ ∀ a n, Tgt.IsFactor (wd x a n) := by
  refine forall_congr' fun a => forall_congr' fun n => exists_congr fun p => ?_
  rw [length_wd]; exact eq_comm

/-- One of the two lifts of a point of `X_K` is in `X_K`. -/
lemma lift_Yh {z : ℤ → Bool} (hz : z ∈ FC.Yh) : ∃ c, lf c z ∈ FC.Yh := by
  by_contra hcon
  push Not at hcon
  have hzX := Yh_sub_Xs hz
  have key : ∀ c, ∃ m : ℕ, ∀ m' ≥ m, ∀ (a : ℤ) (n : ℕ), a ≤ -m' → (m' : ℤ) ≤ a + n →
      ¬ Tgt.IsFactor (wd (lf c z) a n) := by
    intro c
    have h1 := hcon c
    simp only [mem_Yh_iff, not_forall] at h1
    obtain ⟨a, n, h1⟩ := h1
    exact ⟨a.natAbs + n, fun m' hm a' n' h2 h3 h4 =>
      h1 (isFactor_infix (wd_sub _ (by omega) (by omega)) h4)⟩
  obtain ⟨m₀, h₀⟩ := key false
  obtain ⟨m₁, h₁⟩ := key true
  have h2 : ∃ m : ℕ, ∀ c (a : ℤ) (n : ℕ), a ≤ -m → (m : ℤ) ≤ a + n →
      ¬ Tgt.IsFactor (wd (lf c z) a n) := by
    refine ⟨max m₀ m₁, fun c => ?_⟩
    cases c
    · exact h₀ _ (le_max_left _ _)
    · exact h₁ _ (le_max_right _ _)
  obtain ⟨m, hm⟩ := h2
  obtain ⟨p, hp⟩ := hz (-m) (2 * m)
  set c := (p.bodd ^^ (-(m : ℤ)).bodd) with hc
  set x := lf c z with hx
  have hxQ : x ∈ Q c := lf_mem hzX c
  have hN := noTri_of_mem_Xs hxQ.1
  have h0 := hxQ.2.1
  set y := zsh (TT.rs x (-m)) x with hy
  have hyN : NoTri y := hN.zsh _
  have hy0 : IsRS y 0 := isRS_zsh.2 (by rw [zero_add]; exact isRS_rs hN h0 _)
  have e1 := wd_rs hyN hy0 (2 * m)
  have e2 : y 0 = p.bodd := by
    rw [hy, zsh_apply, zero_add, letter_rsZ hN h0, hxQ.2.2, hc]; simp
  rw [e2, hy, Dz_shift hN h0, wd_zsh, wd_zsh, zero_add, zero_add, hx, Dz_lf hzX, hp,
    E_seg (by omega), ← hx, ← hy] at e1
  have g1 := rs_ge hN h0 (show -(m : ℤ) ≤ 0 by omega)
  have g2 := rs_ge hN h0 (show (0 : ℤ) ≤ m by omega)
  have g3 : TT.rs y ((2 * m : ℕ) : ℤ) = TT.rs x m - TT.rs x (-m) := by
    rw [hy, rs_shift hN h0]; congr 2; push_cast; ring
  rw [rs_zero] at g1 g2
  refine hm c (TT.rs x (-m)) (TT.rs y ((2 * m : ℕ) : ℤ)).toNat (by omega) (by omega) ?_
  rw [← hx, e1]
  exact ⟨P p, by rw [length_seg, Nat.add_sub_cancel' (P_mono (by omega))]⟩

/-- `Δ X_K = X_K`. -/
lemma DD_Yh : DD '' FC.Yh = FC.Yh := by
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact Dz_mem_Yh (zsh_mem_Yh hx _) (isRS_hd (noTri_of_mem_Yh hx))
  · intro z hz
    obtain ⟨c, hc⟩ := lift_Yh hz
    have hzX := Yh_sub_Xs hz
    exact ⟨_, hc, by rw [DD_of_mem_Q (lf_mem hzX c), Dz_lf hzX]⟩

/-- `Z = X_K`. -/
def BY : Base := ⟨FC.Yh, nonempty_Yh, isClosed_Yh, OM.Yh_inv, Yh_sub_Xs, DD_Yh⟩

/-- If the ranks of the factors of `K` are bounded, all levels of a history in `X_K` have bounded
rank. -/
lemma finRank_BY (hr : ∃ s, ∀ V, Tgt.IsFactor V → ¬ InB s V) (Y : Sh BY) : FinRank Y.1 := by
  obtain ⟨s, hs⟩ := hr
  refine ⟨s, fun V hV => hs V ?_⟩
  obtain ⟨x, hx, a, h⟩ := hV
  rw [← h]; exact mem_Yh_iff.1 (Y.2.sub hx) a _

/-! ### Phases at cuts -/

/-- First-child paths exist. -/
lemma exists_fc (h : Hi B) {z : ℤ → Bool} (hz : z ∈ (h.1 0).1) :
    ∃ x w, x 0 = z ∧ ∀ n, IsFC h n x w := by
  have key : ∀ i, ∀ y ∈ (h.1 i).1, ∃ c, lf c y ∈ (h.1 (i + 1)).1 := fun i y hy =>
    lift_or (h.1 (i + 1)) (by rw [h.2 i]; exact hy)
  choose! c hc using key
  let x : ℕ → ℤ → Bool := fun n => Nat.rec z (fun i y => lf (c i y) y) n
  have hx : ∀ i, x i ∈ (h.1 i).1 := by
    intro i
    induction i with
    | zero => exact hz
    | succ i ih => exact hc i _ ih
  have hX : ∀ i, x i ∈ Xs := fun i => B.sub ((h.1 i).2.sub (hx i))
  exact ⟨x, fun i => c i (x i), rfl, fun n => ⟨fun j _ => hx j, fun j _ => lf_mem (hX j) _,
    fun j _ => Dz_lf (hX j) _⟩⟩

/-- The images of the cut `m` in the rows of a path. -/
noncomputable def cuts (z : ℕ → ℤ → Bool) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => (TT.rs (z (i + 1)) (cuts z m i)).toNat

/-- Recentring a first-child path at the cut `m`: the phase becomes `g_{z₀[0,m)}` of the phase. -/
theorem IsFC.recentre' {h : Hi B} {n : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (H : IsFC h n z w)
    (m : ℕ) : ∃ z' w', IsFC h n z' w' ∧ z' 0 = zsh m (z 0) ∧ (∀ j, ∃ r : ℕ, z' j = zsh r (z j)) ∧
      (List.range' 0 n).map w' = Bf (wd (z 0) 0 m) ((List.range' 0 n).map w) := by
  set r := cuts z m with hr
  have r1 : ∀ j, r (j + 1) = (TT.rs (z (j + 1)) (r j)).toNat := fun _ => rfl
  have hX : ∀ j ≤ n, z j ∈ Xs := fun j hj => B.sub ((h.1 j).2.sub (H.mem j hj))
  have r2 : ∀ j < n, (r (j + 1) : ℤ) = TT.rs (z (j + 1)) (r j) := by
    intro j hj
    have := rs_nat_ge (noTri_of_mem_Xs (hX (j + 1) hj)) (H.lift j hj).2.1 (r j)
    rw [r1]; omega
  have hz : ∀ (Y : Sh B) (x : ℤ → Bool), x ∈ Y.1 → ∀ k : ℕ, zsh k x ∈ Y.1 := by
    intro Y x hx k
    exact (inv_all Y.2.inv k x).2 hx
  refine ⟨fun j => zsh (r j) (z j), fun j => w j ^^ (r j).bodd, ⟨fun j hj => hz _ _ (H.mem j hj) _,
    fun j hj => ?_, fun j hj => ?_⟩, rfl, fun j => ⟨r j, rfl⟩, ?_⟩
  · have hq := H.lift j hj
    have hN := noTri_of_mem_Xs hq.1
    refine ⟨zsh_mem_Xs hq.1 _, isRS_zsh.2 ?_, ?_⟩
    · rw [zero_add, r2 j hj]; exact isRS_rs hN hq.2.1 _
    · rw [zsh_apply, zero_add, r2 j hj, letter_rsZ hN hq.2.1, hq.2.2, Int.bodd_coe]
  · have hq := H.lift j hj
    change Dz (zsh (r (j + 1)) (z (j + 1))) = _
    rw [r2 j hj, Dz_shift (noTri_of_mem_Xs hq.1) hq.2.1, H.der j hj]
  · have key : ∀ k i, i + k ≤ n → (List.range' i k).map (fun j => w j ^^ (r j).bodd) =
        Bf (wd (z i) 0 (r i)) ((List.range' i k).map w) := by
      intro k
      induction k with
      | zero => intro i _; rfl
      | succ k ih =>
        intro i hi
        have hq := H.lift i (by omega)
        rw [List.range'_succ, List.map_cons, List.map_cons, Bf_cons, length_wd,
          ih (i + 1) (by omega), r1, wd_rs (noTri_of_mem_Xs hq.1) hq.2.1, H.der i (by omega),
          hq.2.2]
    exact key n 0 (by omega)

theorem IsFC.recentre {h : Hi B} {n : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (H : IsFC h n z w)
    (m : ℕ) : ∃ z' w', IsFC h n z' w' ∧ z' 0 = zsh m (z 0) ∧
      (List.range' 0 n).map w' = Bf (wd (z 0) 0 m) ((List.range' 0 n).map w) := by
  obtain ⟨z', w', h1, h2, -, h3⟩ := H.recentre' m
  exact ⟨z', w', h1, h2, h3⟩

/-! ### Unbounded rank -/

/-- Lemma 0.5 and Corollary 0.4 (a): if the ranks of the factors of `K` are unbounded, every smooth
word is a factor of `K`. -/
theorem dekking_of_rank (hr : ∀ s, ∃ V, Tgt.IsFactor V ∧ InB s V) : Tgt.Dekking := by
  intro w hw
  obtain ⟨h₀, H⟩ := in_tile_two hw
  obtain ⟨ts, hts, hin⟩ := H h₀ le_rfl
  obtain ⟨V, ⟨p, hp⟩, hV⟩ := hr (2 ^ h₀ - 1)
  rw [← hp] at hV
  obtain ⟨x, -, -, hx⟩ := rank_cap hV true ts hts
  refine isFactor_infix hin ?_
  rw [keyK, List.cons.injEq] at hx
  have e := Wf_seg h₀ (Nat.le_succ x)
  rw [seg_single, hx.1, hx.2] at e
  rw [W, e]
  exact ⟨P^[h₀] x, by
    rw [length_seg, Nat.add_sub_cancel' ((P_mono.iterate h₀) (Nat.le_succ x))]⟩

/-! ### Theorem 4 -/

/-- The number of visits of the phase `t` at the `|W| + 1` cuts of `W`, entered at the phase `y`. -/
def vis (W y t : List Bool) : ℕ :=
  ((Finset.range (W.length + 1)).filter fun p => Bf (W.take p) y = t).card

/-- `F_n(R)`: the largest number of visits to one `n`-bit phase made by a smooth word of length at
most `R`. -/
noncomputable def Fn (n R : ℕ) : ℕ :=
  sSup {k | ∃ W y t, DB.Smooth W ∧ W.length ≤ R ∧ y.length = n ∧ t.length = n ∧ k = vis W y t}

lemma vis_le (W y t : List Bool) : vis W y t ≤ W.length + 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

lemma vis_le_Fn {n R : ℕ} {W y t : List Bool} (hW : DB.Smooth W) (hl : W.length ≤ R)
    (hy : y.length = n) (ht : t.length = n) : vis W y t ≤ Fn n R :=
  le_csSup ⟨R + 1, by
    rintro k ⟨W, y, t, -, h, -, -, rfl⟩
    exact (vis_le _ _ _).trans (by omega)⟩ ⟨W, y, t, hW, hl, hy, ht, rfl⟩

lemma Fn_le (n R : ℕ) : Fn n R ≤ R + 1 := by
  refine csSup_le' ?_
  rintro k ⟨W, y, t, -, h, -, -, rfl⟩
  exact (vis_le _ _ _).trans (by omega)

/-- A minimising history in `X_K` with at most `2^{qn + o(n)}` phases, `q ≤ ½`. -/
theorem exists_history (hr : ∃ s, ∀ V, Tgt.IsFactor V → ¬ InB s V) :
    ∃ (h : Hi BY) (q : ℝ) (o : ℕ → ℝ), 0 ≤ q ∧ q ≤ 1 / 2 ∧ (∀ n, 0 ≤ o n) ∧
      Tendsto (fun n => o n / n) atTop (𝓝 0) ∧ ∀ n, ((Phi h n).ncard : ℝ) ≤ 2 ^ (q * n + o n) := by
  obtain ⟨μ, hμ⟩ := exists_minLaw BY
  have := hμ.prob
  have hR : ∀ᵐ h ∂μ, ∀ i, FinRank (h.1 i).1 := ae_of_all _ fun h i => finRank_BY hr _
  obtain ⟨h, h1, h2⟩ := hμ.card_Phi.exists
  have hpos : ∀ n, (1 : ℝ) ≤ (Phi h n).ncard := fun n => by
    exact_mod_cast (Nat.one_le_two_pow).trans (h1 n)
  refine ⟨h, qf μ, fun n => max 0 (Real.logb 2 (Phi h n).ncard - qf μ * n), measureReal_nonneg,
    (hμ.free_density hR).1, fun n => le_max_left _ _, ?_, fun n => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := h2 (ε / 2) (by positivity)
    refine ⟨max n₀ 1, fun n hn => ?_⟩
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_max_right n₀ 1).trans hn
    have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith [hpos n])
      (hn₀ n ((le_max_left _ _).trans hn))
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn1]
    exact max_lt (by positivity) (by nlinarith)
  · calc ((Phi h n).ncard : ℝ) = 2 ^ Real.logb 2 (Phi h n).ncard :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hpos n])).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [le_max_right 0 (Real.logb 2 (Phi h n).ncard - qf μ * n)])

/-- **Theorem 4**, the bound: if the ranks of the factors of `K` are bounded, then
`F_n(R) ≥ (R + 1) 2^{-qn - o(n)}` for all `n` and `R`, with `q ≤ ½` and `o(n)` independent of
`R`. -/
theorem theorem4_bound (hr : ∃ s, ∀ V, Tgt.IsFactor V → ¬ InB s V) :
    ∃ (q : ℝ) (o : ℕ → ℝ), 0 ≤ q ∧ q ≤ 1 / 2 ∧ Tendsto (fun n => o n / n) atTop (𝓝 0) ∧
      ∀ n R : ℕ, ((R : ℝ) + 1) * 2 ^ (-(q * n) - o n) ≤ Fn n R := by
  classical
  obtain ⟨h, q, o, q0, q1, -, ho, hP⟩ := exists_history hr
  refine ⟨q, o, q0, q1, ho, fun n R => ?_⟩
  obtain ⟨z, hz⟩ := (h.1 0).2.ne
  obtain ⟨x, w, rfl, H⟩ := exists_fc h hz
  set W := wd (x 0) 0 R
  set y := (List.range' 0 n).map w
  have hy : y.length = n := by simp [y]
  have hWs : DB.Smooth W := BY.sub ((h.1 0).2.sub hz) 0 R
  have hlen : W.length = R := length_wd _ _ _
  have hmem : ∀ p ∈ Finset.range (R + 1), Bf (W.take p) y ∈ (finite_Phi h n).toFinset := by
    intro p hp
    rw [Finset.mem_range] at hp
    obtain ⟨z', w', H', -, e⟩ := (H n).recentre p
    have : W.take p = wd (x 0) 0 p := by
      have := wd_add (x 0) 0 p (R - p)
      rw [Nat.add_sub_cancel' (by omega)] at this
      rw [show W = _ from this, take_left' (length_wd _ _ _)]
    rw [Set.Finite.mem_toFinset, this]
    exact ⟨z', w', H', e.symm⟩
  have hc := Finset.card_eq_sum_card_fiberwise hmem
  rw [Finset.card_range] at hc
  have hle : ∀ t ∈ (finite_Phi h n).toFinset,
      ((Finset.range (R + 1)).filter fun p => Bf (W.take p) y = t).card ≤ Fn n R := by
    intro t ht
    have := vis_le_Fn (R := R) hWs hlen.le hy
      (length_of_mem_Phi ((finite_Phi h n).mem_toFinset.1 ht))
    rwa [vis, hlen] at this
  have h1 := hc.le.trans (Finset.sum_le_card_nsmul _ _ _ hle)
  rw [← Set.ncard_eq_toFinset_card _ (finite_Phi h n), smul_eq_mul] at h1
  have h2 : ((R : ℝ) + 1) ≤ (Phi h n).ncard * Fn n R := by exact_mod_cast h1
  have h3 : (2 : ℝ) ^ (-(q * n) - o n) * 2 ^ (q * n + o n) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf; simp
  have h4 : (0 : ℝ) < 2 ^ (-(q * n) - o n) := by positivity
  calc ((R : ℝ) + 1) * 2 ^ (-(q * n) - o n)
      ≤ (2 ^ (q * n + o n) * Fn n R) * 2 ^ (-(q * n) - o n) :=
        mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right (hP n) (by positivity)))
          h4.le
    _ = (2 ^ (-(q * n) - o n) * 2 ^ (q * n + o n)) * Fn n R := by ring
    _ = Fn n R := by rw [h3, one_mul]

lemma logb_Fn_le {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 (Fn n (2 ^ n)) / n ≤ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn0]
  rcases Nat.eq_zero_or_pos (Fn n (2 ^ n)) with h | h
  · rw [h]; simp
  · have h5 : Fn n (2 ^ n) ≤ 2 ^ (n + 1) := (Fn_le _ _).trans (by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega)
    have h6 : (Fn n (2 ^ n) : ℝ) ≤ 2 ^ ((n : ℝ) + 1) := by
      rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      exact_mod_cast h5
    have h7 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast h) h6
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h7
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- **Theorem 4.** If `liminf (log₂ F_n(2^n)) / n < ½`, then Dekking's conjecture holds. -/
theorem theorem4 (hF : liminf (fun n : ℕ => Real.logb 2 (Fn n (2 ^ n)) / n) atTop < 1 / 2) :
    Tgt.Dekking := by
  by_contra hD
  have hr : ∃ s, ∀ V, Tgt.IsFactor V → ¬ InB s V := by
    by_contra hcon
    push Not at hcon
    exact hD (dekking_of_rank hcon)
  obtain ⟨q, o, q0, q1, ho, hb⟩ := theorem4_bound hr
  have h1 : ∀ n : ℕ, 1 ≤ n → 1 / 2 - o n / n ≤ Real.logb 2 (Fn n (2 ^ n)) / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := hb n (2 ^ n)
    have h3 : (2 : ℝ) ^ ((n : ℝ) - q * n - o n) ≤ Fn n (2 ^ n) := by
      refine le_trans ?_ h2
      rw [show (n : ℝ) - q * n - o n = n + (-(q * n) - o n) by ring, Real.rpow_add (by norm_num),
        Real.rpow_natCast]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h3
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h4
    rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']
    nlinarith
  have hub : ∀ n : ℕ, 1 ≤ n → Real.logb 2 (Fn n (2 ^ n)) / n ≤ 2 := fun _ => logb_Fn_le
  have h8 : Tendsto (fun n : ℕ => 1 / 2 - o n / n) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub ho
  have h9 : (1 / 2 : ℝ) ≤ liminf (fun n : ℕ => Real.logb 2 (Fn n (2 ^ n)) / n) atTop := by
    rw [← h8.liminf_eq]
    refine liminf_le_liminf ((eventually_ge_atTop 1).mono h1) h8.isBoundedUnder_ge ?_
    exact IsBoundedUnder.isCoboundedUnder_ge
      ⟨2, eventually_map.2 ((eventually_ge_atTop 1).mono hub)⟩
  exact absurd hF (not_lt.2 h9)

end DZ
end Kol
