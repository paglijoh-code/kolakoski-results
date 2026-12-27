/-
dekking-zero-one, Proposition 2.2: two return vectors in one row.
-/
import KolakoskiCore.DZRow

/-!
* `RV R w c a b`: some fitting site `p` has the radius-`R` block of `c`, `p - c ≡ a` and
  `P(p) - P(c) ≡ b (mod 2)`; so the note's `T_R(w, c)` is `{(a, b) | RV R w c a b}`.
* `Bt R w c`: `b_R(w, c) = 1`.
* `Bt.hits`, `bt_of_hits`: the two pathwise inequalities.
* `prop22`: `Γ = inf_{R ≥ 1} sup_{H ≥ 2} A^b_R(H)/H`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG Filter Topology

/-- `(a, b) ∈ T_R(w, c)`. -/
def RV (R : ℕ) (w : List Bool) (c : ℕ) (a b : Bool) : Prop :=
  R ≤ c ∧ c + R < w.length ∧ ∃ p, R ≤ p ∧ p + R < w.length ∧ (p.bodd ^^ c.bodd) = a ∧
    ((Ps w p).bodd ^^ (Ps w c).bodd) = b ∧ ∀ k ≤ 2 * R, w[c - R + k]? = w[p - R + k]?

/-- `b_R(w, c) = 1`. -/
def Bt (R : ℕ) (w : List Bool) (c : ℕ) : Prop :=
  RV R w c false true ∧ (RV R w c true false ∨ RV R w c true true)

open Classical in
/-- `b_R(w, c)`. -/
noncomputable def bj (R : ℕ) (w : List Bool) (c : ℕ) : ℕ := if Bt R w c then 1 else 0

variable {t : ℕ → Bool} {x : ℕ → ℤ → Bool}

lemma Em.block_iff (h : Em t x) (j : ℕ) {M c p : ℕ} (a1 : M ≤ c) (a2 : c + M < (Wt t j).length)
    (b1 : M ≤ p) (b2 : p + M < (Wt t j).length) :
    (∀ k ≤ 2 * M, (Wt t j)[c - M + k]? = (Wt t j)[p - M + k]?) ↔
      ∀ k : ℤ, -M ≤ k → k ≤ M → x j (c + k) = x j (p + k) := by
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

lemma RV.hit {R : ℕ} {w : List Bool} {c : ℕ} {b : Bool} (h : RV R w c true b) : Hit w R c := by
  obtain ⟨a1, a2, p, b1, b2, b3, -, b5⟩ := h
  refine ⟨a1, a2, p, b1, b2, fun h' => ?_, b5⟩
  rw [h'] at b3; simp at b3

lemma exists_em' (t : ℕ → Bool) : ∃ x, Em t x := by
  obtain ⟨z, hz, h0⟩ := LZ.exists_smooth_letter true
  obtain ⟨x, -, h⟩ := exists_em t hz h0
  exact ⟨x, h⟩

lemma int_bodd_of {a b : ℕ} : (a.bodd ^^ b.bodd) = true ↔ (a + b) % 2 = 1 := by
  rw [← Nat.bodd_add, Nat.mod_two_of_bodd]; cases (a + b).bodd <;> simp

lemma int_bodd_of' {a b : ℕ} : (a.bodd ^^ b.bodd) = false ↔ (a + b) % 2 = 0 := by
  rw [← Nat.bodd_add, Nat.mod_two_of_bodd]; cases (a + b).bodd <;> simp

/-- **Proposition 2.2**, left inequality: `b_{M+1}(W_j, i_j) ≤ e_j(M) e_{j+1}(M)`. -/
theorem Bt.hits {n : ℕ} {i : ℕ → ℕ} (hi : IsPt t n i) {j : ℕ} (hj : j < n) {M : ℕ}
    (h : Bt (M + 1) (Wt t j) (i j)) :
    Hit (Wt t j) M (i j) ∧ Hit (Wt t (j + 1)) M (i (j + 1)) := by
  refine ⟨h.2.elim (fun h => h.hit.of_le (by omega)) fun h => h.hit.of_le (by omega), ?_⟩
  obtain ⟨x, hE⟩ := exists_em' t
  obtain ⟨a1, a2, p, b1, b2, b3, b4, b5⟩ := h.1
  have H := (hE.block_iff j a1 a2 b1 b2).1 b5
  obtain ⟨h1, h2⟩ := hE.path hi hj
  have hN := hE.noTri j
  have h0 := hE.rs0 j
  obtain ⟨h3, h4⟩ := forces hN h0 (M := M + 1) (c := i j) (p := p) (by rw [hE.der]; exact H) h1 h2
  have hlen : ((Wt t (j + 1)).length : ℤ) = TT.rs (x (j + 1)) (Wt t j).length := by
    rw [hE.rs j le_rfl, Wt, len_E]
  have g0 := rs_zero (x (j + 1))
  have g1 := rs_ge hN h0 (show (0 : ℤ) ≤ i j by omega)
  have g2 := rs_ge hN h0 (show (i j : ℤ) + 1 ≤ (Wt t j).length by omega)
  have g3 := rs_ge hN h0 (show (0 : ℤ) ≤ p by omega)
  have g4 := rs_ge hN h0 (show (p : ℤ) + 1 ≤ (Wt t j).length by omega)
  have e1 := hE.rs j (show i j ≤ _ by omega)
  have e2 := hE.rs j (show p ≤ _ by omega)
  rw [e1] at h1 h3 h4 g1; rw [e2] at h3 h4 g3
  have hpar := int_bodd_of.1 b4
  rw [hE.hit_iff]
  refine ⟨by omega, by omega, Ps (Wt t j) p + (i (j + 1) - Ps (Wt t j) (i j)), by omega, by omega,
    fun hc => ?_, fun k k1 k2 => ?_⟩
  · have := congrArg (· ^^ (i (j + 1)).bodd) hc
    simp only [Bool.xor_self] at this
    have := int_bodd_of'.1 this; omega
  · have := h4 k (by omega) (by omega)
    rw [this]
    have hc : ((i j : ℤ).bodd ^^ (p : ℤ).bodd) = false := by
      rw [Int.bodd_coe, Int.bodd_coe, Bool.xor_comm]; exact b3
    rw [hc, Bool.xor_false]
    congr 1; omega

/-- **Proposition 2.2**, right inequality: `e_j(M) e_{j+1}(M) ≤ b_r(W_j, i_j)` for
`2 r + 3 ≤ M`. -/
theorem bt_of_hits {n : ℕ} {i : ℕ → ℕ} (hi : IsPt t n i) {j : ℕ} (hj : j < n) {M r : ℕ}
    (hr : 2 * r + 3 ≤ M) (h1 : Hit (Wt t j) M (i j)) (h2 : Hit (Wt t (j + 1)) M (i (j + 1))) :
    Bt r (Wt t j) (i j) := by
  constructor
  swap
  · obtain ⟨a1, a2, p, b1, b2, b3, b4⟩ := h1.of_le (show r ≤ M by omega)
    have hp : (p.bodd ^^ (i j).bodd) = true := by
      revert b3; cases p.bodd <;> cases (i j).bodd <;> simp
    rcases hb : ((Ps (Wt t j) p).bodd ^^ (Ps (Wt t j) (i j)).bodd) with _ | _
    · exact .inl ⟨a1, a2, p, b1, b2, hp, hb, b4⟩
    · exact .inr ⟨a1, a2, p, b1, b2, hp, hb, b4⟩
  obtain ⟨x, hE⟩ := exists_em' t
  have a1 := h1.1
  have a2 := h1.2.1
  obtain ⟨c1, c2, e', d1, d2, d3, H⟩ := (hE.hit_iff (j + 1)).1 h2
  obtain ⟨p1, p2⟩ := hE.path hi hj
  have hN := hE.noTri j
  have h0 := hE.rs0 j
  have hder := hE.der j
  have hlen : ((Wt t (j + 1)).length : ℤ) = TT.rs (x (j + 1)) (Wt t j).length := by
    rw [hE.rs j le_rfl, Wt, len_E]
  have hrs := fun k : ℕ => hE.rs j (i := k)
  set y := x (j + 1) with hy
  set c := i j
  set e := i (j + 1)
  have hstep : ∀ k, TT.rs y k + 1 ≤ TT.rs y (k + 1) ∧ TT.rs y (k + 1) ≤ TT.rs y k + 2 := by
    intro k
    rw [rs_succ_eq hN h0 k]
    have := val_pos (Dz y k); have := val_le (Dz y k); omega
  -- transfer of letters and run starts
  have H' : ∀ z : ℤ, (e : ℤ) - M ≤ z → z ≤ e + M → y z = y (z + (e' - e)) := by
    intro z z1 z2
    have := H (z - e) (by omega) (by omega)
    rw [show (e : ℤ) + (z - e) = z by ring, show (e' : ℤ) + (z - e) = z + (e' - e) by ring] at this
    exact this
  have hs : IsRS y (TT.rs y c + (e' - e)) := by
    have := isRS_rs hN h0 c
    have hst := hstep c
    unfold IsRS at this ⊢
    rw [show TT.rs y c + ((e' : ℤ) - e) - 1 = TT.rs y c - 1 + (e' - e) by ring,
      ← H' _ (by omega) (by omega), ← H' _ (by omega) (by omega)]
    exact this
  obtain ⟨q, hq⟩ := exists_rs_eq hN h0 hs
  have hc := hstep c
  have up : ∀ s : ℕ, s ≤ r + 1 → TT.rs y (q + s) = TT.rs y (c + s) + (e' - e) ∧
      TT.rs y (c + s) ≤ e + 2 * s ∧ (e : ℤ) - 1 ≤ TT.rs y (c + s) := by
    intro s
    induction s with
    | zero => intro _; simp only [Nat.cast_zero, add_zero, mul_zero]; exact ⟨hq.symm, p1, by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have hst := hstep (c + s)
      push_cast
      rw [← add_assoc, ← add_assoc]
      refine ⟨?_, by omega, by omega⟩
      rw [rs_succ hN h0, rs_succ hN h0, i1, nxt, nxt, ← H' _ (by omega) (by omega),
        show TT.rs y (c + s) + ((e' : ℤ) - e) + 1 = TT.rs y (c + s) + 1 + (e' - e) by ring,
        ← H' _ (by omega) (by omega)]
      ring
  have down : ∀ s : ℕ, s ≤ r → TT.rs y (q - s) = TT.rs y (c - s) + (e' - e) ∧
      TT.rs y (c - s) ≤ e ∧ (e : ℤ) - 1 - 2 * s ≤ TT.rs y (c - s) := by
    intro s
    induction s with
    | zero =>
      intro _; simp only [Nat.cast_zero, sub_zero, mul_zero]; exact ⟨hq.symm, p1, by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have hst := hstep (c - s - 1)
      rw [sub_add_cancel] at hst
      push_cast
      rw [← sub_sub, ← sub_sub]
      refine ⟨?_, by omega, by omega⟩
      rw [rs_pred hN h0, rs_pred hN h0, i1, prv, prv,
        show TT.rs y (c - s) + ((e' : ℤ) - e) - 2 = TT.rs y (c - s) - 2 + (e' - e) by ring,
        ← H' _ (by omega) (by omega),
        show TT.rs y (c - s) + ((e' : ℤ) - e) - 1 = TT.rs y (c - s) - 1 + (e' - e) by ring,
        ← H' _ (by omega) (by omega)]
      ring
  have hrsall : ∀ s : ℤ, -r ≤ s → s ≤ r + 1 → TT.rs y (q + s) = TT.rs y (c + s) + (e' - e) := by
    intro s s1 s2
    rcases le_total 0 s with h | h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact (up m (by omega)).1
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      obtain rfl : s = -m := by omega
      rw [← sub_eq_add_neg, ← sub_eq_add_neg]; exact (down m (by omega)).1
  have hD : ∀ s : ℤ, -r ≤ s → s ≤ r → Dz y (c + s) = Dz y (q + s) := by
    intro s s1 s2
    have u1 := hrsall s s1 (by omega)
    have u2 := hrsall (s + 1) (by omega) (by omega)
    rw [← add_assoc, ← add_assoc, rs_succ_eq hN h0, rs_succ_eq hN h0] at u2
    have : val (Dz y (c + s)) = val (Dz y (q + s)) := by omega
    revert this
    cases Dz y (c + s) <;> cases Dz y (q + s) <;> simp [val]
  have hcol : (c : ℤ).bodd = q.bodd := by
    have l1 := letter_rsZ hN h0 c
    have l2 := letter_rsZ hN h0 q
    rw [← hq, ← H' _ (by omega) (by omega), l1] at l2
    revert l2; cases y 0 <;> simp
  -- the site `q` fits
  have mono := strictMono_rs hN h0
  have q1 : (r : ℤ) < q := by
    have d := down r le_rfl
    have : TT.rs y 0 < TT.rs y (q - r) := by rw [rs_zero, d.1]; omega
    have := mono.lt_iff_lt.1 this; omega
  have q2 : q + r + 1 < (Wt t j).length := by
    have d := up (r + 1) le_rfl
    have : TT.rs y (q + (r + 1 : ℕ)) < TT.rs y (Wt t j).length := by
      rw [d.1, ← hlen]; push_cast at d ⊢; omega
    have := mono.lt_iff_lt.1 this; push_cast at this; omega
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
  refine ⟨by omega, by omega, p, by omega, by omega, ?_, ?_, ?_⟩
  · rw [Int.bodd_coe, Int.bodd_coe] at hcol; rw [hcol]; simp
  · rw [hrs c (by omega), hrs p (by omega)] at hq
    have h3 : (e'.bodd ^^ e.bodd) = true := by
      revert d3; cases e'.bodd <;> cases e.bodd <;> simp
    have := int_bodd_of.1 h3
    rw [int_bodd_of]; omega
  · rw [hE.block_iff j (by omega) (by omega) (by omega) (by omega)]
    rw [← hder]; exact hD

/-! ### The minimax statement -/

/-- `Σ_{j ≤ n-2} b_R(W_j, i_j)`. -/
noncomputable def Sb (t : ℕ → Bool) (R n : ℕ) (i : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n - 1), bj R (Wt t j) (i j)

/-- `A^b_R(n) = min_t max_{paths ending at a 2} Σ_{j ≤ n-2} b_R(W_j, i_j)`. -/
noncomputable def Ab (R n : ℕ) : ℕ :=
  sInf (Set.range fun t => sSup {s | ∃ i, IsPt t n i ∧ (Wt t n)[i n]? = some true ∧ s = Sb t R n i})

/-- `sup_{H ≥ 2} A^b_R(H)/H`. -/
noncomputable def aB (R : ℕ) : ℝ := ⨆ H : {H : ℕ // 2 ≤ H}, (Ab R H : ℝ) / H

lemma Sb_le (t : ℕ → Bool) (R n : ℕ) (i : ℕ → ℕ) : Sb t R n i ≤ n - 1 := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
  unfold bj; split_ifs <;> simp

lemma le_Ab {R n k : ℕ} (hn : 2 ≤ n) :
    k ≤ Ab R n ↔ ∀ t, ∃ i, IsPt t n i ∧ (Wt t n)[i n]? = some true ∧ k ≤ Sb t R n i := by
  have hb : ∀ t, BddAbove {s | ∃ i, IsPt t n i ∧ (Wt t n)[i n]? = some true ∧ s = Sb t R n i} :=
    fun t => ⟨n - 1, by rintro _ ⟨i, -, -, rfl⟩; exact Sb_le _ _ _ _⟩
  have hne : ∀ t, {s | ∃ i, IsPt t n i ∧ (Wt t n)[i n]? = some true ∧ s = Sb t R n i}.Nonempty := by
    intro t
    obtain ⟨_, i, hi, h2, -⟩ := Sc2_ne t 0 hn
    exact ⟨_, i, hi, h2, rfl⟩
  constructor
  · intro h t
    obtain ⟨i, hi, h2, he⟩ := Nat.sSup_mem (hne t) (hb t)
    exact ⟨i, hi, h2, he ▸ h.trans (Nat.sInf_le ⟨t, rfl⟩)⟩
  · intro h
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi, h2, hk⟩ := h t
    exact hk.trans (le_csSup (hb t) ⟨i, hi, h2, rfl⟩)

/-- **Proposition 2.2**, pathwise:
`b_{M+1}(W_j, i_j) ≤ e_j(M) e_{j+1}(M) ≤ b_{⌊(M-3)/2⌋}(W_j, i_j)`. -/
theorem prop22_path {n : ℕ} {i : ℕ → ℕ} (hi : IsPt t n i) {j : ℕ} (hj : j + 2 ≤ n) {M : ℕ}
    (hM : 5 ≤ M) :
    bj (M + 1) (Wt t j) (i j) ≤ ej (Wt t j) M (i j) * ej (Wt t (j + 1)) M (i (j + 1)) ∧
    ej (Wt t j) M (i j) * ej (Wt t (j + 1)) M (i (j + 1)) ≤ bj ((M - 3) / 2) (Wt t j) (i j) := by
  constructor
  · unfold bj
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h.hits hi (by omega)
      simp [ej, h1, h2]
    · exact Nat.zero_le _
  · unfold ej
    split_ifs with h1 h2
    · rw [bj, ite_eq_left (bt_of_hits hi (by omega) (by omega) h1 h2)]
    all_goals simp

lemma Ab_le_AM {M n : ℕ} (hM : 5 ≤ M) (hn : 2 ≤ n) :
    Ab (M + 1) n ≤ AM M n ∧ AM M n ≤ Ab ((M - 3) / 2) n := by
  constructor
  · rw [le_AM hn]; intro t
    obtain ⟨i, hi, h2, hk⟩ := (le_Ab hn).1 (le_refl (Ab (M + 1) n)) t
    exact ⟨i, hi, h2, hk.trans (Finset.sum_le_sum fun j hj =>
      (prop22_path hi (by have := Finset.mem_range.1 hj; omega) hM).1)⟩
  · rw [le_Ab hn]; intro t
    obtain ⟨i, hi, h2, hk⟩ := (le_AM hn).1 (le_refl (AM M n)) t
    exact ⟨i, hi, h2, hk.trans (Finset.sum_le_sum fun j hj =>
      (prop22_path hi (by have := Finset.mem_range.1 hj; omega) hM).2)⟩

lemma Ab_le (R : ℕ) {n : ℕ} (hn : 2 ≤ n) : Ab R n ≤ n := by
  obtain ⟨i, -, -, hk⟩ := (le_Ab hn).1 (le_refl (Ab R n)) fun _ => true
  exact hk.trans ((Sb_le _ _ _ _).trans (by omega))

lemma aB_bounds {M : ℕ} (hM : 5 ≤ M) : aB (M + 1) ≤ aM M ∧ aM M ≤ aB ((M - 3) / 2) := by
  have b1 : ∀ R, BddAbove (Set.range fun H : {H : ℕ // 2 ≤ H} => (Ab R H : ℝ) / H) := fun R =>
    ⟨1, by rintro _ ⟨H, rfl⟩; exact div_le_one_of_le₀ (by exact_mod_cast Ab_le R H.2) (by positivity)⟩
  have b2 : BddAbove (Set.range fun H : {H : ℕ // 2 ≤ H} => (AM M H : ℝ) / H) :=
    ⟨1, by rintro _ ⟨H, rfl⟩; exact div_le_one_of_le₀ (by exact_mod_cast AM_le M H) (by positivity)⟩
  exact ⟨ciSup_mono b2 fun H =>
      div_le_div_of_nonneg_right (by exact_mod_cast (Ab_le_AM hM H.2).1) (by positivity),
    ciSup_mono (b1 _) fun H =>
      div_le_div_of_nonneg_right (by exact_mod_cast (Ab_le_AM hM H.2).2) (by positivity)⟩

lemma aB_nonneg (R : ℕ) : 0 ≤ aB R := Real.iSup_nonneg fun _ => by positivity

/-- **Proposition 2.2.** `Γ = inf_{R ≥ 1} sup_{H ≥ 2} A^b_R(H)/H`. -/
theorem prop22 : Gam = ⨅ R : {R : ℕ // 1 ≤ R}, aB R := by
  have : Nonempty {R : ℕ // 1 ≤ R} := ⟨⟨1, le_rfl⟩⟩
  have hb : BddBelow (Set.range fun R : {R : ℕ // 1 ≤ R} => aB R) :=
    ⟨0, by rintro _ ⟨R, rfl⟩; exact aB_nonneg R⟩
  have hb' : BddBelow (Set.range aM) := ⟨0, by rintro _ ⟨R, rfl⟩; exact aM_nonneg R⟩
  rw [prop21c.1]
  apply le_antisymm
  · refine le_ciInf fun ⟨R, hR⟩ => (ciInf_le hb' (2 * R + 3)).trans ?_
    have := (aB_bounds (M := 2 * R + 3) (by omega)).2
    rwa [show (2 * R + 3 - 3) / 2 = R by omega] at this
  · refine le_ciInf fun M => ?_
    refine (ciInf_le hb ⟨M + 5 + 1, by omega⟩).trans ?_
    exact (aB_bounds (M := M + 5) (by omega)).1.trans (aM_anti (by omega))

end DZ
end Kol
