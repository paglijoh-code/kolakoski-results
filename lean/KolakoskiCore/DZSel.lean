/-
dekking-zero-one, §9.3: selectors (Lemma 9.4) and the complexity of periodic cycles, (9.6).
-/
import KolakoskiCore.DZPass

/-!
* `lemma94`: at a step that is not free, the allowed first-child lift of `z` is given by a
  continuous `β` with `β(Sz) = 1 - β(z)`; `β` depends only on the past.
* `cyc Z p hp hZ`: the cycle of a `T`-periodic subshift as a history `… → Y_1 → Y_0`.
* `ineq96`: **(9.6)**.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-- The first-child lift map `z ↦ E_c z` is continuous on `X`. -/
lemma isClosed_lift {Y Y' : Sh B} (h : T Y' = Y) (c : Bool) : IsClosed {z ∈ Y.1 | lf c z ∈ Y'.1} := by
  have h1 : {z ∈ Y.1 | lf c z ∈ Y'.1} = Dz '' (Y'.1 ∩ (Bs ∩ {x | x 0 = c})) := by
    ext z; constructor
    · rintro ⟨hz, hl⟩
      have := lf_mem (B.sub (Y.2.sub hz)) c
      exact ⟨_, ⟨hl, mem_Bs_iff.2 this.2.1, this.2.2⟩, Dz_lf (B.sub (Y.2.sub hz)) c⟩
    · rintro ⟨x, ⟨hx, hB, hc⟩, rfl⟩
      have hQ : x ∈ Q c := ⟨B.sub (Y'.2.sub hx), mem_Bs_iff.1 hB, hc⟩
      refine ⟨?_, by rwa [lf_Dz hQ]⟩
      rw [← h]; exact ⟨x, hx, DD_of_isRS hQ.2.1⟩
  rw [h1]
  refine (IsCompact.image ?_ continuous_Dz).isClosed
  refine (Y'.2.closed.inter (isClopen_Bs.1.inter ?_)).isCompact
  exact isClosed_eq (continuous_apply 0) continuous_const

/-- **Lemma 9.4 (selectors).** `Y = ΔY'` with `Y'` minimal and `CY' ≠ Y'`. There is
`β : Y → {0,1}`, depending on a finite window (so continuous), with `E_e z ∈ Y' ⟺ e = β(z)` and
`β(Sz) = 1 - β(z)`; points of `Y` with the same past have the same value of `β`. -/
theorem lemma94 {Y Y' : Sh B} (h : T Y' = Y) (hm : MinSub Y'.1) (hs : ¬ Sym Y'.1) :
    ∃ β : (ℤ → Bool) → Bool,
      (∀ z ∈ Y.1, ∀ e, lf e z ∈ Y'.1 ↔ e = β z) ∧ (∀ z ∈ Y.1, β (zsh 1 z) = !β z) ∧
      (∃ R, ∀ z ∈ Y.1, ∀ z' ∈ Y.1, Bl R z = Bl R z' → β z = β z') ∧
      (∀ z ∈ Y.1, ∀ z' ∈ Y.1, (∀ k < 0, z' k = z k) → β z' = β z) := by
  classical
  have hX : ∀ z ∈ Y.1, z ∈ Xs := fun z hz => B.sub (Y.2.sub hz)
  have hor : ∀ z ∈ Y.1, ∃ c, lf c z ∈ Y'.1 := fun z hz => lift_or Y' (by rwa [h])
  -- not both
  have hnb : ∀ z ∈ Y.1, lf true z ∈ Y'.1 → lf false z ∈ Y'.1 → False := by
    intro z hz h1 h2
    refine hs fun x hx => ?_
    have h3 := hm.min (Y'.1 ∩ OM.cpl ⁻¹' Y'.1) inter_subset_left ⟨lf true z, h1, ?_⟩
      (hm.closed.inter (hm.closed.preimage continuous_cpl)) fun x => ?_
    · rw [← h3] at hx; exact hx.2
    · change OM.cpl (lf true z) ∈ Y'.1
      rw [lf_not (hX z hz)]; exact h2
    · exact and_congr (hm.inv x) (by
        rw [Set.mem_preimage, Set.mem_preimage, cpl_zsh, hm.inv])
  let β : (ℤ → Bool) → Bool := fun z => decide (lf true z ∈ Y'.1)
  have h1 : ∀ z ∈ Y.1, ∀ e, lf e z ∈ Y'.1 ↔ e = β z := by
    intro z hz e
    by_cases ht : lf true z ∈ Y'.1
    · have : β z = true := decide_eq_true ht
      rw [this]
      cases e
      · exact iff_of_false (hnb z hz ht) (by simp)
      · exact iff_of_true ht rfl
    · have : β z = false := decide_eq_false ht
      rw [this]
      cases e
      · refine iff_of_true ?_ rfl
        obtain ⟨c, hc⟩ := hor z hz
        cases c
        · exact hc
        · exact absurd hc ht
      · exact iff_of_false ht (by simp)
  have h2 : ∀ z ∈ Y.1, β (zsh 1 z) = !β z := by
    intro z hz
    have h3 := (h1 z hz (β z)).2 rfl
    refine ((h1 _ ((Y.2.inv z).2 hz) _).1 ?_).symm
    rw [← lf_step (hX z hz)]; exact (inv_all Y'.2.inv _ _).2 h3
  have h3 : ∃ R, ∀ z ∈ Y.1, ∀ z' ∈ Y.1, Bl R z = Bl R z' → β z = β z' := by
    by_contra hcon
    push Not at hcon
    choose z hz z' hz' hb hne using hcon
    let U : Ultrafilter ℕ := hyperfilter ℕ
    have hUt : (U : Filter ℕ) ≤ atTop := by
      rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
    obtain ⟨y, hy, hlim⟩ := Y.2.closed.isCompact.ultrafilter_le_nhds (U.map z)
      (le_principal_iff.2 (Filter.mem_map.2 (univ_mem' hz)))
    obtain ⟨y', hy', hlim'⟩ := Y.2.closed.isCompact.ultrafilter_le_nhds (U.map z')
      (le_principal_iff.2 (Filter.mem_map.2 (univ_mem' hz')))
    have hlim : Tendsto z U (𝓝 y) := hlim
    have hlim' : Tendsto z' U (𝓝 y') := hlim'
    have e : y = y' := by
      funext k
      have a1 := (tendsto_pi_nhds.1 hlim) k
      have a2 := (tendsto_pi_nhds.1 hlim') k
      refine tendsto_nhds_unique (a1.congr' ?_) a2
      filter_upwards [hUt (eventually_ge_atTop k.natAbs)] with R hR
      have := congrArg (fun l : List Bool => l[(k + R).toNat]?) (hb R)
      simp only [Bl, wd, List.getElem?_ofFn] at this
      rw [dite_eq_left (by omega), dite_eq_left (by omega)] at this
      have e : -(R : ℤ) + ((k + R).toNat : ℤ) = k := by omega
      simp only [Option.some.injEq, e] at this
      exact this
    subst e
    have key : ∀ c, β y = c → ∀ᶠ n in (U : Filter ℕ), β (z n) = c ∧ β (z' n) = c := by
      intro c hc
      have hO : ∀ᶠ x in 𝓝 y, x ∈ Y.1 → β x = c := by
        have := (isClosed_lift h (!c)).isOpen_compl.mem_nhds (x := y) (by
          rintro ⟨-, h4⟩
          have := (h1 y hy _).1 h4
          rw [hc] at this; revert this; cases c <;> simp)
        filter_upwards [this] with x hx hxY
        by_contra h4
        refine hx ⟨hxY, (h1 x hxY _).2 ?_⟩
        revert h4; cases c <;> cases β x <;> simp
      filter_upwards [hlim.eventually hO, hlim'.eventually hO] with n a1 a2
      exact ⟨a1 (hz n), a2 (hz' n)⟩
    obtain ⟨n, a1, a2⟩ := (key _ rfl).exists
    exact hne n (a1.trans a2.symm)
  refine ⟨β, h1, h2, h3, fun z hz z' hz' hp => ?_⟩
  obtain ⟨R, hR⟩ := h3
  have hit : ∀ n : ℕ, ∀ x ∈ Y.1, β (zsh (-(n : ℤ)) x) = (β x ^^ n.bodd) := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      have h4 := h2 _ ((inv_all Y.2.inv (-((n + 1 : ℕ) : ℤ)) x).2 hx)
      rw [zsh_zsh, show 1 + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring, ih x hx] at h4
      rw [Nat.bodd_succ]
      revert h4; cases β (zsh (-((n + 1 : ℕ) : ℤ)) x) <;> cases β x <;> cases n.bodd <;> simp
  have h4 := hR _ ((inv_all Y.2.inv (-((R + 1 : ℕ) : ℤ)) z').2 hz') _
    ((inv_all Y.2.inv (-((R + 1 : ℕ) : ℤ)) z).2 hz) (by
      rw [Bl, Bl]
      refine wd_ext fun i hi hi' => ?_
      rw [zsh_apply, zsh_apply]; exact hp _ (by push_cast; omega))
  rw [hit _ _ hz, hit _ _ hz'] at h4
  revert h4; cases β z <;> cases β z' <;> cases (R + 1).bodd <;> simp

lemma hasSel_of_not_sym {Y Y' : Sh B} (h : T Y' = Y) (hm : MinSub Y'.1) (hs : ¬ Sym Y'.1) :
    HasSel Y.1 Y'.1 := by
  obtain ⟨β, h1, -, -, h4⟩ := lemma94 h hm hs
  exact ⟨β, fun x hx => (h1 x hx _).2 rfl, fun x hx y hy => h4 x hx y hy⟩

/-! ### Cycles -/

/-- `T` maps minimal subshifts to minimal subshifts. -/
lemma minSub_T {Y : Sh B} (h : MinSub Y.1) : MinSub (T Y).1 := by
  have h1 := h.deriv fun x hx => Y.2.noTri x hx
  have : DA Y.1 = (T Y).1 := by
    ext z; constructor
    · rintro ⟨x, ⟨hx, hB⟩, rfl⟩; exact ⟨x, hx, DD_of_isRS (mem_Bs_iff.1 hB)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hd x, ⟨(inv_all Y.2.inv _ _).2 hx, mem_Bs_iff.2 (isRS_hd (Y.2.noTri x hx))⟩, rfl⟩
  rwa [this] at h1

lemma minSub_iter {Y : Sh B} (h : MinSub Y.1) (n : ℕ) : MinSub (T^[n] Y).1 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact minSub_T ih

/-- The cycle of `Z` with `T^p Z = Z`, as a history: `Y_i = T^{(p-1)i} Z`, so `ΔY_{i+1} = Y_i` and
`Y_{i+p} = Y_i`. -/
noncomputable def cyc (Z : Sh B) (p : ℕ) (hp : 1 ≤ p) (hZ : T^[p] Z = Z) : Hi B :=
  ⟨fun i => T^[(p - 1) * i] Z, fun i => by
    rw [← Function.iterate_succ_apply' T,
      show ((p - 1) * (i + 1)).succ = (p - 1) * i + p by rw [mul_add]; omega,
      Function.iterate_add_apply, hZ]⟩

section Cyc

variable {Z : Sh B} {p : ℕ} (hp : 1 ≤ p) (hZ : T^[p] Z = Z)

include hZ in
lemma T_mul (k : ℕ) : T^[k * p] Z = Z := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, Function.iterate_add_apply, hZ, ih]

lemma cyc_zero : (cyc Z p hp hZ).1 0 = Z := rfl

lemma cyc_add (i : ℕ) : (cyc Z p hp hZ).1 (i + p) = (cyc Z p hp hZ).1 i := by
  change T^[(p - 1) * (i + p)] Z = T^[(p - 1) * i] Z
  rw [mul_add, Function.iterate_add_apply, T_mul hZ]

lemma minSub_cyc (hm : MinSub Z.1) (i : ℕ) : MinSub ((cyc Z p hp hZ).1 i).1 := minSub_iter hm _

open Classical in
/-- The number of free steps in the cycle: `f = #{i < p : CY_{i+1} = Y_{i+1}}`. -/
noncomputable def fc (h : Hi B) (p : ℕ) : ℕ :=
  ((Finset.range p).filter fun i => Sym (h.1 (i + 1)).1).card

/-- Every window of `kp` steps contains `kf` free steps. -/
lemma card_free {h : Hi B} (hper : ∀ i, h.1 (i + p) = h.1 i) (i k : ℕ) :
    open Classical in
    ((Finset.range (k * p)).filter fun j => Sym (h.1 (i + j + 1)).1).card = k * fc h p := by
  classical
  have h1 : Function.Periodic (fun j => if Sym (h.1 (j + 1)).1 then 1 else 0) p := fun j => by
    beta_reduce; rw [show j + p + 1 = j + 1 + p by ring, hper]
  have h2 : ∀ i, ∑ j ∈ Finset.range p, (if Sym (h.1 (i + j + 1)).1 then 1 else 0) = fc h p := by
    intro i
    rw [fc, Finset.card_filter]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← ih]
      have a1 := Finset.sum_range_succ (fun j => if Sym (h.1 (i + j + 1)).1 then 1 else 0) p
      have a2 := Finset.sum_range_succ' (fun j => if Sym (h.1 (i + j + 1)).1 then 1 else 0) p
      have a3 := h1 i
      beta_reduce at a3
      rw [a1] at a2
      simp only [add_zero] at a2
      rw [a3] at a2
      have a4 := Nat.add_right_cancel a2
      rw [a4]
      exact Finset.sum_congr rfl fun j _ => by rw [show i + 1 + j + 1 = i + (j + 1) + 1 by ring]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [add_mul, one_mul, Finset.sum_range_add, ih, add_mul, one_mul, ← h2 (i + k * p)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← add_assoc]

end Cyc

/-- **(9.6)** along a periodic history of minimal subshifts of `X`, for any letter bound `r`. -/
theorem Bnd.ineq96 {r : ℝ} (hb : Bnd r) (hr : 0 < r) {h : Hi BX} {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ i, h.1 (i + p) = h.1 i) (hm : ∀ i, MinSub (h.1 i).1) (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s →
      c * (s : ℝ) ^ (1 + (fc h p : ℝ) / p * (Real.log 2 / Real.log (1 + r))) ≤ pc (h.1 i).1 s := by
  classical
  obtain ⟨C, hC, H⟩ := hb.length_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hl : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have e : (fc h p : ℝ) / p * (Real.log 2 / Real.log (1 + r)) =
      Real.log (2 ^ fc h p) / Real.log ((1 + r) ^ p) := by
    rw [Real.log_pow, Real.log_pow]; field_simp
  rw [e]
  refine pow_bound (fun s => one_le_pc (h.1 i).2.ne s) (l := fun k => ln r C (k * p))
    (K := (C + 4) / r) (by positivity) (one_lt_pow₀ (by linarith) (by omega))
    (one_le_pow₀ one_le_two) (fun k => ?_) fun k m => ?_
  · refine (ln_le hr hC (k * p)).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm k p]
  · have hT : ∀ j, T (h.1 (i + j + 1)) = h.1 (i + j) := fun j => h.2 (i + j)
    obtain ⟨A, h1, h2, h3⟩ := grow_pasts (fun v hv b => (H v hv b).2)
      (Y := fun j => (h.1 (i + j)).1) (fun j => (h.1 _).2.sub) (fun j => (h.1 _).2.inv)
      (F := fun j => Sym (h.1 (i + j + 1)).1)
      (fun j hs x hx c => lift_both hs (by rw [hT]; exact hx) c)
      (fun j hs => hasSel_of_not_sym (hT j) (hm _) hs)
      (exists_brP (h.1 _).2.ne (h.1 _).2.closed (h.1 _).2.inv (h.1 _).2.sub) (k * p)
    have h4 := pc_ge h1 h2 m
    have h5 := card_free hper i k
    beta_reduce at h4
    have h6 : i + k * p = k * p + i := by ring
    have h7 : h.1 (i + k * p) = h.1 i := by
      clear h1 h2 h3 h4 h5 h6
      induction k with
      | zero => simp
      | succ k ih => rw [add_mul, one_mul, ← add_assoc, hper, ih]
    rw [h7, h3] at h4
    have h8 : ((m * 2 ^ (k * fc h p) : ℕ) : ℝ) ≤ pc (h.1 i).1 (ln r C (k * p) + m) := by
      refine Nat.cast_le.2 (le_trans (le_of_eq ?_) h4)
      rw [← h5]
    push_cast at h8
    rwa [← pow_mul, mul_comm (fc h p) k]

/-- **(9.6)**, with the exponent `1 + (f/p) log 2 / log(79/50)`. -/
theorem ineq96 {h : Hi BX} {p : ℕ} (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i)
    (hm : ∀ i, MinSub (h.1 i).1) (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s →
      c * (s : ℝ) ^ (1 + (fc h p : ℝ) / p * (Real.log 2 / Real.log (79 / 50))) ≤
        pc (h.1 i).1 s := by
  have := fr_29.ineq96 (by norm_num) hp hper hm i
  norm_num at this ⊢; exact this

end DZ
end Kol
