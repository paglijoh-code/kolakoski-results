/-
dekking-zero-one, §3 (iii), (iv) and Lemma 4.1: ranks along histories.
-/
import KolakoskiCore.DZHist

/-!
* `lift_or`, `lift_both`: Lemma 3.1 (iv).
* `no_two_free`: Lemma 3.1 (iii): over a subshift of finite two-return rank there are no two
  consecutive free steps.
* `tiles_of_rank`: Lemma 0.5 for histories.
* `MinLaw.ae_rank_lt`: Lemma 4.1: unless the law is `δ_X`, almost every subshift has finite rank.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-- `r(Y) < ∞`. -/
def FinRank (Y : Set (ℤ → Bool)) : Prop := ∃ s, ∀ V ∈ Lg Y, ¬ InB s V

/-! ### Lifts inside a history (Lemma 3.1 (iv)) -/

lemma lf_eq_hd {x : ℤ → Bool} (hx : x ∈ Xs) : hd x = lf (hd x 0) (DD x) := by
  have h : hd x ∈ Q (hd x 0) := ⟨zsh_mem_Xs hx _, isRS_hd (noTri_of_mem_Xs hx), rfl⟩
  exact lift_unique h (lf_mem (DD_mem_Xs hx) _) (Dz_lf (DD_mem_Xs hx) _).symm

/-- At every step at least one of the two first-child lifts of a point is in the next level. -/
lemma lift_or (Y : Sh B) {z : ℤ → Bool} (hz : z ∈ (T Y).1) : ∃ c, lf c z ∈ Y.1 := by
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨hd x 0, ?_⟩
  rw [← lf_eq_hd (B.sub (Y.2.sub hx))]
  exact (inv_all Y.2.inv _ _).2 hx

/-- At a free step both lifts are. -/
lemma lift_both {Y : Sh B} (hY : Sym Y.1) {z : ℤ → Bool} (hz : z ∈ (T Y).1) (c : Bool) :
    lf c z ∈ Y.1 := by
  obtain ⟨c', h⟩ := lift_or Y hz
  rcases Bool.eq_or_eq_not c c' with rfl | rfl
  · exact h
  · have hzX := B.sub ((T Y).2.sub hz)
    have h1 := lf_mem hzX c'
    have h2 : cpl (lf c' z) ∈ Q (!c') := by
      refine ⟨B.sub (Y.2.sub (hY _ h)), ?_, by simp [cpl, h1.2.2]⟩
      have := h1.2.1
      simpa [IsRS, cpl] using this
    have h3 : lf (!c') z = cpl (lf c' z) :=
      lift_unique (lf_mem hzX _) h2 (by rw [Dz_lf hzX, Dz_cpl, Dz_lf hzX])
    rw [h3]; exact hY _ h

/-! ### Two consecutive free steps (Lemma 3.1 (iii)) -/

lemma cw_Fr (c : Bool) (v : List Bool) : cw (Fr c v) = Fr (!c) v := by
  have : (E c v).map (!·) = E (!c) v := (E_not c v).symm
  simp [cw, Fr, Fx, this]

/-- At a free step both framed expansions of a word are present. -/
lemma Fr_mem_of_sym {Y : Sh B} (hY : Sym Y.1) {v : List Bool} (hv : v ∈ Lg (T Y).1) (c : Bool) :
    Fr c v ∈ Lg Y.1 := by
  obtain ⟨c', h⟩ := mem_Lg_T.1 hv
  rcases Bool.eq_or_eq_not c c' with rfl | rfl
  · exact h
  · rw [← cw_Fr]; exact sym_iff.1 hY _ h

/-- The return vector between two sites of a derivative, from run starts. -/
lemma dv_wd {q : ℤ → Bool} (hN : NoTri q) (h0 : IsRS q 0) (m : ℤ) (n : ℕ) :
    (dv (wd (Dz q) m n)).1 = ((rs q (m + n)).bodd ^^ (rs q m).bodd) ∧
    ((dv (wd (Dz q) m n)).1 ^^ (dv (wd (Dz q) m n)).2) = n.bodd := by
  constructor
  · induction n with
    | zero => simp [dv]
    | succ n ih =>
      have e : (rs q (m + (n + 1 : ℕ))).bodd = ((rs q (m + n)).bodd ^^ !(Dz q (m + n))) := by
        rw [show m + ((n + 1 : ℕ) : ℤ) = m + n + 1 by push_cast; ring, rs_succ_eq hN h0,
          Int.bodd_add]
        cases Dz q (m + n)
        · simp [val]
        · cases (rs q (m + n)).bodd <;> rfl
      rw [e, wd_succ]
      simp only [dv, count_append, Nat.bodd_add] at ih ⊢
      rw [ih]
      cases Dz q (m + n) <;> cases (rs q (m + n)).bodd <;> cases (rs q m).bodd <;> simp
  · rw [dv, ← Nat.bodd_add, ← length_count, length_wd]

/-- **Lemma 3.1 (iii)**: if the rank of `Δ²Y` is finite and `Y` is language-transitive, `Y` and
`ΔY` are not both complement-invariant. -/
theorem no_two_free {Y : Sh B} (hD : OM.Directed Y.1) (h2 : Sym Y.1) (h1 : Sym (T Y).1)
    (hr : FinRank (T (T Y)).1) : False := by
  classical
  have hsub : (T (T Y)).1 ⊆ Xs := (T (T Y)).2.sub.trans B.sub
  -- a word of maximal rank
  obtain ⟨U, s, hU, hUs, hmax⟩ : ∃ U s, U ∈ Lg (T (T Y)).1 ∧ InB s U ∧
      ∀ V ∈ Lg (T (T Y)).1, ¬ InB (s + 1) V := by
    have h0 : ∃ V ∈ Lg (T (T Y)).1, InB 0 V := by
      obtain ⟨x, hx⟩ := (T (T Y)).2.ne
      have hT := noTri_of_mem_Xs (hsub hx) 0
      refine ⟨wd x 0 3, wd_mem_Lg hx 0 3, ?_⟩
      have e : wd x 0 3 = [x 0, x 1, x 2] := by simp [wd, List.ofFn_succ]
      rw [e, InB]
      norm_num at hT
      revert hT
      cases x 0 <;> cases x 1 <;> cases x 2 <;> simp
    have hs := Nat.find_spec hr
    have hs0 : Nat.find hr ≠ 0 := fun h => by
      obtain ⟨V, hV, hV0⟩ := h0
      rw [h] at hs; exact hs V hV hV0
    obtain ⟨s, he⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    have := Nat.find_min hr (show s < Nat.find hr by omega)
    push Not at this
    obtain ⟨U, hU, hUs⟩ := this
    exact ⟨U, s, hU, hUs, fun V hV => by have := hs V hV; rwa [he] at this⟩
  -- the four lifts in one point
  have h4 : ∀ c d, Fr d (Fr c U) ∈ Lg Y.1 := fun c d =>
    Fr_mem_of_sym h2 (Fr_mem_of_sym h1 hU c) d
  obtain ⟨V₁, hV₁, a1, a2⟩ := hD _ (h4 false false) _ (h4 true false)
  obtain ⟨V, hV, a3, a4⟩ := hD _ hV₁ _ (h4 false true)
  obtain ⟨x, hx, hxV⟩ := (Lg_iff_zero Y.2.inv).1 hV
  have hocc : ∀ w, w <:+: V → ∃ a : ℤ, wd x a w.length = w := by
    rintro w ⟨A, C, rfl⟩
    refine ⟨A.length, ?_⟩
    rw [length_append, length_append, wd_add, wd_add, zero_add] at hxV
    exact (append_inj (append_inj hxV (by simp)).1 (by simp)).2
  -- coordinates
  have hN := Y.2.noTri x hx
  set y := hd x
  have hNy : NoTri y := noTri_hd hN
  have hy0 : IsRS y 0 := isRS_hd hN
  have hpT : Dz y ∈ (T Y).1 := ⟨x, hx, rfl⟩
  have hNp := (T Y).2.noTri _ hpT
  set q := hd (Dz y)
  have hNq : NoTri q := noTri_hd hNp
  have hq0 : IsRS q 0 := isRS_hd hNp
  have hz : Dz q ∈ (T (T Y)).1 := ⟨Dz y, hpT, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, q = zsh σ (Dz y) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, y = zsh ρ x := ⟨_, rfl⟩
  have key : ∀ c d, (∃ a : ℤ, wd x a (Fr d (Fr c U)).length = Fr d (Fr c U)) →
      ∃ m : ℤ, wd (Dz q) m U.length = U ∧ m.bodd = (c ^^ q 0) ∧
        (rs q m).bodd = (d ^^ (!(y 0) ^^ σ.bodd)) := by
    rintro c d ⟨a, ha⟩
    have ha' : wd y (a - ρ) (Fr d (Fr c U)).length = Fr d (Fr c U) := by
      rw [hρ, wd_zsh, sub_add_cancel]; exact ha
    rw [wd_Fr_iff hNy] at ha'
    obtain ⟨b1, b2, b3⟩ := ha'
    obtain ⟨k, hk⟩ := exists_rs_eq hNy hy0 (m := a - ρ + 1) (by simpa using isRS_zsh.1 b1)
    rw [hk, Dz_shift hNy hy0] at b3
    rw [hk, letter_rsZ hNy hy0] at b2
    rw [wd_zsh, zero_add] at b3
    rw [wd_Fr_iff hNp] at b3
    obtain ⟨e1, e2, e3⟩ := b3
    have e4 : zsh (k + 1) (Dz y) = zsh (k + 1 - σ) q := by
      rw [hσ, zsh_zsh]; congr 1; ring
    have e5 : IsRS q (k + 1 - σ) := by rw [e4] at e1; simpa using isRS_zsh.1 e1
    obtain ⟨m, hm⟩ := exists_rs_eq hNq hq0 e5
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [e4, hm, Dz_shift hNq hq0, wd_zsh, zero_add] at e3; exact e3
    · have : q (rs q m) = c := by
        rw [← hm, ← e2, hσ, zsh_apply, sub_add_cancel]
      rw [letter_rsZ hNq hq0] at this
      rw [← this]; cases q 0 <;> cases m.bodd <;> rfl
    · rw [← hm, sub_eq_add_neg, Int.bodd_add, Int.bodd_neg, Int.bodd_add, ← b2]
      cases y 0 <;> cases k.bodd <;> cases σ.bodd <;> rfl
  obtain ⟨m₀, u0, v0, w0⟩ := key _ _ (hocc _ (a1.trans a3))
  obtain ⟨m₁, u1, v1, w1⟩ := key _ _ (hocc _ (a2.trans a3))
  obtain ⟨m₂, u2, v2, w2⟩ := key _ _ (hocc _ a4)
  -- the return vectors
  have hret : ∀ m m' : ℤ, wd (Dz q) m U.length = U → wd (Dz q) m' U.length = U →
      ((rs q m).bodd ^^ (rs q m').bodd, ((rs q m).bodd ^^ (rs q m').bodd) ^^ (m.bodd ^^ m'.bodd)) ∈
        Ret (T (T Y)).1 U := by
    have key : ∀ m m' : ℤ, m ≤ m' → wd (Dz q) m U.length = U → wd (Dz q) m' U.length = U →
        ((rs q m).bodd ^^ (rs q m').bodd, ((rs q m).bodd ^^ (rs q m').bodd) ^^
          (m.bodd ^^ m'.bodd)) ∈ Ret (T (T Y)).1 U := by
      intro m m' hmm h h'
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmm)
      obtain rfl : m' = m + n := by omega
      refine ⟨Dz q, hz, m, n, h, h', ?_⟩
      obtain ⟨d1, d2⟩ := dv_wd hNq hq0 m n
      have e : (m + (n : ℤ)).bodd = (m.bodd ^^ n.bodd) := by simp [Int.bodd_add]
      rw [e, Prod.ext_iff]
      revert d1 d2
      generalize dv (wd (Dz q) m n) = D
      obtain ⟨D1, D2⟩ := D
      cases (rs q (m + n)).bodd <;> cases (rs q m).bodd <;> cases n.bodd <;> cases m.bodd <;>
        cases D1 <;> cases D2 <;> simp
    intro m m' h h'
    rcases le_total m m' with hmm | hmm
    · exact key m m' hmm h h'
    · have := key m' m hmm h' h
      rwa [Bool.xor_comm (rs q m').bodd, Bool.xor_comm m'.bodd] at this
  have hZ : OM.Directed (T (T Y)).1 := by
    have hT : ∀ Y : Sh B, OM.Directed Y.1 → OM.Directed (T Y).1 := by
      intro Y hD u hu v hv
      obtain ⟨c, hc⟩ := mem_Lg_T.1 hu
      obtain ⟨d, hd⟩ := mem_Lg_T.1 hv
      obtain ⟨V, ⟨x, hx, a, hV⟩, hu', hv'⟩ := hD _ hc _ hd
      obtain ⟨x₀, hx₀, hV₀⟩ := (Lg_iff_zero Y.2.inv).1 ⟨x, hx, a, hV⟩
      have hO : ∀ w c, Fr c w <:+: V → ∃ b : ℤ, wd (DD x₀) b w.length = w := by
        intro w c hw
        have hxZ := Y.2.sub hx₀
        have : w ∈ Lg (T (Ob ⟨x₀, hxZ⟩)).1 :=
          mem_Lg_T.2 ⟨c, Lg_infix hw (mem_Lg_Ob.2 ⟨0, hV₀⟩)⟩
        rw [← Ob_DZ1] at this
        exact mem_Lg_Ob.1 this
      obtain ⟨b, hb⟩ := hO u c hu'
      obtain ⟨b', hb'⟩ := hO v d hv'
      exact directed_aux (show DD x₀ ∈ (T Y).1 from ⟨x₀, hx₀, rfl⟩) hb hb'
    exact hT _ (hT _ hD)
  refine dependent_returns hZ hUs hmax (hret m₀ m₁ u0 u1) (hret m₀ m₂ u0 u2) ?_
  rw [v0, v1, v2, w0, w1, w2, indep]
  generalize q 0 = A; generalize (!(y 0) ^^ σ.bodd) = C
  revert A C; decide

/-! ### Lemma 4.1 -/

/-- The set of subshifts containing all tile words of height `h`. -/
def Tl (B : Base) (h : ℕ) : Set (Sh B) := {Y | ∀ c (s : List Bool), s.length = h → W c s ∈ Lg Y.1}

lemma E_mem_of_T {Y : Sh B} {v : List Bool} (hv : v ∈ Lg (T Y).1) : ∃ t, E t v ∈ Lg Y.1 := by
  obtain ⟨c, hc⟩ := mem_Lg_T.1 hv
  exact ⟨c, Lg_infix ⟨[!c], [c ^^ v.length.bodd], by simp [Fr, Fx]⟩ hc⟩

/-- **Lemma 0.5** (key forcing) for a history: a word of rank `≥ 2^h − 1` at level `i` puts every
tile word of height `h` in level `i + h`. -/
theorem tiles_of_rank (h : Hi B) {i n : ℕ} {V : List Bool} (hV : V ∈ Lg (h.1 i).1)
    (hr : InB (2 ^ n - 1) V) : h.1 (i + n) ∈ Tl B n := by
  have lift : ∀ n, ∃ t : List Bool, t.length = n ∧ Wf V t ∈ Lg (h.1 (i + n)).1 := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl, hV⟩
    | succ n ih =>
      obtain ⟨t, ht, hW⟩ := ih
      rw [← h.2] at hW
      obtain ⟨b, hb⟩ := E_mem_of_T hW
      exact ⟨t ++ [b], by simp [ht], by rw [Wf_snoc]; exact hb⟩
  intro c s hs
  obtain ⟨t, ht, hW⟩ := lift n
  let z : Ph n := ⟨s, hs⟩
  have h0 := card_miss_le c z hr
  rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at h0
  have h1 : (⟨t, ht⟩ : Ph n) ∉ miss n c z V := h0 ▸ Finset.notMem_empty _
  obtain ⟨p, hp, hz⟩ : ∃ p, V[p]? = some c ∧ gw n (V.take p) ⟨t, ht⟩ = z := by
    by_contra hcon
    push Not at hcon
    exact h1 (OM.mem_miss.2 hcon)
  have hz' : Bf (V.take p) t = s := congrArg Subtype.val hz
  obtain ⟨hpl, hpc⟩ := List.getElem?_eq_some_iff.1 hp
  have e : V = V.take p ++ ([c] ++ V.drop (p + 1)) := by
    conv_lhs => rw [← take_append_drop p V, drop_eq_getElem_cons hpl, hpc]
    rfl
  rw [e, Wf_append, Wf_append, hz'] at hW
  exact Lg_infix ⟨_, _, by rw [append_assoc]; rfl⟩ hW

lemma measurableSet_Tl (n : ℕ) : MeasurableSet (Tl B n) := by
  have : Tl B n = ⋂ c, ⋂ s : List Bool, ⋂ _ : s.length = n, {Y | W c s ∈ Lg Y.1} := by
    ext; simp [Tl]
  rw [this]
  exact .iInter fun c => .iInter fun s => .iInter fun _ => (isClopen_occ _).isOpen.measurableSet

lemma measurableSet_finRank : MeasurableSet {Y : Sh B | FinRank Y.1} := by
  have : {Y : Sh B | FinRank Y.1} = ⋃ s, ⋂ V, ⋂ _ : InB s V, {Y | V ∈ Lg Y.1}ᶜ := by
    ext Y; simp only [FinRank, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff]
    exact ⟨fun ⟨s, h⟩ => ⟨s, fun V hV hL => h V hL hV⟩, fun ⟨s, h⟩ => ⟨s, fun V hL hV => h V hV hL⟩⟩
  rw [this]
  exact .iUnion fun s => .iInter fun V => .iInter fun _ =>
    (isClopen_occ _).isOpen.measurableSet.compl

/-- A subshift with all tile words of infinitely many heights is `X`. -/
lemma eq_Xs_of_tiles {Y : Sh B} (h : ∀ n, ∃ m ≥ n, Y ∈ Tl B m) : Y.1 = Xs := by
  refine subset_antisymm (Y.2.sub.trans B.sub) fun x hx => ?_
  refine mem_of_words Y.2.closed Y.2.inv fun n => ?_
  obtain ⟨h₀, H⟩ := in_tile_two (hx (-n) (2 * n))
  obtain ⟨m, hm, hY⟩ := h h₀
  obtain ⟨ts, hts, hw⟩ := H m hm
  exact Lg_infix hw (hY true ts hts)

lemma measurableSet_eqXs : MeasurableSet {Y : Sh B | Y.1 = Xs} := by
  have : {Y : Sh B | Y.1 = Xs}.Subsingleton := fun Y hY Y' hY' => Subtype.ext (hY.trans hY'.symm)
  exact this.measurableSet

/-- An ergodic history law is concentrated on `Y₀ = X` or gives it probability zero. -/
lemma MinLaw.zero_one {μ : Measure (Hi B)} (hμ : MinLaw μ) :
    (∀ᵐ h ∂μ, (h.1 0).1 ≠ Xs) ∨ ∀ᵐ h ∂μ, (h.1 0).1 = Xs := by
  have := hμ.prob
  have hm : MeasurableSet {h : Hi B | (h.1 0).1 = Xs} := measurable_ev 0 measurableSet_eqXs
  have hs : sg ⁻¹' {h : Hi B | (h.1 0).1 = Xs} ⊆ {h | (h.1 0).1 = Xs} := by
    intro h hh
    change (h.1 1).1 = Xs at hh
    change (h.1 0).1 = Xs
    rw [← h.2 0]
    change DD '' (h.1 1).1 = Xs
    rw [hh, DD_Xs]
  rcases hμ.erg.ae_empty_or_univ_of_preimage_ae_le' hm.nullMeasurableSet
    hs.eventuallySubset (measure_ne_top _ _) with h | h
  · exact .inl ((eventuallyEqSet_empty.1 h).mono fun _ h => h)
  · exact .inr (eventuallyEqSet_univ.1 h)

/-- **Lemma 4.1.** If the full hull has probability zero, ranks are almost surely finite (at every
level). -/
theorem MinLaw.ae_rank_lt {μ : Measure (Hi B)} (hμ : MinLaw μ) (hX : ∀ᵐ h ∂μ, (h.1 0).1 ≠ Xs) :
    ∀ᵐ h ∂μ, ∀ i, FinRank (h.1 i).1 := by
  have := hμ.prob
  refine hμ.ae_level measurableSet_finRank ?_
  -- `P(r = ∞) ≤ P(Tl n)` for every `n`
  have h1 : ∀ n, μ {h | ¬ FinRank (h.1 0).1} ≤ μ {h | ev 0 h ∈ Tl B n} := by
    intro n
    rw [← hμ.preim (measurableSet_Tl n) n]
    refine measure_mono fun h hh => ?_
    simp only [FinRank, Set.mem_ofPred_eq, not_exists] at hh
    have := hh (2 ^ n - 1); push Not at this
    obtain ⟨V, hV, hr⟩ := this
    have := tiles_of_rank h hV hr
    rwa [zero_add] at this
  let A : ℕ → Set (Hi B) := fun n => ⋃ m, ⋃ _ : m ≥ n, {h | ev 0 h ∈ Tl B m}
  have hA : Antitone A := fun n n' hn h hh => by
    simp only [A, Set.mem_iUnion] at hh ⊢
    obtain ⟨m, hm, h⟩ := hh; exact ⟨m, hn.trans hm, h⟩
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    .iUnion fun m => .iUnion fun _ => measurable_ev 0 (measurableSet_Tl m)
  have h2 := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hAm n).nullMeasurableSet) hA
    ⟨0, measure_ne_top _ _⟩
  have h3 : μ (⋂ n, A n) = 0 := by
    refine measure_mono_null (t := {h | ¬ (h.1 0).1 ≠ Xs}) (fun h hh => ?_) (ae_iff.1 hX)
    simp only [A, Set.mem_iInter, Set.mem_iUnion] at hh
    exact not_not.2 (eq_Xs_of_tiles fun n => by
      obtain ⟨m, hm, h⟩ := hh n; exact ⟨m, hm, h⟩)
  rw [h3] at h2
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' h2 fun n => (h1 n).trans (measure_mono ?_)) bot_le
  exact fun h hh => Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨le_rfl, hh⟩⟩

/-- **Lemma 3.1 (iii)** along a history: of two consecutive levels, one is not symmetric. -/
theorem MinLaw.ae_no_two_free {μ : Measure (Hi B)} (hμ : MinLaw μ)
    (hR : ∀ᵐ h ∂μ, ∀ i, FinRank (h.1 i).1) :
    ∀ᵐ h ∂μ, ∀ i, ¬ (Sym (h.1 (i + 1)).1 ∧ Sym (h.1 (i + 2)).1) := by
  filter_upwards [hR, hμ.ae_directed] with h h1 h2 i ⟨s1, s2⟩
  have e1 : T (h.1 (i + 2)) = h.1 (i + 1) := h.2 (i + 1)
  have e0 : T (T (h.1 (i + 2))) = h.1 i := by rw [e1, h.2]
  exact no_two_free (h2 (i + 2)) s2 (e1 ▸ s1) (e0 ▸ h1 i)

end DZ
end Kol
