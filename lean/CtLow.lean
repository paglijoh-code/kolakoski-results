import CtBase

/-!
# The contact set: least lengths, compactness, and the returns

Public note: `results/returns/contact-set`, Lemma 1.2, Lemmas 2.2 and 2.3, Corollary 2.4, the
hand-proved part of Proposition 5.2, and Remark 6.7.
-/

namespace Kol
namespace Ct
open List DZ DZ.Ray Filter Topology
open scoped ENNReal NNReal

lemma qa_three : 3 * qa = 2 := by
  rw [qa]; norm_cast; ext; push_cast; norm_num
lemma qa_ne_zero : qa ≠ 0 := by rw [qa]; norm_num
lemma qa_ne_top : qa ≠ ∞ := ENNReal.coe_ne_top
lemma qa_le_one : qa ≤ 1 := by
  rw [qa]; norm_cast; rw [← NNReal.coe_le_coe]; push_cast; norm_num

/-- `Z_n = (2/3)^n L_n`. -/
noncomputable def Zn (n : ℕ) (s : Bool) (v : R) : ℝ≥0∞ := qa^n * (Ln n s v : ℝ≥0∞)

/-- `m_n`, the least `L_n(2, v)`. -/
noncomputable def mm (n : ℕ) : ℕ := sInf (Set.range fun v : R => Ln n true v)

/-- `c_n = (2/3)^n m_n`. -/
noncomputable def cn (n : ℕ) : ℝ≥0∞ := qa^n * (mm n : ℝ≥0∞)

/-- `c_* = inf c_n`. -/
noncomputable def cs : ℝ≥0∞ := ⨅ n, cn n

lemma mm_le (n : ℕ) (v : R) : mm n ≤ Ln n true v := Nat.sInf_le ⟨v, rfl⟩
lemma mm_mem (n : ℕ) : ∃ v : R, Ln n true v = mm n :=
  Nat.sInf_mem (Set.range_nonempty fun v : R => Ln n true v)
lemma mm_pos (n : ℕ) : 0 < mm n := by obtain ⟨v, h⟩ := mm_mem n; rw [← h]; exact Ln_pos _ _ _

lemma cn_le (n : ℕ) (v : R) : cn n ≤ Zn n true v :=
  mul_le_mul' le_rfl (Nat.cast_le.2 (mm_le n v))
lemma cn_ne_zero (n : ℕ) : cn n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ qa_ne_zero) (Nat.cast_ne_zero.2 (mm_pos n).ne')
lemma cn_ne_top (n : ℕ) : cn n ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top qa_ne_top) (ENNReal.natCast_ne_top _)

lemma Zn_zero (s : Bool) (v : R) : Zn 0 s v = 1 := by simp [Zn, Ln_zero]

lemma Zn_succ (n : ℕ) : Zn (n+1) = Tc qa (Zn n) := by
  funext s v
  rw [Zn, Ln_succ, Tc, Zn, Zn, pow_succ]
  cases s
  · simp only [Bool.false_eq_true, ite_false, add_zero]; ring
  · simp only [ite_true, Nat.cast_add]; ring

lemma Zn_iter (n : ℕ) (s : Bool) (v : R) : (Tc qa)^[n] (fun _ _ => 1) s v = Zn n s v :=
  iter_one qa n s v

/-- The two choices of the last letter have lengths that add up to `3 L_n`. -/
lemma mm_step (n : ℕ) : 2 * mm (n+2) ≤ 3 * mm (n+1) := by
  obtain ⟨v, h⟩ := mm_mem (n+1)
  have h1 := LL_flp n v
  have h2 := mm_le (n+2) v
  have h3 := mm_le (n+2) (flp n v)
  rw [Ln_LL] at h h2 h3
  omega

/-- **Lemma 1.2(a)**: `c_{n+1} ≤ c_n` for `n ≥ 1`. -/
theorem cn_step (n : ℕ) : cn (n+2) ≤ cn (n+1) := by
  have h : (2 * mm (n+2) : ℝ≥0∞) ≤ 3 * mm (n+1) := by exact_mod_cast mm_step n
  rw [← qa_three, mul_assoc] at h
  have h' := (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h
  calc cn (n+2) = qa^(n+1) * (qa * mm (n+2)) := by rw [cn]; ring
    _ ≤ _ := mul_le_mul' le_rfl h'

lemma cn_anti {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : cn n ≤ cn m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact (cn_step n).trans ih

lemma mm_zero : mm 0 = 1 := by obtain ⟨v, h⟩ := mm_mem 0; rw [← h, Ln_zero]
lemma mm_one : mm 1 = 2 := by obtain ⟨v, h⟩ := mm_mem 1; rw [← h, Ln_LL, LL_one]
lemma mm_two : mm 2 = 2 := by
  have h : ∀ v : R, 2 ≤ Ln 2 true v := fun v => by
    have h1 : Ln 2 true v = (W true (Ray.pre 2 v)).length := rfl
    rw [h1, pre_cons, pre_cons]
    change 2 ≤ (W true [v 0, tl v 0]).length
    generalize v 0 = a; generalize tl v 0 = b
    revert a b; decide
  have h2 : Ln 2 true (fun _ => false) = 2 := by
    change (W true (Ray.pre 2 _)).length = 2
    rw [pre_cons, pre_cons]; rfl
  obtain ⟨v, e⟩ := mm_mem 2
  exact le_antisymm (h2 ▸ mm_le 2 _) (e ▸ h v)

/-- **Lemma 1.2(a)**: `c_0 = 1`, `c_1 = 4/3`, `c_2 = 8/9`. -/
theorem cn_values : cn 0 = 1 ∧ cn 1 = ((4/3 : ℝ≥0) : ℝ≥0∞) ∧ cn 2 = ((8/9 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨by simp [cn, mm_zero], ?_, ?_⟩
  · rw [cn, mm_one, qa]; norm_cast; ext; push_cast; norm_num
  · rw [cn, mm_two, qa]; norm_cast; ext; push_cast; norm_num

lemma cn_two_le : cn 2 ≤ 1 := by
  rw [cn_values.2.2]; norm_cast; rw [← NNReal.coe_le_coe]; push_cast; norm_num

/-- **Lemma 1.2(a)**: `c_* = lim c_n`. -/
theorem cn_tendsto : Tendsto cn atTop (𝓝 cs) := by
  have h : Antitone fun n => cn (n+1) := fun m n e => cn_anti (by omega) (by omega)
  have h1 := tendsto_atTop_iInf h
  have h2 : (⨅ n, cn (n+1)) = cs := by
    refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun n => iInf_le _ _)
    rcases n with _ | n
    · exact (iInf_le (fun n => cn (n+1)) 1).trans (cn_two_le.trans cn_values.1.ge)
    · exact iInf_le (fun n => cn (n+1)) n
  rw [h2] at h1
  exact (tendsto_add_atTop_iff_nat 1).1 h1

/-- An antitone version of `c_n`. -/
noncomputable def en (n : ℕ) : ℝ≥0∞ := if n = 1 then 1 else cn n

lemma en_step (n : ℕ) : en (n+1) ≤ en n := by
  rcases n with _ | _ | n
  · simp [en, cn_values.1]
  · simpa [en] using cn_two_le
  · simpa [en] using cn_step (n+1)

lemma en_le_cn (n : ℕ) : en n ≤ cn n := by
  rw [en]; split_ifs with h
  · subst h; rw [cn_values.2.1]; norm_cast; rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · exact le_rfl

lemma en_lh (h : ℕ) : ∀ (n : ℕ) (s : Bool) (v : R), h ≤ n → en n * lh qa h s v ≤ Zn n s v := by
  have root : ∀ (n : ℕ) (s : Bool) (v : R), en n * Ib s v ≤ Zn n s v := fun n s v => by
    cases s
    · simp [Ib]
    · simpa [Ib] using (en_le_cn n).trans (cn_le n v)
  induction h with
  | zero => intro n s v _; exact root n s v
  | succ h ih =>
    intro n s v hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    change en (n+1) * max _ _ ≤ _
    rw [mul_max]
    refine max_le (root _ _ _) ?_
    refine (mul_le_mul' (en_step n) le_rfl).trans ?_
    rw [Zn_succ]
    calc en n * Tc qa (lh qa h) s v = Tc qa (fun s v => en n * lh qa h s v) s v := by
          unfold Tc; split_ifs <;> ring
      _ ≤ _ := Tc_mono le_rfl (fun s v => ih n s v (by omega)) s v

/-- **Lemma 1.2(b)**: `Z_n(t) ≥ c_n l_h(t)` for `n ≥ max(2, h)`. -/
theorem two_b {n h : ℕ} (hn : 2 ≤ n) (hh : h ≤ n) (s : Bool) (v : R) :
    cn n * lh qa h s v ≤ Zn n s v := by
  have := en_lh h n s v hh
  rwa [en, ite_eq_right (by omega)] at this

/-! ### Topology -/

lemma lh_loc (c : ℝ≥0∞) (h : ℕ) (s : Bool) : IsLocallyConstant fun v => lh c h s v := by
  rw [IsLocallyConstant.iff_exists_open]
  intro v
  refine ⟨Cy h v, ?_, Agr.rfl', fun w hw => lh_congr c h hw⟩
  rw [Cy_eq]
  have : SymbolicDynamics.OneSided.wordCylinder (fun i : Fin h => v i) =
      ⋂ i : Fin h, (fun w : R => w i) ⁻¹' {v i} := by
    rw [← Cy_eq]; ext w
    simp only [mem_Cy, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun e i => e i i.2, fun e i hi => e ⟨i, hi⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply _)

lemma lh_cont (c : ℝ≥0∞) (h : ℕ) (s : Bool) : Continuous fun v => lh c h s v :=
  (lh_loc c h s).continuous

/-- **Lemma 1.2(c)**: `l` is lower semicontinuous. -/
theorem ll_lsc (c : ℝ≥0∞) (s : Bool) : LowerSemicontinuous fun v => ll c s v :=
  lowerSemicontinuous_iSup fun h => (lh_cont c h s).lowerSemicontinuous

lemma le_one_iff (c : ℝ≥0∞) (v : R) : ll c true v = 1 ↔ ∀ h, lh c h true v ≤ 1 :=
  ⟨fun e h => e ▸ lh_le_ll c h _ _, fun e => le_antisymm (iSup_le e) (one_le_ll c v)⟩

lemma closed_level (c : ℝ≥0∞) : IsClosed {v : R | ll c true v = 1} := by
  have : {v : R | ll c true v = 1} = ⋂ h, (fun v => lh c h true v) ⁻¹' Set.Iic 1 := by
    ext v
    simp only [Set.mem_ofPred_eq, le_one_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  rw [this]
  exact isClosed_iInter fun h => isClosed_Iic.preimage (lh_cont c h true)

/-- **Lemma 1.2(d)**: the contact set is closed. -/
theorem con_closed : IsClosed Con := closed_level qa

lemma min_lh {n h : ℕ} (hn : 2 ≤ n) (hh : h ≤ n) {v : R} (hv : Ln n true v = mm n) :
    lh qa h true v ≤ 1 := by
  have h1 := two_b hn hh true v
  rw [Zn, hv] at h1
  change cn n * _ ≤ cn n at h1
  nth_rw 2 [← mul_one (cn n)] at h1
  exact (ENNReal.mul_le_mul_iff_right (cn_ne_zero n) (cn_ne_top n)).1 h1

/-- **Lemma 1.2(d)**: every limit point of rays that minimise the length is a contact. -/
theorem two_d {v : ℕ → R} (hv : ∀ n, Ln n true (v n) = mm n) {w : R}
    (hw : MapClusterPt w atTop v) : w ∈ Con := by
  refine (le_one_iff _ _).2 fun h => ?_
  have h1 : IsClosed ((fun v => lh qa h true v) ⁻¹' Set.Iic 1) :=
    isClosed_Iic.preimage (lh_cont qa h true)
  refine h1.mem_of_mapClusterPt hw ?_
  filter_upwards [eventually_ge_atTop (max 2 h)] with n hn
  exact min_lh ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) (hv n)

/-- **Lemma 1.2(d)**: there is a contact. -/
theorem con_nonempty : Con.Nonempty := by
  choose v hv using mm_mem
  obtain ⟨w, hw⟩ := exists_clusterPt_of_compactSpace (map v atTop)
  exact ⟨w, two_d hv hw⟩

/-- **Lemma 1.2(e)**. -/
theorem two_e {V : Set R} (hV : IsClosed V) {b : ℝ≥0∞} (hb : ∀ v ∈ V, b ≤ ll qa true v) :
    b ≤ liminf (fun n => ⨅ v ∈ V, Zn n true v / cn n) atTop := by
  refine le_of_forall_lt fun b' hb' => ?_
  obtain ⟨b'', h1, h2⟩ := exists_between hb'
  have hop : ∀ h, IsOpen {v : R | b'' < lh qa h true v} := fun h =>
    isOpen_Ioi.preimage (lh_cont qa h true)
  have hcov : V ⊆ ⋃ h, {v : R | b'' < lh qa h true v} := fun v hv =>
    Set.mem_iUnion.2 (lt_iSup_iff.1 (h2.trans_le (hb v hv)))
  have hdir : Directed (· ⊆ ·) fun h => {v : R | b'' < lh qa h true v} :=
    Monotone.directed_le fun i j hij v (hv : b'' < _) => hv.trans_le (lh_mono qa true v hij)
  obtain ⟨h, hh⟩ := hV.isCompact.elim_directed_cover _ hop hcov hdir
  refine h1.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_ge_atTop (max 2 h)] with n hn
  refine le_iInf₂ fun v hv => ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (cn_ne_zero n)) (Or.inl (cn_ne_top n)), mul_comm]
  exact (mul_le_mul' le_rfl (hh hv).le).trans
    (two_b ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) true v)

/-- **Remark 6.7**: a closed set of rays on which the least length is asymptotically minimal
contains a contact. -/
theorem existence {V : Set R} (hV : IsClosed V) (hne : V.Nonempty)
    (h : liminf (fun n => ⨅ v ∈ V, Zn n true v / cn n) atTop = 1) : (V ∩ Con).Nonempty := by
  obtain ⟨v, hv, hm⟩ := (ll_lsc qa true).lowerSemicontinuousOn V |>.exists_isMinOn hne hV.isCompact
  have h1 := two_e hV (b := ll qa true v) fun w hw => hm hw
  rw [h] at h1
  exact ⟨v, hv, le_antisymm h1 (one_le_ll _ _)⟩

/-- **Lemma 1.2(f)** for the lengths. -/
theorem Ln_rho (n : ℕ) (v : R) : Ln n true (rho v) = Ln n true v := by
  rw [Ln_LL, Ln_LL, LL_rho]

/-- **Proposition 5.2** (the part that needs no computation): reflection maps the contact set to
itself without fixed points, so the number of contacts is even and at least 2, or infinite. -/
theorem five_two : (∀ v, rho v ∈ Con ↔ v ∈ Con) ∧ (∀ v : R, rho v ≠ v) ∧
    (Con.Infinite ∨ Even Con.ncard ∧ 2 ≤ Con.ncard) := by
  refine ⟨fun v => rho_contact, rho_ne, ?_⟩
  by_cases hf : Con.Finite
  · right
    have hA : (Con ∩ {v | v 1 = false}).ncard = (Con \ {v | v 1 = false}).ncard := by
      have : Con \ {v | v 1 = false} = rho '' (Con ∩ {v | v 1 = false}) := by
        ext v
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨rho v, ⟨rho_contact.2 h1, ?_⟩, rho_rho v⟩
          have h2' : ¬ v 1 = false := h2
          change rho v 1 = false
          rw [rho_one]; simpa using h2'
        · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
          have h2' : w 1 = false := h2
          refine ⟨rho_contact.2 h1, ?_⟩
          change ¬ rho w 1 = false
          rw [rho_one, h2']; decide
      rw [this, Set.ncard_image_of_injective _ fun a b e => by rw [← rho_rho a, e, rho_rho]]
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard Con {v | v 1 = false} hf
    have h3 := (Set.ncard_pos hf).2 con_nonempty
    rw [← hA] at h2
    exact ⟨⟨_, h2.symm⟩, by omega⟩
  · exact Or.inl hf

/-! ### The returns -/

/-- `112u`. -/
def pu (u : R) : R := cons false (cons false (cons true u))

/-- The return `Φ(v) = ρ(1 g(u))` of `v = 112u`. -/
def Phi (v : R) : R := rho (cons false (Ray.g true (tl^[3] v)))

lemma tl_pu (u : R) : tl^[3] (pu u) = u := rfl

lemma cons_congr {n : ℕ} {a : Bool} {u v : R} : Agr (n+1) (cons a u) (cons a v) ↔ Agr n u v := by
  rw [agr_succ]; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

lemma tl_g_pu (u : R) : Ray.g false (cons false (cons true u)) =
    cons true (cons false (Ray.g true u)) := by
  rw [← cons_tl (Ray.g false _), tl_g]
  simp only [Bool.false_eq_true, ite_false, tl_cons, cons_zero, g_zero, Bool.not_false]
  rw [← cons_tl (Ray.g false _), tl_g]
  simp

/-- **Lemma 2.2**, the lengths. -/
theorem return_length (n : ℕ) (u : R) :
    Ln (n+3) true (pu u) = Ln n true u + Ln (n+1) true (cons false (Ray.g true u)) := by
  rw [Ln_succ]
  change Ln (n+2) false (cons false (cons true u)) +
    Ln (n+2) false (Ray.g false (cons false (cons true u))) = _
  rw [tl_g_pu, Ln_succ, Ln_succ (n+1)]
  change Ln (n+1) false (cons true u) + 0 + (Ln (n+1) true (cons false (Ray.g true u)) + 0) = _
  rw [Ln_succ]
  rfl

/-- **Lemma 2.2** at finite depth. -/
theorem return_finite (c : ℝ≥0∞) (h : ℕ) (u : R) :
    lh c (h+3) true (pu u) = max 1 (c^3 * lh c h true u + c^2 * lh c (h+1) true (Phi (pu u))) := by
  have un : ∀ (h : ℕ) (a : Bool) (x : R), lh c (h+1) false (cons a x) = c * lh c h a x := by
    intro h a x
    change max (Ib false _) (c * (lh c h a x + if false = true then _ else 0)) = _
    simp [Ib]
  change max (Ib true _) (c * (lh c (h+2) false (cons false (cons true u)) +
    if true = true then lh c (h+2) false (Ray.g false (cons false (cons true u))) else 0)) = _
  rw [tl_g_pu, ite_eq_left rfl, un, un, un, Phi, lh_rho, tl_pu]
  congr 1
  ring

/-- **Lemma 2.2**: `l(v) = max(1, a³ l(u) + a² l(Φ v))` for `v = 112u`. -/
theorem return_eq (c : ℝ≥0∞) (u : R) :
    ll c true (pu u) = max 1 (c^3 * ll c true u + c^2 * ll c true (Phi (pu u))) := by
  have h1 : ll c true (pu u) = ⨆ h, lh c (h+3) true (pu u) :=
    ((lh_mono c true _).iSup_nat_add 3).symm
  have h2 : ll c true (Phi (pu u)) = ⨆ h, lh c (h+1) true (Phi (pu u)) :=
    ((lh_mono c true _).iSup_nat_add 1).symm
  rw [h1, h2, ll, ENNReal.mul_iSup, ENNReal.mul_iSup, ENNReal.iSup_add_iSup_of_monotone
    (fun i j e => mul_le_mul' le_rfl (lh_mono c true u e))
    (fun i j e => mul_le_mul' le_rfl (lh_mono c true _ (Nat.add_le_add_right e 1))), sup_iSup]
  exact iSup_congr fun h => return_finite c h u

/-- `S = [1121]`. -/
def Ss : Set R := Cw [false, false, true, false]

lemma mem_Ss {v : R} : v ∈ Ss ↔ ∃ u : R, u 0 = false ∧ v = pu u := by
  have h : Ray.pre 4 v = [v 0, v 1, v 2, v 3] := rfl
  change Ray.pre 4 v = _ ↔ _
  rw [h]
  constructor
  · intro e
    simp only [List.cons.injEq, and_true] at e
    refine ⟨tl^[3] v, e.2.2.2, ?_⟩
    funext i
    rcases i with _ | _ | _ | i
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    · rfl
  · rintro ⟨u, hu, rfl⟩
    simp only [List.cons.injEq, and_true]
    exact ⟨rfl, rfl, rfl, hu⟩

/-- The inverse of the return. -/
def Psi (w : R) : R := pu (gi true (tl (rho w)))

lemma Phi_Psi {w : R} (h : w 0 = false) : Phi (Psi w) = w := by
  rw [Phi, Psi, tl_pu, g_gi]
  have : cons false (tl (rho w)) = rho w := by
    rw [← h, ← rho_zero w]; exact cons_tl _
  rw [this, rho_rho]

lemma Psi_Phi (u : R) : Psi (Phi (pu u)) = pu u := by
  rw [Psi, Phi, rho_rho, tl_cons, gi_g, tl_pu]

lemma Psi_mem {w : R} (h : w 1 = false) : Psi w ∈ Ss := by
  refine mem_Ss.2 ⟨_, ?_, rfl⟩
  have : gi true (tl (rho w)) 0 = !(rho w 1) := by
    have e := g_zero true (gi true (tl (rho w)))
    rw [g_gi] at e
    change rho w 1 = _ at e
    rw [e, Bool.not_not]
  rw [this, rho_one, h]; rfl

/-- **Lemma 2.3**: `Φ` is a bijection from `[1121]` onto `[11]`. -/
theorem Phi_bij : Set.BijOn Phi Ss {w | w 0 = false ∧ w 1 = false} := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_Ss.1 hv
    refine ⟨rfl, ?_⟩
    change rho _ 1 = false
    rw [rho_one]
    change (!(Ray.g true u 0)) = false
    rw [g_zero, hu]; rfl
  · intro v hv v' hv' e
    obtain ⟨u, _, rfl⟩ := mem_Ss.1 hv
    obtain ⟨u', _, rfl⟩ := mem_Ss.1 hv'
    rw [← Psi_Phi u, e, Psi_Phi]
  · rintro w ⟨h0, h1⟩
    exact ⟨Psi w, Psi_mem h1, Phi_Psi h0⟩

/-- **Lemma 2.3**, the cylinders: on `[1121]` two rays agree to `m+3` letters exactly when their
returns agree to `m+1`. -/
theorem Phi_agr (m : ℕ) (u u' : R) :
    Agr (m+1) (Phi (pu u)) (Phi (pu u')) ↔ Agr (m+3) (pu u) (pu u') := by
  rw [Phi, Phi, rho_agr_iff, cons_congr, tl_pu, tl_pu, pu, pu, cons_congr, cons_congr, cons_congr]
  exact ⟨fun h => by have := gi_congr (c := true) h; rwa [gi_g, gi_g] at this, g_congr⟩

/-- **Lemma 2.3**: a cylinder of `m+2` letters inside `[1121]` is mapped onto one of `m`. -/
theorem Phi_cyl {m : ℕ} (hm : 2 ≤ m) {v : R} (hv : v ∈ Ss) :
    Phi '' Cy (m+2) v = Cy m (Phi v) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨u, hu, rfl⟩ := mem_Ss.1 hv
  have key : ∀ w ∈ Cy (m+1+2) (pu u), ∃ x : R, w = pu x := fun w hw => by
    refine ⟨tl^[3] w, funext fun i => ?_⟩
    rcases i with _ | _ | _ | i
    · exact hw 0 (by omega)
    · exact hw 1 (by omega)
    · exact hw 2 (by omega)
    · rfl
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := key w hw
    exact (Phi_agr m x u).2 hw
  · intro hw
    have h0 : w 0 = false := hw 0 (by omega)
    refine ⟨Psi w, ?_, Phi_Psi h0⟩
    rw [Psi]
    refine (Phi_agr m _ u).1 ?_
    have := Phi_Psi h0
    rw [Psi] at this
    rwa [this]

lemma Psi_agr {m : ℕ} {w w' : R} (h : Agr (m+1) w w') : Agr (m+3) (Psi w) (Psi w') := by
  have h1 := (rho_agr_iff.2 h).tl
  rw [Psi, Psi, pu, pu, cons_congr, cons_congr, cons_congr]
  exact gi_congr h1

/-- The fixed ray `v_f` of `Ψ`. -/
def vf : R := fun n => (Psi^[n+1] fun _ => false) n

lemma vf_agr (n : ℕ) : Agr (n+1) vf (Psi^[n+1] fun _ => false) := by
  have step : ∀ n, Agr (n+1) (Psi^[n+1] fun _ => false) (Psi^[n+2] fun _ => false) := by
    intro n
    induction n with
    | zero => intro k hk; obtain rfl : k = 0 := by omega
              rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' Psi (n+2)]
      exact (Psi_agr ih).mono (by omega)
  have far : ∀ m n, m ≤ n → Agr (m+1) (Psi^[m+1] fun _ => false) (Psi^[n+1] fun _ => false) := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact Agr.rfl'
    | succ n h ih => exact ih.trans ((step n).mono (by omega))
  intro k hk
  exact far k n (by omega) k (by omega)

/-- **Lemma 2.3**: `v_f` is a fixed ray. -/
theorem Psi_vf : Psi vf = vf := eq_of_agr fun n => by
  have h1 := (Psi_agr (vf_agr n)).mono (show n + 2 ≤ n + 3 by omega)
  rw [← Function.iterate_succ_apply' Psi (n+1)] at h1
  exact (h1.trans (vf_agr (n+1)).symm).mono (by omega)

/-- **Lemma 2.3**: the fixed ray is unique. -/
theorem vf_unique {w : R} (h : Psi w = w) : w = vf := eq_of_agr fun n => by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rcases n with _ | n
    · intro k hk; obtain rfl : k = 0 := by omega
      rw [← h, ← Psi_vf]; rfl
    · rw [← h, ← Psi_vf]; exact (Psi_agr ih).mono (by omega)

/-- `v_f = 112u_f`. -/
def uf : R := tl^[3] vf
lemma vf_eq : vf = pu uf := by rw [uf, ← Psi_vf]; rfl
lemma Phi_vf : Phi vf = vf := by
  conv_lhs => rw [← Psi_vf]
  exact Phi_Psi (by rw [← Psi_vf]; rfl)
lemma vf_zero : vf 0 = false := by rw [← Psi_vf]; rfl
lemma vf_one : vf 1 = false := by rw [← Psi_vf]; rfl

/-- **Lemma 2.3**, the pull-back along the return. -/
theorem pull {m : ℕ} (hm : 2 ≤ m) {x : R} (hx : x ∈ Ss) (h : Agr m (Phi x) vf) :
    Agr (m+2) x vf := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨u, _, rfl⟩ := mem_Ss.1 hx
  rw [vf_eq]
  refine (Phi_agr m u uf).1 ?_
  rwa [← vf_eq, Phi_vf]

lemma vf_mem : vf ∈ Ss := by rw [← Psi_vf]; exact Psi_mem vf_one

lemma num_aux {x : ℝ≥0∞} : 1 < qa^3 * x + qa^2 ↔ ((15/8 : ℝ≥0) : ℝ≥0∞) < x := by
  induction x using ENNReal.recTopCoe with
  | top =>
    have : qa^3 * ∞ + qa^2 = ∞ := by simp [ENNReal.mul_top, qa_ne_zero]
    rw [this]
    exact iff_of_true ENNReal.one_lt_top ENNReal.coe_lt_top
  | coe x =>
    rw [qa]; norm_cast
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; push_cast
    constructor <;> intro h <;> linarith

/-- **Corollary 2.4**, the `15/8` test. -/
theorem two_four_a {u : R} (h : ((15/8 : ℝ≥0) : ℝ≥0∞) < ll qa true u) : pu u ∉ Con := by
  intro hc
  have h1 : ll qa true (pu u) = 1 := hc
  rw [return_eq] at h1
  have h2 := (le_max_right _ _).trans h1.le
  have h3 : qa^3 * ll qa true u + qa^2 ≤ 1 := by
    refine le_trans (add_le_add le_rfl ?_) h2
    calc qa^2 = qa^2 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_rfl (one_le_ll _ _)
  exact absurd (num_aux.2 h) (not_lt.2 h3)

/-- **Corollary 2.4** at the fixed ray. -/
theorem two_four_b : vf ∈ Con ↔ ll qa true uf ≤ ((15/8 : ℝ≥0) : ℝ≥0∞) := by
  constructor
  · intro h
    by_contra h1
    exact two_four_a (not_le.1 h1) (vf_eq ▸ h)
  · intro h
    refine (le_one_iff _ _).2 fun n => ?_
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · refine (lh_mono qa true vf (show n ≤ 3 by omega)).trans ?_
        change lh qa (0+3) true vf ≤ 1
        rw [vf_eq, return_finite, ← vf_eq, Phi_vf]
        have e1 : lh qa 1 true vf ≤ 1 := by
          have h0 : lh qa 1 true vf = max 1 (qa * (lh qa 0 (vf 0) (tl vf) +
            lh qa 0 (vf 0) (Ray.g (vf 0) (tl vf)))) := rfl
          rw [h0, vf_zero]; simp [lh, Ib]
        refine max_le le_rfl ?_
        have h3 : qa^3 * lh qa 0 true uf + qa^2 ≤ 1 :=
          not_lt.1 fun hh => absurd ((num_aux.1 hh).trans_le (lh_le_ll _ _ _ _)) (not_lt.2 h)
        exact (add_le_add le_rfl ((mul_le_mul' le_rfl e1).trans (mul_one _).le)).trans h3
      · obtain ⟨m, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        rw [vf_eq, return_finite, ← vf_eq, Phi_vf]
        refine max_le le_rfl ?_
        have h3 : qa^3 * lh qa m true uf + qa^2 ≤ 1 :=
          not_lt.1 fun hh => absurd ((num_aux.1 hh).trans_le (lh_le_ll _ _ _ _)) (not_lt.2 h)
        exact (add_le_add le_rfl
          ((mul_le_mul' le_rfl (ih (m+1) (by omega))).trans (mul_one _).le)).trans h3

/-! ### Chains (Corollary 4.2), from the two facts it takes from Theorem 4.1 -/

lemma chain_pull {x : ℕ → R} {T m : ℕ} (hm : 2 ≤ m) (hx : ∀ t < T, x (t+1) = Phi (x t))
    (hS : ∀ t < T, x t ∈ Ss) (h : Agr m (x T) vf) : Agr (m + 2 * T) (x 0) vf := by
  induction T generalizing m with
  | zero => exact h
  | succ T ih =>
    have h1 := pull hm (hS T (by omega)) (by rw [← hx T (by omega)]; exact h)
    have := ih (by omega) (fun t ht => hx t (by omega)) (fun t ht => hS t (by omega)) h1
    rwa [show m + 2 * (T+1) = m + 2 + 2 * T by ring]

/-- **Corollary 4.2**, first part, under item 5 of Theorem 4.1. -/
theorem four_two_a (h5 : ∀ v ∈ Con, v ∈ Ss → ¬ Agr 15 v vf) {x : ℕ → R} {T : ℕ}
    (h0 : x 0 ∈ Con) (hx : ∀ t < T, x (t+1) = Phi (x t)) (hS : ∀ t ≤ T, x t ∈ Ss) : T ≤ 5 := by
  by_contra hT
  have h4 : Agr 4 (x T) vf := pre_eq_agr.1 ((hS T le_rfl).trans vf_mem.symm)
  exact h5 _ h0 (hS 0 (by omega))
    ((chain_pull (by omega) hx (fun t ht => hS t ht.le) h4).mono (by omega))

/-- **Corollary 4.2**, second part, under items 4 and 5 of Theorem 4.1. -/
theorem four_two_b (h5 : ∀ v ∈ Con, v ∈ Ss → ¬ Agr 15 v vf)
    (h4 : ∀ v ∈ Con, v ∈ Ss → Phi v ∈ Con → Agr 9 v vf) {x : ℕ → R} {n : ℕ}
    (hx : ∀ t < n+1, x (t+1) = Phi (x t)) (hS : ∀ t < n+1, x t ∈ Ss)
    (hC : ∀ t < n+2, x t ∈ Con) : n + 2 ≤ 4 := by
  by_contra hT
  have h9 := h4 _ (hC n (by omega)) (hS n (by omega)) (hx n (by omega) ▸ hC (n+1) (by omega))
  exact h5 _ (hC 0 (by omega)) (hS 0 (by omega))
    ((chain_pull (by omega) (fun t ht => hx t (by omega)) (fun t ht => hS t (by omega)) h9).mono
      (by omega))

end Ct
end Kol
#print axioms Kol.Ct.five_two
#print axioms Kol.Ct.four_two_b
