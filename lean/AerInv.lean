import AerType
import DkAddr
import KolakoskiCore.DZCentre

/-! The involution of `results/measures/keane-criteria` used in `results/measures/almost-every-row`,
Section 4. A point whose first two rows start a run at `0` has the coordinates (second derivative,
first letter of the derivative, first letter). `Iv` complements the second derivative and changes
the first letter if the derivative starts with 1. It maps shift orbits to shift orbits, and applied
twice together with the reflection it gives the complement. -/
namespace Kol.Aer
open Kol.TT Kol.TZ Kol.FG Kol.DZ Kol.DZ.Ray Set MeasureTheory Filter Topology List
open Kol.OM (cpl Dz_cpl cpl_cpl continuous_Dz continuous_zsh exists_rs_eq inv_all)
variable {x y z : ℤ → Bool}

/-- The points whose first two rows have a run start at `0`. -/
def B2 : Set (ℤ → Bool) := {z | z ∈ Xs ∧ IsRS z 0 ∧ IsRS (Dz z) 0}

/-- The involution. -/
noncomputable def Iv (z : ℤ → Bool) : ℤ → Bool :=
  lf (z 0 ^^ !Dz z 0) (lf (Dz z 0) (cpl (Dz (Dz z))))

/-- The points all of whose words occur in `x`. -/
def Hull (x : ℤ → Bool) : Set (ℤ → Bool) := {y | ∀ (a : ℤ) (n : ℕ), ∃ b : ℤ, wd x b n = wd y a n}

lemma hull_eq (hx : x ∈ Xs) : Hull x = (Ob (B := BX) ⟨x, hx⟩).1 := rfl

/-- The orbit of a lift. -/
lemma shift_lf (hy : y ∈ Xs) (c : Bool) (n : ℤ) :
    zsh (rs (lf c y) n) (lf c y) = lf (c ^^ n.bodd) (zsh n y) := by
  obtain ⟨h1, h2, h3⟩ := lf_mem hy c
  have hN := noTri_of_mem_Xs h1
  have : zsh (rs (lf c y) n) (lf c y) ∈ Q (c ^^ n.bodd) :=
    ⟨zsh_mem_Xs h1 _, isRS_zsh.2 (by simpa using isRS_rs hN h2 n), by
      rw [zsh_apply, zero_add, letter_rsZ hN h2, h3]⟩
  rw [← lf_Dz this, Dz_shift hN h2, Dz_lf hy]

/-- The run starts of two points with complementary derivatives. -/
lemma rs_add (hx : NoTri x) (h0 : IsRS x 0) (hy : NoTri y) (h0' : IsRS y 0)
    (h : Dz y = cpl (Dz x)) (n : ℤ) : rs x n + rs y n = 3 * n := by
  have st (n : ℤ) : (val (Dz x n) : ℤ) + val (Dz y n) = 3 := by
    rw [h, cpl]; cases Dz x n <;> simp [val]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [rs_succ_eq hx h0, rs_succ_eq hy h0']; have := st n; omega
  | pred n ih =>
    have a := rs_succ_eq hx h0 (-n - 1)
    have b := rs_succ_eq hy h0' (-n - 1)
    rw [sub_add_cancel] at a b
    have := st (-n - 1); omega

lemma mem_Q (hz : z ∈ B2) : z ∈ Q (z 0) ∧ Dz z ∈ Q (Dz z 0) ∧ Dz (Dz z) ∈ Xs := by
  have h := Dz_mem_Xs hz.1 hz.2.1
  exact ⟨⟨hz.1, hz.2.1, rfl⟩, ⟨h, hz.2.2, rfl⟩, Dz_mem_Xs h hz.2.2⟩

lemma Dz_Iv (hz : z ∈ B2) : Dz (Iv z) = lf (Dz z 0) (cpl (Dz (Dz z))) :=
  Dz_lf (lf_mem (cpl_mem_Xs (mem_Q hz).2.2) _).1 _

lemma Dz2_Iv (hz : z ∈ B2) : Dz (Dz (Iv z)) = cpl (Dz (Dz z)) := by
  rw [Dz_Iv hz, Dz_lf (cpl_mem_Xs (mem_Q hz).2.2)]

lemma Iv_zero (hz : z ∈ B2) : Iv z 0 = (z 0 ^^ !Dz z 0) :=
  (lf_mem (lf_mem (cpl_mem_Xs (mem_Q hz).2.2) _).1 _).2.2

lemma Dz_Iv_zero (hz : z ∈ B2) : Dz (Iv z) 0 = Dz z 0 := by
  rw [Dz_Iv hz]; exact (lf_mem (cpl_mem_Xs (mem_Q hz).2.2) _).2.2

lemma Iv_mem (hz : z ∈ B2) : Iv z ∈ B2 := by
  have h := lf_mem (cpl_mem_Xs (mem_Q hz).2.2) (Dz z 0)
  have h' := lf_mem h.1 (z 0 ^^ !Dz z 0)
  exact ⟨h'.1, h'.2.1, by rw [Dz_Iv hz]; exact h.2.1⟩

/-- A point is given by its three coordinates. -/
lemma root_ext (hx : x ∈ B2) (hy : y ∈ B2) (h0 : x 0 = y 0) (h1 : Dz x 0 = Dz y 0)
    (h2 : Dz (Dz x) = Dz (Dz y)) : x = y := by
  refine lift_unique (mem_Q hx).1 (h0 ▸ (mem_Q hy).1) ?_
  exact lift_unique (mem_Q hx).2.1 (h1 ▸ (mem_Q hy).2.1) h2

theorem Iv_Iv (hz : z ∈ B2) : Iv (Iv z) = z := by
  have h := Iv_mem hz
  refine root_ext (Iv_mem h) hz ?_ ?_ ?_
  · rw [Iv_zero h, Iv_zero hz, Dz_Iv_zero hz]; cases z 0 <;> cases Dz z 0 <;> rfl
  · rw [Dz_Iv_zero h, Dz_Iv_zero hz]
  · rw [Dz2_Iv h, Dz2_Iv hz, cpl_cpl]

lemma rf_mem (hz : z ∈ B2) : rf z ∈ B2 :=
  ⟨rf_mem_Xs hz.1, isRS_rf.2 hz.2.1, by
    rw [Dz_rf (noTri_of_mem_Xs hz.1) hz.2.1]; exact isRS_rf.2 hz.2.2⟩

lemma rf_co (hz : z ∈ B2) : rf z 0 = !z 0 ∧ Dz (rf z) 0 = !Dz z 0 ∧
    Dz (Dz (rf z)) = rf (Dz (Dz z)) := by
  have h := mem_Q hz
  have e := Dz_rf (noTri_of_mem_Xs hz.1) hz.2.1
  refine ⟨(rf_mem_Q h.1).2.2, ?_, ?_⟩
  · rw [e]; exact (rf_mem_Q h.2.1).2.2
  · rw [e, Dz_rf (noTri_of_mem_Xs h.2.1.1) hz.2.2]

lemma cpl_mem (hz : z ∈ B2) : cpl z ∈ B2 :=
  ⟨cpl_mem_Xs hz.1, isRS_cpl.2 hz.2.1, by rw [Dz_cpl]; exact hz.2.2⟩

/-- Reflection and involution, twice, give the complement. -/
theorem Iv_rf (hz : z ∈ B2) : Iv (rf (Iv (rf z))) = cpl z := by
  have h1 := rf_mem hz
  have h2 := Iv_mem h1
  have h3 := rf_mem h2
  obtain ⟨a1, a2, a3⟩ := rf_co hz
  obtain ⟨b1, b2, b3⟩ := rf_co h2
  refine root_ext (Iv_mem h3) (cpl_mem hz) ?_ ?_ ?_
  · rw [Iv_zero h3, b1, b2, Iv_zero h1, Dz_Iv_zero h1, a1, a2, cpl]
    cases z 0 <;> cases Dz z 0 <;> rfl
  · rw [Dz_Iv_zero h3, b2, Dz_Iv_zero h1, a2, Dz_cpl, Bool.not_not]
  · rw [Dz2_Iv h3, b3, Dz2_Iv h1, a3, Dz_cpl]
    funext k; simp [cpl, rf]

/-- The involution maps orbits to orbits. -/
theorem Iv_shift (hz : z ∈ B2) {a : ℤ} (ha : zsh a z ∈ B2) : ∃ b, Iv (zsh a z) = zsh b (Iv z) := by
  have hN := noTri_of_mem_Xs hz.1
  obtain ⟨q1, q2, q3⟩ := mem_Q hz
  have hN' := noTri_of_mem_Xs q2.1
  obtain ⟨m, rfl⟩ := exists_rs_eq hN hz.2.1 (m := a) (by simpa using isRS_zsh.1 ha.2.1)
  have e1 := Dz_shift hN hz.2.1 m
  have h2 := ha.2.2
  rw [e1] at h2
  obtain ⟨n, rfl⟩ := exists_rs_eq hN' hz.2.2 (m := m) (by simpa using isRS_zsh.1 h2)
  have e2 := Dz_shift hN' hz.2.2 n
  have w := cpl_mem_Xs q3
  have u := lf_mem w (Dz z 0)
  have s := rs_add hN' hz.2.2 (noTri_of_mem_Xs u.1) u.2.1 (Dz_lf w _) n
  refine ⟨rs (Iv z) (rs (lf (Dz z 0) (cpl (Dz (Dz z)))) n), ?_⟩
  have c : zsh n (cpl (Dz (Dz z))) = cpl (zsh n (Dz (Dz z))) := rfl
  rw [Iv, Iv, shift_lf u.1, shift_lf w, e1, e2, c, zsh_apply, zero_add, letter_rsZ hN hz.2.1,
    zsh_apply, zero_add, letter_rsZ hN' hz.2.2]
  congr 1
  have p := congrArg Int.bodd s
  rw [Int.bodd_add, Int.bodd_mul, show Int.bodd 3 = true from rfl, Bool.true_and] at p
  rw [← p]
  cases z 0 <;> cases Dz z 0 <;> cases (rs (Dz z) n).bodd <;>
    cases (rs (lf _ (cpl (Dz (Dz z)))) n).bodd <;> rfl

/-! ### Continuity -/

lemma closed_Q (c : Bool) : IsClosed (Q c) := by
  have h1 : IsClosed {x : ℤ → Bool | x (0 - 1) ≠ x 0 ∧ x 0 = c} :=
    (isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2 ∧ p.2 = c}).preimage
      (f := fun x : ℤ → Bool => (x (0 - 1), x 0)) (by fun_prop)
  exact isClosed_Xs.inter h1

lemma cont_lf (c : Bool) : ContinuousOn (lf c) Xs := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨Dz '' (Q c ∩ t), ?_, ?_⟩
  · exact (((closed_Q c).inter ht).isCompact.image continuous_Dz).isClosed
  · ext y
    constructor
    · rintro ⟨h, hy⟩
      exact ⟨⟨_, ⟨lf_mem hy c, h⟩, Dz_lf hy c⟩, hy⟩
    · rintro ⟨⟨v, ⟨hv, hv'⟩, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      rw [Set.mem_preimage, lf_Dz hv]; exact hv'

lemma cont_cpl : Continuous cpl := OM.continuous_cpl

lemma hull_closed (x : ℤ → Bool) : IsClosed (Hull x) := by
  have : Hull x = ⋂ a : ℤ, ⋂ n : ℕ, {y | (fun v => ∃ b : ℤ, wd x b n = v) (wd y a n)} := by
    ext; simp [Hull]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun n => (OM.isClosed_wd a n fun v => ∃ b : ℤ, wd x b n = v).isClosed

lemma zsh_mem_hull (x : ℤ → Bool) (a : ℤ) : zsh a x ∈ Hull x := fun b n => ⟨b + a, by rw [wd_zsh]⟩

/-- A point of the hull is a limit of shifts. -/
lemma hull_seq (h : z ∈ Hull x) : ∃ a : ℕ → ℤ, Tendsto (fun n => zsh (a n) x) atTop (𝓝 z) := by
  choose b hb using fun n : ℕ => h (-n) (2 * n + 1)
  refine ⟨fun n => b n + n, tendsto_pi_nhds.2 fun j => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j.natAbs] with n hn
  have := congrArg (fun l : List Bool => l[(j + n).toNat]?) (hb n)
  simp only [wd, List.getElem?_ofFn] at this
  rw [dite_eq_left (by omega), dite_eq_left (by omega)] at this
  have t := Option.some.inj this
  rw [Int.toNat_of_nonneg (by omega)] at t
  rw [zsh_apply, show j + (b n + n) = b n + (j + n) by ring, t]
  congr 1; ring

/-- **The involution respects hulls.** -/
theorem Iv_hull (hx : x ∈ B2) (hz : z ∈ B2) (h : z ∈ Hull x) : Iv z ∈ Hull (Iv x) := by
  obtain ⟨a, ha⟩ := hull_seq h
  set J : (ℤ → Bool) → ℤ → Bool := fun y => lf (z 0 ^^ !Dz z 0) (lf (Dz z 0) (cpl (Dz (Dz y))))
  set N : Set (ℤ → Bool) := {y | y ∈ B2 ∧ y 0 = z 0 ∧ Dz y 0 = Dz z 0}
  have hev : ∀ᶠ n in atTop, zsh (a n) x ∈ N := by
    have o : IsOpen {y : ℤ → Bool | (y (0 - 1) ≠ y 0 ∧ Dz y (0 - 1) ≠ Dz y 0) ∧ y 0 = z 0 ∧
        Dz y 0 = Dz z 0} :=
      (isOpen_discrete {p : (Bool × Bool) × Bool × Bool | (p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2) ∧
        p.1.2 = z 0 ∧ p.2.2 = Dz z 0}).preimage
        (f := fun y : ℤ → Bool => ((y (0 - 1), y 0), Dz y (0 - 1), Dz y 0))
        (((continuous_apply _).prodMk (continuous_apply _)).prodMk
          (((continuous_apply _).comp continuous_Dz).prodMk ((continuous_apply _).comp continuous_Dz)))
    filter_upwards [ha.eventually (o.mem_nhds ⟨⟨hz.2.1, hz.2.2⟩, rfl, rfl⟩)] with n hn
    exact ⟨⟨zsh_mem_Xs hx.1 _, hn.1.1, hn.1.2⟩, hn.2⟩
  have hJ : ContinuousOn J N := by
    have c1 : ContinuousOn (fun y => cpl (Dz (Dz y))) N :=
      (cont_cpl.comp (continuous_Dz.comp continuous_Dz)).continuousOn
    have c2 := (cont_lf (Dz z 0)).comp c1 fun y hy => cpl_mem_Xs (mem_Q hy.1).2.2
    exact (cont_lf (z 0 ^^ !Dz z 0)).comp c2 fun y hy =>
      (lf_mem (cpl_mem_Xs (mem_Q hy.1).2.2) _).1
  have hl : Tendsto (fun n => J (zsh (a n) x)) atTop (𝓝 (J z)) :=
    (hJ z ⟨hz, rfl, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ha, hev⟩)
  refine (hull_closed (Iv x)).mem_of_tendsto hl ?_
  filter_upwards [hev] with n hn
  obtain ⟨b, hb⟩ := Iv_shift hx hn.1
  have : J (zsh (a n) x) = Iv (zsh (a n) x) := by
    simp only [J, Iv]; rw [hn.2.1, hn.2.2]
  rw [this, hb]; exact zsh_mem_hull _ _

/-! ### Mirror images -/

/-- With every word the row contains its mirror image. -/
def Mir (x : ℤ → Bool) : Prop :=
  ∀ w : List Bool, (∃ a : ℤ, wd x a w.length = w) → ∃ a : ℤ, wd x a w.reverse.length = w.reverse

lemma wd_rf (x : ℤ → Bool) (a : ℤ) (n : ℕ) : wd (rf x) a n = (wd x (-a - n) n).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [length_wd] at h1
  rw [List.getElem_reverse]
  simp only [wd, List.getElem_ofFn, List.length_ofFn, rf]
  congr 1
  omega

lemma Mir.rf_mem (h : Mir x) (hz : z ∈ Hull x) : rf z ∈ Hull x := by
  intro a n
  obtain ⟨b, hb⟩ := hz (-a - n) n
  obtain ⟨c, hc⟩ := h (wd z (-a - n) n) ⟨b, by rw [length_wd]; exact hb⟩
  rw [length_reverse, length_wd] at hc
  exact ⟨c, by rw [hc, wd_rf]⟩

/-- **From the mirror image to the complement**: if a row and its image under the involution both
contain the mirror images of their words, the row contains its complement. -/
theorem Mir.cpl_mem (hx : x ∈ B2) (h : Mir x) (h' : Mir (Iv x)) : cpl x ∈ Hull x := by
  have self : x ∈ Hull x := fun a n => ⟨a, rfl⟩
  have h1 := Iv_hull hx (Aer.rf_mem hx) (h.rf_mem self)
  have h2 := h'.rf_mem h1
  have h3 := Iv_hull (Iv_mem hx) (Aer.rf_mem (Iv_mem (Aer.rf_mem hx))) h2
  rwa [Iv_rf hx, Iv_Iv hx] at h3

end Kol.Aer
