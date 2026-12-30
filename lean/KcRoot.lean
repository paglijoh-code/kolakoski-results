import AerOne
import KolakoskiCore.FGNote

/-! `results/measures/keane-criteria`, Lemma 3: the block shift and the four maps on roots, in the
coordinates (second derivative; first letter of the derivative, first letter). -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.DZ Kol.DZ.Ray Kol.Aer Set MeasureTheory Filter Topology
open Kol.OM (cpl Dz_cpl cpl_cpl exists_rs_eq)
variable {x y z : ℤ → Bool}

/-- The return time to the roots. -/
def tm (z : ℤ → Bool) : ℕ := val (Dz z 0) + if Dz (Dz z) 0 = true then val (Dz z 1) else 0

/-- The block shift `S₂`: the first return to the roots. -/
def S2 (z : ℤ → Bool) : ℤ → Bool := zsh (tm z) z

lemma tm_le (z : ℤ → Bool) : 1 ≤ tm z ∧ tm z ≤ 4 := by
  unfold tm; cases Dz z 0 <;> cases Dz z 1 <;> split_ifs <;> simp [val]

lemma S2_one (h : Dz (Dz z) 0 = false) : S2 z = FG.fr z := by simp [S2, tm, FG.fr, h]

lemma S2_two (hz : z ∈ B2) (h : Dz (Dz z) 0 = true) : S2 z = FG.fr (FG.fr z) := by
  have e := (fr_spec (mem_Q hz).1).2
  rw [FG.fr, e, S2, tm, ite_eq_left h, FG.fr, zsh_zsh, zsh_apply, zero_add]
  congr 1; push_cast; ring

/-- **(2.3), the block shift.** -/
theorem S2_co (hz : z ∈ B2) : S2 z ∈ B2 ∧ S2 z 0 = (z 0 ^^ !Dz (Dz z) 0) ∧
    Dz (S2 z) 0 = (!Dz z 0) ∧ Dz (Dz (S2 z)) = zsh 1 (Dz (Dz z)) := by
  obtain ⟨h1, h2, h3⟩ := mem_Q hz
  obtain ⟨a1, a2⟩ := fr_spec h1
  obtain ⟨b1, b2⟩ := fr_spec h2
  cases h : Dz (Dz z) 0
  · have e : zsh 1 (Dz z) = FG.fr (Dz z) := by rw [FG.fr, h]; rfl
    rw [S2_one h, a2, e, b2]
    exact ⟨⟨a1.1, a1.2.1, by rw [a2, e]; exact b1.2.1⟩, by rw [a1.2.2]; simp, b1.2.2, rfl⟩
  · obtain ⟨c1, c2⟩ := fr_spec a1
    have e : zsh 1 (zsh 1 (Dz z)) = FG.fr (Dz z) := by rw [FG.fr, h, zsh_zsh]; rfl
    rw [S2_two hz h, c2, a2, e, b2]
    exact ⟨⟨c1.1, c1.2.1, by rw [c2, a2, e]; exact b1.2.1⟩, by rw [c1.2.2]; simp, b1.2.2, rfl⟩

lemma rs_mono (hz : z ∈ B2) : StrictMono (rs z) :=
  strictMono_int_of_lt_succ fun n => rs_lt_succ (noTri_of_mem_Xs hz.1) hz.2.1 n

/-- A visit to the roots is a run start of the derivative. -/
lemma visit (hz : z ∈ B2) {a : ℤ} (ha : zsh a z ∈ B2) : ∃ n, rs z n = a ∧ IsRS (Dz z) n ∧
    Dz (zsh a z) = zsh n (Dz z) ∧ zsh a z 0 = (z 0 ^^ n.bodd) := by
  have hN := noTri_of_mem_Xs hz.1
  obtain ⟨n, rfl⟩ := exists_rs_eq hN hz.2.1 (m := a) (by simpa using isRS_zsh.1 ha.2.1)
  have e := Dz_shift hN hz.2.1 n
  refine ⟨n, rfl, ?_, e, ?_⟩
  · have := ha.2.2; rw [e] at this; simpa using isRS_zsh.1 this
  · rw [zsh_apply, zero_add, letter_rsZ hN hz.2.1]

/-- There is no root before the return time. -/
theorem no_return (hz : z ∈ B2) {i : ℕ} (h0 : 0 < i) (hi : i < tm z) : zsh i z ∉ B2 := by
  intro h
  obtain ⟨n, h1, h2, -, -⟩ := visit hz h
  have hN := noTri_of_mem_Xs hz.1
  have m := rs_mono hz
  have r1 : rs z 1 = val (Dz z 0) := by have := rs_succ_eq hN hz.2.1 0; simpa using this
  have r2 : rs z 2 = val (Dz z 0) + val (Dz z 1) := by
    have := rs_succ_eq hN hz.2.1 1; rw [r1] at this; simpa using this
  have p : 0 < n := m.lt_iff_lt.1 (by rw [rs_zero, h1]; exact_mod_cast h0)
  unfold tm at hi
  split_ifs at hi with c
  · have : n < 2 := m.lt_iff_lt.1 (by rw [r2, h1]; exact_mod_cast hi)
    obtain rfl : n = 1 := by omega
    have q : Dz z 0 ≠ Dz z 1 := by simpa [IsRS] using h2
    have : Dz (Dz z) 0 = false := by
      have := rs_succ_eq (noTri_of_mem_Xs (mem_Q hz).2.1.1) hz.2.2 0
      rcases OM.rs_one_cases (Dz z) with u | u
      · rw [rs_zero, zero_add, u.1] at this
        cases w : Dz (Dz z) 0
        · rfl
        · rw [w] at this; simp [val] at this
      · exact absurd u.2 q
    rw [this] at c; exact absurd c (by decide)
  · have : n < 1 := m.lt_iff_lt.1 (by rw [r1, h1]; exact_mod_cast (by simpa using hi))
    omega

lemma S2_inj : InjOn S2 B2 := by
  intro x hx y hy h
  obtain ⟨-, a1, a2, a3⟩ := S2_co hx
  obtain ⟨-, b1, b2, b3⟩ := S2_co hy
  rw [h] at a1 a2 a3
  have e : Dz (Dz x) = Dz (Dz y) := by
    have := congrArg (zsh (-1)) (a3.symm.trans b3)
    simpa [zsh_zsh] using this
  refine root_ext hx hy ?_ ?_ e
  · have := a1.symm.trans b1; rw [e] at this; simpa using this
  · simpa using a2.symm.trans b2

/-! ### The maps -/

/-- The involution `I₁`: complement of the derivative, same first letter. -/
noncomputable def Iw (z : ℤ → Bool) : ℤ → Bool := lf (z 0) (cpl (Dz z))

lemma Iw_base (hz : z ∈ Xs) (h : IsRS z 0) : Iw z ∈ Q (z 0) ∧ Dz (Iw z) = cpl (Dz z) := by
  have h := cpl_mem_Xs (Dz_mem_Xs hz h)
  exact ⟨lf_mem h _, Dz_lf h _⟩

lemma Iw_mem (hz : z ∈ B2) : Iw z ∈ B2 := by
  obtain ⟨h1, h2⟩ := Iw_base hz.1 hz.2.1
  exact ⟨h1.1, h1.2.1, by rw [h2]; exact isRS_cpl.2 hz.2.2⟩

lemma Iw_co (hz : z ∈ B2) : Iw z 0 = z 0 ∧ Dz (Iw z) 0 = (!Dz z 0) ∧
    Dz (Dz (Iw z)) = Dz (Dz z) := by
  obtain ⟨h1, h2⟩ := Iw_base hz.1 hz.2.1
  exact ⟨h1.2.2, by rw [h2]; rfl, by rw [h2, Dz_cpl]⟩

lemma Iw_Iw (hz : z ∈ B2) : Iw (Iw z) = z := by
  have h := Iw_co hz
  have h' := Iw_co (Iw_mem hz)
  exact root_ext (Iw_mem (Iw_mem hz)) hz (h'.1.trans h.1) (by rw [h'.2.1, h.2.1, Bool.not_not])
    (h'.2.2.trans h.2.2)

lemma cpl_co (z : ℤ → Bool) : cpl z 0 = (!z 0) ∧ Dz (cpl z) = Dz z := ⟨rfl, Dz_cpl z⟩

lemma Iv_co (hz : z ∈ B2) : Iv z 0 = (z 0 ^^ !Dz z 0) ∧ Dz (Iv z) 0 = Dz z 0 ∧
    Dz (Dz (Iv z)) = cpl (Dz (Dz z)) := ⟨Iv_zero hz, Dz_Iv_zero hz, Dz2_Iv hz⟩

/-- **Lemma 3(d).** -/
theorem three_d (hz : z ∈ B2) : Dz (cpl z) = Dz z ∧ Dz (Iw z) = cpl (Dz z) ∧
    Dz (Iv z) = Iw (Dz z) ∧ Dz (rf z) = rf (Dz z) :=
  ⟨Dz_cpl z, (Iw_base hz.1 hz.2.1).2, Dz_Iv hz, Dz_rf (noTri_of_mem_Xs hz.1) hz.2.1⟩

/-- **Lemma 3(b)**, the relation (II₁)² = C. -/
theorem Iv_Iw (hz : z ∈ B2) : Iv (Iw (Iv (Iw z))) = cpl z := by
  have h1 := Iw_mem hz
  have h2 := Iv_mem h1
  have h3 := Iw_mem h2
  obtain ⟨a1, a2, a3⟩ := Iw_co hz
  obtain ⟨b1, b2, b3⟩ := Iv_co h1
  obtain ⟨c1, c2, c3⟩ := Iw_co h2
  obtain ⟨d1, d2, d3⟩ := Iv_co h3
  refine root_ext (Iv_mem h3) (cpl_mem hz) ?_ ?_ ?_
  · rw [d1, c1, c2, b1, b2, a1, a2]; change _ = !z 0; cases z 0 <;> cases Dz z 0 <;> rfl
  · rw [d2, c2, b2, a2, Dz_cpl, Bool.not_not]
  · rw [d3, c3, b3, a3, Dz_cpl, cpl_cpl]

/-- **Lemma 3(b)**, I₁R = RI₁. -/
theorem Iw_rf (hz : z ∈ B2) : Iw (rf z) = rf (Iw z) := by
  have h1 := rf_mem hz
  have h2 := Iw_mem hz
  obtain ⟨a1, a2, a3⟩ := Iw_co hz
  obtain ⟨b1, b2, b3⟩ := rf_co hz
  obtain ⟨c1, c2, c3⟩ := Iw_co h1
  obtain ⟨d1, d2, d3⟩ := rf_co h2
  exact root_ext (Iw_mem h1) (rf_mem h2) (by rw [c1, d1, b1, a1]) (by rw [c2, d2, b2, a2])
    (by rw [c3, d3, b3, a3])

/-- **Lemma 3(b)**, C commutes with the other maps. -/
theorem cpl_comm (hz : z ∈ B2) : Iv (cpl z) = cpl (Iv z) ∧ Iw (cpl z) = cpl (Iw z) ∧
    rf (cpl z) = cpl (rf z) := by
  have h := cpl_mem hz
  obtain ⟨a1, a2, a3⟩ := Iv_co hz
  obtain ⟨b1, b2, b3⟩ := Iv_co h
  obtain ⟨c1, c2, c3⟩ := Iw_co hz
  obtain ⟨d1, d2, d3⟩ := Iw_co h
  refine ⟨root_ext (Iv_mem h) (cpl_mem (Iv_mem hz)) ?_ ?_ ?_,
    root_ext (Iw_mem h) (cpl_mem (Iw_mem hz)) ?_ ?_ ?_, rfl⟩
  · rw [b1, Dz_cpl]; change _ = !Iv z 0; rw [a1]; change (!z 0 ^^ _) = _
    cases z 0 <;> cases Dz z 0 <;> rfl
  · rw [b2, Dz_cpl, Dz_cpl, a2]
  · rw [b3, Dz_cpl, Dz_cpl, a3]
  · rw [d1]; change _ = !Iw z 0; rw [c1]; rfl
  · rw [d2, Dz_cpl, Dz_cpl, c2]
  · rw [d3, Dz_cpl, Dz_cpl, c3]

/-- **Lemma 3(a)**, C. -/
theorem S2_cpl (hz : z ∈ B2) : cpl (S2 z) = S2 (cpl z) := by
  have h := cpl_mem hz
  obtain ⟨h1, a1, a2, a3⟩ := S2_co hz
  obtain ⟨h2, b1, b2, b3⟩ := S2_co h
  refine root_ext (cpl_mem h1) h2 ?_ ?_ ?_
  · rw [b1, Dz_cpl]; change (!S2 z 0) = (!z 0 ^^ _); rw [a1]
    cases z 0 <;> cases Dz (Dz z) 0 <;> rfl
  · rw [Dz_cpl, b2, Dz_cpl, a2]
  · rw [Dz_cpl, b3, Dz_cpl, a3]

/-- **Lemma 3(a)**, I₁. -/
theorem S2_Iw (hz : z ∈ B2) : Iw (S2 z) = S2 (Iw z) := by
  have h := Iw_mem hz
  obtain ⟨h1, a1, a2, a3⟩ := S2_co hz
  obtain ⟨h2, b1, b2, b3⟩ := S2_co h
  obtain ⟨c1, c2, c3⟩ := Iw_co hz
  obtain ⟨d1, d2, d3⟩ := Iw_co h1
  exact root_ext (Iw_mem h1) h2 (by rw [d1, a1, b1, c1, c3]) (by rw [d2, a2, b2, c2])
    (by rw [d3, a3, b3, c3])

/-- **Lemma 3(a)**, I. -/
theorem S2_Iv (hz : z ∈ B2) : Iv (S2 z) = S2 (Iv z) := by
  have h := Iv_mem hz
  obtain ⟨h1, a1, a2, a3⟩ := S2_co hz
  obtain ⟨h2, b1, b2, b3⟩ := S2_co h
  obtain ⟨c1, c2, c3⟩ := Iv_co hz
  obtain ⟨d1, d2, d3⟩ := Iv_co h1
  refine root_ext (Iv_mem h1) h2 ?_ (by rw [d2, a2, b2, c2]) (by rw [d3, a3, b3, c3]; rfl)
  rw [d1, a1, a2, b1, c1, c3]; change _ = ((_ ^^ _) ^^ !!Dz (Dz z) 0)
  cases z 0 <;> cases Dz z 0 <;> cases Dz (Dz z) 0 <;> rfl

/-- **Lemma 3(a)**, R: `S₂RS₂ = R`, that is RS₂ = S₂⁻¹R. -/
theorem S2_rf (hz : z ∈ B2) : S2 (rf (S2 z)) = rf z := by
  obtain ⟨h1, a1, a2, a3⟩ := S2_co hz
  obtain ⟨h2, b1, b2, b3⟩ := S2_co (rf_mem h1)
  obtain ⟨c1, c2, c3⟩ := rf_co hz
  obtain ⟨d1, d2, d3⟩ := rf_co h1
  have e : rf (zsh 1 (Dz (Dz z))) 0 = Dz (Dz z) 0 :=
    congrArg (Dz (Dz z)) (by norm_num : (-1 - 0 + 1 : ℤ) = 0)
  refine root_ext h2 (rf_mem hz) ?_ (by rw [b2, d2, a2, c2, Bool.not_not]) ?_
  · rw [b1, d1, a1, d3, a3, e, c1]; cases z 0 <;> cases Dz (Dz z) 0 <;> rfl
  · rw [b3, d3, a3, c3]; funext i; simp only [zsh_apply, rf]; congr 1; ring

/-- The coordinates are onto. -/
theorem root_onto (hx : x ∈ Xs) (d e : Bool) : lf e (lf d x) ∈ B2 ∧ lf e (lf d x) 0 = e ∧
    Dz (lf e (lf d x)) 0 = d ∧ Dz (Dz (lf e (lf d x))) = x := by
  have h := lf_mem hx d
  have h' := lf_mem h.1 e
  refine ⟨⟨h'.1, h'.2.1, ?_⟩, h'.2.2, ?_, ?_⟩ <;> rw [Dz_lf h.1]
  · exact h.2.1
  · exact h.2.2
  · exact Dz_lf hx d

theorem Iw_shift (hz : z ∈ B2) {a : ℤ} (ha : zsh a z ∈ B2) : ∃ b, Iw (zsh a z) = zsh b (Iw z) := by
  obtain ⟨n, -, -, h1, h2⟩ := visit hz ha
  refine ⟨rs (Iw z) n, ?_⟩
  rw [Iw, h1, h2, Iw, shift_lf (cpl_mem_Xs (mem_Q hz).2.1.1)]; rfl
end Kol.Kc
