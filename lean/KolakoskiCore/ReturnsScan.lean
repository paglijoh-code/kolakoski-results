import KolakoskiCore.PrefixReturns
import KolakoskiCore.EntropySearch
import ReturnsNative

/-!
# `returns/prefix-returns`, Theorem 4: correctness of the scan

`ReturnsNative.lean` holds the program. Here:

* `kbytes_sound`: the byte array of `kbytes N` holds `K₀ … K_N` (`0` = 1, `1` = 2);
* `scan_sound`: `scan` walks the columns `EN.enc (phs 26 i)` with the transport table `EN.raw 26`
  (`EN.raw_spec`), so a `true` answer excludes every cut with letter 2 and 26 one-bits;
* `piter_sound`: `piter` computes `P^[n]`;
* `scanHyp_of`: `scanOK 556582010 = true` gives `PR.ScanHyp`, the hypothesis of Theorem 4's
  first part.
-/

namespace Kol.RN

open Kol List

/-! ### Byte arrays -/

lemma size_set! (a : ByteArray) (i : ℕ) (v : UInt8) : (a.set! i v).size = a.size := by
  show (a.data.setIfInBounds i v).size = a.data.size
  rw [Array.size_setIfInBounds]

lemma get!_set!_eq {a : ByteArray} {i : ℕ} (h : i < a.size) (v : UInt8) :
    (a.set! i v).get! i = v := by
  have h' : i < a.data.size := h
  simp only [ByteArray.set!, ByteArray.get!]
  rw [getElem!_pos _ _ (by simpa using h')]
  simp

lemma get!_set!_ne (a : ByteArray) {i j : ℕ} (h : j ≠ i) (v : UInt8) :
    (a.set! i v).get! j = a.get! j := by
  simp only [ByteArray.set!, ByteArray.get!]
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Ne.symm h]

/-- The byte of a letter. -/
def bb (b : Bool) : UInt8 := if b then 1 else 0

/-- The array holds `K₀ … K_{n-1}`. -/
def Kb (a : ByteArray) (n : ℕ) : Prop := ∀ j < n, a.get! j = bb (k j)

lemma Kb_mono {a : ByteArray} {n n' : ℕ} (h : Kb a n) (hn : n' ≤ n) : Kb a n' :=
  fun j hj => h j (by omega)

lemma bb_eq_one (b : Bool) : (bb b == 1) = b := by cases b <;> rfl

lemma bb_toNat (b : Bool) : (bb b).toNat = b.toNat := by cases b <;> rfl

lemma byte_bodd (x : ℕ) : (if x % 2 == 1 then (1 : UInt8) else 0) = bb x.bodd := by
  have := Nat.mod_two_of_bodd x
  cases hb : x.bodd <;> simp [hb] at this <;> simp [this, bb]

/-! ### The generator -/

lemma gen_sound (N : ℕ) : ∀ (f x : ℕ) (a b : ByteArray), a.size = N + 3 → x ≤ P x →
    Kb a (P x) → gen N f x (P x) a = some b → Kb b (N + 1)
  | 0, _, _, _, _, _, _, h => by simp [gen] at h
  | f + 1, x, a, b, hs, hx, hK, h => by
    rw [gen] at h
    by_cases hN : N < P x
    · simp only [hN, ite_true] at h
      cases h
      exact Kb_mono hK (by omega)
    simp only [hN, ite_false] at h
    simp only [byte_bodd] at h
    set a1 := a.set! (P x) (bb x.bodd) with ha1
    have hs1 : a1.size = N + 3 := by rw [ha1, size_set!, hs]
    have hK1 : Kb a1 (P x + 1) := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [ha1, get!_set!_ne _ (by omega)]; exact hK j hj
      · rw [ha1, get!_set!_eq (by omega), k_P]
    have htwo : (a1.get! x == 1) = k x := by
      rw [hK1 x (by omega), bb_eq_one]
    rw [htwo] at h
    cases hkx : k x
    · rw [hkx] at h
      simp only [Bool.false_eq_true, ite_false] at h
      have hP : P (x + 1) = P x + 1 := by rw [P_succ, hkx]; rfl
      rw [← hP] at h
      exact gen_sound N f (x + 1) a1 b hs1 (by have := le_P (x + 1); omega)
        (by rw [hP]; exact hK1) h
    · rw [hkx] at h
      simp only [ite_true] at h
      have hP : P (x + 1) = P x + 2 := by rw [P_succ, hkx]; rfl
      rw [← hP] at h
      refine gen_sound N f (x + 1) _ b (by rw [size_set!, hs1]) (by have := le_P (x + 1); omega)
        ?_ h
      intro j hj
      rw [hP] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [get!_set!_ne _ (by omega)]; exact hK1 j hj
      · rw [get!_set!_eq (by omega), k_P_succ hkx]

lemma kbytes_sound {N : ℕ} {a : ByteArray} (h : kbytes N = some a) : Kb a (N + 1) := by
  unfold kbytes at h
  refine gen_sound N (N + 2) 0 ⟨Array.replicate (N + 3) 0⟩ a ?_ (by rw [P_zero]) (by rw [P_zero]; intro j hj; omega) ?_
  · show (Array.replicate (N + 3) (0 : UInt8)).size = N + 3
    simp
  · rw [P_zero]; exact h

/-! ### The scan -/

lemma phs_succ' (d i : ℕ) : phs d (i + 1) = Bf [k i] (phs d i) := (B_phs d i).symm

/-- What the scan needs of its table. -/
def TOK (T : Array ℕ) : Prop :=
  ∀ y < 2 ^ 26, ∀ c : Bool, T.getD (2 * y + c.toNat) 0 = EN.enc (Bf [c] (EN.dec 26 y))

lemma TOK_raw : TOK (EN.raw 26) := fun y hy c => EN.raw_spec 26 y hy c

lemma scan_sound {T : Array ℕ} (hT : TOK T) (a : ByteArray) (tgt lo : ℕ) : ∀ (f i : ℕ),
    Kb a (i + f) → scan T a tgt lo f i (EN.enc (phs 26 i)) = true →
    ∀ m, i ≤ m → m < i + f → lo ≤ m → ¬ (k m = true ∧ EN.enc (phs 26 m) = tgt)
  | 0, i, _, _, m, h1, h2, _ => by omega
  | f + 1, i, hK, h, m, h1, h2, hlo => by
    rw [scan] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h0, hrest⟩ := h
    have hc : a.get! i = bb (k i) := hK i (by omega)
    have hy : EN.enc (phs 26 i) < 2 ^ 26 := by
      have := EN.enc_lt (phs 26 i); rwa [length_phs] at this
    have e := EN.dec_enc (phs 26 i)
    rw [length_phs] at e
    have ht : T.getD (2 * EN.enc (phs 26 i) + (a.get! i).toNat) 0 = EN.enc (phs 26 (i + 1)) := by
      rw [hc, bb_toNat, hT _ hy, e, phs_succ']
    rw [ht] at hrest
    rcases Nat.lt_or_ge i m with him | him
    · exact scan_sound hT a tgt lo f (i + 1) (Kb_mono hK (by omega)) hrest m (by omega) (by omega) hlo
    · obtain rfl : m = i := by omega
      rintro ⟨hk, he⟩
      rw [hc, bb_eq_one, hk, he] at h0
      simp [hlo] at h0

/-! ### `P` -/

lemma pvAux_eq (a : ByteArray) : ∀ (f x s : ℕ), Kb a (x + f) → pvAux a f x s = s + P (x + f) - P x
  | 0, x, s, _ => by simp [pvAux]
  | f + 1, x, s, hK => by
    rw [pvAux, pvAux_eq a f (x + 1) _ (Kb_mono hK (by omega)), hK x (by omega), bb_toNat,
      show x + (f + 1) = x + 1 + f by omega, P_succ x]
    have hm : P (x + 1) ≤ P (x + 1 + f) := by
      have := P_iter_mono 1 (show x + 1 ≤ x + 1 + f by omega); simpa using this
    rw [P_succ x] at hm
    cases k x <;> simp [val] at hm ⊢ <;> omega

lemma pvAux_ge (a : ByteArray) : ∀ (f x s : ℕ), s + f ≤ pvAux a f x s
  | 0, _, _ => by simp [pvAux]
  | f + 1, x, s => by
    rw [pvAux]; have := pvAux_ge a f (x + 1) (s + 1 + (a.get! x).toNat); omega

lemma piter_ge (a : ByteArray) : ∀ (n x : ℕ), x ≤ piter a n x
  | 0, _ => le_rfl
  | n + 1, x => by
    rw [piter]
    exact ((by simpa using pvAux_ge a x 0 0) : x ≤ pvAux a x 0 0).trans (piter_ge a n _)

lemma piter_sound {a : ByteArray} {M : ℕ} (hK : Kb a M) :
    ∀ (n x : ℕ), piter a n x ≤ M → piter a n x = P^[n] x
  | 0, _, _ => rfl
  | n + 1, x, h => by
    rw [piter] at h ⊢
    have h1 : pvAux a x 0 0 ≤ M := (piter_ge a n _).trans h
    have h2 : x ≤ M := (by simpa using pvAux_ge a x 0 0 : x ≤ pvAux a x 0 0).trans h1
    have e : pvAux a x 0 0 = P x := by
      rw [pvAux_eq a x 0 0 (Kb_mono hK (by omega))]; simp [P_zero]
    rw [e] at h ⊢
    rw [piter_sound hK n (P x) h, Function.iterate_succ_apply]

lemma hiter_ge (a : ByteArray) : ∀ (n x : ℕ), x ≤ hiter a n x
  | 0, _ => le_rfl
  | n + 1, x => by
    rw [hiter]
    have := (by simpa using pvAux_ge a x 0 0 : x ≤ pvAux a x 0 0)
    exact (by omega : x ≤ pvAux a x 0 0 + 1).trans (hiter_ge a n _)

lemma hiter_sound {a : ByteArray} {M : ℕ} (hK : Kb a M) :
    ∀ (n x : ℕ), hiter a n x ≤ M → hiter a n x = PR.F^[n] x
  | 0, _, _ => rfl
  | n + 1, x, h => by
    rw [hiter] at h ⊢
    have h1 : pvAux a x 0 0 + 1 ≤ M := (hiter_ge a n _).trans h
    have h2 : x ≤ M := (by simpa using pvAux_ge a x 0 0 : x ≤ pvAux a x 0 0).trans (by omega)
    have e : pvAux a x 0 0 = P x := by
      rw [pvAux_eq a x 0 0 (Kb_mono hK (by omega))]; simp [P_zero]
    rw [e] at h ⊢
    rw [hiter_sound hK n (P x + 1) h, Function.iterate_succ_apply]; rfl

/-- The constant `17,857` of (4.1), from the check `gapOK`. -/
theorem gapD25_of (H : gapOK = true) : PR.gapD 25 = 17857 := by
  unfold gapOK at H
  generalize ho : kbytes 167388 = o at H
  cases o with
  | none => exact absurd H (by simp [gapChk])
  | some a =>
    simp only [gapChk, Bool.and_eq_true, beq_iff_eq] at H
    obtain ⟨H1, H2⟩ := H
    have hK := kbytes_sound ho
    have e1 := piter_sound hK 28 2 (by omega)
    have e2 := hiter_sound hK 26 2 (by omega)
    rw [H1] at e1; rw [H2] at e2
    rw [PR.gapD, show 25 + 3 = 28 from rfl, show 25 + 1 = 26 from rfl, PR.H]
    rw [← e1, ← e2]

/-! ### The conclusion -/

lemma enc_rep (n : ℕ) : EN.enc (replicate n true) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replicate_succ, EN.enc, ih]
    have := Nat.one_le_two_pow (n := n)
    simp [pow_succ]; omega

lemma phs_A {m : ℕ} (hm : m ∈ PR.A 25) : phs 26 m = replicate 26 true := by
  apply List.ext_getElem (by simp [length_phs])
  intro i h1 _
  simp only [phs, getElem_map, getElem_range, getElem_replicate]
  exact hm.2.2 i (by rw [length_phs] at h1; omega)

lemma enc_phs_zero : EN.enc (phs 26 0) = 0 := by
  have : phs 26 0 = replicate 26 false := by
    apply List.ext_getElem (by simp [length_phs])
    intro i _ _
    simp [phs, Function.iterate_fixed P_zero]
  rw [this]; rfl

lemma scan_gen {T : Array ℕ} (hT : TOK T) {N : ℕ} {a : ByteArray} (hk : kbytes N = some a)
    (hs : scan T a (2 ^ 26 - 1) 2 (N + 1) 0 0 = true) (hp : piter a 48 2 = N) :
    P^[48] 2 = N ∧ ∀ m ∈ PR.A 25, N < m := by
  have hK := kbytes_sound hk
  refine ⟨by rw [← piter_sound hK 48 2 (by omega), hp], fun m hm => ?_⟩
  by_contra hle
  have := hm.1
  have := scan_sound hT a _ 2 _ 0 (by simpa using hK) (by rw [enc_phs_zero]; exact hs) m
    (by omega) (by omega) (by omega)
  exact this ⟨hm.2.1, by rw [phs_A hm, enc_rep]⟩

/-- **The scan gives `ScanHyp`.** -/
theorem scanHyp_of (H : scanOK 556582010 = true) : PR.ScanHyp := by
  have key : ∀ N, scanOK N = true → P^[48] 2 = N ∧ ∀ m ∈ PR.A 25, N < m := by
    intro N H
    unfold scanOK at H
    split at H
    · simp at H
    · rename_i a hk
      simp only [Bool.and_eq_true, beq_iff_eq] at H
      exact scan_gen TOK_raw hk H.1 H.2
  obtain ⟨h1, h2⟩ := key _ H
  intro m hm
  rw [h1]
  exact h2 m hm

end Kol.RN
