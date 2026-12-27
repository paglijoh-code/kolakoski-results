import KolakoskiCore.DensityBound
import KolakoskiCore.Crossing
import DensityNative

/-!
# Correctness of the density search

`DensityNative.lean` is the search program. This file proves that a nonzero result implies
Theorem A of `density/density-bound` (`Kol.DB.ThmA`, for an explicit `B`), and hence the density
bound. No computation happens here; the runs are in `DensityRun/`.
-/

namespace Kol.DS
open Kol List

/-! ### The byte table -/

/-- `T` stores the words `g 0, …, g (n-1)`, little-endian. -/
def Rep (T : ByteArray) (g : ℕ → UInt64) (n : ℕ) : Prop :=
  T.size = 8 * n ∧ ∀ k < n, ∀ b < 8, T.data[8 * k + b]? = some (g k >>> UInt64.ofNat (8 * b)).toUInt8

lemma push64_data (T : ByteArray) (e : UInt64) :
    (push64 T e).data = T.data ++ #[(e >>> UInt64.ofNat (8 * 0)).toUInt8,
      (e >>> UInt64.ofNat (8 * 1)).toUInt8, (e >>> UInt64.ofNat (8 * 2)).toUInt8,
      (e >>> UInt64.ofNat (8 * 3)).toUInt8, (e >>> UInt64.ofNat (8 * 4)).toUInt8,
      (e >>> UInt64.ofNat (8 * 5)).toUInt8, (e >>> UInt64.ofNat (8 * 6)).toUInt8,
      (e >>> UInt64.ofNat (8 * 7)).toUInt8] := by
  have h0 : e >>> UInt64.ofNat (8 * 0) = e := by
    apply UInt64.toNat_inj.mp; simp
  rw [h0]
  rw [show UInt64.ofNat (8 * 1) = 8 from rfl, show UInt64.ofNat (8 * 2) = 16 from rfl,
    show UInt64.ofNat (8 * 3) = 24 from rfl, show UInt64.ofNat (8 * 4) = 32 from rfl,
    show UInt64.ofNat (8 * 5) = 40 from rfl, show UInt64.ofNat (8 * 6) = 48 from rfl,
    show UInt64.ofNat (8 * 7) = 56 from rfl]
  apply Array.ext'
  simp [push64]

lemma rep_push {T : ByteArray} {g : ℕ → UInt64} {n : ℕ} (h : Rep T g n) :
    Rep (push64 T (g n)) g (n + 1) := by
  obtain ⟨hs, hg⟩ := h
  have hs' : T.data.size = 8 * n := hs
  constructor
  · show (push64 T (g n)).data.size = _
    rw [push64_data]; simp [hs']; ring
  · intro k hk b hb
    rw [push64_data]
    rcases Nat.lt_or_ge k n with hkn | hkn
    · rw [Array.getElem?_append_left (by omega)]; exact hg k hkn b hb
    · obtain rfl : k = n := by omega
      rw [Array.getElem?_append_right (by omega), hs', Nat.add_sub_cancel_left]
      interval_cases b <;> rfl

lemma rep_fill (f : UInt64 → UInt64) (g : ℕ → UInt64) :
    ∀ (n : ℕ) (i : UInt64) (T : ByteArray), i.toNat + n < 2 ^ 64 → Rep T g i.toNat →
      (∀ k, i.toNat ≤ k → k < i.toNat + n → g k = f (UInt64.ofNat k)) →
      Rep (fill f n i T) g (i.toNat + n) := by
  intro n
  induction n with
  | zero => intro i T _ h _; exact h
  | succ n ih =>
    intro i T hi h hg
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; show (i.toNat + 1) % 2 ^ 64 = _; omega
    have e : g i.toNat = f i := by rw [hg _ le_rfl (by omega), UInt64.ofNat_toNat]
    have := ih (i + 1) (push64 T (f i)) (by omega) (by rw [hi1, ← e]; exact rep_push h)
      (fun k h1 h2 => hg k (by omega) (by omega))
    rw [hi1] at this
    rw [fill, show i.toNat + (n + 1) = i.toNat + 1 + n by ring]; exact this

lemma bytes_or (e : UInt64) :
    (e >>> UInt64.ofNat (8 * 0)).toUInt8.toUInt64
    ||| ((e >>> UInt64.ofNat (8 * 1)).toUInt8.toUInt64 <<< 8)
    ||| ((e >>> UInt64.ofNat (8 * 2)).toUInt8.toUInt64 <<< 16)
    ||| ((e >>> UInt64.ofNat (8 * 3)).toUInt8.toUInt64 <<< 24)
    ||| ((e >>> UInt64.ofNat (8 * 4)).toUInt8.toUInt64 <<< 32)
    ||| ((e >>> UInt64.ofNat (8 * 5)).toUInt8.toUInt64 <<< 40)
    ||| ((e >>> UInt64.ofNat (8 * 6)).toUInt8.toUInt64 <<< 48)
    ||| ((e >>> UInt64.ofNat (8 * 7)).toUInt8.toUInt64 <<< 56) = e := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show UInt64.ofNat (8 * 0) = 0 from rfl, show UInt64.ofNat (8 * 1) = 8 from rfl,
    show UInt64.ofNat (8 * 2) = 16 from rfl, show UInt64.ofNat (8 * 3) = 24 from rfl,
    show UInt64.ofNat (8 * 4) = 32 from rfl, show UInt64.ofNat (8 * 5) = 40 from rfl,
    show UInt64.ofNat (8 * 6) = 48 from rfl, show UInt64.ofNat (8 * 7) = 56 from rfl]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, UInt64.toBitVec_ofNat]
  rw [show (0#64 % 64).toNat = 0 from rfl, show (8#64 % 64).toNat = 8 from rfl,
    show (16#64 % 64).toNat = 16 from rfl, show (24#64 % 64).toNat = 24 from rfl,
    show (32#64 % 64).toNat = 32 from rfl, show (40#64 % 64).toNat = 40 from rfl,
    show (48#64 % 64).toNat = 48 from rfl, show (56#64 % 64).toNat = 56 from rfl]
  generalize e.toBitVec.getLsbD = g
  interval_cases i <;> simp

lemma get64_rep {T : ByteArray} {g : ℕ → UInt64} {n : ℕ} (h : Rep T g n) (hn : n ≤ 2 ^ 29)
    {i : UInt64} (hi : i.toNat < n) : get64 T i = g i.toNat := by
  obtain ⟨hs, hg⟩ := h
  have h1 : i < 0x20000000 := by show i.toNat < 536870912; omega
  have ho := toNat_off h1
  have hb : ∀ k < 8, ((i <<< 3).toUSize + USize.ofNat k).toNat = 8 * i.toNat + k := by
    intro k hk
    have h3 : (USize.ofNat k).toNat = k := by
      apply USize.toNat_ofNat_of_lt'
      show k < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
    rw [USize.toNat_add, h3, ho, Nat.mod_eq_of_lt]
    · ring
    · rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
  have key : ∀ k (hk : k < 8) (o : USize) (ho : o.toNat = 8 * i.toNat + k) (h' : o.toNat < T.size),
      T.uget o h' = (g i.toNat >>> UInt64.ofNat (8 * k)).toUInt8 := by
    intro k hk o ho h'
    have := hg i.toNat hi k hk
    rw [← ho] at this
    obtain ⟨_, h2⟩ := Array.getElem?_eq_some_iff.mp this
    exact h2
  unfold get64
  rw [dite_eq_left ⟨h1, by rw [ho]; omega⟩]
  simp only []
  rw [← bytes_or (g i.toNat), ← key 0 (by decide) (i <<< 3).toUSize (by rw [ho]; ring) (by omega),
    ← key 1 (by decide) ((i <<< 3).toUSize + 1) (hb 1 (by decide)) (lt_of_eq_of_lt (hb 1 (by decide)) (by omega)),
    ← key 2 (by decide) ((i <<< 3).toUSize + 2) (hb 2 (by decide)) (lt_of_eq_of_lt (hb 2 (by decide)) (by omega)),
    ← key 3 (by decide) ((i <<< 3).toUSize + 3) (hb 3 (by decide)) (lt_of_eq_of_lt (hb 3 (by decide)) (by omega)),
    ← key 4 (by decide) ((i <<< 3).toUSize + 4) (hb 4 (by decide)) (lt_of_eq_of_lt (hb 4 (by decide)) (by omega)),
    ← key 5 (by decide) ((i <<< 3).toUSize + 5) (hb 5 (by decide)) (lt_of_eq_of_lt (hb 5 (by decide)) (by omega)),
    ← key 6 (by decide) ((i <<< 3).toUSize + 6) (hb 6 (by decide)) (lt_of_eq_of_lt (hb 6 (by decide)) (by omega)),
    ← key 7 (by decide) ((i <<< 3).toUSize + 7) (hb 7 (by decide)) (lt_of_eq_of_lt (hb 7 (by decide)) (by omega))]

/-! ### Entries -/

/-- The biased field `f` is an upper bound for the cost `c` (or carries no information). -/
def FOk (f : UInt64) (c : ℤ) : Prop := f.toNat < 2 ^ 36 ∧ (f = top ∨ c + 2 ^ 35 ≤ (f.toNat : ℤ))

/-- The entry `e` has target state `s` and a cost field bounding `c`. -/
def Ok (e : UInt64) (s : ℕ) (c : ℤ) : Prop := (e &&& msk).toNat = s ∧ FOk (e >>> 28) c

lemma top_toNat : top.toNat = 2 ^ 36 - 1 := rfl
lemma bias_toNat : bias.toNat = 2 ^ 35 := rfl

lemma addF_ok {f g : UInt64} {a b : ℤ} (hf : FOk f a) (hg : FOk g b) : FOk (addF f g) (a + b) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  unfold addF
  by_cases h : f == top || g == top
  · rw [ite_eq_left h]; exact ⟨by decide, Or.inl rfl⟩
  rw [ite_eq_right h]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
  have hf3 := hf2.resolve_left h.1
  have hg3 := hg2.resolve_left h.2
  have hs : (f + g).toNat = f.toNat + g.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  simp only []
  by_cases h1 : f + g < bias
  · rw [ite_eq_left h1]
    have : (f + g).toNat < 2 ^ 35 := h1
    refine ⟨by decide, Or.inr ?_⟩
    show _ ≤ ((0 : ℕ) : ℤ)
    omega
  · rw [ite_eq_right h1]
    have h1' : 2 ^ 35 ≤ (f + g).toNat := not_lt.mp h1
    have hd : (f + g - bias).toNat = f.toNat + g.toNat - 2 ^ 35 := by
      rw [UInt64.toNat_sub_of_le _ _ (show bias.toNat ≤ _ from h1'), hs]; rfl
    by_cases h2 : f + g - bias < top
    · rw [ite_eq_left h2]
      have : (f + g - bias).toNat < 2 ^ 36 - 1 := h2
      exact ⟨by omega, Or.inr (by rw [hd]; omega)⟩
    · rw [ite_eq_right h2]; exact ⟨by decide, Or.inl rfl⟩

lemma and_msk (e : UInt64) : (e &&& msk).toNat = e.toNat % 2 ^ 28 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 28

lemma shr28 (e : UInt64) : (e >>> 28).toNat = e.toNat / 2 ^ 28 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 28

lemma pack_ok {t f : UInt64} {c : ℤ} (ht : t.toNat < 2 ^ 28) (hf : FOk f c) :
    Ok (t ||| (f <<< 28)) t.toNat c := by
  have h1 : (f <<< 28).toNat = 2 ^ 28 * f.toNat := by
    rw [UInt64.toNat_shiftLeft]; show f.toNat <<< 28 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]; have := hf.1; omega
  have h2 : (t ||| (f <<< 28)).toNat = 2 ^ 28 * f.toNat + t.toNat := by
    rw [UInt64.toNat_or, h1, Nat.lor_comm, Nat.two_pow_add_eq_or_of_lt ht]
  have h3 : (t ||| (f <<< 28)) >>> 28 = f := by
    apply UInt64.toNat_inj.mp; rw [shr28, h2]; omega
  exact ⟨by rw [and_msk, h2]; omega, by rw [h3]; exact hf⟩

/-! ### The machine table -/

/-- State number of a phase list (top level = highest bit, `true` = letter 2 = bit 1). -/
def enc : List Bool → ℕ
  | [] => 0
  | t :: ts => t.toNat * 2 ^ ts.length + enc ts

lemma enc_lt (ts : List Bool) : enc ts < 2 ^ ts.length := by
  induction ts with
  | nil => simp [enc]
  | cons t ts ih => cases t <;> simp [enc, pow_succ] <;> omega

/-- Cost (in the program's units) of the input `w`, with the bottom `r` rows counted. -/
def cc (r : ℕ) (a : ℤ) : List Bool → List Bool → ℤ
  | [], _ => 0
  | t :: ts, w => (if ts.length < r then a * d (E t w) - (E t w).length else 0) + cc r a ts (E t w)

lemma cc_append (r : ℕ) (a : ℤ) (ts u v : List Bool) :
    cc r a ts (u ++ v) = cc r a ts u + cc r a (Bf u ts) v := by
  induction ts generalizing u v with
  | nil => simp [cc]
  | cons t ts ih =>
    simp only [cc, Bf_cons, E_append, ih, d_append, length_append, DB.length_Bf]
    split_ifs <;> push_cast <;> ring

/-- `T` is the correct `j`-level table. -/
def TabOk (r : ℕ) (a : ℤ) (j : ℕ) (T : ByteArray) : Prop :=
  ∃ g, Rep T g (2 ^ (j + 1)) ∧ ∀ ts : List Bool, ts.length = j → ∀ b : Bool,
    Ok (g (2 * enc ts + b.toNat)) (enc (Bf [b] ts)) (cc r a ts [b])

lemma shl1_or {s x : UInt64} (hs : s.toNat < 2 ^ 28) (hx : x.toNat < 2) :
    (s <<< 1 ||| x).toNat = 2 * s.toNat + x.toNat := by
  have h1 : (s <<< 1).toNat = 2 ^ 1 * s.toNat := by
    rw [UInt64.toNat_shiftLeft]; show s.toNat <<< 1 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]; omega
  rw [UInt64.toNat_or, h1, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

lemma d_one (t : Bool) : d [t] = if t then 1 else -1 := by cases t <;> rfl
lemma d_two (t : Bool) : d [t, t] = if t then 2 else -2 := by cases t <;> rfl

/-- One step of the table recurrence is correct. -/
lemma stepE_ok {r j : ℕ} {a : ℤ} {T : ByteArray} (hj : j < 28) (hT : TabOk r a j T)
    {m c1 c2 : UInt64} (hm : m.toNat = 2 ^ j)
    (h1 : FOk c1 (if j < r then -a - 1 else 0)) (h2 : FOk c2 (if j < r then a - 1 else 0))
    (t : Bool) (ts : List Bool) (hts : ts.length = j) (b : Bool) {i : UInt64}
    (hi : i.toNat = 2 * enc (t :: ts) + b.toNat) :
    Ok (stepE T m c1 c2 i) (enc (Bf [b] (t :: ts))) (cc r a (t :: ts) [b]) := by
  obtain ⟨g, hrep, hg⟩ := hT
  have hp : (2 : ℕ) ^ j ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn : (2 : ℕ) ^ (j + 1) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hj1 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have he : enc ts < 2 ^ j := hts ▸ enc_lt ts
  have hb : b.toNat < 2 := Bool.toNat_lt b
  have hi' : i.toNat = 2 * (t.toNat * 2 ^ j + enc ts) + b.toNat := by rw [hi, enc, hts]
  have hst : (i >>> 1).toNat = t.toNat * 2 ^ j + enc ts := by
    rw [UInt64.toNat_shiftRight]; show i.toNat >>> 1 = _
    rw [Nat.shiftRight_eq_div_pow, hi']; omega
  have ha : (i &&& 1 == 0) = !b := by
    have : (i &&& 1).toNat = b.toNat := by
      rw [UInt64.toNat_and]; show i.toNat &&& (2 ^ 1 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hi']; omega
    cases b
    · have : i &&& 1 = 0 := UInt64.toNat_inj.mp this
      rw [this]; rfl
    · have : i &&& 1 = 1 := UInt64.toNat_inj.mp this
      rw [this]; rfl
  have hlt : (i >>> 1 < m) ↔ t = false := by
    show (i >>> 1).toNat < m.toNat ↔ _
    rw [hst, hm]; cases t <;> simp; omega
  have hx : (if i >>> 1 < m then (0 : UInt64) else 1).toNat = t.toNat := by
    cases t
    · rw [ite_eq_left (hlt.mpr rfl)]; rfl
    · rw [ite_eq_right (by rw [hlt]; simp)]; rfl
  have hs : (if i >>> 1 < m then i >>> 1 else i >>> 1 - m).toNat = enc ts := by
    cases t
    · rw [ite_eq_left (hlt.mpr rfl), hst]; simp
    · have h : ¬ i >>> 1 < m := by rw [hlt]; simp
      rw [ite_eq_right h, UInt64.toNat_sub_of_le _ _ (show m.toNat ≤ (i >>> 1).toNat by
        rw [hst, hm]; simp), hst, hm]; simp
  have hhi : (if i >>> 1 < m then m else 0).toNat = (!t).toNat * 2 ^ j := by
    cases t
    · rw [ite_eq_left (hlt.mpr rfl), hm]; simp
    · rw [ite_eq_right (by rw [hlt]; simp)]; simp
  have hc : FOk (if i >>> 1 < m then c1 else c2)
      (if j < r then a * (if t then 1 else -1) - 1 else 0) := by
    cases t
    · rw [ite_eq_left (hlt.mpr rfl)]; simpa using h1
    · rw [ite_eq_right (by rw [hlt]; simp)]; simpa using h2
  unfold stepE
  simp only [ha]
  generalize (if i >>> 1 < m then (0 : UInt64) else 1) = x at hx ⊢
  generalize (if i >>> 1 < m then i >>> 1 else i >>> 1 - m) = s at hs ⊢
  generalize (if i >>> 1 < m then m else 0) = hh at hhi ⊢
  generalize (if i >>> 1 < m then c1 else c2) = c at hc ⊢
  have ht2 : t.toNat < 2 := Bool.toNat_lt t
  have hu : get64 T (s <<< 1 ||| x) = g (2 * enc ts + t.toNat) := by
    have e : (s <<< 1 ||| x).toNat = 2 * enc ts + t.toNat := by
      rw [shl1_or (by omega) (by omega), hs, hx]
    rw [get64_rep hrep hn (by omega), e]
  rw [hu]
  have Hu := hg ts hts t
  generalize g (2 * enc ts + t.toNat) = u at Hu ⊢
  have hl1 : (Bf [t] ts).length = j := (DB.length_Bf _ _).trans hts
  have he1 : enc (Bf [t] ts) < 2 ^ j := hl1 ▸ enc_lt _
  have hv : get64 T ((u &&& msk) <<< 1 ||| x) = g (2 * enc (Bf [t] ts) + t.toNat) := by
    have e : ((u &&& msk) <<< 1 ||| x).toNat = 2 * enc (Bf [t] ts) + t.toNat := by
      rw [shl1_or (by rw [Hu.1]; omega) (by omega), Hu.1, hx]
    rw [get64_rep hrep hn (by omega), e]
  rw [hv]
  have Hv := hg (Bf [t] ts) hl1 t
  generalize g (2 * enc (Bf [t] ts) + t.toNat) = v at Hv ⊢
  have hl2 : (Bf [t] (Bf [t] ts)).length = j := (DB.length_Bf _ _).trans hl1
  have he2 : enc (Bf [t] (Bf [t] ts)) < 2 ^ j := hl2 ▸ enc_lt _
  have hnt : (!t).toNat * 2 ^ j ≤ 2 ^ j := by cases t <;> simp
  have hadd : ∀ (w : UInt64) (l : ℕ), (w &&& msk).toNat = l → l < 2 ^ j →
      (hh + (w &&& msk)).toNat = (!t).toNat * 2 ^ j + l := by
    intro w l h1 h2
    rw [UInt64.toNat_add, h1, hhi]; exact Nat.mod_eq_of_lt (by omega)
  have Hf := addF_ok Hu.2 hc
  cases b
  · rw [ite_eq_left (by rfl)]
    have := pack_ok (t := hh + (u &&& msk)) (by rw [hadd u _ Hu.1 he1]; omega) Hf
    rw [hadd u _ Hu.1 he1] at this
    convert this using 1
    · simp [Bf_cons, E, val, enc, hl1]
    · simp only [cc, E, val, hts]
      simp [d_one]; ring
  · rw [ite_eq_right (by simp)]
    have := pack_ok (t := hh + (v &&& msk)) (by rw [hadd v _ Hv.1 he2]; omega)
      (addF_ok Hf (addF_ok Hv.2 hc))
    rw [hadd v _ Hv.1 he2] at this
    have eB : Bf [t, t] ts = Bf [t] (Bf [t] ts) := Bf_append [t] [t] ts
    have eC : cc r a ts [t, t] = cc r a ts [t] + cc r a (Bf [t] ts) [t] := cc_append r a ts [t] [t]
    have eE : E t [true] = [t, t] := rfl
    convert this using 1
    · simp [Bf_cons, eE, eB, enc, hl2]
    · simp only [cc, eE, eC, hts, d_two]
      cases t <;> simp <;> split_ifs <;> ring

lemma table_ok (r : ℕ) (a : ℤ) {c1 c2 : UInt64} (h1 : FOk c1 (-a - 1)) (h2 : FOk c2 (a - 1)) :
    ∀ j ≤ 28, TabOk r a j (table r c1 c2 j) := by
  have h0 : FOk bias 0 := ⟨by decide, Or.inr (by rw [bias_toNat]; norm_num)⟩
  have hempty : ∀ g, Rep ByteArray.empty g 0 := fun g => ⟨rfl, fun k hk => absurd hk (by omega)⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => bias <<< 28, ?_, ?_⟩
    · exact rep_fill (fun _ => bias <<< 28) (fun _ => bias <<< 28) 2 0
        (ByteArray.emptyWithCapacity 16) (by decide) (hempty _) (fun _ _ _ => rfl)
    · intro ts hts b
      obtain rfl := List.length_eq_zero_iff.mp hts
      have e0 : (bias <<< 28 : UInt64) &&& msk = 0 := by decide
      have e1 : (bias <<< 28 : UInt64) >>> 28 = bias := by decide
      refine ⟨?_, ?_⟩
      · show ((bias <<< 28 : UInt64) &&& msk).toNat = 0
        rw [e0]; rfl
      · show FOk ((bias <<< 28 : UInt64) >>> 28) 0
        rw [e1]; exact h0
  | succ j ih =>
    intro hj
    have hT := ih (by omega)
    have hp : (2 : ℕ) ^ (j + 2) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm : ((1 : UInt64) <<< UInt64.ofNat j).toNat = 2 ^ j := by
      have e : (UInt64.ofNat j).toNat = j := by
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hq : (2 : ℕ) ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hj64 : j % 64 = j := Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_shiftLeft, e, hj64, Nat.shiftLeft_eq, h1, one_mul]
      exact Nat.mod_eq_of_lt hq
    refine ⟨fun k => stepE (table r c1 c2 j) ((1 : UInt64) <<< UInt64.ofNat j)
      (if j < r then c1 else bias) (if j < r then c2 else bias) (UInt64.ofNat k), ?_, ?_⟩
    · have := rep_fill (stepE (table r c1 c2 j) ((1 : UInt64) <<< UInt64.ofNat j)
        (if j < r then c1 else bias) (if j < r then c2 else bias)) _ (2 ^ (j + 2)) 0
        (ByteArray.emptyWithCapacity (2 ^ (j + 5)))
        (by show 0 + 2 ^ (j + 2) < 2 ^ 64; omega) (hempty _) (fun _ _ _ => rfl)
      rw [show (0 : UInt64).toNat = 0 from rfl, zero_add] at this
      exact this
    · intro ts hts b
      rcases ts with _ | ⟨t, ts⟩
      · simp at hts
      have hts' : ts.length = j := by simpa using hts
      have hl := enc_lt (t :: ts)
      rw [hts] at hl
      have hb : b.toNat < 2 := Bool.toNat_lt b
      have hp2 : (2 : ℕ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      refine stepE_ok (by omega) hT hm ?_ ?_ t ts hts' b ?_
      · split_ifs; exacts [h1, h0]
      · split_ifs; exacts [h2, h0]
      · rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

/-! ### Smoothness, online -/

open Kol.DB (rl Dw Smooth d1 dl)

/-- The nibble describing one level of the derivative tower. -/
def code (w : List Bool) : ℕ :=
  if w = [] then 0 else
    8 + 4 * (if 2 ≤ (rl w).length then 1 else 0) + 2 * (if (rl w).getLast? = some 2 then 1 else 0)
      + (if w.getLast? = some true then 1 else 0)

/-- The stack `st` describes `w, D w, …, D^{n-1} w`. -/
def Desc : ℕ → ℕ → List Bool → Prop
  | 0, _, _ => True
  | n + 1, st, w => st % 16 = code w ∧ Desc n (st / 16) (Dw w)

lemma Desc_congr : ∀ (n : ℕ) {s t : ℕ} (w : List Bool), s % 16 ^ n = t % 16 ^ n → Desc n s w → Desc n t w
  | 0, _, _, _, _, _ => trivial
  | n + 1, s, t, w, h, ⟨h1, h2⟩ => by
    have e : (16 : ℕ) ^ (n + 1) = 16 * 16 ^ n := by ring
    rw [e] at h
    refine ⟨?_, Desc_congr n _ ?_ h2⟩
    · rw [← h1, ← Nat.mod_mul_right_mod s 16 (16 ^ n), h, Nat.mod_mul_right_mod]
    · rw [← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self]

lemma smooth_Dw {w : List Bool} (h : Smooth w) : Smooth (Dw w) := fun k n hn =>
  h (k + 1) n (by rwa [Function.iterate_succ_apply])

lemma rl_eq_nil {w : List Bool} : rl w = [] ↔ w = [] :=
  ⟨fun h => by by_contra h'; exact DB.rl_ne_nil h' h, fun h => by rw [h]; rfl⟩

lemma rl_pos : ∀ (w : List Bool), ∀ n ∈ rl w, 1 ≤ n
  | [] => by simp [rl]
  | a :: w => by
    have ih := rl_pos w
    rw [DB.rl_cons]
    split_ifs with h
    · obtain ⟨b, v, rfl⟩ : ∃ b v, w = b :: v := by
        rcases w with _ | ⟨b, v⟩
        · simp at h
        · exact ⟨_, _, rfl⟩
      obtain ⟨n, r, hr, hn⟩ := DB.rl_head b v
      rw [hr] at ih ⊢
      intro m hm
      simp only [DB.bump, mem_cons] at hm
      rcases hm with rfl | hm
      · omega
      · exact ih m (by simp [hm])
    · intro m hm
      simp only [mem_cons] at hm
      rcases hm with rfl | hm
      · exact le_rfl
      · exact ih m hm

lemma dl_concat (r : List ℕ) (n : ℕ) : dl (r ++ [n]) = if n = 1 then r else r ++ [n] := by
  simp [dl]

lemma d1_concat {r : List ℕ} (h : r ≠ []) (n : ℕ) : d1 (r ++ [n]) = d1 r ++ [n] := by
  rcases r with _ | ⟨m, r⟩
  · exact absurd rfl h
  · by_cases hm : m = 1 <;> simp [d1, hm]

/-- The run structure of a nonempty word with runs `≤ 2`, seen from its last run. -/
lemma last_run {w : List Bool} (hw : w ≠ []) (h2 : ∀ n ∈ rl w, n ≤ 2) :
    ∃ R, rl w = R ++ [1] ∨ rl w = R ++ [2] := by
  obtain h | ⟨R, n, h⟩ := (rl w).eq_nil_or_concat
  · exact absurd h (DB.rl_ne_nil hw)
  · rw [concat_eq_append] at h
    have h1 := rl_pos w n (by simp [h])
    have h2 := h2 n (by simp [h])
    refine ⟨R, ?_⟩
    interval_cases n
    · exact Or.inl h
    · exact Or.inr h

lemma bumpL_concat (R : List ℕ) (n : ℕ) : DB.bumpL (R ++ [n]) = R ++ [n + 1] := by
  simp [DB.bumpL, DB.bump]

lemma smooth_two {w : List Bool} (h : Smooth w) : ∀ n ∈ rl w, n ≤ 2 := h 0

/-- `(q <<< 4) ||| c` for a nibble `c`. -/
lemma nib {q c : UInt64} (hc : c.toNat < 16) :
    ((q <<< 4) ||| c).toNat % 16 = c.toNat ∧ ((q <<< 4) ||| c).toNat / 16 = q.toNat % 2 ^ 60 := by
  have h1 : (q <<< 4).toNat = 2 ^ 4 * (q.toNat % 2 ^ 60) := by
    rw [UInt64.toNat_shiftLeft]; show q.toNat <<< 4 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]; omega
  have h2 : ((q <<< 4) ||| c).toNat = 2 ^ 4 * (q.toNat % 2 ^ 60) + c.toNat := by
    rw [UInt64.toNat_or, h1, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  rw [h2]; omega

lemma desc_nib {n : ℕ} (hn : n < 16) {q c : UInt64} {w : List Bool} (hc : c.toNat < 16)
    (h1 : c.toNat = code w) (h2 : Desc n q.toNat (Dw w)) :
    ((q <<< 4) ||| c) ≠ 0 ∧ Desc (n + 1) ((q <<< 4) ||| c).toNat w ∨ code w = 0 := by
  obtain ⟨e1, e2⟩ := nib (q := q) hc
  by_cases h0 : code w = 0
  · exact Or.inr h0
  refine Or.inl ⟨fun h => ?_, by rw [e1, h1], ?_⟩
  · rw [h] at e1; exact h0 (by rw [← h1, ← e1]; rfl)
  · refine Desc_congr n _ ?_ h2
    rw [e2]
    have : (16 : ℕ) ^ n ∣ 2 ^ 60 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]; exact Nat.pow_dvd_pow 2 (by omega)
    exact (Nat.mod_mod_of_dvd _ this).symm

lemma code_snoc_ne (w : List Bool) (b : Bool) : code (w ++ [b]) ≠ 0 := by
  simp [code]

lemma code_of {v S : List Bool} {b : Bool} {R : List ℕ} {m : ℕ} (hS : S = v ++ [b])
    (h : rl S = R ++ [m]) :
    code S = 8 + 4 * (if 1 ≤ R.length then 1 else 0) + 2 * (if m = 2 then 1 else 0)
      + (if b then 1 else 0) := by
  have h1 : S.getLast? = some b := by simp [hS]
  have h2 : S ≠ [] := by simp [hS]
  unfold code
  rw [ite_eq_right h2, h, h1]
  simp

/-- Pushing a letter updates the stack, and rejects only non-smooth words. -/
lemma push_ok : ∀ (n : ℕ), n ≤ 16 → ∀ (st : UInt64) (w : List Bool) (b : Bool), Desc n st.toNat w →
    Smooth (w ++ [b]) → push n st (if b then 1 else 0) ≠ 0 ∧
      Desc n (push n st (if b then 1 else 0)).toNat (w ++ [b])
  | 0, _, _, _, _, _, _ => ⟨by simp [push], trivial⟩
  | n + 1, hn, st, w, b, ⟨h1, h2⟩, hs => by
    have hdiv : (st >>> 4).toNat = st.toNat / 16 := by
      rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 4
    have hmod : (st &&& 15).toNat = code w := by
      rw [UInt64.toNat_and, ← h1]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
    rw [← hdiv] at h2
    have fin : ∀ (q c : UInt64), c.toNat = code (w ++ [b]) → c.toNat < 16 →
        Desc n q.toNat (Dw (w ++ [b])) →
        ((q <<< 4) ||| c) ≠ 0 ∧ Desc (n + 1) ((q <<< 4) ||| c).toNat (w ++ [b]) := fun q c hc hc' hq =>
      (desc_nib (by omega) hc' hc hq).resolve_right (code_snoc_ne w b)
    have hsD := smooth_Dw hs
    unfold push
    generalize hA : st &&& 15 = A at hmod
    generalize st >>> 4 = q at h2
    simp only []
    rcases eq_or_ne w [] with rfl | hw
    · have hA0 : A = 0 := UInt64.toNat_inj.mp (by rw [hmod]; rfl)
      subst hA0
      have hD : Dw ([] ++ [b]) = Dw [] := by cases b <;> decide
      rw [ite_eq_left (by rfl)]
      exact fin _ _ (by cases b <;> decide) (by cases b <;> decide) (by rw [hD]; exact h2)
    · have hw2 : ∀ n ∈ rl w, n ≤ 2 := smooth_two (DB.smooth_prefix (prefix_append w [b]) hs)
      have hwb2 := smooth_two hs
      obtain ⟨u, c, rfl⟩ : ∃ u c, w = u ++ [c] := by
        obtain ⟨u, c, h⟩ := (w.eq_nil_or_concat).resolve_left hw
        exact ⟨u, c, by rw [h, concat_eq_append]⟩
      have hsn := DB.rl_snoc (u ++ [c]) b
      have hlast : (u ++ [c]).getLast? = some c := by simp
      rw [hlast] at hsn
      obtain ⟨R, hR⟩ := last_run hw hw2
      by_cases hcb : c = b
      · subst hcb
        rw [ite_eq_left rfl] at hsn
        rcases hR with hR | hR
        · -- single run becomes double
          rw [hR, bumpL_concat] at hsn
          have hD : Dw (u ++ [c] ++ [c]) = Dw (u ++ [c]) ++ [true] := by
            unfold Dw
            rw [hsn, hR]
            rcases eq_or_ne R [] with rfl | hR0
            · decide
            · rw [d1_concat hR0, d1_concat hR0, dl_concat, dl_concat]; simp
          have hcA : code (u ++ [c]) = 8 + 4 * (if 1 ≤ R.length then 1 else 0) + (if c then 1 else 0) := by
            rw [code_of rfl hR]; simp
          have hcB : code (u ++ [c] ++ [c]) =
              8 + 4 * (if 1 ≤ R.length then 1 else 0) + 2 + (if c then 1 else 0) := by
            rw [code_of rfl hsn]; simp
          rw [hD] at hsD fin
          obtain ⟨p1, p2⟩ := push_ok n (by omega) q _ true h2 hsD
          simp only [ite_true] at p1 p2
          rw [hcA] at hmod
          rw [hcB] at fin
          have hA' : A = UInt64.ofNat (8 + 4 * (if 1 ≤ R.length then 1 else 0) + (if c then 1 else 0)) := by
            apply UInt64.toNat_inj.mp; rw [hmod]; cases c <;> split_ifs <;> rfl
          have p1' : (push n q 1 == 0) = false := by simpa using p1
          have := fin (push n q 1) (A ||| 2) (by subst hA'; cases c <;> split_ifs <;> rfl)
            (by subst hA'; cases c <;> split_ifs <;> decide) p2
          clear fin hmod
          subst hA'
          cases c <;> by_cases hl : 1 ≤ R.length <;> simp only [hl] at this ⊢ <;>
            simpa [p1'] using this
        · rw [hR, bumpL_concat] at hsn
          exact absurd (hwb2 3 (by rw [hsn]; simp)) (by norm_num)
      · rw [ite_eq_right (by simpa using hcb)] at hsn
        have hb : b = !c := by cases b <;> cases c <;> simp_all
        subst hb
        rcases hR with hR | hR
        · rw [hR] at hsn
          have hcA : code (u ++ [c]) = 8 + 4 * (if 1 ≤ R.length then 1 else 0) + (if c then 1 else 0) := by
            rw [code_of rfl hR]; simp
          have hcB : code (u ++ [c] ++ [!c]) = 12 + (if c then 0 else 1) := by
            rw [code_of rfl hsn]; cases c <;> simp
          rw [hcA] at hmod
          rw [hcB] at fin
          have hA' : A = UInt64.ofNat (8 + 4 * (if 1 ≤ R.length then 1 else 0) + (if c then 1 else 0)) := by
            apply UInt64.toNat_inj.mp; rw [hmod]; cases c <;> split_ifs <;> rfl
          rcases eq_or_ne R [] with rfl | hR0
          · have hD : Dw (u ++ [c] ++ [!c]) = Dw (u ++ [c]) := by
              unfold Dw; rw [hsn, hR]; decide
            rw [hD] at fin
            have := fin q (12 ||| if (!c) then 1 else 0) (by cases c <;> rfl) (by cases c <;> decide) h2
            clear fin hmod
            subst hA'
            cases c <;> simpa using this
          · have hD : Dw (u ++ [c] ++ [!c]) = Dw (u ++ [c]) ++ [false] := by
              unfold Dw
              rw [hsn, hR, d1_concat (by simp), d1_concat hR0, dl_concat, dl_concat]; simp
            rw [hD] at hsD fin
            obtain ⟨p1, p2⟩ := push_ok n (by omega) q _ false h2 hsD
            simp only [Bool.false_eq_true, ite_false] at p1 p2
            have p1' : (push n q 0 == 0) = false := by simpa using p1
            have hl : 1 ≤ R.length := length_pos_iff.mpr hR0
            have := fin (push n q 0) (12 ||| if (!c) then 1 else 0) (by cases c <;> rfl)
              (by cases c <;> decide) p2
            clear fin hmod
            simp only [hl] at hA'
            subst hA'
            cases c <;> simpa [p1'] using this
        · rw [hR] at hsn
          have hcA : code (u ++ [c]) =
              8 + 4 * (if 1 ≤ R.length then 1 else 0) + 2 + (if c then 1 else 0) := by
            rw [code_of rfl hR]; simp
          have hcB : code (u ++ [c] ++ [!c]) = 12 + (if c then 0 else 1) := by
            rw [code_of rfl hsn]; cases c <;> simp
          rw [hcA] at hmod
          rw [hcB] at fin
          have hA' : A =
              UInt64.ofNat (8 + 4 * (if 1 ≤ R.length then 1 else 0) + 2 + (if c then 1 else 0)) := by
            apply UInt64.toNat_inj.mp; rw [hmod]; cases c <;> split_ifs <;> rfl
          have hD : Dw (u ++ [c] ++ [!c]) = Dw (u ++ [c]) := by
            unfold Dw
            rw [hsn, hR, d1_concat (by simp), dl_concat, ite_eq_left rfl]
            rcases eq_or_ne R [] with rfl | hR0
            · decide
            · rw [d1_concat hR0, dl_concat]; simp
          rw [hD] at fin
          have := fin q (12 ||| if (!c) then 1 else 0) (by cases c <;> rfl) (by cases c <;> decide) h2
          clear fin hmod
          subst hA'
          cases c <;> by_cases hl : 1 ≤ R.length <;> simp only [hl] at this ⊢ <;> simpa using this

/-! ### The search -/

lemma child_ok {rec : UInt64 → UInt64 → UInt64 → UInt64} {v st e x : UInt64} {s' : ℕ} {c : ℤ}
    (he : Ok e s' c) (hv : v.toNat < 2 ^ 62) (hc : 0 < (v.toNat : ℤ) + c) (hx : push 16 st x ≠ 0)
    (h : child rec v st e x ≠ 0) :
    ∃ s v' : UInt64, s.toNat = s' ∧ (v.toNat : ℤ) + c ≤ v'.toNat ∧ v'.toNat ≤ v.toNat + 2 ^ 35 ∧
      c ≤ 2 ^ 35 ∧ rec s v' (push 16 st x) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := he
  unfold child at h
  simp only [] at h
  generalize e >>> 28 = f at h h2 h3
  by_cases ht : f = top
  · rw [ht] at h; exact absurd rfl h
  have h3 := h3.resolve_left ht
  rw [ite_eq_right (by simpa using ht)] at h
  have hadd : (v + f).toNat = v.toNat + f.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : ¬ v + f ≤ bias := by
    intro hh
    have hh : (v + f).toNat ≤ bias.toNat := hh
    rw [hadd, bias_toNat] at hh; push_cast at *; omega
  rw [ite_eq_right hlt, ite_eq_right (by simpa using hx)] at h
  have hle : bias.toNat ≤ (v + f).toNat := by
    have : ¬ (v + f).toNat ≤ bias.toNat := hlt
    omega
  have hsub : (v + f - bias).toNat = v.toNat + f.toNat - 2 ^ 35 := by
    rw [UInt64.toNat_sub_of_le _ _ hle, hadd, bias_toNat]
  rw [hadd, bias_toNat] at hle
  refine ⟨e &&& msk, v + f - bias, h1, ?_, ?_, ?_, ?_⟩
  · rw [hsub]; omega
  · rw [hsub]; omega
  · have : (f.toNat : ℤ) < 2 ^ 36 := by exact_mod_cast h2
    linarith
  · intro hz; rw [hz] at h; exact h rfl

lemma go_ok {r : ℕ} {a : ℤ} {T : ByteArray} (hT : TabOk r a 28 T) :
    ∀ (n : ℕ) (s v st : UInt64) (ts p : List Bool), ts.length = 28 → s.toNat = enc ts →
      v.toNat + n * 2 ^ 36 < 2 ^ 62 → Desc 16 st.toNat p → go T n s v st ≠ 0 →
      ∀ x, Smooth (p ++ x) → (∀ y z, x = y ++ z → y ≠ [] → 0 < (v.toNat : ℤ) + cc r a ts y) →
        cc r a ts x ≤ n * 2 ^ 36
  | 0, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, s, v, st, ts, p, hts, hs, hv, hst, h => by
    have hcc0 : ∀ ts : List Bool, cc r a ts [] = 0 := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih => simp [cc, E, ih, d]
    rintro (_ | ⟨b, x⟩) hsm hlive
    · rw [hcc0]; positivity
    have hsb : Smooth (p ++ [b]) :=
      DB.smooth_prefix ⟨x, by simp⟩ hsm
    obtain ⟨g, hrep, hg⟩ := hT
    have hsl : s.toNat < 2 ^ 28 := by rw [hs, ← hts]; exact enc_lt ts
    obtain ⟨q1, q2⟩ := push_ok 16 le_rfl st p b hst hsb
    have hc := hlive [b] x rfl (by simp)
    -- the relevant child did not fail
    have key : child (fun s v st => go T n s v st) v st
        (get64 T (s <<< 1 ||| (if b then 1 else 0))) (if b then 1 else 0) ≠ 0 := by
      unfold go at h
      simp only [] at h
      split_ifs at h with h1 h2
      · exact absurd rfl h
      · exact absurd rfl h
      · cases b
        · simpa using h1
        · simpa using h2
    have hbx : (if b then (1 : UInt64) else 0).toNat = b.toNat := by cases b <;> rfl
    have hb2 : b.toNat < 2 := Bool.toNat_lt b
    have hidx : (s <<< 1 ||| (if b then 1 else 0)).toNat = 2 * enc ts + b.toNat := by
      rw [shl1_or hsl (by omega), hs, hbx]
    have hent := hg ts hts b
    rw [get64_rep hrep (by norm_num) (by rw [hidx]; rw [hs] at hsl; omega), hidx] at key
    obtain ⟨s', v', e1, e2, e3, e4, e5⟩ := child_ok hent (by omega) hc q1 key
    have ih := go_ok ⟨g, hrep, hg⟩ n s' v' _ (Bf [b] ts) (p ++ [b]) ((DB.length_Bf _ _).trans hts) e1
      (by have : (n + 1) * 2 ^ 36 = n * 2 ^ 36 + 2 ^ 36 := by ring
          omega) q2 e5 x (by simpa using hsm) (by
        intro y z hyz hy
        have := hlive (b :: y) z (by rw [hyz]; rfl) (by simp)
        rw [← singleton_append, cc_append] at this
        linarith)
    rw [← singleton_append, cc_append]
    push_cast; linarith

lemma roots_ok (T : ByteArray) (fuel : ℕ) : ∀ (n : ℕ) (s acc : UInt64), roots T fuel n s acc ≠ 0 →
    ∀ k < n, go T fuel (s + UInt64.ofNat k) 0 0 ≠ 0
  | 0, _, _, _, _, hk => absurd hk (by omega)
  | n + 1, s, acc, h, k, hk => by
    unfold roots at h
    simp only [] at h
    split_ifs at h with h1
    · exact absurd rfl h
    · rcases k with _ | k
      · simpa using h1
      · have := roots_ok T fuel n _ _ h k (by omega)
        rwa [show s + UInt64.ofNat (k + 1) = s + 1 + UInt64.ofNat k by
          rw [Nat.add_comm, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl]

lemma collect_ok : ∀ (l : List (Task UInt64)) (acc : UInt64), collect l acc ≠ 0 → ∀ t ∈ l, t.get ≠ 0
  | [], _, _, _, ht => absurd ht (by simp)
  | t :: l, acc, h, u, hu => by
    unfold collect at h
    simp only [] at h
    split_ifs at h with h1
    · exact absurd rfl h
    · rcases mem_cons.mp hu with rfl | hu
      · simpa using h1
      · exact collect_ok l _ h u hu

/-- The table used for the sign `σ = -1` (`neg`) or `σ = +1`. -/
def tab (d r A : ℕ) (neg : Bool) : ByteArray :=
  if neg then table r (up A) (dn A) d else table r (dn A) (up A) d

lemma search_ok {d r A : ℕ} {neg : Bool} {fuel lo n per : ℕ}
    (h : search d r A neg fuel lo n per ≠ 0) :
    ∀ k < n, ∀ j < per, go (tab d r A neg) fuel (UInt64.ofNat (lo + k * per + j)) 0 0 ≠ 0 := by
  intro k hk j hj
  have := collect_ok _ _ h (Task.spawn fun _ => roots (tab d r A neg) fuel per
    (UInt64.ofNat (lo + k * per)) 1) (mem_map.mpr ⟨k, mem_range.mpr hk, rfl⟩)
  have := roots_ok _ _ _ _ _ this j hj
  rwa [← UInt64.ofNat_add] at this

/-- The cost of `DensityBound` is 50 times the program's cost. -/
lemma cc_sum (r : ℕ) (a : ℤ) (ts w : List Bool) :
    cc r a ts w = ∑ j ∈ Finset.range ts.length, if ts.length - (j + 1) < r then
      a * d (Wf w (ts.take (j + 1))) - ((Wf w (ts.take (j + 1))).length : ℤ) else 0 := by
  induction ts generalizing w with
  | nil => simp [cc]
  | cons t ts ih =>
    rw [length_cons, Finset.sum_range_succ', cc, ih, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ts.length + 1 - (j + 1 + 1) = ts.length - (j + 1) by omega]; rfl

lemma cost_eq (σ : ℤ) {ts : List Bool} (hts : ts.length = 28) (x : List Bool) :
    DB.cost σ ts x = 50 * cc 15 (20000 * σ) ts x := by
  rw [cc_sum, hts, DB.cost, Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- **Correctness of the search**: if no chunk of the 50 ppm search fails, Theorem A holds. -/
theorem thmA_of_chunks (neg : Bool) (h : ∀ k < 16, chunk neg k ≠ 0) :
    DB.ThmA (if neg then -1 else 1) (50 * (2048 * 2 ^ 36)) := by
  intro ts hts x hx
  have hm : enc ts < 2 ^ 28 := hts ▸ enc_lt ts
  have hgo : go (tab 28 15 20000 neg) 2048 (UInt64.ofNat (enc ts)) 0 0 ≠ 0 := by
    have := search_ok (h (enc ts / 2 ^ 24) (by omega)) (enc ts % 2 ^ 24 / 4096) (by omega)
      (enc ts % 4096) (by omega)
    rwa [show enc ts / 2 ^ 24 * 2 ^ 24 + enc ts % 2 ^ 24 / 4096 * 4096 + enc ts % 4096 = enc ts by
      omega] at this
  have hT : TabOk 15 (20000 * if neg then -1 else 1) 28 (tab 28 15 20000 neg) := by
    have hu : FOk (up 20000) 19999 := ⟨by rw [show (up 20000).toNat = 34359758367 from rfl]; norm_num, Or.inr (by
      rw [show (up 20000).toNat = 34359758367 from rfl]; norm_num)⟩
    have hd : FOk (dn 20000) (-20001) := ⟨by rw [show (dn 20000).toNat = 34359718367 from rfl]; norm_num, Or.inr (by
      rw [show (dn 20000).toNat = 34359718367 from rfl]; norm_num)⟩
    cases neg
    · have := table_ok 15 20000 (by simpa using hd) (by simpa using hu) 28 le_rfl
      simpa [tab] using this
    · have := table_ok 15 (-20000) (by simpa using hu) (by simpa using hd) 28 le_rfl
      simpa [tab] using this
  have hD : Desc 16 (0 : UInt64).toNat [] := by
    have : ∀ n, Desc n 0 [] := by
      intro n; induction n with
      | zero => trivial
      | succ n ih => exact ⟨rfl, ih⟩
    exact this 16
  rw [cost_eq _ hts]
  have := go_ok hT 2048 _ 0 0 ts [] hts
    (by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)) (by decide) hD hgo x
    (by simpa using hx.1) (by
      intro y z hyz hy
      have := hx.2 y z hyz hy
      rw [cost_eq _ hts] at this
      have e : ((0 : UInt64).toNat : ℤ) = 0 := rfl
      rw [e]; linarith)
  push_cast at this
  linarith

open Filter in
/-- **The density bound from the two runs**, with no other hypothesis. -/
theorem density_bound_of_chunks (h₁ : ∀ k < 16, chunk false k ≠ 0) (h₂ : ∀ k < 16, chunk true k ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (499975 / 1000000 : ℝ) - ε ≤ DB.q N ∧ DB.q N ≤ 500025 / 1000000 + ε :=
  DB.density_bound (by simpa using thmA_of_chunks false h₁) (by simpa using thmA_of_chunks true h₂) hε

end Kol.DS
