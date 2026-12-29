import KolakoskiCore.DensitySearch
import PpmBound
import PpmNative

/-!
# Density search with a finite past: the tables are correct

`Ex f c`: the biased field `f` is exactly the cost `c`, or it is the overflow value `top`.
`TabX`: the lower table is correct. `JOk`: the table of the two levels above it is correct.
`nxt_ok`: one letter read by the machine with `L + 3` levels gives the right state and cost.
-/

namespace Kol.Ppm
open Kol List Kol.DS

/-- The biased field `f` is the cost `c`, or it carries no information. -/
def Ex (f : UInt64) (c : ℤ) : Prop := f.toNat < 2 ^ 36 ∧ (f = top ∨ (f.toNat : ℤ) = c + 2 ^ 35)

/-- The entry `e` has target state `s` and cost field `c`. -/
def OkX (e : UInt64) (s : ℕ) (c : ℤ) : Prop := (e &&& msk).toNat = s ∧ Ex (e >>> 28) c

lemma addX_ok {f g : UInt64} {a b : ℤ} (hf : Ex f a) (hg : Ex g b) : Ex (addX f g) (a + b) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  have ht : Ex top (a + b) := ⟨by decide, Or.inl rfl⟩
  unfold addX
  by_cases h : f == top || g == top
  · rw [ite_eq_left h]; exact ht
  rw [ite_eq_right h]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
  have hf3 := hf2.resolve_left h.1
  have hg3 := hg2.resolve_left h.2
  have hs : (f + g).toNat = f.toNat + g.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  simp only []
  by_cases h1 : f + g < bias
  · rw [ite_eq_left h1]; exact ht
  · rw [ite_eq_right h1]
    have h1' : 2 ^ 35 ≤ (f + g).toNat := not_lt.mp h1
    have hd : (f + g - bias).toNat = f.toNat + g.toNat - 2 ^ 35 := by
      rw [UInt64.toNat_sub_of_le _ _ (show bias.toNat ≤ _ from h1'), hs]; rfl
    by_cases h2 : f + g - bias < top
    · rw [ite_eq_left h2]
      have : (f + g - bias).toNat < 2 ^ 36 - 1 := h2
      exact ⟨by omega, Or.inr (by rw [hd]; omega)⟩
    · rw [ite_eq_right h2]; exact ht

lemma pack_nat {t f : UInt64} (ht : t.toNat < 2 ^ 28) (hf : f.toNat < 2 ^ 36) :
    (t ||| (f <<< 28)).toNat = 2 ^ 28 * f.toNat + t.toNat ∧ (t ||| (f <<< 28)) >>> 28 = f := by
  have h1 : (f <<< 28).toNat = 2 ^ 28 * f.toNat := by
    rw [UInt64.toNat_shiftLeft]; show f.toNat <<< 28 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]; omega
  have h2 : (t ||| (f <<< 28)).toNat = 2 ^ 28 * f.toNat + t.toNat := by
    rw [UInt64.toNat_or, h1, Nat.lor_comm, Nat.two_pow_add_eq_or_of_lt ht]
  exact ⟨h2, UInt64.toNat_inj.mp (by rw [shr28, h2]; omega)⟩

lemma packX {t f : UInt64} {c : ℤ} (ht : t.toNat < 2 ^ 28) (hf : Ex f c) :
    OkX (t ||| (f <<< 28)) t.toNat c := by
  obtain ⟨h2, h3⟩ := pack_nat ht hf.1
  exact ⟨by rw [and_msk, h2]; omega, by rw [h3]; exact hf⟩

/-! ### The lower table -/

/-- `T` is the correct `j`-level table. -/
def TabX (a : ℤ) (j : ℕ) (T : ByteArray) : Prop :=
  ∃ g, Rep T g (2 ^ (j + 1)) ∧ ∀ ts : List Bool, ts.length = j → ∀ b : Bool,
    OkX (g (2 * DS.enc ts + b.toNat)) (DS.enc (Bf [b] ts)) (cx a ts [b])

lemma stepX_ok {j : ℕ} {a : ℤ} {T : ByteArray} (hj : j < 28) (hT : TabX a j T)
    {m c1 c2 : UInt64} (hm : m.toNat = 2 ^ j) (h1 : Ex c1 (-a - 1)) (h2 : Ex c2 (a - 1))
    (t : Bool) (ts : List Bool) (hts : ts.length = j) (b : Bool) {i : UInt64}
    (hi : i.toNat = 2 * DS.enc (t :: ts) + b.toNat) :
    OkX (stepX T m c1 c2 i) (DS.enc (Bf [b] (t :: ts))) (cx a (t :: ts) [b]) := by
  obtain ⟨g, hrep, hg⟩ := hT
  have hp : (2 : ℕ) ^ j ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn : (2 : ℕ) ^ (j + 1) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hj1 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have he : DS.enc ts < 2 ^ j := hts ▸ enc_lt ts
  have hb : b.toNat < 2 := Bool.toNat_lt b
  have hi' : i.toNat = 2 * (t.toNat * 2 ^ j + DS.enc ts) + b.toNat := by rw [hi, DS.enc, hts]
  have hst : (i >>> 1).toNat = t.toNat * 2 ^ j + DS.enc ts := by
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
  have hs : (if i >>> 1 < m then i >>> 1 else i >>> 1 - m).toNat = DS.enc ts := by
    cases t
    · rw [ite_eq_left (hlt.mpr rfl), hst]; simp
    · have h : ¬ i >>> 1 < m := by rw [hlt]; simp
      rw [ite_eq_right h, UInt64.toNat_sub_of_le _ _ (show m.toNat ≤ (i >>> 1).toNat by
        rw [hst, hm]; simp), hst, hm]; simp
  have hhi : (if i >>> 1 < m then m else 0).toNat = (!t).toNat * 2 ^ j := by
    cases t
    · rw [ite_eq_left (hlt.mpr rfl), hm]; simp
    · rw [ite_eq_right (by rw [hlt]; simp)]; simp
  have hc : Ex (if i >>> 1 < m then c1 else c2) (a * d [t] - 1) := by
    cases t
    · rw [ite_eq_left (hlt.mpr rfl)]; simpa [d_one] using h1
    · rw [ite_eq_right (by rw [hlt]; simp)]; simpa [d_one] using h2
  unfold stepX
  simp only [ha]
  generalize (if i >>> 1 < m then (0 : UInt64) else 1) = x at hx ⊢
  generalize (if i >>> 1 < m then i >>> 1 else i >>> 1 - m) = s at hs ⊢
  generalize (if i >>> 1 < m then m else 0) = hh at hhi ⊢
  generalize (if i >>> 1 < m then c1 else c2) = c at hc ⊢
  have ht2 : t.toNat < 2 := Bool.toNat_lt t
  have hu : get64 T (s <<< 1 ||| x) = g (2 * DS.enc ts + t.toNat) := by
    have e : (s <<< 1 ||| x).toNat = 2 * DS.enc ts + t.toNat := by
      rw [shl1_or (by omega) (by omega), hs, hx]
    rw [get64_rep hrep hn (by omega), e]
  rw [hu]
  have Hu := hg ts hts t
  generalize g (2 * DS.enc ts + t.toNat) = u at Hu ⊢
  have hl1 : (Bf [t] ts).length = j := (DB.length_Bf _ _).trans hts
  have he1 : DS.enc (Bf [t] ts) < 2 ^ j := hl1 ▸ enc_lt _
  have hv : get64 T ((u &&& msk) <<< 1 ||| x) = g (2 * DS.enc (Bf [t] ts) + t.toNat) := by
    have e : ((u &&& msk) <<< 1 ||| x).toNat = 2 * DS.enc (Bf [t] ts) + t.toNat := by
      rw [shl1_or (by rw [Hu.1]; omega) (by omega), Hu.1, hx]
    rw [get64_rep hrep hn (by omega), e]
  rw [hv]
  have Hv := hg (Bf [t] ts) hl1 t
  generalize g (2 * DS.enc (Bf [t] ts) + t.toNat) = v at Hv ⊢
  have hl2 : (Bf [t] (Bf [t] ts)).length = j := (DB.length_Bf _ _).trans hl1
  have he2 : DS.enc (Bf [t] (Bf [t] ts)) < 2 ^ j := hl2 ▸ enc_lt _
  have hnt : (!t).toNat * 2 ^ j ≤ 2 ^ j := by cases t <;> simp
  have hadd : ∀ (w : UInt64) (l : ℕ), (w &&& msk).toNat = l → l < 2 ^ j →
      (hh + (w &&& msk)).toNat = (!t).toNat * 2 ^ j + l := by
    intro w l h1 h2
    rw [UInt64.toNat_add, h1, hhi]; exact Nat.mod_eq_of_lt (by omega)
  have Hf := addX_ok Hu.2 hc
  cases b
  · rw [ite_eq_left (by rfl)]
    have := packX (t := hh + (u &&& msk)) (by rw [hadd u _ Hu.1 he1]; omega) Hf
    rw [hadd u _ Hu.1 he1] at this
    convert this using 1
    · simp [Bf_cons, E, val, DS.enc, hl1]
    · simp only [cx, E, val]
      simp; ring
  · rw [ite_eq_right (by simp)]
    have := packX (t := hh + (v &&& msk)) (by rw [hadd v _ Hv.1 he2]; omega)
      (addX_ok Hf (addX_ok Hv.2 hc))
    rw [hadd v _ Hv.1 he2] at this
    have eB : Bf [t, t] ts = Bf [t] (Bf [t] ts) := Bf_append [t] [t] ts
    have eC : cx a ts [t, t] = cx a ts [t] + cx a (Bf [t] ts) [t] := cx_append a ts [t] [t]
    have eD : d [t, t] = d [t] + d [t] := d_append [t] [t]
    have eE : E t [true] = [t, t] := rfl
    convert this using 1
    · simp [Bf_cons, eE, eB, DS.enc, hl2]
    · simp only [cx, eE, eC, eD]
      simp; ring

lemma tableX_ok (a : ℤ) {c1 c2 : UInt64} (h1 : Ex c1 (-a - 1)) (h2 : Ex c2 (a - 1)) :
    ∀ j ≤ 28, TabX a j (tableX c1 c2 j) := by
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
      · show Ex ((bias <<< 28 : UInt64) >>> 28) 0
        rw [e1]; exact ⟨by decide, Or.inr (by rw [bias_toNat]; norm_num)⟩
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
    refine ⟨fun k => stepX (tableX c1 c2 j) ((1 : UInt64) <<< UInt64.ofNat j) c1 c2
      (UInt64.ofNat k), ?_, ?_⟩
    · have := rep_fill (stepX (tableX c1 c2 j) ((1 : UInt64) <<< UInt64.ofNat j) c1 c2) _
        (2 ^ (j + 2)) 0 (ByteArray.emptyWithCapacity (2 ^ (j + 5)))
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
      refine stepX_ok (by omega) hT hm h1 h2 t ts hts' b ?_
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

/-! ### The two levels above the table -/

/-- A word as a number, first letter in the lowest bit. -/
def lw : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * lw w

/-- Index `4x + 2p + r`. -/
def ix (x p r : Bool) : UInt64 :=
  (if x then 4 else 0) + (if p then 2 else 0) + (if r then 1 else 0)

/-- Cost of the letter `x` and of the two rows it produces. -/
def jc (a : ℤ) (x p r : Bool) : ℤ := a * d [x] - 1 + cx a [p, r] [x]

/-- What an entry of the small table has to say. -/
def JOk (a : ℤ) (J : ByteArray) : Prop := ∀ x p r : Bool,
  (((get64 J (ix x p r) >>> 4) &&& 7 : UInt64).toNat = (Wf [x] [p, r]).length) ∧
  ((get64 J (ix x p r) &&& 15).toNat = lw (Wf [x] [p, r])) ∧
  (((get64 J (ix x p r) >>> 7) &&& 3).toNat = DS.enc (Bf [x] [p, r])) ∧
  Ex (get64 J (ix x p r) >>> 28) (jc a x p r)

/-- Low part of an entry. -/
def lowJ (x p r : Bool) : UInt64 :=
  UInt64.ofNat (lw (Wf [x] [p, r]) + 16 * (Wf [x] [p, r]).length + 128 * DS.enc (Bf [x] [p, r]))

/-- Cost field of an entry. -/
def costJ (c1 c2 : UInt64) (x p r : Bool) : UInt64 :=
  let c := fun b : Bool => if b then c2 else c1
  let cone := fun r : Bool => if p then addX (c p) (addX (c r) (c r)) else addX (c p) (c r)
  if x then addX c2 (addX (cone r) (cone (!r))) else addX c1 (cone r)

lemma feedE_eq (c1 c2 : UInt64) (x p r : Bool) :
    feedE c1 c2 (ix x p r) = lowJ x p r ||| (costJ c1 c2 x p r <<< 28) := by
  cases x <;> cases p <;> cases r <;> rfl

lemma costJ_ok {a : ℤ} {c1 c2 : UInt64} (h1 : Ex c1 (-a - 1)) (h2 : Ex c2 (a - 1)) (x p r : Bool) :
    Ex (costJ c1 c2 x p r) (jc a x p r) := by
  have hc : ∀ b : Bool, Ex (if b then c2 else c1) (a * d [b] - 1) := by
    intro b; cases b
    · simpa [d_one] using h1
    · simpa [d_one] using h2
  have hone : ∀ r : Bool, Ex (if p then addX (if p then c2 else c1)
      (addX (if r then c2 else c1) (if r then c2 else c1)) else
      addX (if p then c2 else c1) (if r then c2 else c1))
      (a * d [p] - 1 + (if p then 2 else 1) * (a * d [r] - 1)) := by
    intro r
    have h3 := addX_ok (hc p) (hc r)
    have h4 := addX_ok (hc p) (addX_ok (hc r) (hc r))
    cases p
    · simpa using h3
    · have e : (a * d [true] - 1 + 2 * (a * d [r] - 1)) =
        a * d [true] - 1 + (a * d [r] - 1 + (a * d [r] - 1)) := by ring
      simp only [ite_true]
      rw [e]; exact h4
  unfold costJ
  simp only []
  have g1 := addX_ok (hc false) (hone r)
  have g2 := addX_ok (hc true) (addX_ok (hone r) (hone (!r)))
  cases x
  · simp only [Bool.false_eq_true, ite_false] at g1 ⊢
    convert g1 using 1
    cases p <;> cases r <;> simp [jc, cx, E, val, d, replicate] <;> ring
  · simp only [ite_true] at g2 ⊢
    convert g2 using 1
    cases p <;> cases r <;> simp [jc, cx, E, val, d, replicate] <;> ring

lemma J_ok {a : ℤ} {c1 c2 : UInt64} (h1 : Ex c1 (-a - 1)) (h2 : Ex c2 (a - 1)) :
    JOk a (fill (feedE c1 c2) 8 0 (ByteArray.emptyWithCapacity 64)) := by
  intro x p r
  have hrep : Rep (fill (feedE c1 c2) 8 0 (ByteArray.emptyWithCapacity 64))
      (fun k => feedE c1 c2 (UInt64.ofNat k)) 8 :=
    rep_fill (feedE c1 c2) _ 8 0 _ (by decide) ⟨rfl, fun k hk => absurd hk (by simp)⟩
      (fun _ _ _ => rfl)
  have hi : (ix x p r).toNat < 8 := by cases x <;> cases p <;> cases r <;> decide
  rw [get64_rep hrep (by norm_num) hi]
  simp only [UInt64.ofNat_toNat]
  rw [feedE_eq]
  have hc := costJ_ok h1 h2 x p r
  have hlow : (lowJ x p r).toNat < 2 ^ 28 := by cases x <;> cases p <;> cases r <;> decide
  obtain ⟨g1, g2⟩ := pack_nat hlow hc.1
  generalize lowJ x p r ||| (costJ c1 c2 x p r <<< 28) = e at g1 g2
  have b1 : ((e >>> 4) &&& 7 : UInt64).toNat = (lowJ x p r).toNat / 16 % 8 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    show (e.toNat >>> 4) &&& (2 ^ 3 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, g1]; omega
  have b2 : (e &&& 15).toNat = (lowJ x p r).toNat % 16 := by
    rw [UInt64.toNat_and]
    show e.toNat &&& (2 ^ 4 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, g1]; omega
  have b3 : ((e >>> 7) &&& 3).toNat = (lowJ x p r).toNat / 128 % 4 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    show (e.toNat >>> 7) &&& (2 ^ 2 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, g1]; omega
  rw [b1, b2, b3, g2]
  exact ⟨by cases x <;> cases p <;> cases r <;> decide,
    by cases x <;> cases p <;> cases r <;> decide,
    by cases x <;> cases p <;> cases r <;> decide, hc⟩

/-! ### Feeding the table -/

lemma feed_ok {a : ℤ} {L : ℕ} (hL : L ≤ 26) {T : ByteArray} (hT : TabX a L T) :
    ∀ (w : List Bool) (W e : UInt64) (ts : List Bool) (c : ℤ), W.toNat = lw w → ts.length = L →
      OkX e (DS.enc ts) c → OkX (feed T w.length W e) (DS.enc (Bf w ts)) (c + cx a ts w)
  | [], _, e, ts, c, _, hts, he => by
    have h1 : Bf [] ts = ts := by
      clear he hts
      induction ts with
      | nil => rfl
      | cons t ts ih => simpa [Bf_cons, E] using ih
    have h2 : cx a ts [] = 0 := by have := cx_append a ts [] []; rw [h1] at this; simpa using this
    rw [h1, h2, add_zero]; exact he
  | b :: w, W, e, ts, c, hW, hts, he => by
    obtain ⟨g, hrep, hg⟩ := hT
    have hp : (2 : ℕ) ^ L ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hL
    have hp1 : (2 : ℕ) ^ (L + 1) = 2 * 2 ^ L := by ring
    have hl : DS.enc ts < 2 ^ L := hts ▸ enc_lt ts
    have hb : b.toNat < 2 := Bool.toNat_lt b
    have hW1 : (W &&& 1).toNat = b.toNat := by
      rw [UInt64.toNat_and]; show W.toNat &&& (2 ^ 1 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hW, lw]; omega
    have hW2 : (W >>> 1).toNat = lw w := by
      rw [UInt64.toNat_shiftRight]; show W.toNat >>> 1 = _
      rw [Nat.shiftRight_eq_div_pow, hW, lw]; omega
    have hidx : ((e &&& msk) <<< 1 ||| (W &&& 1)).toNat = 2 * DS.enc ts + b.toNat := by
      rw [shl1_or (by rw [he.1]; omega) (by omega), he.1, hW1]
    have hent := hg ts hts b
    have hlt : ((g (2 * DS.enc ts + b.toNat)) &&& msk).toNat < 2 ^ 28 := by
      rw [and_msk]; exact Nat.mod_lt _ (by norm_num)
    have hstep := packX hlt (addX_ok he.2 hent.2)
    rw [hent.1] at hstep
    have := feed_ok hL ⟨g, hrep, hg⟩ w (W >>> 1) _ (Bf [b] ts) _ hW2
      ((DB.length_Bf _ _).trans hts) hstep
    rw [length_cons, feed]
    rw [get64_rep hrep (by omega) (by omega), hidx, ← singleton_append, Bf_append, cx_append,
      ← add_assoc]
    exact this

/-! ### One letter -/

lemma enc_two (p r : Bool) (l : List Bool) :
    DS.enc (p :: r :: l) = DS.enc [p, r] * 2 ^ l.length + DS.enc l := by
  simp [DS.enc, pow_succ]; ring

lemma Bf_two (w : List Bool) (p r : Bool) (l : List Bool) :
    ∃ p' r', Bf w [p, r] = [p', r'] ∧ Bf w (p :: r :: l) = p' :: r' :: Bf (Wf w [p, r]) l :=
  ⟨_, _, rfl, rfl⟩

lemma cx_two (a : ℤ) (w : List Bool) (p r : Bool) (l : List Bool) :
    cx a (p :: r :: l) w = cx a [p, r] w + cx a l (Wf w [p, r]) := by
  simp only [cx, Wf]; ring

lemma ix_of {t p r : Bool} {u : UInt64} (h : u.toNat = 4 * t.toNat + 2 * p.toNat + r.toNat) :
    u = ix t p r := by
  apply UInt64.toNat_inj.mp; rw [h]; cases t <;> cases p <;> cases r <;> rfl

lemma enc_pair (p r : Bool) : DS.enc [p, r] = 2 * p.toNat + r.toNat := by simp [DS.enc]; ring

lemma join_nat {L : ℕ} (hL : L ≤ 26) {L' A B X : UInt64} (hL' : L'.toNat = L)
    (hA : A = 0 ∨ A = 4) (hB : B.toNat < 4) (hX : X.toNat < 2 ^ L) :
    ((A <<< L') ||| (B <<< L') ||| X).toNat = (A.toNat + B.toNat) * 2 ^ L + X.toNat := by
  have hp : (2 : ℕ) ^ L ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hL
  have hsh : ∀ C : UInt64, C.toNat < 8 → (C <<< L').toNat = C.toNat <<< L := by
    intro C hC
    rw [UInt64.toNat_shiftLeft, hL', Nat.mod_eq_of_lt (show L < 64 by omega)]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.shiftLeft_eq]
    calc C.toNat * 2 ^ L ≤ 8 * 2 ^ 26 := Nat.mul_le_mul hC.le hp
      _ < 2 ^ 64 := by norm_num
  have hAB : A.toNat ||| B.toNat = A.toNat + B.toNat := by
    rcases hA with rfl | rfl
    · simp
    · show 4 ||| B.toNat = 4 + B.toNat
      have := Nat.two_pow_add_eq_or_of_lt (i := 2) hB 1
      simpa using this.symm
  have hA8 : A.toNat < 8 := by rcases hA with rfl | rfl <;> decide
  rw [UInt64.toNat_or, UInt64.toNat_or, hsh A hA8, hsh B (by omega), ← Nat.shiftLeft_or_distrib, hAB,
    Nat.shiftLeft_eq, mul_comm, ← Nat.two_pow_add_eq_or_of_lt hX]

/-- One letter `t` read by the levels below the top one: two small levels, then the table. -/
lemma half_ok {a : ℤ} {L : ℕ} (hL : L ≤ 26) {T J : ByteArray} (hT : TabX a L T) (hJ : JOk a J)
    (t p r : Bool) (l : List Bool) (hl : l.length = L) {e : UInt64} {c : ℤ}
    (he : OkX e (DS.enc l) (c + jc a t p r)) :
    ∃ p' r' l', Bf [t] (p :: r :: l) = p' :: r' :: l' ∧ l'.length = L ∧
      ((get64 J (ix t p r) >>> 7) &&& 3).toNat = 2 * p'.toNat + r'.toNat ∧
      OkX (feed T ((get64 J (ix t p r) >>> 4) &&& 7 : UInt64).toNat (get64 J (ix t p r) &&& 15) e)
        (DS.enc l') (c + (a * d [t] - 1 + cx a (p :: r :: l) [t])) := by
  obtain ⟨j1, j2, j3, -⟩ := hJ t p r
  obtain ⟨p', r', b1, b2⟩ := Bf_two [t] p r l
  refine ⟨p', r', _, b2, (DB.length_Bf _ _).trans hl, by rw [j3, b1, enc_pair], ?_⟩
  have := feed_ok hL hT (Wf [t] [p, r]) _ e l _ j2 hl he
  rw [j1]
  convert this using 1
  rw [cx_two, jc]; ring

/-- **One letter read by the whole machine.** -/
lemma nxt_ok {a : ℤ} {L : ℕ} (hL : L ≤ 26) {T J : ByteArray} (hT : TabX a L T) (hJ : JOk a J)
    {L' S : UInt64} (hL' : L'.toNat = L) {ts : List Bool} (hts : ts.length = L + 3)
    (hS : S.toNat = DS.enc ts) (b : Bool) :
    (nxt T J L' S b).1.toNat = DS.enc (Bf [b] ts) ∧ Ex (nxt T J L' S b).2 (cx a ts [b]) := by
  obtain ⟨t, p, r, l, rfl⟩ : ∃ t p r l, ts = t :: p :: r :: l := by
    rcases ts with _ | ⟨t, _ | ⟨p, _ | ⟨r, l⟩⟩⟩
    · simp at hts
    · simp at hts
    · simp at hts
    · exact ⟨t, p, r, l, rfl⟩
  have hl : l.length = L := by simpa using hts
  have hp : (2 : ℕ) ^ L ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hL
  have hp0 : 0 < (2 : ℕ) ^ L := by positivity
  have hel : DS.enc l < 2 ^ L := hl ▸ enc_lt l
  have hS' : S.toNat = (4 * t.toNat + 2 * p.toNat + r.toNat) * 2 ^ L + DS.enc l := by
    rw [hS]; simp only [DS.enc, length_cons, hl, pow_succ]; ring
  have hL64 : L % 64 = L := Nat.mod_eq_of_lt (by omega)
  have hu : S >>> L' = ix t p r := by
    apply ix_of
    rw [UInt64.toNat_shiftRight, hL', hL64, Nat.shiftRight_eq_div_pow, hS',
      Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hel, zero_add]
  have hmask : (S &&& (((1 : UInt64) <<< L') - (1 : UInt64))).toNat = DS.enc l := by
    have e1 : ((1 : UInt64) <<< L').toNat = 2 ^ L := by
      rw [UInt64.toNat_shiftLeft, hL', hL64, Nat.shiftLeft_eq]
      show 1 * 2 ^ L % 2 ^ 64 = _
      rw [one_mul]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : (((1 : UInt64) <<< L') - (1 : UInt64)).toNat = 2 ^ L - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (show (1 : UInt64).toNat ≤ ((1 : UInt64) <<< L').toNat by
        rw [e1]; exact hp0), e1]; rfl
    rw [UInt64.toNat_and, e2, Nat.and_two_pow_sub_one_eq_mod, hS', Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hel]
  have hc4 : ix t p r &&& 4 = ix t false false := by cases t <;> cases p <;> cases r <;> rfl
  have hc' : (ix t false false ^^^ 4 = 0 ∨ ix t false false ^^^ 4 = 4) ∧
      (ix t false false ^^^ 4).toNat = 4 * (!t).toNat := by cases t <;> decide
  -- first letter `t`
  have h0 := packX (by rw [hmask]; omega) (hJ t p r).2.2.2
  rw [hmask, ← zero_add (jc a t p r)] at h0
  obtain ⟨p', r', l', b1, b2, b3, b4⟩ := half_ok hL hT hJ t p r l hl h0
  have hel' : DS.enc l' < 2 ^ L := b2 ▸ enc_lt l'
  have hb2 : ∀ x : Bool, x.toNat < 2 := Bool.toNat_lt
  unfold nxt
  simp only [hu, hc4]
  generalize feed T ((get64 J (ix t p r) >>> 4) &&& 7 : UInt64).toNat (get64 J (ix t p r) &&& 15)
    ((S &&& (((1 : UInt64) <<< L') - (1 : UInt64))) ||| ((get64 J (ix t p r) >>> 28) <<< 28)) = e1
    at b4 ⊢
  generalize (get64 J (ix t p r) >>> 7) &&& 3 = k1 at b3 ⊢
  have hr1 := hb2 r'
  have hp1 := hb2 p'
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_⟩
    · rw [join_nat hL hL' hc'.1 (by omega) (by rw [b4.1]; exact hel'), hc'.2, b3, b4.1]
      have : Bf [false] (t :: p :: r :: l) = (!t) :: p' :: r' :: l' := by
        rw [← b1]; simp [Bf_cons, E, val]
      rw [this]
      simp only [DS.enc, length_cons, b2, pow_succ]; ring
    · convert b4.2 using 1
      simp [cx, E, val]
  · simp only [ite_true]
    have hk : ix t false false ||| k1 = ix t p' r' := by
      have : k1 = ix false p' r' := ix_of (by rw [b3]; simp)
      rw [this]; cases t <;> cases p' <;> cases r' <;> rfl
    rw [hk]
    have hlt : (e1 &&& msk).toNat < 2 ^ 28 := by rw [b4.1]; omega
    have h1 := packX hlt (addX_ok b4.2 (hJ t p' r').2.2.2)
    rw [b4.1] at h1
    obtain ⟨p'', r'', l'', g1, g2, g3, g4⟩ := half_ok hL hT hJ t p' r' l' b2 h1
    have hel'' : DS.enc l'' < 2 ^ L := g2 ▸ enc_lt l''
    have hr2 := hb2 r''
    have hp2 := hb2 p''
    refine ⟨?_, ?_⟩
    · rw [join_nat hL hL' hc'.1 (by omega) (by rw [g4.1]; exact hel''), hc'.2, g3, g4.1]
      have : Bf [true] (t :: p :: r :: l) = (!t) :: p'' :: r'' :: l'' := by
        rw [← g1, ← b1, ← Bf_append]; simp [Bf_cons, E, val, replicate]
      rw [this]
      simp only [DS.enc, length_cons, g2, pow_succ]; ring
    · convert g4.2 using 1
      have e3 := cx_append a (p :: r :: l) [t] [t]
      have e4 : d [t, t] = d [t] + d [t] := d_append [t] [t]
      rw [b1] at e3
      show a * d [t, t] - (([t, t] : List Bool).length : ℤ) + cx a (p :: r :: l) ([t] ++ [t]) = _
      rw [e3, e4]; simp; ring

end Kol.Ppm

#print axioms Kol.Ppm.nxt_ok
