import KolakoskiCore.DensitySearch
import KolakoskiCore.PrefixReturns
import ReturnsNative

/-!
# Correctness of the Lemma 4.2 search of `returns/prefix-returns`

`ReturnsNative.lean` holds the program: the 23-level machine of the density search
(`Kol.DS.table`, proved correct there as `Kol.DS.table_ok`) with only its bottom row counted, at
letter weights `2499` (letter 1) and `−2501` (letter 2); a bounded depth-first search over the live
smooth words (`goB`); and a peak table for unfinished tiles (`pk`). This file proves that the two
checks `l42search ≠ 0` and `l42peak = true` give `Kol.PR.L42Hyp`. The runs are in `ReturnsRun/`.
-/

namespace Kol.RN
open Kol List Kol.DS
open Kol.DB (Smooth)

/-- Weight of a word: `2499` per letter 1, `−2501` per letter 2. -/
def wt (u : List Bool) : ℤ := -2500 * d u - u.length

lemma wt_append (u v : List Bool) : wt (u ++ v) = wt u + wt v := by
  simp only [wt, d_append, length_append]; push_cast; ring

lemma wt_nil : wt [] = 0 := by simp [wt, d]

lemma wt_one (b : Bool) : wt [b] = if b then -2501 else 2499 := by
  cases b <;> simp [wt, d]

/-- With one counted row, the machine's cost is the weight of the bottom row. -/
lemma cc_wt : ∀ (ts : List Bool) (t : Bool) (w : List Bool),
    DS.cc 1 (-2500) (t :: ts) w = wt (Wf w (t :: ts))
  | [], t, w => by simp [DS.cc, wt]
  | t' :: ts, t, w => by
    rw [DS.cc, cc_wt ts t' (E t w)]
    simp

/-! ### Decoding a table index -/

lemma idx_dec {j : ℕ} {m i : UInt64} (hm : m.toNat = 2 ^ j) {t b : Bool}
    {ts : List Bool} (hts : ts.length = j) (hi : i.toNat = 2 * DS.enc (t :: ts) + b.toNat) :
    (i &&& 1 == 0) = !b ∧ (if i >>> 1 < m then (0 : UInt64) else 1).toNat = t.toNat ∧
      (if i >>> 1 < m then i >>> 1 else i >>> 1 - m).toNat = DS.enc ts := by
  have he : DS.enc ts < 2 ^ j := hts ▸ DS.enc_lt ts
  have hi' : i.toNat = 2 * (t.toNat * 2 ^ j + DS.enc ts) + b.toNat := by rw [hi, DS.enc, hts]
  have hb : b.toNat < 2 := Bool.toNat_lt b
  have hst : (i >>> 1).toNat = t.toNat * 2 ^ j + DS.enc ts := by
    rw [UInt64.toNat_shiftRight]; show i.toNat >>> 1 = _
    rw [Nat.shiftRight_eq_div_pow, hi']; omega
  have hlt : (i >>> 1 < m) ↔ t = false := by
    show (i >>> 1).toNat < m.toNat ↔ _
    rw [hst, hm]; cases t <;> simp; omega
  refine ⟨?_, ?_, ?_⟩
  · have : (i &&& 1).toNat = b.toNat := by
      rw [UInt64.toNat_and]; show i.toNat &&& (2 ^ 1 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hi']; omega
    cases b
    · have : i &&& 1 = 0 := UInt64.toNat_inj.mp this
      rw [this]; rfl
    · have : i &&& 1 = 1 := UInt64.toNat_inj.mp this
      rw [this]; rfl
  · cases t
    · rw [ite_eq_left (hlt.mpr rfl)]; rfl
    · rw [ite_eq_right (by rw [hlt]; simp)]; rfl
  · cases t
    · rw [ite_eq_left (hlt.mpr rfl), hst]; simp
    · have h : ¬ i >>> 1 < m := by rw [hlt]; simp
      rw [ite_eq_right h, UInt64.toNat_sub_of_le _ _ (show m.toNat ≤ (i >>> 1).toNat by
        rw [hst, hm]; simp), hst, hm]; simp

lemma shl_lt {j : ℕ} (hj : j < 28) {s x : UInt64} {l : ℕ} {t : Bool} (hs : s.toNat = l)
    (hl : l < 2 ^ j) (hx : x.toNat = t.toNat) :
    (s <<< 1 ||| x).toNat = 2 * l + t.toNat := by
  have : (2 : ℕ) ^ j ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hj.le
  have := Bool.toNat_lt t
  rw [shl1_or (by omega) (by omega), hs, hx]

/-! ### The peak table -/

/-- `Q` is a correct `j`-level peak table: each entry is `sent` or bounds the weight of every prefix
of the bottom row of its tile. -/
def PkOk (j : ℕ) (Q : ByteArray) : Prop :=
  ∃ g, Rep Q g (2 ^ (j + 1)) ∧ (∀ i < 2 ^ (j + 1), (g i).toNat ≤ sent.toNat) ∧
    ∀ ts : List Bool, ts.length = j → ∀ b : Bool, g (2 * DS.enc ts + b.toNat) = sent ∨
      ∀ u v, Wf [b] ts = u ++ v → wt u ≤ (g (2 * DS.enc ts + b.toNat)).toNat

lemma sent_toNat : sent.toNat = 2 ^ 62 := rfl

lemma Wf_two (t : Bool) (ts : List Bool) :
    Wf [true] (t :: ts) = Wf [t] ts ++ Wf [t] (Bf [t] ts) := by
  rw [Wf_cons, show E t [true] = [t] ++ [t] from rfl, Wf_append]

lemma comb_ok {p1 p2 f : UInt64} {c : ℤ} {X Y : List Bool} (hs1 : p1.toNat ≤ sent.toNat)
    (hs2 : p2.toNat ≤ sent.toNat) (hfl : f.toNat < 2 ^ 36) (hf : f ≠ top → wt X ≤ c ∧ c ≤ f.toNat)
    (H1 : p1 = sent ∨ ∀ u v, X = u ++ v → wt u ≤ p1.toNat)
    (H2 : p2 = sent ∨ ∀ u v, Y = u ++ v → wt u ≤ p2.toNat) :
    (comb p1 p2 f c).toNat ≤ sent.toNat ∧ (comb p1 p2 f c = sent ∨
      ∀ u v, X ++ Y = u ++ v → wt u ≤ (comb p1 p2 f c).toNat) := by
  unfold comb
  by_cases hc : (p1 == sent || p2 == sent || f == top || sent ≤ p2 + f) = true
  · rw [if_pos hc]; exact ⟨le_rfl, Or.inl rfl⟩
  rw [if_neg hc]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
  obtain ⟨⟨⟨hp1, hp2⟩, hft⟩, hsum⟩ := hc
  have H1 := H1.resolve_left hp1
  have H2 := H2.resolve_left hp2
  obtain ⟨hX, hcf⟩ := hf hft
  rw [sent_toNat] at hs1 hs2
  have hsum' : p2.toNat + f.toNat < 2 ^ 62 := by
    have : (p2 + f).toNat < sent.toNat := by
      rw [UInt64.le_iff_toNat_le] at hsum; omega
    rw [UInt64.toNat_add, sent_toNat] at this
    omega
  have h0 : 0 ≤ (p1.toNat : ℤ) := by positivity
  have key : ∀ u v, X ++ Y = u ++ v → wt u ≤ c + p2.toNat ∨ wt u ≤ p1.toNat := by
    intro u v huv
    rcases List.append_eq_append_iff.mp huv.symm with ⟨a', h1, _⟩ | ⟨c', h1, h2⟩
    · exact Or.inr (H1 u a' h1)
    · rw [h1, wt_append]; have := H2 c' v h2; left; omega
  simp only []
  by_cases hq : c + (p2.toNat : ℤ) ≤ p1.toNat
  · rw [if_pos hq]
    refine ⟨by rw [sent_toNat]; omega, Or.inr fun u v huv => ?_⟩
    rcases key u v huv with h | h <;> omega
  · rw [if_neg hq]
    have hofn : (UInt64.ofNat (c + (p2.toNat : ℤ)).toNat).toNat = (c + (p2.toNat : ℤ)).toNat := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by rw [hofn, sent_toNat]; omega, Or.inr fun u v huv => ?_⟩
    rw [hofn]
    rcases key u v huv with h | h <;> omega

lemma pkStep_ok {j : ℕ} (hj : j < 28) {T Q : ByteArray} (hT : TabOk 1 (-2500) j T) (hQ : PkOk j Q)
    {m : UInt64} (hm : m.toNat = 2 ^ j) (t : Bool) (ts : List Bool) (hts : ts.length = j) (b : Bool)
    {i : UInt64} (hi : i.toNat = 2 * DS.enc (t :: ts) + b.toNat) :
    (pkStep T Q j m i).toNat ≤ sent.toNat ∧ (pkStep T Q j m i = sent ∨
      ∀ u v, Wf [b] (t :: ts) = u ++ v → wt u ≤ (pkStep T Q j m i).toNat) := by
  obtain ⟨g, hrep, hgs, hg⟩ := hQ
  obtain ⟨G, hRep, hG⟩ := hT
  obtain ⟨ha, hx, hs⟩ := idx_dec hm hts hi
  have hn : (2 : ℕ) ^ (j + 1) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hj1 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have he : DS.enc ts < 2 ^ j := hts ▸ DS.enc_lt ts
  have ht2 := Bool.toNat_lt t
  unfold pkStep
  simp only [ha]
  generalize (if i >>> 1 < m then (0 : UInt64) else 1) = x at hx ⊢
  generalize (if i >>> 1 < m then i >>> 1 else i >>> 1 - m) = s at hs ⊢
  have e1 := shl_lt hj hs he hx
  rw [get64_rep hrep hn (by omega), e1, get64_rep hRep hn (by omega), e1]
  have H1 := hg ts hts t
  have hs1 := hgs _ (show 2 * DS.enc ts + t.toNat < 2 ^ (j + 1) by omega)
  generalize g (2 * DS.enc ts + t.toNat) = p1 at H1 hs1 ⊢
  have HG := hG ts hts t
  generalize G (2 * DS.enc ts + t.toNat) = e at HG ⊢
  have hl1 : (Bf [t] ts).length = j := (DB.length_Bf _ _).trans hts
  have he1 : DS.enc (Bf [t] ts) < 2 ^ j := hl1 ▸ DS.enc_lt _
  have e2 := shl_lt hj HG.1 he1 hx
  rw [get64_rep hrep hn (by omega), e2]
  have H2 := hg (Bf [t] ts) hl1 t
  have hs2 := hgs _ (show 2 * DS.enc (Bf [t] ts) + t.toNat < 2 ^ (j + 1) by omega)
  generalize g (2 * DS.enc (Bf [t] ts) + t.toNat) = p2 at H2 hs2 ⊢
  cases b
  · simp only [Bool.not_false, ite_true]
    refine ⟨hs1, ?_⟩
    rcases H1 with h | h
    · exact Or.inl h
    · exact Or.inr fun u v huv => h u v (by rw [← huv, Wf_cons]; rfl)
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [Wf_two]
    refine comb_ok hs1 hs2 HG.2.1 (fun hft => ?_) H1 H2
    have hc := HG.2.2.resolve_left hft
    unfold wc
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain rfl := List.eq_nil_of_length_eq_zero hts
      have : x = if t then 1 else 0 := by
        apply UInt64.toNat_inj.mp; rw [hx]; cases t <;> rfl
      subst this
      simp only [DS.cc] at hc
      generalize ((e >>> 28).toNat : ℤ) = F at hc ⊢
      cases t <;> simp [wt_one] at hc ⊢ <;> omega
    · have hne : ts ≠ [] := by rintro rfl; simp at hts; omega
      obtain ⟨t', ts', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hj0' : (j == 0) = false := by simp; omega
      rw [hj0', ← cc_wt]
      simp only [Bool.false_eq_true, ite_false]
      constructor <;> omega

lemma enc_surj : ∀ (n i : ℕ), i < 2 ^ n → ∃ ts : List Bool, ts.length = n ∧ DS.enc ts = i
  | 0, i, h => ⟨[], rfl, by simp [DS.enc]; omega⟩
  | n + 1, i, h => by
    obtain ⟨ts, h1, h2⟩ := enc_surj n (i % 2 ^ n) (Nat.mod_lt _ (by positivity))
    refine ⟨decide (2 ^ n ≤ i) :: ts, by simp [h1], ?_⟩
    rw [DS.enc, h1, h2]
    rw [pow_succ] at h
    by_cases hi : 2 ^ n ≤ i
    · simp [hi]
      rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)]; omega
    · simp [hi]; exact Nat.mod_eq_of_lt (by omega)

lemma w1_ok : FOk w1 (-(-2500) - 1) :=
  ⟨by decide, Or.inr (by rw [show w1.toNat = 2 ^ 35 + 2499 from rfl]; norm_num)⟩

lemma w2_ok : FOk w2 (-2500 - 1) :=
  ⟨by decide, Or.inr (by rw [show w2.toNat = 2 ^ 35 - 2501 from rfl]; norm_num)⟩

lemma tabL_ok {j : ℕ} (hj : j ≤ 28) : TabOk 1 (-2500) j (tabL j) :=
  table_ok 1 (-2500) w1_ok w2_ok j hj

lemma pk_ok : ∀ j ≤ 28, PkOk j (pk j) := by
  have hempty : ∀ g, Rep ByteArray.empty g 0 := fun g => ⟨rfl, fun k hk => absurd hk (by omega)⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun i => if UInt64.ofNat i == 0 then 2499 else 0, ?_, ?_, ?_⟩
    · exact rep_fill _ _ 2 0 (ByteArray.emptyWithCapacity 16) (by decide) (hempty _)
        (fun _ _ _ => rfl)
    · intro i _; show (if _ then (2499 : UInt64) else 0).toNat ≤ _; split <;> decide
    · intro ts hts b
      obtain rfl := List.eq_nil_of_length_eq_zero hts
      right
      intro u v huv
      have hu : u = [] ∨ u = [b] := by
        rcases u with _ | ⟨c, u⟩
        · exact Or.inl rfl
        · simp only [Wf_nil, cons_append, cons.injEq] at huv
          obtain ⟨rfl, h⟩ := huv
          rw [eq_comm, List.append_eq_nil_iff] at h
          rw [h.1]; exact Or.inr rfl
      cases b <;> rcases hu with rfl | rfl <;> simp [DS.enc, wt_one, wt_nil]
  | succ j ih =>
    intro hj
    have hQ := ih (by omega)
    have hT := tabL_ok (j := j) (by omega)
    have hm : ((1 : UInt64) <<< UInt64.ofNat j).toNat = 2 ^ j := by
      have e : (UInt64.ofNat j).toNat = j := by
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hq : (2 : ℕ) ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hj64 : j % 64 = j := Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_shiftLeft, e, hj64, Nat.shiftLeft_eq, h1, one_mul]
      exact Nat.mod_eq_of_lt hq
    have hp : (2 : ℕ) ^ (j + 2) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (2 : ℕ) ^ (j + 2) = 4 * 2 ^ j := by ring
    have h2 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
    refine ⟨fun k => pkStep (tabL j) (pk j) j ((1 : UInt64) <<< UInt64.ofNat j) (UInt64.ofNat k),
      ?_, ?_, ?_⟩
    · have := rep_fill (pkStep (tabL j) (pk j) j ((1 : UInt64) <<< UInt64.ofNat j)) _
        (2 ^ (j + 2)) 0 (ByteArray.emptyWithCapacity (2 ^ (j + 5)))
        (by show 0 + 2 ^ (j + 2) < 2 ^ 64; omega) (hempty _) (fun _ _ _ => rfl)
      rw [show (0 : UInt64).toNat = 0 from rfl, zero_add] at this
      exact this
    · intro i hi
      -- every index below `2^(j+2)` is `2·enc(t :: ts) + b` for some `t :: ts` of length `j+1`
      obtain ⟨ts', hl, hts'⟩ : ∃ ts' : List Bool, ts'.length = j + 1 ∧ DS.enc ts' = i / 2 :=
        enc_surj (j + 1) (i / 2) (by rw [show j + 1 + 1 = j + 2 by ring] at hi; rw [pow_succ] at hi; omega)
      rcases ts' with _ | ⟨t, ts⟩
      · simp at hl
      have hb : i % 2 = (decide (i % 2 = 1)).toNat := by
        rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
      exact (pkStep_ok (by omega) hT hQ hm t ts (by simpa using hl) (decide (i % 2 = 1))
        (i := UInt64.ofNat i) (by rw [UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega)).1
    · intro ts hts b
      rcases ts with _ | ⟨t, ts⟩
      · simp at hts
      have hts' : ts.length = j := by simpa using hts
      have hl := DS.enc_lt (t :: ts)
      rw [hts] at hl
      have hb : b.toNat < 2 := Bool.toNat_lt b
      exact (pkStep_ok (by omega) hT hQ hm t ts hts' b
        (by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by rw [pow_succ] at hl; omega))).2

/-! ### The bounded search -/

lemma childB_ok {Bm : UInt64} {rec : UInt64 → UInt64 → UInt64 → UInt64} {v st e x : UInt64}
    {s' : ℕ} {c : ℤ} (hB : Bm.toNat < 2 ^ 40) (he : DS.Ok e s' c) (hv : v.toNat ≤ Bm.toNat)
    (hc : 0 < (v.toNat : ℤ) + c) (hx : push 16 st x ≠ 0) (h : childB Bm rec v st e x ≠ 0) :
    ∃ s v' : UInt64, s.toNat = s' ∧ (v.toNat : ℤ) + c ≤ v'.toNat ∧ v'.toNat ≤ Bm.toNat ∧
      rec s v' (push 16 st x) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := he
  unfold childB at h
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
  have hBm : ¬ Bm < v + f - bias := by
    intro hh; rw [ite_eq_left hh] at h; exact h rfl
  rw [ite_eq_right hBm] at h
  have hBm' : (v + f - bias).toNat ≤ Bm.toNat := by
    have : ¬ Bm.toNat < (v + f - bias).toNat := hBm
    omega
  rw [hadd, bias_toNat] at hle
  refine ⟨e &&& msk, v + f - bias, h1, ?_, hBm', ?_⟩
  · rw [hsub]; omega
  · intro hz; rw [hz] at h; exact h rfl

lemma goB_ok {T : ByteArray} {Bm : UInt64} (hB : Bm.toNat < 2 ^ 40) (hT : TabOk 1 (-2500) 23 T) :
    ∀ (n : ℕ) (s v st : UInt64) (ts p : List Bool), ts.length = 23 → s.toNat = DS.enc ts →
      v.toNat ≤ Bm.toNat → Desc 16 st.toNat p → goB T Bm n s v st ≠ 0 →
      ∀ x, Smooth (p ++ x) →
        (∀ y z, x = y ++ z → y ≠ [] → 0 < (v.toNat : ℤ) + DS.cc 1 (-2500) ts y) →
        (v.toNat : ℤ) + DS.cc 1 (-2500) ts x ≤ Bm.toNat
  | 0, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, s, v, st, ts, p, hts, hs, hv, hst, h => by
    have hcc0 : ∀ ts : List Bool, DS.cc 1 (-2500) ts [] = 0 := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih => simp [DS.cc, E, ih, d]
    rintro (_ | ⟨b, x⟩) hsm hlive
    · rw [hcc0]; omega
    have hsb : Smooth (p ++ [b]) := DB.smooth_prefix ⟨x, by simp⟩ hsm
    obtain ⟨g, hrep, hg⟩ := hT
    have hsl : s.toNat < 2 ^ 23 := by rw [hs, ← hts]; exact DS.enc_lt ts
    obtain ⟨q1, q2⟩ := push_ok 16 le_rfl st p b hst hsb
    have hc := hlive [b] x rfl (by simp)
    have key : childB Bm (fun s v st => goB T Bm n s v st) v st
        (get64 T (s <<< 1 ||| (if b then 1 else 0))) (if b then 1 else 0) ≠ 0 := by
      unfold goB at h
      simp only [] at h
      split_ifs at h with h1 h2
      · exact absurd rfl h
      · exact absurd rfl h
      · cases b
        · simpa using h1
        · simpa using h2
    have hbx : (if b then (1 : UInt64) else 0).toNat = b.toNat := by cases b <;> rfl
    have hb2 : b.toNat < 2 := Bool.toNat_lt b
    have hidx : (s <<< 1 ||| (if b then 1 else 0)).toNat = 2 * DS.enc ts + b.toNat := by
      rw [shl1_or (by omega) (by omega), hs, hbx]
    have hent := hg ts hts b
    rw [get64_rep hrep (by norm_num) (by rw [hidx]; rw [hs] at hsl; omega), hidx] at key
    obtain ⟨s', v', e1, e2, e3, e5⟩ := childB_ok hB hent hv hc q1 key
    have ih := goB_ok hB ⟨g, hrep, hg⟩ n s' v' _ (Bf [b] ts) (p ++ [b])
      ((DB.length_Bf _ _).trans hts) e1 e3 q2 e5 x (by simpa using hsm) (by
        intro y z hyz hy
        have := hlive (b :: y) z (by rw [hyz]; rfl) (by simp)
        rw [← singleton_append, cc_append] at this
        linarith)
    rw [← singleton_append, cc_append]
    linarith

lemma rootsB_ok (T : ByteArray) (Bm : UInt64) (fuel : ℕ) :
    ∀ (n : ℕ) (s acc : UInt64), rootsB T Bm fuel n s acc ≠ 0 →
      ∀ k < n, goB T Bm fuel (s + UInt64.ofNat k) 0 0 ≠ 0
  | 0, _, _, _, _, hk => absurd hk (by omega)
  | n + 1, s, acc, h, k, hk => by
    unfold rootsB at h
    simp only [] at h
    split_ifs at h with h1
    · exact absurd rfl h
    · rcases k with _ | k
      · simpa using h1
      · have := rootsB_ok T Bm fuel n _ _ h k (by omega)
        rwa [show s + UInt64.ofNat (k + 1) = s + 1 + UInt64.ofNat k by
          rw [Nat.add_comm, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl]

lemma searchB_ok {Bm : UInt64} {fuel lo n per : ℕ} (h : searchB Bm fuel lo n per ≠ 0) :
    ∀ k < n, ∀ j < per, goB (tabL 23) Bm fuel (UInt64.ofNat (lo + k * per + j)) 0 0 ≠ 0 := by
  intro k hk j hj
  have := collect_ok _ _ h (Task.spawn fun _ => rootsB (tabL 23) Bm fuel per
    (UInt64.ofNat (lo + k * per)) 1) (mem_map.mpr ⟨k, mem_range.mpr hk, rfl⟩)
  have := rootsB_ok _ _ _ _ _ _ this j hj
  rwa [← UInt64.ofNat_add] at this

/-- **The search bound.** If the search succeeds, every live smooth word, from every one of the
`2^23` states, has bottom-row weight at most `752253`. -/
theorem live_bound (h : l42search ≠ 0) (ts : List Bool) (hts : ts.length = 23) (x : List Bool)
    (hx : Smooth x) (hp : ∀ y z, x = y ++ z → y ≠ [] → 0 < DS.cc 1 (-2500) ts y) :
    DS.cc 1 (-2500) ts x ≤ 752253 := by
  have hm : DS.enc ts < 2 ^ 23 := hts ▸ DS.enc_lt ts
  have hgo : goB (tabL 23) 752253 768 (UInt64.ofNat (DS.enc ts)) 0 0 ≠ 0 := by
    have := searchB_ok h (DS.enc ts / 2 ^ 17) (by omega) (DS.enc ts % 2 ^ 17) (by omega)
    rwa [show 0 + DS.enc ts / 2 ^ 17 * 2 ^ 17 + DS.enc ts % 2 ^ 17 = DS.enc ts by omega] at this
  have hD : Desc 16 (0 : UInt64).toNat [] := by
    have : ∀ n, Desc n 0 [] := by
      intro n; induction n with
      | zero => trivial
      | succ n ih => exact ⟨rfl, ih⟩
    exact this 16
  have := goB_ok (by decide) (tabL_ok (by norm_num)) 768 _ 0 0 ts [] hts
    (by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)) (by decide) hD hgo x
    (by simpa using hx) (by
      intro y z hyz hy
      have := hp y z hyz hy
      have e : ((0 : UInt64).toNat : ℤ) = 0 := rfl
      rw [e]; linarith)
  have e : ((0 : UInt64).toNat : ℤ) = 0 := rfl
  have e2 : ((752253 : UInt64).toNat : ℤ) = 752253 := rfl
  rw [e, e2] at this; linarith

/-- With Lemma 2 (passage): every smooth word, from every state, has weight at most `752253`. -/
theorem smooth_bound (h : l42search ≠ 0) :
    ∀ ts : List Bool, ts.length = 23 → ∀ x, Smooth x → DS.cc 1 (-2500) ts x ≤ 752253 :=
  DB.passage (DS.cc 1 (-2500)) (fun ts u => Bf u ts) (fun ts => ts.length = 23)
    (fun s u hs => (DB.length_Bf u s).trans hs)
    (cc_append 1 (-2500)) Smooth (fun u v h => DB.smooth_suffix (suffix_append u v) h) 752253
    (fun ts hts x hx hp => live_bound h ts hts x hx hp)

/-! ### The peak check and Lemma 4.2 -/

lemma allLe_ok {Q : ByteArray} {g : ℕ → UInt64} {N : ℕ} (hQ : Rep Q g N) (hN : N ≤ 2 ^ 29)
    (B : UInt64) : ∀ (n : ℕ) (i : UInt64), i.toNat + n ≤ N → allLe Q B n i = true →
      ∀ k, i.toNat ≤ k → k < i.toNat + n → (g k).toNat ≤ B.toNat
  | 0, _, _, _, k, h1, h2 => by omega
  | n + 1, i, hi, h, k, h1, h2 => by
    unfold allLe at h
    rw [Bool.and_eq_true] at h
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; show (i.toNat + 1) % 2 ^ 64 = _; omega
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have := h.1
      rw [get64_rep hQ hN (by omega)] at this
      exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true this)
    · exact allLe_ok hQ hN B n (i + 1) (by omega) h.2 k (by omega) (by omega)

/-- **The peak bound.** If the peak check passes, every prefix of the bottom row of every tile has
weight at most `167273`. -/
theorem peak_bound (h : l42peak = true) (ts : List Bool) (hts : ts.length = 23) (b : Bool)
    (u v : List Bool) (huv : Wf [b] ts = u ++ v) : wt u ≤ 167273 := by
  obtain ⟨g, hrep, -, hg⟩ := pk_ok 23 (by norm_num)
  have hm : DS.enc ts < 2 ^ 23 := hts ▸ DS.enc_lt ts
  have hb := Bool.toNat_lt b
  have hle := allLe_ok hrep (by norm_num) 167273 (2 ^ 24) 0 (by norm_num) h
    (2 * DS.enc ts + b.toNat) (by simp) (by simp; omega)
  have e : (167273 : UInt64).toNat = 167273 := rfl
  rw [e] at hle
  rcases hg ts hts b with h1 | h1
  · rw [h1, sent_toNat] at hle; norm_num at hle
  · have := h1 u v huv; omega

lemma wt_pre (t : ℕ) : wt (pre t) = 7499 * t - 5000 * P t := by
  induction t with
  | zero => simp [pre, wt, d, P_zero]
  | succ t ih =>
    rw [pre_succ, wt_append, ih, wt_one, P_succ]
    cases k t <;> simp [val] <;> ring

lemma iter_zero (n : ℕ) : P^[n] 0 = 0 := Function.iterate_fixed P_zero n

/-- **Lemma 4.2** from the two checks. -/
theorem l42_of (h1 : l42search ≠ 0) (h2 : l42peak = true) : PR.L42Hyp := by
  intro t
  have hex : ∃ N, t < P^[23] (N + 1) := ⟨t, by have := le_P_iter 23 (t + 1); omega⟩
  set N := Nat.find hex
  have hN1 : t < P^[23] (N + 1) := Nat.find_spec hex
  have hN0 : P^[23] N ≤ t := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, iter_zero]; omega
    · have := Nat.find_min hex (show N - 1 < N by omega)
      rw [show N - 1 + 1 = N by omega] at this; omega
  have hmono : P^[23] N ≤ P^[23] (N + 1) := P_iter_mono 23 (Nat.le_succ N)
  -- the complete tiles
  have hA : wt (pre (P^[23] N)) ≤ 752253 := by
    have e : pre (P^[23] N) = Wf (pre N) (phs 23 0) := by
      have := Wf_seg 23 (Nat.zero_le N)
      rw [iter_zero] at this
      simpa [seg] using this.symm
    rw [e, phs_succ, ← cc_wt]
    rw [← phs_succ]
    exact smooth_bound h1 _ (length_phs 23 0) _ (by simpa [seg] using DB.smooth_seg 0 N)
  -- the unfinished tile
  have hB : wt (seg (P^[23] N) t) ≤ 167273 := by
    have e : seg (P^[23] N) (P^[23] (N + 1)) = Wf [k N] (phs 23 N) := by
      rw [← Wf_seg 23 (Nat.le_succ N), seg_single]
    rw [← seg_append hN0 hN1.le] at e
    exact peak_bound h2 _ (length_phs 23 N) _ _ _ e.symm
  have := wt_pre t
  rw [← pre_append_seg hN0, wt_append] at this
  omega

end Kol.RN
