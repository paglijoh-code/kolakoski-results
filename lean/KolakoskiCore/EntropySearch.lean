import KolakoskiCore.Kseq
import KolakoskiCore.Crossing
import EntropyNative

/-!
# Correctness of the search of `entropy/entropy-bound`, Lemma 1

`EntropyNative.lean` is the search program. This file proves that its success implies the finite
lemma, for every type (letter and arbitrary phases): (4a) and (4b) in the form `Lemma1`. No
computation happens here; the run is `EntropyRun.lean`.

* `cost n lab v = Σ_{i<n} #{j < n : lab j = lab i}² · v i`, which is `Σ_f m(f)³ V(f)`.
* `good_iff`: **gap truncation** (c): equality of `d`-bit labels depends on the first `d − 3` bits of
  the column only.
* `cost_mono`: **refinement** (d): longer labels cost less.
-/

namespace Kol.EN
open Kol List

/-! ### Costs -/

/-- `Σ_f m(f)³ v(f)`, written as a sum over positions `i < n` with labels `lab i`. -/
def cost {β : Type*} [DecidableEq β] (n : ℕ) (lab : ℕ → β) (v : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ((Finset.range n).filter fun j => lab j = lab i).card ^ 2 * v i

lemma cost_mono {β γ : Type*} [DecidableEq β] [DecidableEq γ] {n : ℕ} {lab : ℕ → β} {lab' : ℕ → γ}
    {v v' : ℕ → ℕ} (h : ∀ i < n, ∀ j < n, lab j = lab i → lab' j = lab' i)
    (hv : ∀ i < n, v i ≤ v' i) : cost n lab v ≤ cost n lab' v' := by
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (Finset.card_le_card fun j hj => ?_) 2) (hv i hi')
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, h i hi' j (Finset.mem_range.1 hj.1) hj.2⟩

/-- `Σ_f m(f)³ v(f)` as a sum over label values. -/
lemma cost_eq {n N : ℕ} {lab : ℕ → ℕ} (hlab : ∀ i < n, lab i < N) (v : ℕ → ℕ) :
    ∑ k ∈ Finset.range N, ((Finset.range n).filter fun j => lab j = k).card ^ 3 * v k =
      cost n lab fun i => v (lab i) := by
  rw [cost, ← Finset.sum_fiberwise_of_maps_to (s := Finset.range n) (t := Finset.range N) (g := lab)
    (fun i hi => Finset.mem_range.2 (hlab i (Finset.mem_range.1 hi)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ =>
    ((Finset.range n).filter fun j => lab j = k).card ^ 2 * v k)
    (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
  rw [Finset.sum_const, smul_eq_mul]; ring

/-! ### Labels -/

/-- The label (letter, then phases) of position `i` of the word `w`, if the left edge of `w` has the
phases `y`. -/
def lb (w y : List Bool) (i : ℕ) : List Bool := w.getD i false :: Bf (w.take i) y

/-- The weight: `V(f) = max(5, L₉(f))`, or `1` in the unweighted case. -/
def wgt (b : Bool) (f : List Bool) : ℕ := if b then max 5 (Wty (f.take 10)).length else 1

lemma Bf_take (w ts : List Bool) (k : ℕ) : (Bf w ts).take k = Bf w (ts.take k) := by
  induction ts generalizing w k with
  | nil => simp
  | cons t ts ih => cases k <;> simp [ih]

lemma lb_cons_succ (c : Bool) (w y : List Bool) (i : ℕ) :
    lb (c :: w) y (i + 1) = lb w (Bf [c] y) i := by
  simp only [lb, List.getD_cons_succ, List.take_succ_cons]
  rw [show c :: w.take i = [c] ++ w.take i from rfl, Bf_append]

lemma lb_take (w y : List Bool) (i k : ℕ) : (lb w y i).take (k + 1) = lb w (y.take k) i := by
  simp only [lb, List.take_succ_cons, Bf_take]

lemma wgt_take (b : Bool) (w y : List Bool) {k : ℕ} (hk : 9 ≤ k) (i : ℕ) :
    wgt b (lb w (y.take k) i) = wgt b (lb w y i) := by
  simp only [wgt, lb_take w _ i 9, List.take_take, min_eq_left hk]

/-! ### Gap truncation -/

lemma len_E (b b' : Bool) (v : List Bool) : (E b v).length = (E b' v).length := by
  have h1 := two_length_E b v; have h2 := two_length_E b' v; omega

lemma two_E (b b' : Bool) (t t' : Bool) (v : List Bool) (hv : (E b v).length.bodd = false) :
    (E t (E b v)).length.bodd = (E t' (E b' v)).length.bodd := by
  have e1 := two_length_E t (E b v)
  have e2 := two_length_E t' (E b' v)
  have l := len_E b b' v
  have h3 : d (E b' v) = d (E b v) ∨ d (E b' v) = - d (E b v) := by
    rw [d_E, d_E]; cases b <;> cases b' <;> simp [eps]
  have h4 : (E b v).length % 2 = 0 := by rw [Nat.mod_two_of_bodd, hv]; rfl
  have h5 : (E t (E b v)).length % 2 = (E t' (E b' v)).length % 2 := by omega
  rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd] at h5
  revert h5; cases (E t (E b v)).length.bodd <;> cases (E t' (E b' v)).length.bodd <;> simp

/-- **Gap truncation (§4.1(c)).** Whether a gap `u` fixes a `d`-bit phase vector depends only on its
first `d − 3` bits. -/
lemma good_iff : ∀ (n : ℕ) (u p p' : List Bool), p.length = n + 3 → p'.length = n + 3 →
    p.take n = p'.take n → (Bf u p = p ↔ Bf u p' = p')
  | 0, u, p, p', h, h', _ => by
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 h
    obtain ⟨a', b', c', rfl⟩ := List.length_eq_three.1 h'
    simp only [Bf_cons, Bf_nil, List.cons.injEq, and_true]
    have x : ∀ s t : Bool, (s ^^ t) = s ↔ t = false := by decide
    rw [x, x, x, x, x, x, len_E a a' u]
    refine and_congr_right fun _ => and_congr_right fun h2 => ?_
    rw [two_E a' a b' b u h2]
  | n + 1, u, a :: p, a' :: p', h, h', ht => by
    simp only [List.take_succ_cons, List.cons.injEq] at ht
    obtain ⟨rfl, ht⟩ := ht
    simp only [Bf_cons, List.cons.injEq]
    exact and_congr_right fun _ => good_iff n _ p p' (by simpa using h) (by simpa using h') ht

lemma lb_iff_aux {n : ℕ} (w y y' : List Bool) (hy : y.length = n + 3) (hy' : y'.length = n + 3)
    (ht : y.take n = y'.take n) {i j : ℕ} (hij : i ≤ j) :
    lb w y j = lb w y i ↔ lb w y' j = lb w y' i := by
  have e : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; omega
  simp only [lb, List.cons.injEq]
  rw [e, Bf_append, Bf_append]
  refine and_congr_right fun _ => good_iff n _ _ _ (by rw [Bf_length, hy]) (by rw [Bf_length, hy']) ?_
  rw [Bf_take, Bf_take, ht]

lemma lb_iff {n : ℕ} (w y y' : List Bool) (hy : y.length = n + 3) (hy' : y'.length = n + 3)
    (ht : y.take n = y'.take n) (i j : ℕ) :
    lb w y j = lb w y i ↔ lb w y' j = lb w y' i := by
  rcases le_total i j with h | h
  · exact lb_iff_aux w y y' hy hy' ht h
  · rw [eq_comm, lb_iff_aux w y y' hy hy' ht h, eq_comm]

/-- Cost of the word `w` with left-edge phases `y`. -/
def wcost (b : Bool) (w y : List Bool) : ℕ := cost w.length (lb w y) fun i => wgt b (lb w y i)

/-- Gap truncation for costs. -/
lemma wcost_congr (b : Bool) {n : ℕ} (hn : 9 ≤ n) (w y y' : List Bool) (hy : y.length = n + 3)
    (hy' : y'.length = n + 3) (ht : y.take n = y'.take n) : wcost b w y ≤ wcost b w y' := by
  refine cost_mono (fun i _ j _ => (lb_iff w y y' hy hy' ht i j).1) fun i _ => ?_
  rw [← wgt_take b w y hn, ht, wgt_take b w y' hn]

/-- A prefix with the same left edge costs less. -/
lemma wcost_prefix (b : Bool) (w w' y : List Bool) : wcost b w y ≤ wcost b (w ++ w') y := by
  have e : ∀ i < w.length, lb (w ++ w') y i = lb w y i := fun i hi => by
    rw [lb, lb, List.getD_append _ _ _ _ hi, List.take_append_of_le_length hi.le]
  rw [wcost, wcost, cost, cost, List.length_append]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_)
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_right _ _)))
  have hi' := Finset.mem_range.1 hi
  rw [e i hi']
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_le_card fun j hj => ?_) 2)
  rw [Finset.mem_filter] at hj ⊢
  have hj' := Finset.mem_range.1 hj.1
  exact ⟨Finset.mem_range.2 (by omega), by rw [e j hj']; exact hj.2⟩

/-- Refinement (§4.1(d)). -/
lemma wcost_take (b : Bool) {k : ℕ} (hk : 9 ≤ k) (w y : List Bool) :
    wcost b w y ≤ wcost b w (y.take k) := by
  refine cost_mono (fun i _ j _ h => ?_) fun i _ => (wgt_take b w y hk i).ge
  rw [← lb_take, ← lb_take, h]

/-! ### Bit columns -/

/-- The first `d` bits of `y`, lowest first. -/
def dec : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, y => (y % 2 == 1) :: dec d (y / 2)

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

lemma length_dec (d y : ℕ) : (dec d y).length = d := by
  induction d generalizing y with
  | zero => rfl
  | succ d ih => simp [dec, ih]

lemma enc_lt (l : List Bool) : enc l < 2 ^ l.length := by
  induction l with
  | nil => simp [enc]
  | cons b l ih => simp only [enc, List.length_cons, pow_succ]; cases b <;> simp <;> omega

lemma dec_enc (l : List Bool) : dec l.length (enc l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons, dec, enc]
    rw [show (b.toNat + 2 * enc l) / 2 = enc l by cases b <;> simp <;> omega, ih]
    cases b <;> simp <;> omega

lemma enc_dec : ∀ (d y : ℕ), y < 2 ^ d → enc (dec d y) = y
  | 0, y, h => by simp at h; simp [dec, enc, h]
  | d + 1, y, h => by
    rw [dec, enc, enc_dec d (y / 2) (by rw [pow_succ] at h; omega)]
    rcases Nat.mod_two_eq_zero_or_one y with e | e <;> simp [e] <;> omega

lemma dec_take : ∀ (d k y : ℕ), k ≤ d → (dec d y).take k = dec k y
  | _, 0, _, _ => by simp [dec]
  | d + 1, k + 1, y, h => by simp [dec, dec_take d k (y / 2) (by omega)]

lemma dec_add : ∀ (d x : ℕ) , x < 2 ^ d →
    dec (d + 1) x = dec d x ++ [false] ∧ dec (d + 1) (x + 2 ^ d) = dec d x ++ [true]
  | 0, x, h => by obtain rfl : x = 0 := by simpa using h
                  simp [dec]
  | d + 1, x, h => by
    have ih := dec_add d (x / 2) (by rw [pow_succ] at h; omega)
    have e1 : (x + 2 ^ (d + 1)) / 2 = x / 2 + 2 ^ d := by rw [pow_succ]; omega
    have e2 : (x + 2 ^ (d + 1)) % 2 = x % 2 := by rw [pow_succ]; omega
    constructor
    · rw [dec, ih.1]; rfl
    · rw [dec, e1, e2, ih.2]; rfl

/-! ### The program's building blocks -/

lemma ex_eq (a : Bool) (w : List Bool) : ex a w = E a w := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih => cases c <;> simp [ex, ih, val, List.replicate]

lemma tile_eq (n z : ℕ) (w : List Bool) : tile n z w = Wf w (dec n z) := by
  induction n generalizing z w with
  | zero => rfl
  | succ n ih => rw [tile, ih, dec, Wf_cons, ex_eq]

lemma getD_map_range (f : ℕ → ℕ) {n k : ℕ} (h : k < n) :
    ((Array.range n).map f).getD k 0 = f k := by
  simp [Array.getD, h]

lemma raw_spec : ∀ (d y : ℕ), y < 2 ^ d → ∀ c : Bool,
    (raw d).getD (2 * y + c.toNat) 0 = enc (Bf [c] (dec d y))
  | 0, y, h, c => by
    obtain rfl : y = 0 := by simpa using h
    cases c <;> simp [raw, dec, enc]
  | d + 1, y, h, c => by
    have hc : c.toNat < 2 := by cases c <;> simp
    have hy : y / 2 < 2 ^ d := by rw [pow_succ] at h; omega
    rw [raw]
    simp only []
    rw [getD_map_range _ (by rw [pow_succ]; omega)]
    have e1 : (2 * y + c.toNat) / 2 = y := by omega
    have e2 : (2 * y + c.toNat) % 2 = c.toNat := by omega
    rw [e1, e2, dec, Bf_cons, enc]
    have e3 : y % 2 = (y % 2 == 1).toNat := by
      rcases Nat.mod_two_eq_zero_or_one y with e | e <;> simp [e]
    generalize (y % 2 == 1) = i at e3
    rw [e3, raw_spec d (y / 2) hy i]
    have h1 : (Bf [i] (dec d (y / 2))).length = d := by rw [Bf_length, length_dec]
    have h2 : enc (Bf [i] (dec d (y / 2))) < 2 ^ d := by
      have := enc_lt (Bf [i] (dec d (y / 2))); rwa [h1] at this
    have h3 : dec d (enc (Bf [i] (dec d (y / 2)))) = Bf [i] (dec d (y / 2)) := by
      have := dec_enc (Bf [i] (dec d (y / 2))); rwa [h1] at this
    rw [raw_spec d _ h2 i, h3]
    cases c
    · cases i <;> simp [val] <;> omega
    · have : Bf (E i [true]) (dec d (y / 2)) = Bf [i] (Bf [i] (dec d (y / 2))) := by
        rw [← Bf_append]; rfl
      rw [this]; cases i <;> simp <;> omega

/-- Weight of the key `k = 2·column + letter`. -/
def wt (b : Bool) (k : ℕ) : ℕ := if b then price (k % 1024) else 1

lemma price_lt : ∀ k < 1024, price k < 128 := by decide +kernel

lemma wt_lt (b : Bool) (k : ℕ) : wt b k < 128 := by
  cases b
  · simp [wt]
  · simpa [wt] using price_lt _ (Nat.mod_lt k (by norm_num))

lemma table_spec (b : Bool) {d y : ℕ} (hy : y < 2 ^ d) (c : Bool) :
    (table b d).getD (2 * y + c.toNat) 0 =
      enc (Bf [c] (dec d y)) * 128 + wt b (2 * y + c.toNat) := by
  have hc : c.toNat < 2 := by cases c <;> simp
  rw [table]
  rw [getD_map_range _ (by rw [pow_succ]; omega), raw_spec d y hy c]
  cases b
  · simp [wt]
  · simp only [wt, ite_true]
    rw [getD_map_range _ (Nat.mod_lt _ (by norm_num))]

/-- The keys met by the walk. -/
def keys (d : ℕ) : List Bool → ℕ → List ℕ
  | [], _ => []
  | c :: w, y => (2 * y + c.toNat) :: keys d w (enc (Bf [c] (dec d y)))

/-- Code of a label: `2·column + letter`. -/
def code : List Bool → ℕ
  | [] => 0
  | c :: l => 2 * enc l + c.toNat

lemma code_inj {l l' : List Bool} (h : l.length = l'.length) (e : code l = code l') : l = l' := by
  cases l with
  | nil => simpa using h.symm
  | cons c l =>
    cases l' with
    | nil => simp at h
    | cons c' l' =>
      simp only [code] at e
      have : c = c' ∧ enc l = enc l' := by cases c <;> cases c' <;> simp at e ⊢ <;> omega
      have hl : l.length = l'.length := by simpa using h
      rw [this.1, ← dec_enc l, ← dec_enc l', this.2, hl]

lemma keys_eq (d : ℕ) : ∀ (w : List Bool) (y : ℕ), y < 2 ^ d →
    keys d w y = (List.range w.length).map fun i => code (lb w (dec d y) i)
  | [], _, _ => rfl
  | c :: w, y, hy => by
    have h1 : (Bf [c] (dec d y)).length = d := by rw [Bf_length, length_dec]
    have h2 : enc (Bf [c] (dec d y)) < 2 ^ d := by
      have := enc_lt (Bf [c] (dec d y)); rwa [h1] at this
    have h3 : dec d (enc (Bf [c] (dec d y))) = Bf [c] (dec d y) := by
      have := dec_enc (Bf [c] (dec d y)); rwa [h1] at this
    rw [keys, keys_eq d w _ h2, h3, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · have : Bf [] (dec d y) = dec d y := by
        generalize dec d y = l
        induction l with
        | nil => rfl
        | cons a l ih => simp [ih]
      simp [lb, code, this, enc_dec d y hy]
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one, lb_cons_succ]

/-! ### The walk -/

/-- The byte array holds the counts `g k`, `k < n`. -/
def Rp (cnt : ByteArray) (g : ℕ → ℕ) (n : ℕ) : Prop :=
  cnt.size = n ∧ ∀ k < n, (cnt.get! k).toNat = g k

lemma rp_zeros (n : ℕ) : Rp (zeros n) (fun _ => 0) n := by
  refine ⟨by simp [zeros, ByteArray.size], fun k hk => ?_⟩
  show ((Array.replicate n (0 : UInt8))[k]!).toNat = 0
  rw [getElem!_pos _ _ (by simpa using hk), Array.getElem_replicate]; rfl

lemma rp_set {cnt : ByteArray} {g : ℕ → ℕ} {n : ℕ} (h : Rp cnt g n) {k m : ℕ} (hm : m < 256) :
    Rp (cnt.set! k (UInt8.ofNat m)) (Function.update g k m) n := by
  obtain ⟨hs, hg⟩ := h
  have hs' : cnt.data.size = n := hs
  refine ⟨by
    show (cnt.data.setIfInBounds k _).size = n
    rw [Array.size_setIfInBounds]; exact hs', fun j hj => ?_⟩
  have := hg j hj
  simp only [ByteArray.set!, ByteArray.get!] at this ⊢
  by_cases e : j = k
  · subst e
    simp [hs', hj, Nat.mod_eq_of_lt hm]
  · rw [Function.update_of_ne e, ← this]
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      Ne.symm e]

lemma run_sound (b : Bool) (d bd : ℕ) : ∀ (w : List Bool) (y s : ℕ) (cnt : ByteArray) (g : ℕ → ℕ),
    y < 2 ^ d → Rp cnt g (2 ^ (d + 1)) → s = ∑ k ∈ Finset.range (2 ^ (d + 1)), g k ^ 3 * wt b k →
    s ≤ bd → run (table b d) bd w y s cnt = true →
    ∑ k ∈ Finset.range (2 ^ (d + 1)), (g k + (keys d w y).count k) ^ 3 * wt b k ≤ bd
  | [], y, s, cnt, g, _, _, hs, hb, _ => by simpa [keys, ← hs] using hb
  | c :: w, y, s, cnt, g, hy, hr, hs, hb, h => by
    have hc : c.toNat < 2 := by cases c <;> simp
    have hk : 2 * y + c.toNat < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have h1 : (Bf [c] (dec d y)).length = d := by rw [Bf_length, length_dec]
    have h2 : enc (Bf [c] (dec d y)) < 2 ^ d := by
      have := enc_lt (Bf [c] (dec d y)); rwa [h1] at this
    have hw := wt_lt b (2 * y + c.toNat)
    rw [run] at h
    simp only [table_spec b hy c, hr.2 _ hk] at h
    rw [show (127 : ℕ) = 2 ^ 7 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      show (enc (Bf [c] (dec d y)) * 128 + wt b (2 * y + c.toNat)) / 2 ^ 7 = enc (Bf [c] (dec d y)) by
        norm_num; omega,
      show (enc (Bf [c] (dec d y)) * 128 + wt b (2 * y + c.toNat)) % 2 ^ 7 = wt b (2 * y + c.toNat) by
        norm_num; omega] at h
    set K := 2 * y + c.toNat with hK
    split_ifs at h with h3 h4
    have := run_sound b d bd w _ _ _ (Function.update g K (g K + 1)) h2 (rp_set hr (by omega)) ?_
      (by omega) h
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) this
      rw [keys, List.count_cons]
      by_cases e : k = K
      · subst e; simp only [Function.update_self, ← hK]; simp; left; ring
      · have e' : ¬ (K = k) := fun h => e h.symm
        rw [Function.update_of_ne e]; simp [← hK, e']
    · rw [hs, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hk),
        ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hk), Function.update_self]
      rw [Finset.sum_congr (s₂ := (Finset.range (2 ^ (d + 1))).erase K) rfl
        (f := fun k => Function.update g K (g K + 1) k ^ 3 * wt b k) (g := fun k => g k ^ 3 * wt b k)
        (fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])]
      ring

lemma wt_code (b : Bool) {d : ℕ} (hd : 9 ≤ d) {f : List Bool} (hf : f.length = d + 1) :
    wt b (code f) = wgt b f := by
  cases b
  · rfl
  obtain ⟨c, l, rfl⟩ : ∃ c l, f = c :: l := by cases f; simp at hf; exact ⟨_, _, rfl⟩
  have hl : l.length = d := by simpa using hf
  have hc : c.toNat < 2 := by cases c <;> simp
  simp only [wt, wgt, ite_true, code, price, List.take_succ_cons, Wty, W]
  rw [show (2 * enc l + c.toNat) % 1024 / 2 = enc l % 512 by omega,
    show ((2 * enc l + c.toNat) % 1024 % 2 == 1) = c by
      rw [show (2 * enc l + c.toNat) % 1024 % 2 = c.toNat by omega]; cases c <;> rfl, tile_eq]
  congr 3
  have key : ∀ (n x : ℕ), dec n (x % 2 ^ n) = dec n x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [dec, dec]
      rw [show x % 2 ^ (n + 1) / 2 = x / 2 % 2 ^ n by rw [pow_succ']; exact Nat.mod_mul_right_div_self ..,
        ih, show x % 2 ^ (n + 1) % 2 = x % 2 by
          exact Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
  rw [show (512 : ℕ) = 2 ^ 9 by norm_num, key, ← dec_take d 9 _ hd, ← hl, dec_enc]

/-- A successful walk bounds the cost. -/
lemma run_wcost (b : Bool) {d bd x : ℕ} (hd : 9 ≤ d) (hx : x < 2 ^ d) (w : List Bool)
    (h : run (table b d) bd w x 0 (zeros (2 ^ (d + 1))) = true) : wcost b w (dec d x) ≤ bd := by
  have h1 := run_sound b d bd w x 0 _ _ hx (rp_zeros _) (by simp) (Nat.zero_le _) h
  have hlen : ∀ i, (lb w (dec d x) i).length = d + 1 := fun i => by
    simp [lb, Bf_length, length_dec]
  have h2 := cost_eq (n := w.length) (N := 2 ^ (d + 1)) (lab := fun i => code (lb w (dec d x) i))
    (fun i _ => by
      have h3 := enc_lt (Bf (w.take i) (dec d x))
      rw [Bf_length, length_dec] at h3
      have : (w.getD i false).toNat < 2 := by cases w.getD i false <;> simp
      simp only [lb, code, pow_succ]; omega) (wt b)
  have h3 : wcost b w (dec d x) ≤ cost w.length (fun i => code (lb w (dec d x) i))
      fun i => wt b (code (lb w (dec d x) i)) :=
    cost_mono (fun i _ j _ e => by rw [e]) fun i _ => (wt_code b hd (hlen i)).ge
  refine h3.trans (h2 ▸ le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) h1)
  rw [keys_eq d w x hx, List.count, List.countP_map, zero_add]
  congr 2
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card, List.countP_eq_length_filter]
  congr 1

/-! ### Nodes, roots, levels -/

lemma node_sound (b : Bool) (D : ℕ) {Ts : Array (Array ℕ)} {Zs : Array ByteArray}
    (hT : ∀ d ≤ D, Ts.getD d #[] = table b d)
    (hZ : ∀ d ≤ D, Zs.getD d (zeros 0) = zeros (2 ^ (d + 1))) (w : List Bool) (bd : ℕ) :
    ∀ (f n x : ℕ), 9 ≤ n → n + 3 + f = D → x < 2 ^ n → node Ts Zs w bd f (n + 3) x = true →
      ∀ y : List Bool, y.length = D → y.take n = dec n x → wcost b w y ≤ bd := by
  have leaf : ∀ n x, 9 ≤ n → n + 3 ≤ D → x < 2 ^ n →
      run (Ts.getD (n + 3) #[]) bd w x 0 (Zs.getD (n + 3) (zeros 0)) = true →
      ∀ y : List Bool, y.length = D → y.take n = dec n x → wcost b w y ≤ bd := by
    intro n x hn hD hx h y hy ht
    rw [hT _ hD, hZ _ hD] at h
    have h1 := run_wcost b (by omega) (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) w h
    refine (wcost_take b (k := n + 3) (by omega) w y).trans
      ((wcost_congr b hn w _ _ (by simp [hy, hD]) (length_dec _ _) ?_).trans h1)
    rw [List.take_take, min_eq_left (by omega), ht, dec_take _ _ _ (by omega)]
  intro f
  induction f with
  | zero => intro n x hn hD hx h; exact leaf n x hn (by omega) hx h
  | succ f ih =>
    intro n x hn hD hx h y hy ht
    rw [node, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact leaf n x hn (by omega) hx h y hy ht
    · have hn' : n < y.length := by omega
      have e : y.take (n + 1) = dec n x ++ [y[n]] := by
        rw [← ht, List.take_append_getElem hn']
      have hp : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      rw [show n + 3 - 3 = n by omega] at h2
      cases hb : y[n]
      · exact ih (n + 1) x (by omega) (by omega) (by omega) h1 y hy
          (by rw [e, hb, (dec_add n x hx).1])
      · exact ih (n + 1) (x + 2 ^ n) (by omega) (by omega) (by omega) h2 y hy
          (by rw [e, hb, (dec_add n x hx).2])

lemma allB_iff (p : ℕ → Bool) (n : ℕ) : allB p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    rw [allB, Bool.and_eq_true, ih]
    refine ⟨fun h i hi => ?_, fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact h.2 i hi
    · exact h.1

lemma tabs_spec (b : Bool) {d D : ℕ} (h : d ≤ D) : (tabs b D).getD d #[] = table b d := by
  simp [tabs, Array.getD, Nat.lt_succ_iff.2 h]

lemma zers_spec {d D : ℕ} (h : d ≤ D) : (zers D).getD d (zeros 0) = zeros (2 ^ (d + 1)) := by
  simp [zers, Array.getD, Nat.lt_succ_iff.2 h]

lemma level_sound (b : Bool) {f h : ℕ} (H : level b (tabs b (12 + f)) (zers (12 + f)) f h = true)
    {zs y : List Bool} (hz : zs.length = h) (hy : y.length = 12 + f) :
    wcost b (Wf [true] zs) y ≤ bound b h (enc zs) := by
  have hr : ∀ z < 2 ^ h, root b (tabs b (12 + f)) (zers (12 + f)) f h z = true := by
    intro z hz
    unfold level at H
    split_ifs at H with h6
    · exact (allB_iff _ _).1 H z hz
    · simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at H
      have h1 := H (z / 64) (by
        rw [Nat.div_lt_iff_lt_mul (by norm_num), show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]
        convert hz using 2; omega)
      have h2 := (allB_iff _ _).1 h1 (z % 64) (Nat.mod_lt _ (by norm_num))
      rwa [Nat.div_add_mod] at h2
  have h1 := hr (enc zs) (hz ▸ enc_lt zs)
  unfold root at h1
  simp only [] at h1
  have hl : (y.take 9).length = 9 := by rw [List.length_take, hy]; omega
  have h2 := (allB_iff _ _).1 h1 (enc (y.take 9)) (by have := enc_lt (y.take 9); rwa [hl] at this)
  rw [tile_eq, ← hz, dec_enc] at h2
  rw [← hz]
  refine node_sound b (12 + f) (fun d hd => tabs_spec b hd) (fun d hd => zers_spec hd) _ _ f 9
    (enc (y.take 9)) le_rfl rfl (by have := enc_lt (y.take 9); rwa [hl] at this) h2 y hy ?_
  have := dec_enc (y.take 9); rw [hl] at this; exact this.symm

/-- **(4b)** for doubles followed by `h ≤ 18` phases. -/
lemma weighted_sound {lo n : ℕ} (H : weightedOK lo n = true) {h : ℕ} (h1 : lo ≤ h) (h2 : h < lo + n)
    {zs y : List Bool} (hz : zs.length = h) (hy : y.length = 18) :
    wcost true (Wf [true] zs) y ≤ 3650 * max 5 (Wf [true] (zs.take (h - 9))).length := by
  have := (allB_iff _ _).1 H (h - lo) (by omega)
  rw [Nat.add_sub_cancel' h1] at this
  have h3 := level_sound true (f := 6) this hz hy
  simp only [bound, ite_true, tile_eq] at h3
  subst hz
  rwa [← dec_take zs.length (zs.length - 9) _ (by omega), dec_enc] at h3

/-- **(4a)** for doubles followed by 18 phases. -/
lemma unweighted_sound {h : ℕ} (H : unweightedOK h = true) {zs y : List Bool} (hz : zs.length = h)
    (hy : y.length = 21) : wcost false (Wf [true] zs) y ≤ 5926 := by
  simpa [bound] using level_sound false (f := 9) H hz hy

/-! ### Every type -/

/-- A unary type becomes a double at its first phase bit equal to `true`. -/
lemma unary (z : List Bool) : Wf [false] z = [false] ∧ (∀ k, Wf [false] (z.take k) = [false]) ∨
    ∃ a zs, z = a ++ true :: zs ∧ a = List.replicate a.length false ∧ Wf [false] z = Wf [true] zs := by
  induction z with
  | nil => left; simp
  | cons t z ih =>
    cases t
    · have e : ∀ l : List Bool, Wf [false] (false :: l) = Wf [false] l := fun l => rfl
      rcases ih with ⟨h, h'⟩ | ⟨a, zs, rfl, ha, h⟩
      · refine Or.inl ⟨h, fun k => ?_⟩
        cases k with
        | zero => rfl
        | succ k => exact h' k
      · refine Or.inr ⟨false :: a, zs, rfl, ?_, h⟩
        rw [List.length_cons, List.replicate_succ, ← ha]
    · exact Or.inr ⟨[], z, rfl, rfl, rfl⟩

lemma Wf_zeros (n : ℕ) (l : List Bool) :
    Wf [false] (List.replicate n false ++ l) = Wf [false] l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append]; exact ih

/-- **Lemma 1, (4b), for every type** `(c, z ++ y)`: the 18-step tile word `W` of `(c, z)`, its left
edge having the 18 further phases `y`, satisfies `Σ_f m(f)³ V(f) ≤ 3650 · max(5, L₉(c, z))`. -/
theorem lemma1b (H : weightedOK 0 19 = true) (c : Bool) {z y : List Bool} (hz : z.length = 18)
    (hy : y.length = 18) :
    wcost true (W c z) y ≤ 3650 * max 5 (W c (z.take 9)).length := by
  cases c
  · rcases unary z with ⟨h, h'⟩ | ⟨a, zs, rfl, ha, h⟩
    · rw [W, W, h, h']
      have : wgt true (lb [false] y 0) < 128 := by
        rw [← wt_code true (d := 18) (by norm_num) (by simp [lb, Bf_length, hy])]; exact wt_lt _ _
      have h1 : wcost true [false] y = wgt true (lb [false] y 0) := by
        rw [wcost, cost, List.length_singleton, Finset.sum_range_one, Finset.range_one,
          Finset.filter_singleton, ite_eq_left rfl, Finset.card_singleton, one_pow, one_mul]
      rw [h1]
      refine this.le.trans (le_trans ?_ (Nat.mul_le_mul_left 3650 (le_max_left 5 _))); norm_num
    · rw [W, W, h]
      have hl : a.length + (1 + zs.length) = 18 := by simp at hz; omega
      refine (weighted_sound H (Nat.zero_le _) (by omega) rfl hy).trans ?_
      refine Nat.mul_le_mul_left _ ?_
      rcases Nat.lt_or_ge zs.length 9 with h9 | h9
      · rw [Nat.sub_eq_zero_of_le h9.le]; simp
      · have : (a ++ true :: zs).take 9 = List.replicate a.length false ++ true :: zs.take (zs.length - 9) := by
          rw [List.take_append, List.take_of_length_le (by omega),
            show 9 - a.length = (zs.length - 9) + 1 by omega, List.take_succ_cons]
          exact congrArg (· ++ _) ha
        rw [this, Wf_zeros]; exact le_rfl
  · have := weighted_sound H (Nat.zero_le 18) (by norm_num) hz hy
    exact this

/-- **Lemma 1, (4a), for every type**, with 21-bit labels: `Σ_f m(f)³ ≤ 5926`. The search needs only
doubles with 18 phases, because the tile of a unary type is a prefix of one of those. -/
theorem lemma1a (H : unweightedOK 18 = true) (c : Bool) {z y : List Bool} (hz : z.length = 18)
    (hy : y.length = 21) : wcost false (W c z) y ≤ 5926 := by
  have h2 := unweighted_sound H hz hy
  cases c
  · refine le_trans ?_ h2
    cases z with
    | nil => simp at hz
    | cons t ts =>
      have e : Wf [true] (t :: ts) = W false (t :: ts) ++ Wf [t] (Bf [t] ts) := by
        have : E t [true] = [t] ++ [t] := rfl
        rw [W, Wf_cons, Wf_cons, this, Wf_append]; rfl
      rw [e]; exact wcost_prefix _ _ _ _
  · exact h2

end Kol.EN
