import KolakoskiCore.FCThmB
import KolakoskiCore.MarkedRepCert

/-!
# Marked repetitions (published note `structure/marked-repetitions`)

The column of a cut `n` of `K` is `c(n) = (Pᵏ(n) mod 2)_k`; its first `J` entries are
`phs J n`. Everything here is for the Kolakoski word `K` itself (cuts `n : ℕ`).

* `cand n`: a finite list of words of length `n` that contains every factor of `K` of length
  `n` (`mem_cand`). It is built by closure: all words without a triple up to length 4, then the
  length-`n` infixes of the two expansions of the words of `cand (mfun n)`.
* `dies j w`: every colour path from `w` meets an odd expansion length within `j` steps.
* `search` (in `MarkedRepCert`): every word of `cand n`, `1 ≤ n ≤ 15`, dies within 17 steps
  (`decide +kernel`).
* `thm2b`: two cuts of `K` at distance `1 … 15` have columns that differ among the first 18
  entries; `thm2`: equal columns force distance `≥ 16` (hence `≥ 10`).
-/

namespace Kol
namespace MR

open List Kol.RO Kol.FC

/-! ### Eq. (1): letter sums of words without a triple -/

/-- `noTriple` passes to the tail. -/
lemma noTriple_tail {x : Bool} {w : List Bool} (h : noTriple (x :: w) = true) :
    noTriple w = true := by
  match w, h with
  | [], _ => rfl
  | [_], _ => rfl
  | y :: z :: t, h => simp only [noTriple, Bool.and_eq_true] at h; exact h.2

lemma count_ge (b : Bool) : ∀ (w : List Bool), noTriple w = true →
    w.length / 3 ≤ w.count b
  | [], _ => by simp
  | [_], _ => by simp
  | [_, _], _ => by simp
  | x :: y :: z :: t, h => by
    have h3 := noTriple_tail (noTriple_tail (noTriple_tail h))
    have ih := count_ge b t h3
    simp only [noTriple, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hxyz := h.1
    simp only [length_cons, count_cons]
    have : 1 ≤ (if x == b then 1 else 0) + (if y == b then 1 else 0) +
        (if z == b then 1 else 0) := by
      cases x <;> cases y <;> cases z <;> cases b <;> simp_all
    omega

/-- **Eq. (1).** A word of length `a` without a triple has `a + ⌊a/3⌋ ≤ S(w) ≤ 2a − ⌊a/3⌋`. -/
theorem eq1 (w : List Bool) (h : noTriple w = true) :
    w.length + w.length / 3 ≤ valsum w ∧ valsum w ≤ 2 * w.length - w.length / 3 := by
  have h1 := count_ge true w h
  have h2 := count_ge false w h
  have hs := count_tf w
  rw [valsum_eq]; omega

/-- Eq. (1), second form: `(4a − 2)/3 ≤ S(w) ≤ (5a + 2)/3`, over `ℚ`. -/
theorem eq1' (w : List Bool) (h : noTriple w = true) :
    (4 * (w.length : ℚ) - 2) / 3 ≤ valsum w ∧ (valsum w : ℚ) ≤ (5 * w.length + 2) / 3 := by
  obtain ⟨h1, h2⟩ := eq1 w h
  have d := Nat.div_add_mod w.length 3
  have m := Nat.mod_lt w.length (show 0 < 3 by norm_num)
  constructor
  · have : (w.length : ℚ) + (w.length / 3 : ℕ) ≤ valsum w := by exact_mod_cast h1
    have e : (3 : ℚ) * (w.length / 3 : ℕ) + (w.length % 3 : ℕ) = w.length := by exact_mod_cast d
    have : ((w.length % 3 : ℕ) : ℚ) ≤ 2 := by exact_mod_cast (show w.length % 3 ≤ 2 by omega)
    linarith
  · have h2' : valsum w + w.length / 3 ≤ 2 * w.length := by omega
    have : (valsum w : ℚ) + (w.length / 3 : ℕ) ≤ 2 * w.length := by exact_mod_cast h2'
    have e : (3 : ℚ) * (w.length / 3 : ℕ) + (w.length % 3 : ℕ) = w.length := by exact_mod_cast d
    have : ((w.length % 3 : ℕ) : ℚ) ≤ 2 := by exact_mod_cast (show w.length % 3 ≤ 2 by omega)
    linarith

/-! ### Columns, transport (2) and loops -/

/-- The first `J` entries of the column of cut `n`: `phs J n = (Pᵏ(n) mod 2)_{k<J}`. -/
abbrev col (J n : ℕ) : List Bool := phs J n

lemma col_get {J n i : ℕ} (hi : i < J) : (col J n)[i]? = some (P^[i] n).bodd := by
  simp [col, phs, hi]

/-- Columns agree on the first `J` entries iff the `J` parities agree. -/
lemma col_eq_iff (J m m' : ℕ) :
    col J m = col J m' ↔ ∀ i < J, (P^[i] m).bodd = (P^[i] m').bodd := by
  constructor
  · intro h i hi
    have := congrArg (fun l => l[i]?) h
    simp only [col_get hi] at this
    exact Option.some.inj this
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < J
    · rw [col_get hi, col_get hi, h i hi]
    · simp [col, phs, hi]

/-- **(2), for `K`.** `Eᵏ` of the factor `w = K[m, m')` with the colours of `col(m)` is the
factor `K[Pᵏm, Pᵏm')`, and `col(m')ₖ = col(m)ₖ + |Eᵏ(w)| (mod 2)`. -/
theorem transport_eq (J : ℕ) {m m' : ℕ} (h : m ≤ m') :
    Wf (seg m m') (col J m) = seg (P^[J] m) (P^[J] m') ∧
    ∀ i, (P^[i] m').bodd = ((P^[i] m).bodd ^^ (seg (P^[i] m) (P^[i] m')).length.bodd) := by
  refine ⟨Wf_seg J h, fun i => ?_⟩
  rw [length_seg, bodd_sub (P_iter_mono i h)]

/-- **Transport.** Two occurrences of the same word in `K` with equal column (first `J` entries)
at their left ends have equal columns at every cut. -/
theorem transport {J m m' w : ℕ} (hw : seg m (m + w) = seg m' (m' + w))
    (hc : col J m = col J m') {i : ℕ} (hi : i ≤ w) : col J (m + i) = col J (m' + i) := by
  have e1 : seg m (m + i) = seg m' (m' + i) := by
    rw [seg_window (le_refl m) (show m + i ≤ m + w by omega),
      seg_window (le_refl m') (show m' + i ≤ m' + w by omega), hw]
    simp
  show phs J (m + i) = phs J (m' + i)
  rw [← Bf_seg J (show m ≤ m + i by omega), ← Bf_seg J (show m' ≤ m' + i by omega)]
  simp only [col] at hc
  rw [e1, hc]

/-- **Loops.** Cuts `m ≤ m'` have columns equal on the first `J` entries iff
`|Eᵏ(K[m,m'))| = Pᵏm' − Pᵏm` is even for every `k < J`. -/
theorem loop_iff (J : ℕ) {m m' : ℕ} (h : m ≤ m') :
    col J m = col J m' ↔ ∀ i < J, (seg (P^[i] m) (P^[i] m')).length % 2 = 0 := by
  rw [col_eq_iff]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  have e := bodd_sub (P_iter_mono i h)
  have key : ∀ n : ℕ, n % 2 = 0 ↔ n.bodd = false := by
    intro n; rw [Nat.mod_two_of_bodd]; cases n.bodd <;> simp
  rw [length_seg, key]
  generalize (P^[i] m' - P^[i] m).bodd = C at e ⊢
  generalize (P^[i] m).bodd = A at e ⊢
  generalize (P^[i] m').bodd = B at e ⊢
  cases A <;> cases B <;> cases C <;> simp at e ⊢

/-! ### The closure lists `cand n` -/

/-- All words of length `n`. -/
def allW : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allW n).flatMap fun w => [false :: w, true :: w]

lemma mem_allW : ∀ (w : List Bool), w ∈ allW w.length
  | [] => by simp [allW]
  | x :: w => by
    simp only [allW, length_cons, mem_flatMap, mem_cons, List.cons.injEq, not_mem_nil,
      or_false]
    exact ⟨w, mem_allW w, by cases x <;> simp⟩

/-- The length-`n` infixes of `e`. -/
def infixes (n : ℕ) (e : List Bool) : List (List Bool) :=
  (List.range (e.length + 1 - n)).map fun i => (e.drop i).take n

/-- The source length: every factor of `K` of length `n ≥ 5` lies inside the expansion of a
factor of length `mfun n`. -/
def mfun (n : ℕ) : ℕ := n - (n - 1) / 4

/-- Base of the closure: every word of length `≤ 4` without a triple is listed. -/
theorem cand_base : (List.range 5).all (fun n =>
    (allW n).all (fun w => !noTriple w || (cand n).contains w)) = true := by
  decide +kernel

/-- Closure step: for `5 ≤ n ≤ 15`, every length-`n` infix of either expansion of a word of
`cand (mfun n)` is listed in `cand n`. -/
theorem cand_step : (List.range 11).all (fun i => (cand (mfun (i + 5))).all (fun v =>
    (infixes (i + 5) (E false v)).all (fun u => (cand (i + 5)).contains u) &&
    (infixes (i + 5) (E true v)).all (fun u => (cand (i + 5)).contains u))) = true := by
  decide +kernel

/-! ### Every factor of `K` is in `cand` -/

theorem mem_cand : ∀ n, n ≤ 15 → ∀ a, seg a (a + n) ∈ cand n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a
    rcases Nat.lt_or_ge n 5 with h4 | h4
    · have hb := cand_base
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_iff_mem] at hb
      have hw := mem_allW (seg a (a + n))
      rw [length_seg, show a + n - a = n by omega] at hw
      rcases hb n h4 _ hw with h | h
      · rw [noTriple_seg n a] at h; exact absurd h (by decide)
      · exact h
    · obtain ⟨c, hc1, hc2⟩ := exists_run a
      set m := mfun n with hm
      have hmn : m < n := by rw [hm]; unfold mfun; omega
      have hv := ih m hmn (by omega) c
      have g := run_grow (c + 1) (m - 1)
      have hm1 : n ≤ (m - 1) + (m - 1) / 3 + 1 := by rw [hm]; unfold mfun; omega
      have e1 : c + 1 + (m - 1) = c + m := by rw [hm]; unfold mfun; omega
      rw [e1] at g
      have hq : a + n ≤ P (c + m) := by omega
      have hE := E_seg (show c ≤ c + m by omega)
      have key : seg a (a + n) ∈ infixes n (E c.bodd (seg c (c + m))) := by
        rw [hE, infixes, List.mem_map]
        refine ⟨a - P c, ?_, ?_⟩
        · rw [List.mem_range, length_seg]; omega
        · rw [seg_window hc1 hq]
      have hs := cand_step
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true,
        List.contains_iff_mem] at hs
      have hs' := hs (n - 5) (by omega) _ (by rw [show n - 5 + 5 = n by omega]; exact hv)
      rw [show n - 5 + 5 = n by omega] at hs'
      cases hb : c.bodd
      · rw [hb] at key; exact hs'.1 _ key
      · rw [hb] at key; exact hs'.2 _ key

/-! ### The colour-path search (Theorem 2(b)) -/

lemma Er_eq : ∀ (w : List Bool) (b : Bool), Er w b = E b w
  | [], _ => rfl
  | x :: w, b => by
    show (if x then b :: b :: Er w (!b) else b :: Er w (!b)) = _
    rw [Er_eq w (!b)]; cases x <;> rfl

lemma par_eq : ∀ (w : List Bool), par w = (w.length % 2 == 1)
  | [] => rfl
  | x :: w => by
    show (!par w) = _
    rw [par_eq w, List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one w.length with h | h <;> simp [h, Nat.add_mod]

/-- `dies j w`: along every colour path, some expansion `Eⁱ(w)`, `i ≤ j`, has odd length. -/
abbrev dies (j : ℕ) (w : List Bool) : Bool := diesR j w

lemma dies_zero (w : List Bool) : dies 0 w = (w.length % 2 == 1) := par_eq w

lemma dies_succ (j : ℕ) (w : List Bool) :
    dies (j + 1) w = (w.length % 2 == 1 || (dies j (E false w) && dies j (E true w))) := by
  show (par w || (diesR j (Er w false) && diesR j (Er w true))) = _
  rw [par_eq, Er_eq, Er_eq]

lemma bodd_ne_of_odd {x y : ℕ} (h : x ≤ y) (ho : (y - x) % 2 = 1) : x.bodd ≠ y.bodd := by
  have e := bodd_sub h
  have : (y - x).bodd = true := by
    have := Nat.mod_two_of_bodd (y - x)
    cases hb : (y - x).bodd <;> simp_all
  rw [this] at e
  intro h'; rw [← h'] at e; cases x.bodd <;> simp at e

/-- Soundness of `dies` on factors of `K`: the colour path of `K` is `(Pⁱ x mod 2)ᵢ`. -/
theorem dies_sound : ∀ (j x y : ℕ), x ≤ y → dies j (seg x y) = true →
    ∃ i ≤ j, (P^[i] x).bodd ≠ (P^[i] y).bodd := by
  intro j
  induction j with
  | zero =>
    intro x y h hd
    rw [dies_zero, length_seg, beq_iff_eq] at hd
    exact ⟨0, le_rfl, bodd_ne_of_odd h hd⟩
  | succ j ih =>
    intro x y h hd
    rw [dies_succ] at hd
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hd
    rcases hd with hd | ⟨h1, h2⟩
    · rw [length_seg] at hd
      exact ⟨0, Nat.zero_le _, bodd_ne_of_odd h hd⟩
    · have hE : dies j (seg (P x) (P y)) = true := by
        rw [← E_seg h]; cases x.bodd
        · exact h1
        · exact h2
      obtain ⟨i, hi, hne⟩ := ih (P x) (P y) (P_mono h) hE
      exact ⟨i + 1, by omega, by simpa [Function.iterate_succ_apply] using hne⟩

/-- **Theorem 2(b), for `K`.** If `1 ≤ m' − m ≤ 15`, the columns of `m` and `m'` differ among
their first 18 entries. -/
theorem thm2b {m m' : ℕ} (h1 : m < m') (h2 : m' ≤ m + 15) : col 18 m ≠ col 18 m' := by
  intro hc
  rw [col_eq_iff] at hc
  have hs := search (n := m' - m) (by omega) (by omega)
  rw [List.all_eq_true] at hs
  have hm := mem_cand (m' - m) (by omega) m
  rw [show m + (m' - m) = m' by omega] at hm
  obtain ⟨i, hi, hne⟩ := dies_sound 17 m m' h1.le (hs _ hm)
  exact hne (hc i (by omega))

/-- Full columns: `col(m) = col(m')` means `Pⁱm ≡ Pⁱm' (mod 2)` for every `i`. -/
def ceq (m m' : ℕ) : Prop := ∀ i, (P^[i] m).bodd = (P^[i] m').bodd

lemma ceq_col {m m' : ℕ} (h : ceq m m') (J : ℕ) : col J m = col J m' :=
  (col_eq_iff J m m').2 fun i _ => h i

/-- **Theorem 2, for `K`.** Two distinct cuts of `K` with equal columns are at least 16 apart
(computer-assisted, part (b)); in particular at least 10 apart (part (a)). Every ∞-regular
factor of `K` has length at least 16. -/
theorem thm2 {m m' : ℕ} (h : m < m') (hc : ceq m m') : m + 16 ≤ m' := by
  by_contra h'
  exact thm2b h (by omega) (ceq_col hc 18)

theorem thm2a {m m' : ℕ} (h : m < m') (hc : ceq m m') : m + 10 ≤ m' := by
  have := thm2 h hc; omega

/-- **17-regular factors.** If the columns of `m < m'` agree on their first 18 entries
(the factor is 17-regular), then `m' − m ≥ 16`. -/
theorem thm2_reg {m m' : ℕ} (h : m < m') (hc : col 18 m = col 18 m') : m + 16 ≤ m' := by
  by_contra h'
  exact thm2b h (by omega) hc


/-! ### Theorem 3: marked repeats, by decoding (§5) -/

lemma E_inj : ∀ (b : Bool) (u v : List Bool), E b u = E b v → u = v
  | _, [], [] => fun _ => rfl
  | b, [], y :: v => by
    intro h; cases y <;> simp [E, val] at h
  | b, x :: u, [] => by
    intro h; cases x <;> simp [E, val] at h
  | b, x :: u, y :: v => by
    intro h
    have key : ∀ (c : Bool) (u : List Bool), E c u = [] ∨ ∃ t, E c u = c :: t := by
      intro c u; cases u with
      | nil => left; rfl
      | cons z u => right; cases z <;> simp [E, val]
    cases x <;> cases y <;> simp only [E, val, Bool.false_eq_true, if_false, if_true,
      List.replicate, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    · rw [E_inj _ u v h]
    · rcases key (!b) u with h1 | ⟨t, h1⟩ <;> rw [h1] at h <;> simp at h
    · rcases key (!b) v with h1 | ⟨t, h1⟩ <;> rw [h1] at h <;> simp at h
    · rw [E_inj _ u v h]

lemma seg_sub {s s' w a l : ℕ} (h : seg s (s + w) = seg s' (s' + w)) (ha : s ≤ a)
    (hl : a + l ≤ s + w) : seg a (a + l) = seg (a - s + s') (a - s + s' + l) := by
  rw [seg_window ha hl, seg_window (show s' ≤ a - s + s' by omega)
    (show a - s + s' + l ≤ s' + w by omega), h, show a - s + s' - s' = a - s by omega]

lemma letters_eq {s s' w : ℕ} (h : seg s (s + w) = seg s' (s' + w)) {i : ℕ} (hi : i < w) :
    k (s + i) = k (s' + i) := by
  have e := seg_sub h (show s ≤ s + i by omega) (show s + i + 1 ≤ s + w by omega)
  rw [show s + i - s + s' = s' + i by omega, seg_single, seg_single] at e
  simpa using e

lemma ceq_transport {m m' w : ℕ} (hw : seg m (m + w) = seg m' (m' + w)) (hc : ceq m m')
    {i : ℕ} (hi : i ≤ w) : ceq (m + i) (m' + i) := by
  intro r
  have := transport (J := r + 1) hw (ceq_col hc _) hi
  rw [col_eq_iff] at this
  exact this r (by omega)

lemma ceq_of_P {c d : ℕ} (h0 : c.bodd = d.bodd) (h : ceq (P c) (P d)) : ceq c d := by
  intro i
  cases i with
  | zero => exact h0
  | succ i => simpa [Function.iterate_succ_apply] using h i

/-- Left trim: if the first two letters agree, `s` is a run start; otherwise `s + 1` is. -/
lemma bd_left (s : ℕ) : bd (s + if k s = k (s + 1) then 0 else 1) := by
  by_cases e : k s = k (s + 1)
  · rw [if_pos e, Nat.add_zero]
    rcases Nat.eq_zero_or_pos s with h | h
    · exact ⟨0, by rw [h, P_zero]⟩
    · rw [bd_iff h]; intro h'
      have := no3 (s - 1) (by rw [show s - 1 + 1 = s by omega]; exact h')
      rw [show s - 1 + 2 = s + 1 by omega, show s - 1 + 1 = s by omega] at this
      exact this e.symm
  · rw [if_neg e, bd_iff (by omega)]; simpa using e

/-- Right trim: if the last two letters agree, `s + w` is a run start; otherwise `s + w − 1`. -/
lemma bd_right (s w : ℕ) (hw : 2 ≤ w) :
    bd (s + w - if k (s + w - 2) = k (s + w - 1) then 0 else 1) := by
  by_cases e : k (s + w - 2) = k (s + w - 1)
  · rw [if_pos e, Nat.sub_zero, bd_iff (by omega)]; intro h'
    have := no3 (s + w - 2) (by rw [show s + w - 2 + 1 = s + w - 1 by omega]; exact e)
    rw [show s + w - 2 + 2 = s + w by omega, show s + w - 2 + 1 = s + w - 1 by omega] at this
    exact this h'.symm
  · rw [if_neg e, bd_iff (by omega)]
    rw [show s + w - 1 - 1 = s + w - 2 by omega]; exact e

/-- **One decoding step (§5.1).** A word of length `f ≥ 2` occurring marked equal at cuts `x`
and `y` decodes to a shorter word occurring marked equal at cuts `c` and `d` of the derivative:
the trimmed word `K[x + tL, x + f − tR)` is `E(K[c, c'))`, and likewise at `y`. -/
lemma decode_step {x y f : ℕ} (hf : 2 ≤ f) (hw : seg x (x + f) = seg y (y + f))
    (hc : ceq x y) : ∃ c c' d tL tR : ℕ, tL ≤ 1 ∧ tR ≤ 1 ∧ P c = x + tL ∧ P c' = x + f - tR ∧
      P d = y + tL ∧ P (d + (c' - c)) = y + f - tR ∧ c ≤ c' ∧
      seg c c' = seg d (d + (c' - c)) ∧ ceq c d ∧ c' - c < f := by
  set tL := if k x = k (x + 1) then 0 else 1 with htL
  set tR := if k (x + f - 2) = k (x + f - 1) then 0 else 1 with htR
  have tL1 : tL ≤ 1 := by rw [htL]; split_ifs <;> omega
  have tR1 : tR ≤ 1 := by rw [htR]; split_ifs <;> omega
  have l0 := letters_eq hw (show 0 < f by omega)
  have l1 := letters_eq hw (show 1 < f by omega)
  have r2 := letters_eq hw (show f - 2 < f by omega)
  have r1 := letters_eq hw (show f - 1 < f by omega)
  have tL' : tL = if k y = k (y + 1) then 0 else 1 := by
    rw [htL, ← l1]; simp only [Nat.add_zero] at l0; rw [← l0]
  have tR' : tR = if k (y + f - 2) = k (y + f - 1) then 0 else 1 := by
    rw [htR, show y + f - 2 = y + (f - 2) by omega,
      show y + f - 1 = y + (f - 1) by omega, ← r2, ← r1,
      show x + (f - 2) = x + f - 2 by omega, show x + (f - 1) = x + f - 1 by omega]
  obtain ⟨c, hc1⟩ := bd_left x
  obtain ⟨c', hc2⟩ := bd_right x f hf
  obtain ⟨d, hd1⟩ := bd_left y
  obtain ⟨d', hd2⟩ := bd_right y f hf
  rw [← htL] at hc1; rw [← htR] at hc2; rw [← tL'] at hd1; rw [← tR'] at hd2
  have hcc : c ≤ c' := P_le_iff.mp (by omega)
  have hdd : d ≤ d' := P_le_iff.mp (by omega)
  have hseg : seg (x + tL) (x + f - tR) = seg (y + tL) (y + f - tR) := by
    have := seg_sub hw (show x ≤ x + tL by omega)
      (show x + tL + (x + f - tR - (x + tL)) ≤ x + f by omega)
    rwa [show x + tL + (x + f - tR - (x + tL)) = x + f - tR by omega,
      show x + tL - x + y = y + tL by omega,
      show y + tL + (x + f - tR - (x + tL)) = y + f - tR by omega] at this
  have hcol : c.bodd = d.bodd := by
    rw [← k_P, ← k_P, hc1, hd1]
    exact letters_eq hw (show tL < f by omega)
  have hE : seg c c' = seg d d' := by
    apply E_inj c.bodd
    rw [E_seg hcc, hcol, E_seg hdd, hc1, hc2, hd1, hd2, hseg]
  have hlen : c' - c = d' - d := by
    have := congrArg List.length hE; rwa [length_seg, length_seg] at this
  have hc' : ceq c d := by
    apply ceq_of_P hcol
    rw [hc1, hd1]
    exact ceq_transport hw hc (show tL ≤ f by omega)
  have g1 := run_grow c (c' - c)
  rw [show c + (c' - c) = c' by omega] at g1
  have hlt : c' - c < f := by
    by_contra hge
    have hw2' : f = 2 ∧ tL = 0 ∧ tR = 0 := by omega
    obtain ⟨rfl, htl0, htr0⟩ := hw2'
    have e : k x = k (x + 1) := by
      by_contra hne; rw [htL, if_neg hne] at htl0; omega
    have q1 := P_lt_succ c
    have q2 := P_lt_succ (c + 1)
    have hc'' : c' = c + 2 := by omega
    rw [hc''] at hc2
    have : P (c + 1) = x + 1 := by
      rw [show c + 1 + 1 = c + 2 by omega] at q2; omega
    have := (bd_iff (show 1 ≤ x + 1 by omega)).mp ⟨c + 1, this⟩
    exact this (by simpa using e)
  refine ⟨c, c', d, tL, tR, tL1, tR1, hc1, hc2, hd1, ?_, hcc, ?_, hc', hlt⟩
  · rw [hlen, Nat.add_sub_cancel' hdd, hd2]
  · rw [hlen, Nat.add_sub_cancel' hdd, hE]

/-- **Theorem 3 (3), for `K`, with a general spacing bound `δ`.** If a word of length `w`
occurs marked equal at cuts `s` and `s + D` (`D > 0`), then for some `j` and final length
`L ≤ 1`: `g − 8 ≥ (δ − 8 − L)(4/3)ʲ` and `w + 4 ≤ (4 + L)(5/3)ʲ`, where `g = D − w`. -/
theorem thm3_gen (δ : ℕ) (hδ : ∀ m m', m < m' → ceq m m' → m + δ ≤ m') (hδ9 : 9 ≤ δ) :
    ∀ w s D, 0 < D → seg s (s + w) = seg (s + D) (s + D + w) → ceq s (s + D) →
    ∃ j L : ℕ, L ≤ 1 ∧ ((δ : ℝ) - 8 - L) * (4 / 3) ^ j ≤ (D : ℝ) - w - 8 ∧
      (w : ℝ) + 4 ≤ (4 + L) * (5 / 3) ^ j := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro s D hD hw hc
  rcases Nat.lt_or_ge w 2 with hw2 | hw2
  · have := hδ s (s + D) (by omega) hc
    refine ⟨0, w, by omega, ?_, ?_⟩
    · have : (δ : ℝ) ≤ D := by exact_mod_cast (show δ ≤ D by omega)
      simp; linarith
    · simp; linarith
  obtain ⟨c, c', d, tL, tR, tL1, tR1, hc1, hc2, hd1, hd2, hcc, hE, hcd', hlt⟩ :=
    decode_step hw2 hw hc
  have hcd : c < d := P_lt_iff.mp (by omega)
  set w' := c' - c with hw'
  set D' := d - c with hD'
  have hw'' : seg c (c + w') = seg (c + D') (c + D' + w') := by
    rw [show c + w' = c' by omega, show c + D' = d by omega]; exact hE
  have hc' : ceq c (c + D') := by rw [show c + D' = d by omega]; exact hcd'
  obtain ⟨j, L, hL, h1, h2⟩ := ih w' hlt c D' (by omega) hw'' hc'
  refine ⟨j + 1, L, hL, ?_, ?_⟩
  · -- the gap
    have hpos : (0 : ℝ) ≤ ((δ : ℝ) - 8 - L) * (4 / 3) ^ j := by
      apply mul_nonneg _ (by positivity)
      have : (L : ℝ) ≤ 1 := by exact_mod_cast hL
      have : (9 : ℝ) ≤ δ := by exact_mod_cast hδ9
      linarith
    have hge8 : (8 : ℝ) ≤ (D' : ℝ) - w' := by linarith
    have e1 : (D' : ℝ) = d - c := by rw [hD']; push_cast [hcd.le]; ring
    have e2 : (w' : ℝ) = c' - c := by rw [hw']; push_cast [hcc]; ring
    have hdc : c' + 8 ≤ d := by
      have : (c' : ℝ) + 8 ≤ d := by linarith
      exact_mod_cast this
    have g2 := run_grow c' (d - c')
    rw [show c' + (d - c') = d by omega] at g2
    have hgap : (d - c') + (d - c') / 3 + (s + w - tR) ≤ s + tL + D := by omega
    have hdiv := Nat.div_add_mod (d - c') 3
    have hmod := Nat.mod_lt (d - c') (show 0 < 3 by norm_num)
    have r1 : (((d - c') : ℕ) : ℝ) + (((d - c') / 3 : ℕ) : ℝ) + ((s + w - tR : ℕ) : ℝ) ≤
        ((s + tL + D : ℕ) : ℝ) := by exact_mod_cast hgap
    have r2 : (3 : ℝ) * (((d - c') / 3 : ℕ) : ℝ) + (((d - c') % 3 : ℕ) : ℝ) =
        ((d - c' : ℕ) : ℝ) := by exact_mod_cast hdiv
    have r3 : (((d - c') % 3 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast (show (d - c') % 3 ≤ 2 by omega)
    have r4 : ((d - c' : ℕ) : ℝ) = (D' : ℝ) - w' := by
      rw [e1, e2]; push_cast [hdc.trans' (by omega : c' ≤ c' + 8)]; ring
    have r5 : ((s + w - tR : ℕ) : ℝ) = s + w - tR := by push_cast [show tR ≤ s + w by omega]; ring
    have r6 : (tL : ℝ) + tR ≤ 2 := by exact_mod_cast (show tL + tR ≤ 2 by omega)
    push_cast at r1
    rw [pow_succ]
    nlinarith
  · -- the length
    have g3 := run_sum c w'
    rw [show c + w' = c' by omega] at g3
    have hwl : w + w' / 3 ≤ 2 + 2 * w' := by omega
    have hdiv := Nat.div_add_mod w' 3
    have hmod := Nat.mod_lt w' (show 0 < 3 by norm_num)
    have r1 : (w : ℝ) + ((w' / 3 : ℕ) : ℝ) ≤ 2 + 2 * w' := by exact_mod_cast hwl
    have r2 : (3 : ℝ) * ((w' / 3 : ℕ) : ℝ) + ((w' % 3 : ℕ) : ℝ) = w' := by exact_mod_cast hdiv
    have r3 : ((w' % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show w' % 3 ≤ 2 by omega)
    rw [pow_succ]
    nlinarith


/-- **Theorem 3 (3), for `K`, δ = 16 (computer-assisted, via Theorem 2(b)).** If a word of
length `w` occurs marked equal at cuts `s` and `s + D`, `D > 0`, then for some `j` and final
length `L ≤ 1`: `g − 8 ≥ (8 − L)(4/3)ʲ` and `w + 4 ≤ (4 + L)(5/3)ʲ`, `g = D − w`. -/
theorem thm3 {w s D : ℕ} (hD : 0 < D) (hw : seg s (s + w) = seg (s + D) (s + D + w))
    (hc : ceq s (s + D)) :
    ∃ j L : ℕ, L ≤ 1 ∧ (8 - (L : ℝ)) * (4 / 3) ^ j ≤ (D : ℝ) - w - 8 ∧
      (w : ℝ) + 4 ≤ (4 + L) * (5 / 3) ^ j := by
  obtain ⟨j, L, hL, h1, h2⟩ := thm3_gen 16 (fun m m' h hc => thm2 h hc) (by norm_num) w s D hD hw hc
  exact ⟨j, L, hL, by push_cast at h1; linarith, h2⟩

/-- The least gap: `g = D − w ≥ 15`. -/
theorem thm3_gap {w s D : ℕ} (hD : 0 < D) (hw : seg s (s + w) = seg (s + D) (s + D + w))
    (hc : ceq s (s + D)) : w + 15 ≤ D := by
  obtain ⟨j, L, hL, h1, -⟩ := thm3 hD hw hc
  have : (L : ℝ) ≤ 1 := by exact_mod_cast hL
  have : (1 : ℝ) ≤ (4 / 3) ^ j := one_le_pow₀ (by norm_num)
  have : (7 : ℝ) ≤ D - w - 8 := by nlinarith
  have : (w : ℝ) + 15 ≤ D := by linarith
  exact_mod_cast this

/-- `γ = log(5/3)/log(4/3) ≈ 1.7757`. -/
noncomputable def γ : ℝ := Real.log (5 / 3) / Real.log (4 / 3)

lemma pow_gamma (j : ℕ) : ((4 / 3 : ℝ) ^ j) ^ γ = (5 / 3 : ℝ) ^ j := by
  have hl : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, γ]
  have : (j : ℝ) * Real.log (4 / 3) * (Real.log (5 / 3) / Real.log (4 / 3)) =
      Real.log ((5 / 3 : ℝ) ^ j) := by
    rw [Real.log_pow]; field_simp
  rw [this, Real.exp_log (by positivity)]

/-- **Theorem 3 (3), third bound, δ = 16.** `w ≤ 5((g − 8)/7)^γ − 4`. -/
theorem thm3_third {w s D : ℕ} (hD : 0 < D) (hw : seg s (s + w) = seg (s + D) (s + D + w))
    (hc : ceq s (s + D)) : (w : ℝ) ≤ 5 * (((D : ℝ) - w - 8) / 7) ^ γ - 4 := by
  obtain ⟨j, L, hL, h1, h2⟩ := thm3 hD hw hc
  have hL' : (L : ℝ) ≤ 1 := by exact_mod_cast hL
  have hx : (0 : ℝ) ≤ (4 / 3) ^ j := by positivity
  have hle : (4 / 3 : ℝ) ^ j ≤ ((D : ℝ) - w - 8) / 7 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hγ : 0 ≤ γ := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have := Real.rpow_le_rpow hx hle hγ
  rw [pow_gamma] at this
  have h5 : (0 : ℝ) ≤ (5 / 3) ^ j := by positivity
  nlinarith

/-- **Theorem 3 (3), third bound, hand column (and the abstract's form).**
`w ≤ 5(g − 8)^γ − 4`; weaker than `thm3_third`. -/
theorem thm3_hand {w s D : ℕ} (hD : 0 < D) (hw : seg s (s + w) = seg (s + D) (s + D + w))
    (hc : ceq s (s + D)) : (w : ℝ) ≤ 5 * ((D : ℝ) - w - 8) ^ γ - 4 := by
  have h1 := thm3_third hD hw hc
  have hg := thm3_gap hD hw hc
  have hg' : (7 : ℝ) ≤ (D : ℝ) - w - 8 := by
    have : ((w + 15 : ℕ) : ℝ) ≤ D := by exact_mod_cast hg
    push_cast at this; linarith
  have hγ : 0 ≤ γ := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have := Real.rpow_le_rpow (show (0 : ℝ) ≤ ((D : ℝ) - w - 8) / 7 by positivity)
    (show ((D : ℝ) - w - 8) / 7 ≤ (D : ℝ) - w - 8 by linarith) hγ
  linarith

/-- **Theorem 1, for `K` (no marked square).** No nonempty `u` with `uu` at cuts
`m, m + p, m + 2p` and `col(m) = col(m + p)`. -/
theorem thm1 {m p : ℕ} (hp : 0 < p) (hw : seg m (m + p) = seg (m + p) (m + p + p)) :
    ¬ ceq m (m + p) := fun hc => by
  have := thm3_gap hp hw hc; omega

/-- **Theorem 1, consequence.** Two marked equal occurrences of a word of length `w` at distinct
cuts at distance `d` have `d > w` (indeed `d ≥ w + 15`). -/
theorem thm1_far {m d w : ℕ} (hd : 0 < d) (hw : seg m (m + w) = seg (m + d) (m + d + w))
    (hc : ceq m (m + d)) : w < d := by
  have := thm3_gap hd hw hc; omega


/-! ### Theorem 4: no near-containment (§6) -/

lemma ceq_symm {m m' : ℕ} (h : ceq m m') : ceq m' m := fun i => (h i).symm

lemma ceq_trans {a b c : ℕ} (h1 : ceq a b) (h2 : ceq b c) : ceq a c := fun i => (h1 i).trans (h2 i)

/-- Parities of expansion lengths of short words: two distinct words of equal length `l ≤ 2`,
expanded with the same colours, differ in the parity of `|Eⁱ|` for some `i ≤ 2`. -/
theorem short_cert : (List.range 3).all (fun l => (allW l).all (fun U => (allW l).all (fun V =>
    (allW 2).all (fun cs => U == V || (List.range 3).any (fun i =>
      (Wf U (cs.take i)).length % 2 != (Wf V (cs.take i)).length % 2))))) = true := by
  decide +kernel

lemma len_Wf {m l : ℕ} (i : ℕ) :
    (Wf (seg m (m + l)) (phs i m)).length = P^[i] (m + l) - P^[i] m := by
  rw [Wf_seg i (by omega), length_seg]

/-- **Lemma 6.1 (ii), for `K`.** Parallel words of equal length `l ≤ 2` are equal. -/
lemma parallel_short {u v l : ℕ} (hl : l ≤ 2) (h0 : ceq u v) (h1 : ceq (u + l) (v + l)) :
    seg u (u + l) = seg v (v + l) := by
  by_contra hne
  have hc := short_cert
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    bne_iff_ne, ne_eq] at hc
  have hu := mem_allW (seg u (u + l))
  have hv := mem_allW (seg v (v + l))
  rw [length_seg, show u + l - u = l by omega] at hu
  rw [length_seg, show v + l - v = l by omega] at hv
  have hcs := mem_allW (phs 2 u)
  rw [length_phs] at hcs
  rcases hc l (by omega) _ hu _ hv _ hcs with h | ⟨i, hi, hne'⟩
  · exact hne h
  · apply hne'
    have hpu : phs 2 u = phs 2 v := ceq_col h0 2
    have eU : (Wf (seg u (u + l)) (take i (phs 2 u))).length = P^[i] (u + l) - P^[i] u := by
      rw [take_phs (by omega), len_Wf]
    have eV : (Wf (seg v (v + l)) (take i (phs 2 u))).length = P^[i] (v + l) - P^[i] v := by
      rw [hpu, take_phs (by omega), len_Wf]
    rw [eU, eV]
    have e1 := bodd_sub (P_iter_mono i (show u ≤ u + l by omega))
    have e2 := bodd_sub (P_iter_mono i (show v ≤ v + l by omega))
    rw [h0 i, h1 i] at e1
    apply mod_of_bodd
    revert e1 e2
    generalize (P^[i] v).bodd = A
    generalize (P^[i] (v + l)).bodd = B
    cases A <;> cases B <;> cases (P^[i] (u + l) - P^[i] u).bodd <;>
      cases (P^[i] (v + l) - P^[i] v).bodd <;> simp

lemma iter_grow (i : ℕ) {a b : ℕ} (h : a ≤ b) : b - a ≤ P^[i] b - P^[i] a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hm := P_iter_mono i h
    have := run_grow (P^[i] a) (P^[i] b - P^[i] a)
    rw [show P^[i] a + (P^[i] b - P^[i] a) = P^[i] b by omega] at this
    omega

lemma iter_six {a h : ℕ} (hh : 5 ≤ h) (i : ℕ) : 6 ≤ P^[i + 1] (a + h) - P^[i + 1] a := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  have h1 := iter_grow i (show a ≤ a + h by omega)
  have hm := P_iter_mono i (show a ≤ a + h by omega)
  have := run_grow (P^[i] a) (P^[i] (a + h) - P^[i] a)
  rw [show P^[i] a + (P^[i] (a + h) - P^[i] a) = P^[i] (a + h) by omega] at this
  omega

/-- **Theorem 4, for `K` (no near-containment).** Let `U = K[u, u+h)` and `V = K[v, v+h)`,
`h ≥ 5`, be distinct parallel marked words (`col u = col v`, `col (u+h) = col (v+h)`). After
`d` expansions, `EᵈU = K[Pᵈu, Pᵈ(u+h))`. A marked match `F = K[x, x+f) = K[y, y+f)`
(`f > 0`, `col x = col y`) inside `EᵈU` and `EᵈV` never leaves at most two letters of `EᵈU`
uncovered at each end. -/
theorem thm4 {u v h : ℕ} (hh : 5 ≤ h) (hUV : seg u (u + h) ≠ seg v (v + h)) (hl : ceq u v)
    (hr : ceq (u + h) (v + h)) :
    ∀ (d x y f : ℕ), 0 < f → seg x (x + f) = seg y (y + f) → ceq x y →
      P^[d] u ≤ x → x + f ≤ P^[d] (u + h) → P^[d] v ≤ y → y + f ≤ P^[d] (v + h) →
      ¬ (x - P^[d] u ≤ 2 ∧ P^[d] (u + h) - (x + f) ≤ 2) := by
  intro d
  induction d with
  | zero =>
    intro x y f hf hm hxy hx1 hx2 hy1 hy2 ⟨ha, hb⟩
    simp only [Function.iterate_zero, id] at *
    have hxy' := ceq_transport hm hxy (le_refl f)
    -- parities of the margins
    have p1 := bodd_sub hx1
    have p2 := bodd_sub hy1
    have p3 := bodd_sub hx2
    have p4 := bodd_sub hy2
    rw [show u.bodd = v.bodd from hl 0, show x.bodd = y.bodd from hxy 0] at p1
    rw [show (x + f).bodd = (y + f).bodd from hxy' 0,
      show (u + h).bodd = (v + h).bodd from hr 0] at p3
    have hpa : (x - u) % 2 = (y - v) % 2 := by
      apply mod_of_bodd; revert p1 p2
      cases (x - u).bodd <;> cases (y - v).bodd <;> cases v.bodd <;> cases y.bodd <;> simp
    have hpb : (u + h - (x + f)) % 2 = (v + h - (y + f)) % 2 := by
      apply mod_of_bodd; revert p3 p4
      cases (u + h - (x + f)).bodd <;> cases (v + h - (y + f)).bodd <;> cases (y + f).bodd <;>
        cases (v + h).bodd <;> simp
    rcases Nat.lt_trichotomy (x - u) (y - v) with hlt | heq | hgt
    · -- the right margins are 2 and 0
      have e : x + f + 2 = u + h := by omega
      have e' : y + f = v + h := by omega
      rw [e'] at hxy'
      have := thm2 (show x + f < u + h by omega) (ceq_trans hxy' (ceq_symm hr))
      omega
    · apply hUV
      have hA := parallel_short (show x - u ≤ 2 by omega) hl
        (by rw [show u + (x - u) = x by omega, show v + (x - u) = y by omega]; exact hxy)
      have hB := parallel_short (show u + h - (x + f) ≤ 2 by omega) hxy'
        (by rw [show x + f + (u + h - (x + f)) = u + h by omega,
          show y + f + (u + h - (x + f)) = v + h by omega]; exact hr)
      rw [show u + (x - u) = x by omega, show v + (x - u) = y by omega] at hA
      rw [show x + f + (u + h - (x + f)) = u + h by omega,
        show y + f + (u + h - (x + f)) = v + h by omega] at hB
      rw [← seg_append (show u ≤ x by omega) (show x ≤ u + h by omega),
        ← seg_append (show x ≤ x + f by omega) (show x + f ≤ u + h by omega),
        ← seg_append (show v ≤ y by omega) (show y ≤ v + h by omega),
        ← seg_append (show y ≤ y + f by omega) (show y + f ≤ v + h by omega), hA, hB, hm]
    · -- the left margins are 2 and 0
      have e : u + 2 = x := by omega
      have e' : y = v := by omega
      rw [e'] at hxy
      have := thm2 (show u < x by omega) (ceq_trans hl (ceq_symm hxy))
      omega
  | succ d ih =>
    intro x y f hf hm hxy hx1 hx2 hy1 hy2 ⟨ha, hb⟩
    have h6 := iter_six (a := u) hh d
    have hf2 : 2 ≤ f := by omega
    obtain ⟨c, c', e, tL, tR, tL1, tR1, hc1, hc2, he1, he2, hcc, hE, hce, -⟩ :=
      decode_step hf2 hm hxy
    rw [Function.iterate_succ_apply'] at hx1 hx2 hy1 hy2 ha hb h6
    rw [Function.iterate_succ_apply'] at h6
    have q1 : P^[d] u ≤ c := P_le_iff.mp (by omega)
    have q2 : c' ≤ P^[d] (u + h) := P_le_iff.mp (by omega)
    have q3 : P^[d] v ≤ e := P_le_iff.mp (by omega)
    have q4 : e + (c' - c) ≤ P^[d] (v + h) := P_le_iff.mp (by omega)
    have g1 := run_grow (P^[d] u) (c - P^[d] u)
    rw [show P^[d] u + (c - P^[d] u) = c by omega] at g1
    have g2 := run_grow c' (P^[d] (u + h) - c')
    rw [show c' + (P^[d] (u + h) - c') = P^[d] (u + h) by omega] at g2
    have h5 := iter_grow d (show u ≤ u + h by omega)
    have hm' := P_iter_mono d (show u ≤ u + h by omega)
    refine ih c e (c' - c) (by omega) (by rw [Nat.add_sub_cancel' hcc]; exact hE) hce q1
      (by omega) q3 q4 ⟨by omega, by omega⟩

/-- **Theorem 4, with `U` and `V` exchanged.** -/
theorem thm4_swap {u v h : ℕ} (hh : 5 ≤ h) (hUV : seg u (u + h) ≠ seg v (v + h)) (hl : ceq u v)
    (hr : ceq (u + h) (v + h)) (d x y f : ℕ) (hf : 0 < f) (hm : seg x (x + f) = seg y (y + f))
    (hxy : ceq x y) (hx1 : P^[d] u ≤ x) (hx2 : x + f ≤ P^[d] (u + h)) (hy1 : P^[d] v ≤ y)
    (hy2 : y + f ≤ P^[d] (v + h)) : ¬ (y - P^[d] v ≤ 2 ∧ P^[d] (v + h) - (y + f) ≤ 2) :=
  thm4 hh (Ne.symm hUV) (ceq_symm hl) (ceq_symm hr) d y x f hf hm.symm (ceq_symm hxy) hy1 hy2
    hx1 hx2

end MR
end Kol
