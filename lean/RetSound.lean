import RetRow
import RetTest
import KolakoskiCore.DensityBound

/-!
# What a passed finite check means

* `Row.wd_R`: the block of row `0` below a block of row `k` is `exs` of it, for phases `S.ph k q`
  that depend only on the left end.
* `Row.smooth_wd`: every block of every row passes the run test.
* `Row.sound`: a passed check bounds `min(d(p), e_k(p))` for every cut of every smooth row over
  `{1,2}`.
-/

namespace Kol.Ret
open List

/-- The `n` letters of `t` after cut `p`. -/
def wd (t : ℤ → Bool) (p : ℤ) (n : ℕ) : List Bool := (List.range n).map fun i : ℕ => t (p + (i : ℤ))

@[simp] lemma length_wd (t : ℤ → Bool) (p : ℤ) (n : ℕ) : (wd t p n).length = n := by simp [wd]

lemma wd_add (t : ℤ → Bool) (p : ℤ) (m n : ℕ) : wd t p (m + n) = wd t p m ++ wd t (p + m) n := by
  simp only [wd, List.range_add, map_append, map_map]
  congr 1
  refine map_congr_left fun i _ => ?_
  simp [add_assoc]

lemma wd_succ (t : ℤ → Bool) (p : ℤ) (n : ℕ) : wd t p (n + 1) = wd t p n ++ [t (p + n)] := by
  rw [wd_add]; simp [wd]

lemma wd_cons (t : ℤ → Bool) (p : ℤ) (n : ℕ) : wd t p (n + 1) = t p :: wd t (p + 1) n := by
  rw [add_comm, wd_add]; simp [wd]

lemma take_wd (t : ℤ → Bool) (p : ℤ) {m n : ℕ} (h : m ≤ n) : (wd t p n).take m = wd t p m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wd_add, take_left' (by simp)]

lemma drop_wd (t : ℤ → Bool) (p : ℤ) {m n : ℕ} (h : m ≤ n) :
    (wd t p n).drop m = wd t (p + m) (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wd_add, drop_left' (by simp)]; simp

lemma wd_infix {t : ℤ → Bool} {p : ℤ} {n : ℕ} {u : List Bool} (h : u <:+: wd t p n) :
    ∃ m : ℕ, u = wd t (p + m) u.length := by
  obtain ⟨s, v, e⟩ := h
  refine ⟨s.length, ?_⟩
  have hl := congrArg length e
  simp only [length_append, length_wd] at hl
  have h1 : u = ((wd t p n).drop s.length).take u.length := by
    rw [← e, append_assoc, drop_left' rfl, take_left' rfl]
  rw [drop_wd _ _ (by omega), take_wd _ _ (by omega)] at h1
  exact h1

/-- Number of 2s minus number of 1s in a word. -/
def hh (w : List Bool) : ℤ := (w.map sg).sum

lemma hh_wd (t : ℤ → Bool) (p : ℤ) (n : ℕ) : hh (wd t p n) = bal t p n := by
  induction n with
  | zero => simp [hh, wd]
  | succ n ih => rw [wd_succ, bal_succ, ← ih]; simp [hh]

/-! ### The program for the first return -/

lemma go_spec (l : List Bool) : ∀ (s : Bool) (h i : ℕ),
    (go s h i l = 0 ∧ ∀ j ≤ l.length, sg s * (h + 1) + hh (l.take j) ≠ 0) ∨
    ∃ m, 0 < m ∧ m ≤ l.length ∧ go s h i l = i + m ∧ sg s * (h + 1) + hh (l.take m) = 0 ∧
      ∀ j < m, sg s * (h + 1) + hh (l.take j) ≠ 0 := by
  induction l with
  | nil =>
    intro s h i; left
    refine ⟨by cases s <;> rfl, fun j _ => ?_⟩
    cases s <;> simp [hh, sg] <;> omega
  | cons y l ih =>
    have key : ∀ (s : Bool) (h i h' : ℕ), sg s * (h' + 1) = sg s * (h + 1) + sg y →
        go s h i (y :: l) = go s h' (i + 1) l →
        (go s h i (y :: l) = 0 ∧ ∀ j ≤ (y :: l).length, sg s * (h + 1) + hh ((y :: l).take j) ≠ 0) ∨
        ∃ m, 0 < m ∧ m ≤ (y :: l).length ∧ go s h i (y :: l) = i + m ∧
          sg s * (h + 1) + hh ((y :: l).take m) = 0 ∧
          ∀ j < m, sg s * (h + 1) + hh ((y :: l).take j) ≠ 0 := by
      intro s h i h' e1 e2
      have z : sg s * ((h : ℤ) + 1) ≠ 0 := by cases s <;> simp [sg] <;> omega
      have sh : ∀ j, sg s * ((h : ℤ) + 1) + hh ((y :: l).take (j + 1)) =
          sg s * ((h' : ℤ) + 1) + hh (l.take j) := by
        intro j; rw [e1]; simp [hh]; ring
      rw [e2]
      rcases ih s h' (i + 1) with ⟨g, H⟩ | ⟨m, h1, h2, h3, h4, h5⟩
      · left; refine ⟨g, fun j hj => ?_⟩
        cases j with
        | zero => simpa [hh] using z
        | succ j => rw [sh]; exact H j (by simpa using hj)
      · right; refine ⟨m + 1, by omega, by simpa using h2, by omega, by rw [sh]; exact h4, ?_⟩
        intro j hj
        cases j with
        | zero => simpa [hh] using z
        | succ j => rw [sh]; exact h5 j (by omega)
    have one : ∀ (s : Bool) (i : ℕ), y = (!s) → go s 0 i (y :: l) = i + 1 →
        ∃ m, 0 < m ∧ m ≤ (y :: l).length ∧ go s 0 i (y :: l) = i + m ∧
          sg s * ((0 : ℕ) + 1) + hh ((y :: l).take m) = 0 ∧
          ∀ j < m, sg s * ((0 : ℕ) + 1) + hh ((y :: l).take j) ≠ 0 := by
      intro s i e1 e2
      refine ⟨1, one_pos, by simp, e2, ?_, ?_⟩
      · subst e1; cases s <;> simp [hh, sg]
      · intro j hj; obtain rfl : j = 0 := by omega
        cases s <;> simp [hh, sg]
    intro s h i
    cases s <;> cases y
    · exact key false h i (h + 1) (by simp [sg]; ring) rfl
    · cases h with
      | zero => exact Or.inr (one false i rfl rfl)
      | succ h => exact key false (h + 1) i h (by simp [sg]) rfl
    · cases h with
      | zero => exact Or.inr (one true i rfl rfl)
      | succ h => exact key true (h + 1) i h (by simp [sg]) rfl
    · exact key true h i (h + 1) (by simp [sg]) rfl

/-- `ret` returns the length of the shortest nonempty balanced prefix, or `0` if there is none. -/
lemma ret_spec (w : List Bool) :
    (ret w = 0 ∧ ∀ j, 0 < j → j ≤ w.length → hh (w.take j) ≠ 0) ∨
    (0 < ret w ∧ ret w ≤ w.length ∧ hh (w.take (ret w)) = 0 ∧
      ∀ j, 0 < j → j < ret w → hh (w.take j) ≠ 0) := by
  cases w with
  | nil => left; exact ⟨rfl, fun j h1 h2 => by simp at h2; omega⟩
  | cons x l =>
    have sh : ∀ j, hh ((x :: l).take (j + 1)) = sg x * ((0 : ℕ) + 1) + hh (l.take j) := by
      intro j; simp [hh]
    have e : ret (x :: l) = go x 0 1 l := rfl
    rw [e]
    rcases go_spec l x 0 1 with ⟨g, H⟩ | ⟨m, h1, h2, h3, h4, h5⟩
    · left; refine ⟨g, fun j hj hl => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [sh]; exact H j (by simpa using hl)
    · right; rw [h3, add_comm 1 m]
      refine ⟨by omega, by simpa using h2, by rw [sh]; exact h4, fun j hj hl => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [sh]; exact h5 j (by omega)

lemma ret_wd_wait {t : ℤ → Bool} {p : ℤ} {n : ℕ} (h : ret (wd t p n) ≠ 0) :
    ret (wd t p n) ≤ n ∧ wait t p = ret (wd t p n) := by
  rcases ret_spec (wd t p n) with ⟨g, -⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd g h
  · rw [length_wd] at h2
    refine ⟨h2, wait_eq h1 ?_ fun i hi hl => ?_⟩
    · rwa [take_wd _ _ h2, hh_wd] at h3
    · have := h4 i hi hl
      rwa [take_wd _ _ (by omega), hh_wd] at this

/-! ### The program for the run test -/

lemma rln_eq : ∀ w : List Bool, rln w = DB.rl w
  | [] => rfl
  | [x] => by cases x <;> rfl
  | true :: true :: w => by
    rw [DB.rl_cons, ← rln_eq (true :: w)]
    simp only [rln, head?_cons, ite_true]; cases rln (true :: w) <;> rfl
  | false :: false :: w => by
    rw [DB.rl_cons, ← rln_eq (false :: w)]
    simp only [rln, head?_cons, ite_true]; cases rln (false :: w) <;> rfl
  | true :: false :: w => by
    rw [DB.rl_cons, ← rln_eq (false :: w)]; simp [rln]
  | false :: true :: w => by
    rw [DB.rl_cons, ← rln_eq (true :: w)]; simp [rln]

lemma drop1_eq (r : List ℕ) : drop1 r = DB.d1 r := by
  unfold drop1 DB.d1
  split
  · simp
  · next h =>
    split_ifs with h'
    · cases r with
      | nil => rfl
      | cons n r => simp only [head?_cons, Option.some.injEq] at h'; exact absurd (h' ▸ rfl) (h r)
    · rfl

lemma dropl_eq : ∀ r : List ℕ, dropl r = DB.dl r
  | [] => rfl
  | [n] => by
    by_cases h : n = 1
    · subst h; rfl
    · unfold dropl DB.dl
      split <;> simp_all
  | n :: m :: r => by
    rw [dropl, dropl_eq (m :: r)]
    unfold DB.dl
    simp only [getLast?_cons_cons, dropLast_cons_cons]
    split_ifs <;> rfl

lemma tst_of_smooth (n : ℕ) : ∀ {w : List Bool}, DB.Smooth w → tst n w = true := by
  induction n with
  | zero => intro w _; rfl
  | succ n ih =>
    intro w h
    have e : (dropl (drop1 (rln w))).map (Nat.beq · 2) = DB.Dw w := by
      rw [rln_eq, drop1_eq, dropl_eq]; rfl
    have l2 : ∀ r : List ℕ, (∀ n ∈ r, n ≤ 2) → le2 r = true := by
      intro r; induction r with
      | nil => intro _; rfl
      | cons n r ih =>
        intro h
        simp only [le2, Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le (h n (by simp)), ih fun m hm => h m (by simp [hm])⟩
    simp only [tst, Bool.and_eq_true]
    refine ⟨l2 _ (by rw [rln_eq]; exact h 0), ?_⟩
    rw [e]; exact ih fun k => by simpa [Function.iterate_succ_apply] using h (k + 1)

/-! ### Images -/

lemma ex_eq (c : Bool) (w : List Bool) : ex c w = E c w := by
  induction w generalizing c with
  | nil => rfl
  | cons x w ih => cases x <;> simp [ex, E, ih, val, replicate_succ]

lemma exs_append (α : List Bool) (c : Bool) (w : List Bool) :
    exs (c :: α) w = exs α (ex c w) := rfl

lemma tf_infix {u w : List Bool} (h : u <:+: w) (hw : ∀ n ∈ DB.rl w, n ≤ 2) :
    ∀ n ∈ DB.rl u, n ≤ 2 := by
  obtain ⟨v, h1, h2⟩ := infix_iff_prefix_suffix.mp h
  have h3 := DB.tf_suffix h2 hw
  have h4 := DB.tf_suffix (reverse_suffix.mpr h1) (by rw [DB.rl_reverse]; simpa using h3)
  rw [DB.rl_reverse] at h4; simpa using h4

lemma Dw_infix {u w : List Bool} (h : u <:+: w) (hw : ∀ n ∈ DB.rl w, n ≤ 2) :
    DB.Dw u <:+: DB.Dw w := by
  obtain ⟨v, h1, h2⟩ := infix_iff_prefix_suffix.mp h
  have h3 := DB.tf_suffix h2 hw
  have h4 := DB.Dw_suffix (reverse_suffix.mpr h1) (by rw [DB.rl_reverse]; simpa using h3)
  rw [DB.Dw_reverse, DB.Dw_reverse, reverse_suffix] at h4
  exact h4.isInfix.trans (DB.Dw_suffix h2 hw).isInfix

namespace Row

lemma len_eq (x : Bool) : len 1 2 x = val x := by cases x <;> rfl

variable (S : Row 1 2)

/-- The phases, from the ancestor down: the letters at the left ends of the successive images. -/
def ph : ℕ → ℤ → List Bool
  | 0, _ => []
  | k + 1, q => S.x k (S.r k q) :: ph k (S.r k q)

variable {S}

lemma length_ph (k : ℕ) (q : ℤ) : (S.ph k q).length = k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => simp [ph, ih]

lemma wd_r (k n : ℕ) {q : ℤ} (h : S.In q) : ex (S.x k (S.r k q)) (wd (S.x (k + 1)) q n) =
    wd (S.x k) (S.r k q) (S.r k (q + n) - S.r k q).toNat := by
  induction n generalizing q with
  | zero => simp [wd, ex]
  | succ n ih =>
    have h1 := S.step k q h
    have h2 := r_le one_pos two_pos k h.succ (show q + 1 ≤ q + 1 + n by omega)
    rw [wd_cons, ex_eq, E, ← S.alt k q h, ← ex_eq, ih h.succ]
    rw [show ((n + 1 : ℕ) : ℤ) = 1 + n by push_cast; ring, ← add_assoc,
      show (S.r k (q + 1 + n) - S.r k q).toNat =
        val (S.x (k + 1) q) + (S.r k (q + 1 + n) - S.r k (q + 1)).toNat by
        rw [← len_eq]; omega, wd_add]
    congr 1
    · rw [eq_comm, eq_replicate_iff]
      refine ⟨by simp, fun y hy => ?_⟩
      simp only [wd, mem_map, mem_range] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact S.same k q h _ (by omega) (by rw [h1, len_eq]; omega)
    · rw [h1, len_eq]

/-- The block of row `0` below a block of row `k`. -/
theorem wd_R (k n : ℕ) {q : ℤ} (h : S.In q) : exs (S.ph k q) (wd (S.x k) q n) =
    wd (S.x 0) (S.R k q) (S.R k (q + n) - S.R k q).toNat := by
  induction k generalizing q n with
  | zero => simp [ph, exs, R]
  | succ k ih =>
    have h2 := r_le one_pos two_pos k h (show q ≤ q + n by omega)
    rw [ph, exs, wd_r k n h, ih _ (r_in one_pos two_pos k h)]
    simp only [R]
    rw [show S.r k q + ((S.r k (q + n) - S.r k q).toNat : ℤ) = S.r k (q + n) by omega]

/-- Every block of a row lies in the image of a block of the next row. -/
lemma cover (k n : ℕ) {q : ℤ} (h : S.In q) : ∃ u, S.In u ∧ ∃ m,
    wd (S.x k) q n <:+: ex (S.x k (S.r k u)) (wd (S.x (k + 1)) u m) := by
  obtain ⟨u, hu, h1, h2⟩ := parent one_pos two_pos k h
  refine ⟨u, hu, n + 1, ?_⟩
  rw [wd_r k _ hu]
  have h3 := r_le one_pos two_pos k hu.succ (show u + 1 ≤ u + 1 + n by omega)
  rw [show u + ((n + 1 : ℕ) : ℤ) = u + 1 + n by push_cast; ring]
  set L := S.r k (u + 1 + n)
  have e : (L - S.r k u).toNat = (q - S.r k u).toNat + (n + (L - q - n).toNat) := by omega
  rw [e, wd_add, wd_add, show S.r k u + ((q - S.r k u).toNat : ℤ) = q by omega]
  exact ⟨_, _, append_assoc _ _ _⟩

/-- Every block of every row passes the run test. -/
theorem smooth_wd (k n : ℕ) {q : ℤ} (h : S.In q) : DB.Smooth (wd (S.x k) q n) := by
  intro j
  induction j generalizing k q n with
  | zero =>
    obtain ⟨u, hu, m, hm⟩ := cover k n h
    refine tf_infix hm ?_
    rw [ex_eq, DB.rl_E]; intro i hi
    obtain ⟨x, -, rfl⟩ := mem_map.mp hi; cases x <;> simp [val]
  | succ j ih =>
    obtain ⟨u, hu, m, hm⟩ := cover k n h
    have tf : ∀ i ∈ DB.rl (ex (S.x k (S.r k u)) (wd (S.x (k + 1)) u m)), i ≤ 2 := by
      rw [ex_eq, DB.rl_E]; intro i hi
      obtain ⟨x, -, rfl⟩ := mem_map.mp hi; cases x <;> simp [val]
    have h1 := (Dw_infix hm tf).trans (show DB.Dw (ex _ _) <:+: wd (S.x (k + 1)) u m by rw [ex_eq]; exact DB.Dw_E_infix _ _)
    obtain ⟨i, hi⟩ := wd_infix h1
    rw [Function.iterate_succ_apply, hi]
    exact ih (k + 1) _ (hu.add i)

end Row

/-! ### The search -/

lemma offs_spec {N e : ℕ} {exc : ℕ → Bool} : ∀ {m j : ℕ} {v : List Bool},
    offs N e exc m j v = true → ∀ i < m, (exc (j + i) || ok N e (j + i) (v.drop i)) = true
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | m + 1, j, v, h, i, hi => by
    rw [offs, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := offs_spec h.2 i (by omega)
      rw [show j + (i + 1) = j + 1 + i by omega]
      simpa [← drop_one, drop_drop, add_comm] using this

lemma srch_spec {N : ℕ} {exc : List Bool → List Bool → ℕ → Bool} {α : List Bool} {t : ℤ → Bool}
    {q : ℤ} (ht : ∀ n, DB.Smooth (wd t q n)) : ∀ (n m : ℕ), srch N exc α n (wd t q m) = true →
      ∃ m', m ≤ m' ∧ chk N exc α (wd t q m') = true
  | 0, m, h => ⟨m, le_rfl, h⟩
  | n + 1, m, h => by
    rw [srch, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨m, le_rfl, h⟩
    · have hs := tst_of_smooth 9 (ht (m + 1))
      have : srch N exc α n (wd t q (m + 1)) = true := by
        rw [wd_succ] at hs ⊢
        cases e : t (q + m) <;> rw [e] at hs
        · simpa [hs] using h1
        · simpa [hs] using h2
      obtain ⟨m', h3, h4⟩ := srch_spec ht n (m + 1) this
      exact ⟨m', by omega, h4⟩

lemma mem_cube : ∀ α : List Bool, α ∈ cube α.length
  | [] => by simp [cube]
  | x :: α => by cases x <;> simp [cube, mem_cube α]

/-- **What a passed check means.** For a cut `p` with `k`-th ancestor `q`, either the exception
applies, or one of the two distances is at most `N`. -/
theorem Row.sound (S : Row 1 2) {N k n : ℕ} {exc : List Bool → List Bool → ℕ → Bool}
    (h : all N exc k n = true) {p q : ℤ} (hq : S.Anc k q p) :
    (∃ m, 0 < m ∧ exc (S.ph k q) (wd (S.x k) q m) (p - S.R k q).toNat = true) ∨
      min (wait (S.x 0) p) (S.far k q p) ≤ N := by
  obtain ⟨hI, hl, hr⟩ := hq
  set α := S.ph k q
  have hα : α ∈ cube k := by have := mem_cube α; rwa [Row.length_ph] at this
  have h0 := List.all_eq_true.mp h α hα
  rw [Bool.and_eq_true] at h0
  have h1 : srch N exc α n (wd (S.x k) q 1) = true := by
    cases e : S.x k q <;> simp [wd, e, h0]
  obtain ⟨m, hm, hc⟩ := srch_spec (fun n => S.smooth_wd k n hI) n 1 h1
  set j := (p - S.R k q).toNat
  have hp : S.R k q + (j : ℤ) = p := by omega
  have o2 : ((1 : ℕ) : ℤ) = 1 := rfl
  have hR := Row.R_le one_pos two_pos k hI.succ (show q + 1 ≤ q + m by omega)
  have hlen : (exs α ((wd (S.x k) q m).take 1)).length = (S.R k (q + 1) - S.R k q).toNat := by
    rw [take_wd _ _ hm, Row.wd_R k 1 hI, length_wd, o2]
  have h2 := offs_spec hc j (by rw [hlen]; omega)
  rw [Bool.or_eq_true, zero_add, Row.wd_R k m hI, drop_wd _ _ (by omega), hp] at h2
  rcases h2 with h2 | h2
  · exact Or.inl ⟨m, by omega, h2⟩
  right
  unfold ok at h2
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · refine min_le_of_left_le ?_
    split at h2
    · simp at h2
    · next i hi =>
      have := (ret_wd_wait (hi ▸ Nat.succ_ne_zero i)).2
      rw [this, hi]; exact_mod_cast Nat.le_of_ble_eq_true h2
  · refine min_le_of_right_le ?_
    split at h2
    · simp at h2
    · next i hi =>
      unfold top at hi
      split at hi
      · simp at hi
      · next u hu =>
        have h3 := ret_wd_wait (hu ▸ Nat.succ_ne_zero u)
        rw [hu, Nat.succ_eq_add_one] at h3
        rw [take_wd _ _ (show u + 1 ≤ m from h3.1), Row.wd_R k _ hI, length_wd] at hi
        rw [Row.far_eq h3.2]
        have := Nat.le_of_ble_eq_true h2
        exact_mod_cast (show (S.R k (q + (u + 1 : ℕ)) - p).toNat ≤ N by omega)

end Kol.Ret
