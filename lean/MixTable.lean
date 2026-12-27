import Mathlib

/-!
# The table of mixed-alphabets, Lemma 1 and the two limit sequences

The 24 symbols, the substitutions σ_k and τ_k for the alphabet {1,8k}, Lemma 1 on neighbouring
symbols, and u = lim (τσ)ⁿ(A), v = σ(u). The rest of the note is in the other Mix files.
-/

namespace Kol.MA

/-! ## 1. The table -/

/-- The 24 symbols: capitals `A … J`, small letters `a … n`. -/
inductive Symb
  | A | B | C | D | E | F | G | H | I | J
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Symb :=
  ⟨⟨↑[Symb.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k, .l,
    .m, .n], by decide⟩, fun x => by cases x <;> simp⟩

section Table
open Symb

/-- π as a Boolean: `true` for the ten capitals (they stand for the letter `b`). -/
def isCap : Symb → Bool
  | A | B | C | D | E | F | G | H | I | J => true
  | _ => false

/-- The letter `h` of the table, as a Boolean (`true` is the letter `b`, `false` the letter `1`):
the letter that all symbols of `w t` stand for. -/
def hB : Symb → Bool
  | A => false | B => false | C => true | D => true | E => true | F => true | G => true
  | H => true | I => false | J => false
  | a => true | b => false | c => true | d => false | e => true | f => false | g => true
  | h => false | i => true | j => false | k => true | l => false | m => false | n => false

/-- The word `w` of the table. -/
def w : Symb → List Symb
  | A => [a, b, c, d, a, b, c, d]
  | B => [f, g, h, i, j, k, l, e]
  | C => [C, A, C, A, C, A, C, A]
  | D => [B, G, B, G, B, G, B, G]
  | E => [H, I, H, I, H, I, H, I]
  | F => [J, D, J, D, J, D, J, D]
  | G => [A, C, A, C, A, C, A, C]
  | H => [G, B, G, B, G, B, G, B]
  | I => [e, f, g, h, i, j, k, l]
  | J => [b, c, d, a, b, c, d, a]
  | a => [A] | b => [e] | c => [B] | d => [a] | e => [C] | f => [d] | g => [D]
  | h => [m] | i => [E] | j => [n] | k => [F] | l => [f] | m => [b] | n => [c]

/-- The neighbour list `N` of the table. -/
def N : Symb → List Symb
  | A => [C, e] | B => [G, a] | C => [A, d] | D => [J, m] | E => [n] | F => [f]
  | G => [B, l] | H => [I, b] | I => [H] | J => [D, c]
  | a => [A, d] | b => [G, a] | c => [I, b] | d => [D, c] | e => [B, l] | f => [C, e]
  | g => [f] | h => [g] | i => [h] | j => [i] | k => [j] | l => [k] | m => [E] | n => [F]

end Table

/-- A number for a letter: `true ↦ 8k` (the letter `b`), `false ↦ 1`. -/
def lt (k : ℕ) (c : Bool) : ℕ := if c then 8 * k else 1

/-- The map π (numerically): `8k` for a capital, `1` for a small letter. -/
def pi (k : ℕ) (t : Symb) : ℕ := lt k (isCap t)

/-- The letter `h(t)` (numerically). -/
def hn (k : ℕ) (t : Symb) : ℕ := lt k (hB t)

/-- `σ_k(t) = w^k` for a capital `t`, `σ_k(t) = w` for a small letter. -/
def sigma (k : ℕ) (t : Symb) : List Symb :=
  if isCap t then (List.replicate k (w t)).flatten else w t

/-- `τ_k(t)` is `σ_k(t)` read backwards. -/
def tau (k : ℕ) (t : Symb) : List Symb := (sigma k t).reverse

/-- `σ_k` on words. -/
def sigW (k : ℕ) (l : List Symb) : List Symb := l.flatMap (sigma k)

/-- `τ_k` on words. -/
def tauW (k : ℕ) (l : List Symb) : List Symb := l.flatMap (tau k)

/-- `τσ` on words. -/
def tsW (k : ℕ) (l : List Symb) : List Symb := tauW k (sigW k l)

/-! ### Sanity checks (`b = 8`) -/

/-- The word `π(l)` as a list of numbers. -/
def piW (k : ℕ) (l : List Symb) : List ℕ := l.map (pi k)

#guard (tsW 1 [.A]).take 8 == [.A, .e, .B, .a, .A, .e, .B, .a]
#guard (sigma 1 .A).length == 8 && (tau 1 .A).length == 8 && (sigma 1 .a).length == 1
#guard (sigma 3 .C).length == 24 && (sigma 3 .c).length == 1
-- x = 8 1 8 1 8 1 8 1 8^8 1 8 1 8 1 8 1 8 1^8 8 1 ...
#guard (piW 1 (((tsW 1)^[3]) [.A])).take 34 ==
  [8, 1, 8, 1, 8, 1, 8, 1] ++ List.replicate 8 8 ++ [1, 8, 1, 8, 1, 8, 1, 8] ++ List.replicate 8 1 ++
  [8, 1]
-- y = 𝒟(x) = 1^8 8 1^8 8 1^8 8 1^8 8 1^8 8^8 ... (v = σ(u))
#guard (piW 1 (sigW 1 (((tsW 1)^[3]) [.A]))).take 36 ==
  (List.replicate 8 1 ++ [8]) ++ (List.replicate 8 1 ++ [8]) ++ (List.replicate 8 1 ++ [8]) ++
  (List.replicate 8 1 ++ [8])

/-! ## 2. Lemma 1 -/

/-- Adjacent symbols `s s'` of `u` satisfy `s' ∈ N s`. -/
def Ru (s s' : Symb) : Prop := s' ∈ N s

/-- Adjacent symbols `y z` of `v` satisfy `y ∈ N z`. -/
def Rv (y z : Symb) : Prop := y ∈ N z

instance : DecidableRel Ru := fun s s' => inferInstanceAs (Decidable (s' ∈ N s))
instance : DecidableRel Rv := fun y z => inferInstanceAs (Decidable (y ∈ N z))

/-- The word of a symbol is nonempty and has length `8` or `1`. -/
theorem tab_len : ∀ t, (w t).length = if isCap t then 8 else 1 := by decide

theorem tab_ne : ∀ t, w t ≠ [] := by decide

/-- All symbols of `w t` stand for the letter `h(t)`. -/
theorem tab_h : ∀ t, ∀ s ∈ w t, isCap s = hB t := by decide

/-- (i), inside a block. -/
theorem tab_i : ∀ t, (w t).IsChain Rv := by decide

/-- (i), the pair last-first of `w` (for the capitals, where `σ(t)` is a power of `w`). -/
theorem tab_i_wrap :
    ∀ t, isCap t = true → ∀ y ∈ (w t).getLast?, ∀ z ∈ (w t).head?, Rv y z := by decide

/-- (ii) -/
theorem tab_ii :
    ∀ s, ∀ s' ∈ N s, ∀ y ∈ (w s).getLast?, ∀ z ∈ (w s').head?, Rv y z := by decide

/-- (iii) -/
theorem tab_iii : ∀ s, ∀ s' ∈ N s, hB s ≠ hB s' := by decide

section Sigma
variable {k : ℕ}

theorem sigma_cap {t : Symb} (h : isCap t = true) : sigma k t = (List.replicate k (w t)).flatten := by
  simp [sigma, h]

theorem sigma_small {t : Symb} (h : isCap t = false) : sigma k t = w t := by
  simp [sigma, h]

theorem sigma_length (k : ℕ) (t : Symb) : (sigma k t).length = pi k t := by
  cases h : isCap t
  · simp [sigma_small h, pi, lt, h, tab_len]
  · simp [sigma_cap h, pi, lt, h, tab_len, List.length_flatten, List.map_replicate,
      List.sum_replicate]
    ring

theorem tau_length (k : ℕ) (t : Symb) : (tau k t).length = pi k t := by
  simp [tau, sigma_length]

theorem pi_pos (hk : 1 ≤ k) (t : Symb) : 0 < pi k t := by
  unfold pi lt; split <;> omega

theorem sigma_ne (hk : 1 ≤ k) (t : Symb) : sigma k t ≠ [] := by
  intro h
  have := sigma_length k t
  rw [h] at this
  have := pi_pos hk t
  simp_all

theorem sigma_head? (hk : 1 ≤ k) (t : Symb) : (sigma k t).head? = (w t).head? := by
  cases h : isCap t
  · simp [sigma_small h]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have := tab_ne t
    simp [sigma_cap h, List.replicate_succ, List.head?_append]
    cases hw : w t with
    | nil => exact absurd hw this
    | cons x xs => simp

theorem sigma_getLast? (hk : 1 ≤ k) (t : Symb) : (sigma k t).getLast? = (w t).getLast? := by
  cases h : isCap t
  · simp [sigma_small h]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have := tab_ne t
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr this)
    simp [sigma_cap h, List.replicate_succ', hz]

theorem sigma_mem (hk : 1 ≤ k) (t s : Symb) : s ∈ sigma k t ↔ s ∈ w t := by
  cases h : isCap t
  · simp [sigma_small h]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [sigma_cap h, List.replicate_succ]

/-- For a capital, `σ_k(t) = w^k` is a chain when `w` is and its wrap-around pair is related. -/
theorem chain_pow {α : Type*} {R : α → α → Prop} {l : List α} (hl : l ≠ [])
    (h1 : l.IsChain R) (h2 : ∀ y ∈ l.getLast?, ∀ z ∈ l.head?, R y z) :
    ∀ n, (List.replicate n l).flatten.IsChain R := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    refine h1.append ih ?_
    intro x hx y hy
    cases n with
    | zero => simp at hy
    | succ n =>
      rw [List.replicate_succ, List.flatten_cons, List.head?_append] at hy
      have : l.head?.isSome := by
        cases l with
        | nil => exact absurd rfl hl
        | cons _ _ => simp
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp this
      rw [hz] at hy
      simp at hy
      subst hy
      exact h2 x hx _ hz

theorem sigma_chain (t : Symb) : (sigma k t).IsChain Rv := by
  cases h : isCap t
  · simpa [sigma_small h] using tab_i t
  · rw [sigma_cap h]
    exact chain_pow (tab_ne t) (tab_i t) (tab_i_wrap t h) k

end Sigma

/-- `σ` carries chains to chains: the abstract form of "if `p` is `u`-good then `σ(p)` is
`v`-good". -/
theorem chain_flatMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (ρ : α → List β)
    (hρ : ∀ t, ρ t ≠ []) (h1 : ∀ t, (ρ t).IsChain S)
    (h2 : ∀ s s', R s s' → ∀ y ∈ (ρ s).getLast?, ∀ z ∈ (ρ s').head?, S y z) :
    ∀ l : List α, l.IsChain R → (l.flatMap ρ).IsChain S := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons s l ih =>
    intro hl
    rw [List.flatMap_cons]
    refine (h1 s).append (ih hl.tail) ?_
    intro x hx y hy
    cases l with
    | nil => simp at hy
    | cons s' l' =>
      rw [List.flatMap_cons, List.head?_append] at hy
      have hne := hρ s'
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
        (show (ρ s').head?.isSome by cases hh : ρ s' with
          | nil => exact absurd hh hne
          | cons _ _ => simp)
      rw [hz] at hy
      simp at hy
      subst hy
      exact h2 s s' (List.isChain_cons_cons.mp hl).1 x hx _ hz

/-- If `p` is `u`-good, then `σ(p)` is `v`-good. -/
theorem sigma_good {k : ℕ} (hk : 1 ≤ k) {p : List Symb} (hp : p.IsChain Ru) :
    (sigW k p).IsChain Rv :=
  chain_flatMap (sigma k) (sigma_ne hk) sigma_chain
    (fun s s' h y hy z hz => by
      rw [sigma_getLast? hk] at hy
      rw [sigma_head? hk] at hz
      exact tab_ii s s' h y hy z hz) p hp

theorem tauW_eq (k : ℕ) (q : List Symb) : tauW k q = (sigW k q.reverse).reverse := by
  simp only [tauW, sigW, List.reverse_flatMap, List.reverse_reverse]
  rfl

/-- If `q` is `v`-good, then `τ(q)` is `u`-good. -/
theorem tau_good {k : ℕ} (hk : 1 ≤ k) {q : List Symb} (hq : q.IsChain Rv) :
    (tauW k q).IsChain Ru := by
  rw [tauW_eq]
  have h1 : q.reverse.IsChain Ru := by
    rw [List.isChain_reverse]; exact hq
  have h2 := sigma_good hk h1
  rw [List.isChain_reverse]
  exact h2

/-! ## 3. The sequences `u = lim (τσ)ⁿ(A)` and `v = σ(u)` -/

/-- The list `l` is a prefix of the sequence `s`. -/
def Pre {α : Type*} (l : List α) (s : ℕ → α) : Prop := ∀ i (h : i < l.length), l[i] = s i

/-- The sequence determined by a family of lists, each a prefix of the next, `N < |c N|`. -/
def chainSeq {α : Type*} [Inhabited α] (c : ℕ → List α) (n : ℕ) : α := (c (n + 1)).getD n default

theorem chain_prefix_mono {α : Type*} {c : ℕ → List α} (hc : ∀ N, c N <+: c (N + 1)) :
    ∀ {N M : ℕ}, N ≤ M → c N <+: c M := by
  intro N M h
  induction M, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ M _ ih => exact ih.trans (hc M)

theorem pre_chainSeq {α : Type*} [Inhabited α] {c : ℕ → List α} (hc : ∀ N, c N <+: c (N + 1))
    (hl : ∀ N, N < (c N).length) (N : ℕ) : Pre (c N) (chainSeq c) := by
  intro i hi
  have h1 : i < (c (i + 1)).length := by have := hl (i + 1); omega
  have e : chainSeq c i = (c (i + 1))[i] := by simp [chainSeq, List.getD_eq_getElem?_getD, h1]
  rw [e]
  have p1 := chain_prefix_mono hc (Nat.le_max_left N (i + 1))
  have p2 := chain_prefix_mono hc (Nat.le_max_right N (i + 1))
  rw [p1.getElem hi, p2.getElem h1]

theorem flatMap_prefix {α β : Type*} (g : α → List β) {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₁.flatMap g <+: l₂.flatMap g := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.flatMap g, by simp⟩

theorem length_le_flatMap {α β : Type*} (g : α → List β) (hg : ∀ t, 1 ≤ (g t).length) :
    ∀ l : List α, l.length ≤ (l.flatMap g).length := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hg x
    omega

section Seq
variable {k : ℕ}

theorem sigma_len_pos (hk : 1 ≤ k) (t : Symb) : 1 ≤ (sigma k t).length := by
  rw [sigma_length]; exact pi_pos hk t

theorem tau_len_pos (hk : 1 ≤ k) (t : Symb) : 1 ≤ (tau k t).length := by
  rw [tau_length]; exact pi_pos hk t

theorem length_le_sigW (hk : 1 ≤ k) (l : List Symb) : l.length ≤ (sigW k l).length :=
  length_le_flatMap _ (sigma_len_pos hk) l

theorem length_le_tsW (hk : 1 ≤ k) (l : List Symb) : l.length ≤ (tsW k l).length :=
  (length_le_sigW hk l).trans (length_le_flatMap _ (tau_len_pos hk) _)

theorem tsW_append (l₁ l₂ : List Symb) : tsW k (l₁ ++ l₂) = tsW k l₁ ++ tsW k l₂ := by
  simp [tsW, tauW, sigW, List.flatMap_append]

theorem tsW_cons (x : Symb) (l : List Symb) : tsW k (x :: l) = tsW k [x] ++ tsW k l :=
  tsW_append [x] l

theorem tsW_A (hk : 1 ≤ k) : ∃ l, tsW k [Symb.A] = Symb.A :: l := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hs : ∃ rest, sigma (k' + 1) Symb.A = Symb.a :: rest :=
    ⟨[Symb.b, .c, .d, .a, .b, .c, .d] ++ (List.replicate k' (w Symb.A)).flatten, by
      simp [sigma, isCap, List.replicate_succ, w]⟩
  obtain ⟨rest, hs⟩ := hs
  have ha : tau (k' + 1) Symb.a = [Symb.A] := by simp [tau, sigma, isCap, w]
  exact ⟨tauW (k' + 1) rest, by simp [tsW, sigW, hs, tauW, List.flatMap_cons, ha]⟩

/-- `f k n = (τσ)ⁿ(A)`. -/
def f (k n : ℕ) : List Symb := (tsW k)^[n] [Symb.A]

theorem f_succ (n : ℕ) : f k (n + 1) = tsW k (f k n) := by
  simp [f, Function.iterate_succ_apply']

theorem f_zero : f k 0 = [Symb.A] := rfl

theorem f_prefix (hk : 1 ≤ k) (n : ℕ) : f k n <+: f k (n + 1) := by
  induction n with
  | zero =>
    obtain ⟨l, hl⟩ := tsW_A hk
    rw [f_succ, f_zero, hl]
    exact ⟨l, rfl⟩
  | succ n ih =>
    rw [f_succ] at ih
    obtain ⟨t, ht⟩ := ih
    have e : f k (n + 1) = f k n ++ t := by rw [f_succ, ← ht]
    refine ⟨tsW k t, ?_⟩
    calc f k (n + 1) ++ tsW k t = tsW k (f k n) ++ tsW k t := by rw [f_succ n]
      _ = tsW k (f k n ++ t) := (tsW_append _ _).symm
      _ = tsW k (f k (n + 1)) := by rw [e]
      _ = f k (n + 1 + 1) := (f_succ _).symm

theorem f_head (hk : 1 ≤ k) (n : ℕ) : ∃ l, f k n = Symb.A :: l := by
  have := chain_prefix_mono (c := f k) (f_prefix hk) (Nat.zero_le n)
  obtain ⟨l, hl⟩ := this
  exact ⟨l, by rw [← hl, f_zero]; rfl⟩

theorem lt_length_f (hk : 1 ≤ k) (n : ℕ) : n < (f k n).length := by
  induction n with
  | zero => simp [f_zero]
  | succ n ih =>
    obtain ⟨l, hl⟩ := f_head hk n
    obtain ⟨l₀, hl₀⟩ := tsW_A hk
    rw [f_succ, hl, tsW_cons, hl₀]
    have := length_le_tsW hk l
    have h8 : 8 ≤ (tsW k [Symb.A]).length := by
      have : 8 ≤ (sigma k Symb.A).length := by
        rw [sigma_length]; simp [pi, lt, isCap]; omega
      refine this.trans ?_
      have h' := length_le_flatMap (tau k) (tau_len_pos hk) (sigW k [Symb.A])
      simpa [tsW, tauW, sigW] using h'
    rw [hl₀] at h8
    rw [hl] at ih
    simp only [List.length_append, List.length_cons] at *
    omega

theorem f_good (hk : 1 ≤ k) (n : ℕ) : (f k n).IsChain Ru := by
  induction n with
  | zero => simp [f_zero]
  | succ n ih => rw [f_succ]; exact tau_good hk (sigma_good hk ih)

theorem sf_good (hk : 1 ≤ k) (n : ℕ) : (sigW k (f k n)).IsChain Rv := sigma_good hk (f_good hk n)

theorem sf_prefix (hk : 1 ≤ k) (n : ℕ) : sigW k (f k n) <+: sigW k (f k (n + 1)) :=
  flatMap_prefix _ (f_prefix hk n)

theorem lt_length_sf (hk : 1 ≤ k) (n : ℕ) : n < (sigW k (f k n)).length :=
  lt_of_lt_of_le (lt_length_f hk n) (length_le_sigW hk _)

/-- The sequence `u = lim (τσ)ⁿ(A)`. -/
def u (k : ℕ) : ℕ → Symb := chainSeq (f k)

/-- The sequence `v = σ(u)`: the limit of `σ((τσ)ⁿ(A))`. -/
def v (k : ℕ) : ℕ → Symb := chainSeq (fun n => sigW k (f k n))

theorem pre_u (hk : 1 ≤ k) (n : ℕ) : Pre (f k n) (u k) :=
  pre_chainSeq (f_prefix hk) (lt_length_f hk) n

theorem pre_v (hk : 1 ≤ k) (n : ℕ) : Pre (sigW k (f k n)) (v k) :=
  pre_chainSeq (c := fun n => sigW k (f k n)) (sf_prefix hk) (lt_length_sf hk) n

/-- **Lemma 1** for `u`: if `s s'` is a factor of `u`, then `s' ∈ N s` (and `h s ≠ h s'`). -/
theorem u_adj (hk : 1 ≤ k) (i : ℕ) : u k (i + 1) ∈ N (u k i) := by
  have hi := lt_length_f hk (i + 2)
  have h := (List.isChain_iff_getElem.mp (f_good hk (i + 2))) i (by omega)
  rw [pre_u hk (i + 2) i (by omega), pre_u hk (i + 2) (i + 1) (by omega)] at h
  exact h

/-- **Lemma 1** for `v`: if `s' s` is a factor of `v`, then `s' ∈ N s` (and `h s ≠ h s'`). -/
theorem v_adj (hk : 1 ≤ k) (i : ℕ) : v k i ∈ N (v k (i + 1)) := by
  have hi := lt_length_sf hk (i + 2)
  have h := (List.isChain_iff_getElem.mp (sf_good hk (i + 2))) i (by omega)
  rw [pre_v hk (i + 2) i (by omega), pre_v hk (i + 2) (i + 1) (by omega)] at h
  exact h

theorem u_hB (hk : 1 ≤ k) (i : ℕ) : hB (u k i) ≠ hB (u k (i + 1)) :=
  tab_iii _ _ (u_adj hk i)

theorem v_hB (hk : 1 ≤ k) (i : ℕ) : hB (v k (i + 1)) ≠ hB (v k i) :=
  tab_iii _ _ (v_adj hk i)

theorem u_zero (hk : 1 ≤ k) : u k 0 = Symb.A := by
  have := pre_u hk 0 0 (by simp [f_zero])
  exact (by simpa [f_zero] using this : Symb.A = u k 0).symm

theorem v_zero (hk : 1 ≤ k) : v k 0 = Symb.a := by
  have h := pre_v hk 0 0 (by have := lt_length_sf hk 0; simpa using this)
  rw [← h]
  have h2 : (sigW k (f k 0)).head? = some Symb.a := by
    have : sigW k (f k 0) = sigma k Symb.A := by simp [sigW, f_zero]
    rw [this, sigma_head? hk]; rfl
  have h3 : (sigW k (f k 0))[0]? = some Symb.a := by rw [← List.head?_eq_getElem?]; exact h2
  rw [List.getElem?_eq_getElem (by have := lt_length_sf hk 0; simpa using this)] at h3
  exact Option.some.inj h3

end Seq

