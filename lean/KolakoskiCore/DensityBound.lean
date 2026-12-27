import KolakoskiCore.FCThmB
import KolakoskiCore.RangeF4

/-!
# density/density-bound: the frequency of 2s in `K` lies in `[0.499975, 0.500025]`

Published note `results/density/density-bound/NOTE.md` (kolakoski-results).

* `Smooth`, `Dw`: finite smooth words, with the derivative `D` (end singleton runs deleted).
* `smooth_infix` (**Lemma 1**, factor closure), `smooth_seg` (every factor of `K` is smooth).
* `passage` (**Lemma 2**, abstract) and `lemma2` (for the 28-level machine).
* `cost`, `Live`, `ThmA`: the machine (`Wf`/`Bf`, rows `14..28` counted), live words, and
  **Theorem A** as a hypothesis. `DensitySearch.lean` and `DensityRun/` discharge it with a
  verified search run by `native_decide`.
* `cost_K`, `ineqT`: the machine started at the `K`-state reproduces the rows of `K` exactly
  (proved, not sampled), giving inequality (T).
* `thmB` (**Theorem B**, `σΔ(N) ≤ 0.00005·N + O(log N)` with an explicit log bound) and
  `density_bound` (`0.499975 ≤ liminf q ≤ limsup q ≤ 0.500025`).
-/

namespace Kol.DB
open Kol List

/-- `bump r` adds one to the first entry (`[1]` for the empty list). -/
def bump : List ℕ → List ℕ
  | [] => [1]
  | n :: r => (n + 1) :: r

/-- Run lengths of a word, in order. -/
def rl : List Bool → List ℕ
  | [] => []
  | a :: w => match w with
    | [] => [1]
    | b :: _ => if a = b then bump (rl w) else 1 :: rl w

/-- Drop a leading `1`. -/
def d1 (r : List ℕ) : List ℕ := if r.head? = some 1 then r.tail else r

/-- Drop a trailing `1`. -/
def dl (r : List ℕ) : List ℕ := if r.getLast? = some 1 then r.dropLast else r

/-- The note's `D(w)`: run lengths with a run of length 1 deleted at each end where one occurs,
as a word over `{1,2}` (`true` = 2). -/
def Dw (w : List Bool) : List Bool := (dl (d1 (rl w))).map (· == 2)

/-- `w` is *finite smooth*: none of `w, D(w), D²(w), …` has a run of length `≥ 3`. -/
def Smooth (w : List Bool) : Prop := ∀ k, ∀ n ∈ rl (Dw^[k] w), n ≤ 2

lemma rl_cons (a : Bool) (w : List Bool) :
    rl (a :: w) = if w.head? = some a then bump (rl w) else 1 :: rl w := by
  cases w with
  | nil => rfl
  | cons b t =>
    simp only [rl, head?_cons, Option.some.injEq]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

lemma rl_head (a : Bool) (w : List Bool) : ∃ n r, rl (a :: w) = n :: r ∧ 1 ≤ n := by
  induction w generalizing a with
  | nil => exact ⟨1, [], rfl, le_rfl⟩
  | cons b t ih =>
    obtain ⟨n, r, hr, hn⟩ := ih b
    rw [rl_cons]; simp only [head?_cons, Option.some.injEq]
    split_ifs
    · rw [hr]; exact ⟨n + 1, r, rfl, by omega⟩
    · exact ⟨1, _, rfl, le_rfl⟩

lemma d1_suffix (r : List ℕ) : d1 r <:+ r := by
  unfold d1; split_ifs
  · exact tail_suffix r
  · exact suffix_refl _

lemma dl_prefix (r : List ℕ) : dl r <+: r := by
  unfold dl; split_ifs
  · exact dropLast_prefix r
  · exact prefix_refl _

lemma dl_append {p x : List ℕ} (hx : x ≠ []) : dl (p ++ x) = p ++ dl x := by
  unfold dl
  rw [getLast?_append_of_ne_nil _ hx, dropLast_append_of_ne_nil hx]
  split_ifs <;> rfl

lemma dl_mono_suffix {x y : List ℕ} (h : x <:+ y) : dl x <:+ dl y := by
  obtain ⟨p, rfl⟩ := h
  by_cases hx : x = []
  · subst hx; simp [dl]
  · rw [dl_append hx]; exact suffix_append _ _

/-- One-step suffix property of `D` (for a triple-free word). -/
lemma D_cons_suffix (a : Bool) (w : List Bool) (h : ∀ n ∈ rl (a :: w), n ≤ 2) :
    dl (d1 (rl w)) <:+ dl (d1 (rl (a :: w))) := by
  rw [rl_cons] at h ⊢
  split_ifs at h ⊢ with hw
  · cases w with
    | nil => simp at hw
    | cons b t =>
      obtain ⟨n, r, hr, hpos⟩ := rl_head b t
      rw [hr] at h ⊢
      simp only [bump, mem_cons] at h
      have := h (n + 1) (Or.inl rfl)
      obtain rfl : n = 1 := by omega
      have e2 : d1 (bump (1 :: r)) = 2 :: r := by simp [d1, bump]
      have e1 : d1 (1 :: r) = r := by simp [d1]
      rw [e1, e2]
      by_cases hr0 : r = []
      · subst hr0; simp [dl]
      · have := dl_append (p := [2]) hr0
        simp only [singleton_append] at this
        rw [this]; exact suffix_cons _ _
  · have e1 : d1 (1 :: rl w) = rl w := by simp [d1]
    rw [e1]; exact dl_mono_suffix (d1_suffix _)

lemma rl_mem_cons {a : Bool} {w : List Bool} {n : ℕ} (hn : n ∈ rl w) : ∃ m ∈ rl (a :: w), n ≤ m := by
  rw [rl_cons]; split_ifs
  · rcases e : rl w with _ | ⟨m, r⟩
    · simp [e] at hn
    · rw [e] at hn; simp only [bump, mem_cons] at hn ⊢
      rcases hn with rfl | hn
      · exact ⟨n + 1, Or.inl rfl, by omega⟩
      · exact ⟨n, Or.inr hn, le_rfl⟩
  · exact ⟨n, mem_cons_of_mem _ hn, le_rfl⟩

lemma rl_mem_suffix {u w : List Bool} (h : u <:+ w) {n : ℕ} (hn : n ∈ rl u) : ∃ m ∈ rl w, n ≤ m := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact ⟨n, hn, le_rfl⟩
  | cons a p ih =>
    obtain ⟨m, hm, hle⟩ := ih
    obtain ⟨m', hm', hle'⟩ := rl_mem_cons (a := a) hm
    exact ⟨m', hm', hle.trans hle'⟩

lemma tf_suffix {u w : List Bool} (h : u <:+ w) (hw : ∀ n ∈ rl w, n ≤ 2) : ∀ n ∈ rl u, n ≤ 2 := by
  intro n hn; obtain ⟨m, hm, hle⟩ := rl_mem_suffix h hn; exact hle.trans (hw m hm)

/-- `D` maps suffixes of a triple-free word to suffixes. -/
lemma Dw_suffix {u w : List Bool} (h : u <:+ w) (hw : ∀ n ∈ rl w, n ≤ 2) : Dw u <:+ Dw w := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact suffix_refl _
  | cons a p ih =>
    have h1 := ih (tf_suffix (suffix_cons a _) hw)
    have h2 := (D_cons_suffix a (p ++ u) hw).map (· == 2)
    exact h1.trans h2

/-- **Lemma 1, suffix half.** -/
theorem smooth_suffix {u w : List Bool} (h : u <:+ w) (hw : Smooth w) : Smooth u := by
  have key : ∀ k, Dw^[k] u <:+ Dw^[k] w := by
    intro k; induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Dw_suffix ih (hw k)
  intro k; exact tf_suffix (key k) (hw k)

/-- `bump` at the last entry. -/
def bumpL (r : List ℕ) : List ℕ := (bump r.reverse).reverse

lemma bump_bumpL (r : List ℕ) : bump (bumpL r) = bumpL (bump r) := by
  rcases r with _ | ⟨n, r⟩
  · rfl
  · rcases r.eq_nil_or_concat with rfl | ⟨m, k, rfl⟩
    · rfl
    · simp [bumpL, bump]

lemma bump_append {r : List ℕ} (h : r ≠ []) (s : List ℕ) : bump (r ++ s) = bump r ++ s := by
  rcases r with _ | ⟨n, r⟩
  · exact absurd rfl h
  · rfl

lemma bumpL_cons {r : List ℕ} (h : r ≠ []) (n : ℕ) : bumpL (n :: r) = n :: bumpL r := by
  unfold bumpL
  rw [reverse_cons, bump_append (by simpa using h)]; simp

lemma rl_ne_nil {w : List Bool} (h : w ≠ []) : rl w ≠ [] := by
  rcases w with _ | ⟨a, w⟩
  · exact absurd rfl h
  · obtain ⟨n, r, hr, -⟩ := rl_head a w; rw [hr]; simp

lemma rl_snoc (w : List Bool) (a : Bool) :
    rl (w ++ [a]) = if w.getLast? = some a then bumpL (rl w) else rl w ++ [1] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases w with _ | ⟨y, w⟩
    · by_cases h : a = x
      · subst h; simp [rl, bumpL, bump]
      · simp [rl, Ne.symm h]
    · rw [cons_append, rl_cons, ih, rl_cons x]
      have hne : rl (y :: w) ≠ [] := rl_ne_nil (by simp)
      simp only [cons_append, head?_cons, getLast?_cons_cons, Option.some.injEq]
      by_cases hl : (y :: w).getLast? = some a
      · simp only [hl, ↓reduceIte]
        by_cases hy : y = x
        · simp only [hy, ↓reduceIte, bump_bumpL]
        · simp only [hy, ↓reduceIte, bumpL_cons hne]
      · simp only [hl, ↓reduceIte]
        by_cases hy : y = x
        · subst hy; simp only [↓reduceIte, bump_append hne]
        · simp only [hy, ↓reduceIte, cons_append]

lemma rl_reverse (w : List Bool) : rl w.reverse = (rl w).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [reverse_cons, rl_snoc, rl_cons, getLast?_reverse, ih]
    split_ifs <;> simp [bumpL]

lemma getLast?_cons_snoc (a b : ℕ) (l : List ℕ) : (a :: (l ++ [b])).getLast? = some b := by
  rw [← cons_append, getLast?_append]; simp

lemma dropLast_cons_snoc (a b : ℕ) (l : List ℕ) : (a :: (l ++ [b])).dropLast = a :: l := by
  rw [← cons_append, dropLast_concat]

lemma d1_dl_reverse (r : List ℕ) : dl (d1 r.reverse) = (dl (d1 r)).reverse := by
  rcases r with _ | ⟨n, r⟩
  · rfl
  rcases r.eq_nil_or_concat with rfl | ⟨m, k, rfl⟩
  · by_cases h : n = 1 <;> simp [d1, dl, h]
  · rw [concat_eq_append]
    have e1 : (n :: (m ++ [k])).reverse = (k :: m.reverse) ++ [n] := by simp
    rw [e1]
    by_cases h1 : n = 1 <;> by_cases h2 : k = 1 <;>
      simp [d1, dl, h1, h2, -cons_append, getLast?_append, dropLast_append_of_ne_nil] <;>
      simp [getLast?_cons_snoc, dropLast_cons_snoc, h1, h2]

lemma Dw_reverse (w : List Bool) : Dw w.reverse = (Dw w).reverse := by
  simp [Dw, rl_reverse, d1_dl_reverse, map_reverse]

lemma iter_Dw_reverse (k : ℕ) (w : List Bool) : Dw^[k] w.reverse = (Dw^[k] w).reverse := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Dw_reverse]

lemma smooth_reverse {w : List Bool} (h : Smooth w) : Smooth w.reverse := by
  intro k n hn
  rw [iter_Dw_reverse, rl_reverse, mem_reverse] at hn
  exact h k n hn

/-- **Lemma 1, prefix half.** -/
theorem smooth_prefix {u w : List Bool} (h : u <+: w) (hw : Smooth w) : Smooth u := by
  have := smooth_suffix (reverse_suffix.mpr h) (smooth_reverse hw)
  simpa using smooth_reverse this

/-- **Lemma 1 (factor closure).** Every factor of a finite smooth word is finite smooth. -/
theorem smooth_infix {u w : List Bool} (h : u <:+: w) (hw : Smooth w) : Smooth u := by
  obtain ⟨s, t, rfl⟩ := h
  exact smooth_suffix (suffix_append s u) (smooth_prefix (prefix_append _ t) hw)

/-! ### Factors of `K` -/

lemma rl_rep_append (b : Bool) (y : List Bool) (hy : y.head? ≠ some b) :
    ∀ n, 1 ≤ n → rl (replicate n b ++ y) = n :: rl y
  | 1, _ => by rw [replicate_one, singleton_append, rl_cons]; simp only [hy, ↓reduceIte]
  | n + 2, _ => by
    rw [replicate_succ, cons_append, rl_cons, rl_rep_append b y hy (n + 1) (by omega)]
    simp [bump, replicate_succ]

lemma head?_E (c : Bool) (w : List Bool) : (E c w).head? ≠ some (!c) := by
  cases w with
  | nil => simp [E]
  | cons x w =>
    have : 0 < val x := by cases x <;> simp [val]
    obtain ⟨n, hn⟩ : ∃ n, val x = n + 1 := ⟨val x - 1, by omega⟩
    simp [E, hn, replicate_succ]

lemma rl_E (b : Bool) (w : List Bool) : rl (E b w) = w.map val := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    rw [E, rl_rep_append b _ (by simpa using head?_E (!b) w) _ (by cases x <;> simp [val]), ih]
    rfl

lemma Dw_E_infix (b : Bool) (w : List Bool) : Dw (E b w) <:+: w := by
  have h1 : dl (d1 (w.map val)) <:+: w.map val :=
    ((dl_prefix _).isInfix).trans (d1_suffix _).isInfix
  have h2 := h1.map (· == 2)
  have e : (w.map val).map (· == 2) = w := by
    rw [map_map]; conv_rhs => rw [← map_id w]
    congr 1; funext x; cases x <;> rfl
  rw [e] at h2
  simpa [Dw, rl_E] using h2

lemma smooth_E {w : List Bool} (hw : Smooth w) (b : Bool) : Smooth (E b w) := by
  intro k
  cases k with
  | zero =>
    intro n hn
    simp only [Function.iterate_zero, id, rl_E, mem_map] at hn
    obtain ⟨x, -, rfl⟩ := hn; cases x <;> simp [val]
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact smooth_infix (Dw_E_infix b w) hw k

lemma smooth_of_iter {w : List Bool} (K : ℕ) (hK : Dw^[K] w = [])
    (h : ∀ k < K, ∀ n ∈ rl (Dw^[k] w), n ≤ 2) : Smooth w := by
  intro k n hn
  rcases Nat.lt_or_ge k K with hk | hk
  · exact h k hk n hn
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have e : ∀ j, Dw^[j] ([] : List Bool) = [] := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [add_comm, Function.iterate_add_apply, hK, e] at hn
    simp [rl] at hn

lemma pre_three : pre 3 = [false, true, true] := by decide

lemma smooth_pre_three : Smooth (pre 3) := by
  rw [pre_three]; exact smooth_of_iter 2 (by decide) (by decide)

/-- **Lemma 1 for `K`**: every prefix of `K` is finite smooth. -/
theorem smooth_pre (n : ℕ) : Smooth (pre n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · exact smooth_prefix ⟨_, (pre_append_seg (show n ≤ 3 by omega))⟩ smooth_pre_three
    · have hg := FC.run_grow 0 (n - 1)
      rw [P_zero, zero_add] at hg
      have hP : n ≤ P (n - 1) := by omega
      have hs := smooth_E (ih (n - 1) (by omega)) false
      rw [E_pre] at hs
      exact smooth_prefix ⟨_, pre_append_seg hP⟩ hs

/-- **Lemma 1 for `K`**: every finite factor of `K` is finite smooth. -/
theorem smooth_seg (a b : ℕ) : Smooth (seg a b) :=
  smooth_suffix (drop_suffix a (pre b)) (smooth_pre b)

/-! ### Lemma 2 (passage) -/

/-- **Lemma 2 (passage), abstract form.** A cost `c s x` of an input word `x` from state `s`,
additive along concatenation (`next s u` is the state reached after `u`); states restricted to a
class `G` closed under `next`; admissible words `Sm` closed under suffixes. If every *live* word
(admissible, every nonempty prefix of strictly positive cost) costs at most `B`, then every
admissible word does. -/
theorem passage {S α : Type*} (c : S → List α → ℤ) (next : S → List α → S) (G : S → Prop)
    (hG : ∀ s u, G s → G (next s u))
    (hadd : ∀ s u v, c s (u ++ v) = c s u + c (next s u) v) (Sm : List α → Prop)
    (hsuf : ∀ u v, Sm (u ++ v) → Sm v) (B : ℤ)
    (hlive : ∀ s, G s → ∀ x, Sm x → (∀ p q, x = p ++ q → p ≠ [] → 0 < c s p) → c s x ≤ B) :
    ∀ s, G s → ∀ x, Sm x → c s x ≤ B := by
  intro s hs x
  induction h : x.length using Nat.strong_induction_on generalizing s x with
  | _ n ih =>
    intro hx
    by_cases hp : ∃ p q, x = p ++ q ∧ p ≠ [] ∧ c s p ≤ 0
    · obtain ⟨p, q, rfl, hne, hc⟩ := hp
      have hlen : q.length < n := by
        rw [← h, length_append]
        have := length_pos_iff.mpr hne
        omega
      rw [hadd]
      have := ih q.length hlen (next s p) (hG s p hs) q rfl (hsuf p q hx)
      linarith
    · push Not at hp
      exact hlive s hs x hx (fun p q hpq hne => hp p q hpq hne)

/-! ### The 28-level machine -/

/-- The machine's cost of input `x` from state `ts` (a list of 28 phases, top level first):
`10⁶·σ·D − 50·L` over the counted levels `1,…,15`, which emit `Wf x (ts.take j)`, `j = 14,…,28`. -/
def cost (σ : ℤ) (ts x : List Bool) : ℤ :=
  ∑ j ∈ Finset.Ico 14 29,
    (1000000 * σ * d (Wf x (ts.take j)) - 50 * ((Wf x (ts.take j)).length : ℤ))

lemma Bf_take (u : List Bool) : ∀ (ts : List Bool) (j : ℕ), Bf u (ts.take j) = (Bf u ts).take j := by
  intro ts
  induction ts generalizing u with
  | nil => intro j; simp
  | cons t ts ih =>
    intro j; cases j with
    | zero => simp
    | succ j => simp [ih]

lemma length_Bf (u : List Bool) (ts : List Bool) : (Bf u ts).length = ts.length := by
  induction ts generalizing u with
  | nil => rfl
  | cons t ts ih => simp [ih]

lemma cost_append (σ : ℤ) (ts u v : List Bool) :
    cost σ ts (u ++ v) = cost σ ts u + cost σ (Bf u ts) v := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Wf_append, d_append, length_append, Bf_take]
  push_cast; ring

/-- A live word from state `ts`. -/
def Live (σ : ℤ) (ts x : List Bool) : Prop :=
  Smooth x ∧ ∀ p q, x = p ++ q → p ≠ [] → 0 < cost σ ts p

/-- **Theorem A** (computer-assisted; a hypothesis in this file, proved with `native_decide` in
`DensityRun/Main.lean`): from every one of the `2^28` states,
every live word costs at most `B`. The published search gives this for `σ = +1` with
`B = 3588876400` and for `σ = −1` with `B = 3391681950`. -/
def ThmA (σ B : ℤ) : Prop := ∀ ts : List Bool, ts.length = 28 → ∀ x, Live σ ts x → cost σ ts x ≤ B

/-- **Lemma 2 (passage)** for the machine: under Theorem A, every finite smooth input word, from
every state, costs at most `B`. -/
theorem lemma2 {σ B : ℤ} (hA : ThmA σ B) :
    ∀ ts : List Bool, ts.length = 28 → ∀ x, Smooth x → cost σ ts x ≤ B :=
  passage (cost σ) (fun ts u => Bf u ts) (fun ts => ts.length = 28)
    (fun s u hs => (length_Bf u s).trans hs)
    (cost_append σ) Smooth (fun u v h => smooth_suffix (suffix_append u v) h) B
    (fun ts hts x hx hp => hA ts hts x ⟨hx, hp⟩)

lemma Wf_nil_word (ts : List Bool) : Wf [] ts = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [E] using ih

lemma ThmA_nonneg {σ B : ℤ} (hA : ThmA σ B) : 0 ≤ B := by
  have := hA (List.replicate 28 false) (by simp) [] ⟨smooth_seg 0 0, fun p q h hp => by
    simp at h; exact absurd h.1 hp⟩
  simpa [cost, Wf_nil_word, d] using this

/-! ### Theorem B (transfer to `K`) -/

/-- `f(n) = 10⁶·(σΔ(n) − 0.00005·n)` with `Δ(n) = #₂ − #₁` in the first `n` letters. -/
def F (σ : ℤ) (n : ℕ) : ℤ := 1000000 * σ * d (pre n) - 50 * (n : ℤ)

lemma d_seg {x y : ℕ} (h : x ≤ y) : d (seg x y) = d (pre y) - d (pre x) := by
  have := congrArg d (pre_append_seg h); rw [d_append] at this; linarith

/-- The machine started in the state `phs 28 a` on the top word `K(a, P(a)]` emits, on its counted
levels, exactly the rows of `K` between `P^14(a)` and `P^29(a)`. -/
lemma cost_K (σ : ℤ) (a : ℕ) :
    cost σ (phs 28 a) (seg a (P a)) = F σ (P^[29] a) - F σ (P^[14] a) := by
  have hterm : ∀ j ∈ Finset.Ico 14 29,
      (1000000 * σ * d (Wf (seg a (P a)) ((phs 28 a).take j))
        - 50 * ((Wf (seg a (P a)) ((phs 28 a).take j)).length : ℤ))
      = F σ (P^[j + 1] a) - F σ (P^[j] a) := by
    intro j hj
    have hj28 : j ≤ 28 := by simp at hj; omega
    rw [take_phs hj28, Wf_seg j (le_P a), ← Function.iterate_succ_apply P j a,
      length_seg]
    have hle : P^[j] a ≤ P^[j + 1] a := by
      rw [Function.iterate_succ_apply']; exact le_P _
    rw [d_seg hle, F, F, Nat.cast_sub hle]; ring
  unfold cost
  rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring_nf

/-- Inequality (T): `f(P^29(a)) ≤ f(P^14(a)) + B`. -/
theorem ineqT {σ B : ℤ} (hA : ThmA σ B) (a : ℕ) : F σ (P^[29] a) ≤ F σ (P^[14] a) + B := by
  have := lemma2 hA (phs 28 a) (length_phs 28 a) _ (smooth_seg a (P a))
  rw [cost_K] at this; linarith

lemma d_single (b : Bool) : d [b] = 1 ∨ d [b] = -1 := by cases b <;> simp [d]

lemma F_succ_le {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : F σ (n + 1) ≤ F σ n + 1000000 := by
  unfold F
  rw [pre_succ, d_append]
  rcases hσ with rfl | rfl <;> rcases d_single (k n) with h | h <;> rw [h] <;> push_cast <;> linarith

lemma F_le_add {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {M N : ℕ} (h : M ≤ N) :
    F σ N ≤ F σ M + 1000000 * ((N - M : ℕ) : ℤ) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    have := F_succ_le hσ N
    rw [show N + 1 - M = (N - M) + 1 by omega]; push_cast at ih ⊢; linarith

lemma F_le {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : F σ n ≤ 1000000 * n := by
  have := F_le_add hσ (Nat.zero_le n)
  have h0 : F σ 0 = 0 := by simp [F, d, pre, kpUntil]
  simpa [h0] using this

lemma P_iter_zero (j : ℕ) : P^[j] 0 = 0 := Function.iterate_fixed P_zero j

/-- `P^15(M) ≥ 2M` for `M ≥ 3` (from `P(n) ≥ n + ⌊n/3⌋`). -/
lemma two_le_P15 {M : ℕ} (hM : 3 ≤ M) : 2 * M ≤ P^[15] M := by
  have step : ∀ m, 3 ≤ m → 3 ≤ P m ∧ 4 * (m - 2) ≤ 3 * (P m - 2) := by
    intro m hm
    have := FC.run_grow 0 m; rw [P_zero, zero_add] at this; omega
  have key : ∀ j, 3 ≤ P^[j] M ∧ 4 ^ j * (M - 2) ≤ 3 ^ j * (P^[j] M - 2) := by
    intro j; induction j with
    | zero => simpa using hM
    | succ j ih =>
      obtain ⟨h3, hj⟩ := ih
      obtain ⟨h3', hs⟩ := step _ h3
      rw [Function.iterate_succ_apply']
      refine ⟨h3', ?_⟩
      calc 4 ^ (j + 1) * (M - 2) = 4 * (4 ^ j * (M - 2)) := by ring
        _ ≤ 4 * (3 ^ j * (P^[j] M - 2)) := Nat.mul_le_mul_left _ hj
        _ = 3 ^ j * (4 * (P^[j] M - 2)) := by ring
        _ ≤ 3 ^ j * (3 * (P (P^[j] M) - 2)) := Nat.mul_le_mul_left _ hs
        _ = 3 ^ (j + 1) * (P (P^[j] M) - 2) := by ring
  have := (key 15).2
  rw [show (4 : ℕ) ^ 15 = 1073741824 from rfl, show (3 : ℕ) ^ 15 = 14348907 from rfl] at this
  omega

/-- **Theorem B, quantitative form.** Under Theorem A for the sign `σ`,
`10⁶·σΔ(N) − 50·N ≤ 2·10⁶ + (B + 10⁶·2^29)·log₂ N` for every `N`; that is,
`σΔ(N) ≤ 0.00005·N + O(log N)`. -/
theorem thmB {σ B : ℤ} (hσ : σ = 1 ∨ σ = -1) (hA : ThmA σ B) :
    ∀ N, F σ N ≤ 2000000 + (B + 1000000 * 2 ^ 29) * (Nat.log 2 N : ℤ) := by
  have hB := ThmA_nonneg hA
  have hC : 0 ≤ B + 1000000 * 2 ^ 29 := by positivity
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 2 with hN | hN
    · have := F_le hσ N
      have : (N : ℤ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
      nlinarith [Nat.cast_nonneg (α := ℤ) (Nat.log 2 N)]
    set a := Nat.findGreatest (fun a => P^[29] a ≤ N) N with ha
    have h1 : P^[29] a ≤ N := Nat.findGreatest_spec (P := fun a => P^[29] a ≤ N)
      (Nat.zero_le N) (by simp [P_iter_zero])
    have h2 : N < P^[29] (a + 1) := by
      by_contra hc; push Not at hc
      by_cases hle : a + 1 ≤ N
      · exact Nat.findGreatest_is_greatest (P := fun a => P^[29] a ≤ N) (Nat.lt_succ_self a) hle hc
      · have := le_P_iter 29 (a + 1); omega
    have h3 := iter_sub_le 29 (show a ≤ a + 1 by omega)
    have hgap : N - P^[29] a ≤ 2 ^ 29 := by
      rw [show a + 1 - a = 1 by omega, mul_one] at h3; omega
    have hT := ineqT hA a
    have hstep := F_le_add hσ h1
    have hgapZ : ((N - P^[29] a : ℕ) : ℤ) ≤ 2 ^ 29 := by exact_mod_cast hgap
    set M := P^[14] a with hM
    have h29 : P^[29] a = P^[15] M := by
      rw [hM, ← Function.iterate_add_apply]
    have hlogN : 1 ≤ Nat.log 2 N := Nat.log_pos (by norm_num) hN
    have hbase : F σ N ≤ F σ M + (B + 1000000 * 2 ^ 29) := by nlinarith
    rcases Nat.lt_or_ge M 3 with hM3 | hM3
    · have := F_le hσ M
      have : (M : ℤ) ≤ 2 := by exact_mod_cast (show M ≤ 2 by omega)
      have : (1 : ℤ) ≤ Nat.log 2 N := by exact_mod_cast hlogN
      nlinarith
    · have h2M := two_le_P15 hM3
      have hMN : 2 * M ≤ N := by rw [h29] at h1; omega
      have ihM := ih M (by omega)
      have hlog : Nat.log 2 M + 1 ≤ Nat.log 2 N := by
        rw [← Nat.log_mul_base (by norm_num) (by omega)]
        exact Nat.log_mono_right (by omega)
      have : ((Nat.log 2 M : ℕ) : ℤ) + 1 ≤ Nat.log 2 N := by exact_mod_cast hlog
      nlinarith

open Filter in
lemma eventually_log_le (c0 C : ℝ) (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, c0 + C * (Nat.log 2 N : ℝ) ≤ δ * N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hc : 0 < δ * Real.log 2 / (2 * (C + 1)) := by positivity
  filter_upwards [hlo.bound hc, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * c0 / δ),
    eventually_ge_atTop 1] with N hN hN0 hN1
  simp only [Function.comp, id, Real.norm_eq_abs] at hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [abs_of_pos hNpos] at hN
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    have := Real.natLog_le_logb N 2; simpa [Real.logb] using this
  have hlogabs : Real.log N ≤ |Real.log N| := le_abs_self _
  have e1 : C * (Nat.log 2 N : ℝ) ≤ C * (Real.log N / Real.log 2) := mul_le_mul_of_nonneg_left hlog hC
  have e2 : C * (Real.log N / Real.log 2) ≤ δ / 2 * N := by
    rw [mul_div_assoc', div_le_iff₀ hl2]
    have : Real.log N ≤ δ * Real.log 2 / (2 * (C + 1)) * N := hlogabs.trans hN
    have h3 : C * Real.log N ≤ C * (δ * Real.log 2 / (2 * (C + 1)) * N) :=
      mul_le_mul_of_nonneg_left this hC
    have h4 : C * (δ * Real.log 2 / (2 * (C + 1)) * N) ≤ δ / 2 * N * Real.log 2 := by
      have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hrw : C * (δ * Real.log 2 / (2 * (C + 1)) * N) = C / (C + 1) * (δ / 2 * N * Real.log 2) := by
        field_simp
      rw [hrw]
      exact mul_le_of_le_one_left (by positivity) this
    linarith
  have e3 : c0 ≤ δ / 2 * N := by
    rw [div_le_iff₀ hδ] at hN0; linarith
  linarith

/-- The frequency of the letter 2 among the first `N` letters of `K`. -/
noncomputable def q (N : ℕ) : ℝ := ((N : ℝ) + d (pre N)) / (2 * N)

open Filter in
/-- **Theorem B (density bound).** Assume Theorem A for both signs. Then for every `ε > 0`,
eventually `0.499975 − ε ≤ q(N) ≤ 0.500025 + ε`; that is,
`0.499975 ≤ liminf q(N) ≤ limsup q(N) ≤ 0.500025` (and likewise for the letter 1, whose
frequency is `1 − q(N)`). -/
theorem density_bound {B₁ B₂ : ℤ} (h₁ : ThmA 1 B₁) (h₂ : ThmA (-1) B₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (499975 / 1000000 : ℝ) - ε ≤ q N ∧ q N ≤ 500025 / 1000000 + ε := by
  have t1 := thmB (Or.inl rfl) h₁
  have t2 := thmB (Or.inr rfl) h₂
  have hB1 := ThmA_nonneg h₁
  have hB2 := ThmA_nonneg h₂
  have hδ : (0 : ℝ) < 2000000 * ε := by positivity
  filter_upwards [eventually_log_le 2000000 ((B₁ : ℝ) + 1000000 * 2 ^ 29) (by positivity) hδ,
    eventually_log_le 2000000 ((B₂ : ℝ) + 1000000 * 2 ^ 29) (by positivity) hδ,
    eventually_ge_atTop 1] with N e1 e2 hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have a1 : (F 1 N : ℝ) ≤ 2000000 + ((B₁ : ℝ) + 1000000 * 2 ^ 29) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast t1 N
  have a2 : (F (-1) N : ℝ) ≤ 2000000 + ((B₂ : ℝ) + 1000000 * 2 ^ 29) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast t2 N
  simp only [F] at a1 a2
  push_cast at a1 a2
  unfold q
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

end Kol.DB
