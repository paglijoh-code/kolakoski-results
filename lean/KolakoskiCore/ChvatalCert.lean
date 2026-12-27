/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.Parity
import KolakoskiCore.Crossing
import KolakoskiCore.RangeF4
import KolakoskiCore.NoAffineTrendMain
import Foundations.Combinatorics.PotentialBound

/-!
# [Ch] Chvátal's density bound, by a checked potential certificate

Chvátal (*Notes on the Kolakoski sequence*, DIMACS TR 93-84, 1993) bounds the upper densities of
1s and of 2s in `K` by `0.50084`: the letters of any `d`-feasible sequence are, after a prefix, the
edge labels of a walk in a graph `G_d` on `2^d` types, and the largest content-to-weight ratio of a
cycle of `G_22` is `u₂₂ = 616904/1231743 < 0.50084`.

Here the same graph appears as the depth-`D` expansion machine of the project (`Wf`, `Bf`): its
state is a list of `D` phases, reading the letter `x` in state `s` emits the block `Wf [x] s` and
moves to `Bf [x] s`. (Its cycle ratios are Chvátal's `u_{D+1}`: at `D = 17` the maximum is
`28157/56097 = u₁₈`.) For the gain `b·#₁ − a·|·|` of a block, a potential `π` on the `2^D` states
with `π s + gain ≤ π (Bf [x] s)` bounds the gain of every input by `max π − min π`
(`PotentialBound.gainSum_le`).

* `lev a b k`: the tables of `Bf [c] u` (coded) and of the gain of `Wf [c] u` for all `|u| = k`,
  by the recursion `Bf [c] (u₀ :: u') = ¬u₀ :: Bf [u₀]^{val c} u'`; `lev_good` proves the tables.
* `check D a b R`: builds the depth-`D` tables, computes a potential by Bellman–Ford, and checks
  the `2^{D+1}` edge inequalities and the range `[0, R]`. `bound_of_check` is its correctness.
* `cert`: `check 21 12521 25000 800000 = true`, by `native_decide` (**flagged**: the kernel cannot
  evaluate tables of `2^22` entries in reasonable time).
  `check_small` runs the same checker in the kernel at depth 4.
* `count_le`: `25000·#₂(pre N) ≤ 12521·N + C` and the same for `#₁`, for every `N`.
-/

namespace Kol.Ch

open Kol List

/-! ### Coding phase lists -/

/-- Binary code of a phase list, head = bit 0. -/
def enc : List Bool → ℕ
  | [] => 0
  | t :: ts => t.toNat + 2 * enc ts

lemma enc_lt : ∀ ts : List Bool, enc ts < 2 ^ ts.length
  | [] => by simp [enc]
  | t :: ts => by
    have := enc_lt ts
    have : t.toNat ≤ 1 := Bool.toNat_le t
    simp only [enc, length_cons, pow_succ]
    omega

lemma length_Bf (u : List Bool) : ∀ ts : List Bool, (Bf u ts).length = ts.length
  | [] => rfl
  | t :: ts => by simp [Bf, length_Bf _ ts]

lemma Wf_nil : ∀ ts : List Bool, Wf [] ts = []
  | [] => rfl
  | _ :: ts => Wf_nil ts

lemma Bf_nil : ∀ ts : List Bool, Bf [] ts = ts
  | [] => rfl
  | t :: ts => by simp [Bf, E, Bf_nil ts]

/-! ### Gains and the level tables -/

/-- Gain of a word: `b·#₁ − a·length` (the letter `1` is `false`). -/
def gw (a b : ℤ) (w : List Bool) : ℤ := b * (w.count false : ℤ) - a * (w.length : ℤ)

lemma gw_append (a b : ℤ) (u v : List Bool) : gw a b (u ++ v) = gw a b u + gw a b v := by
  simp only [gw, count_append, length_append]; push_cast; ring

/-- Gain of the block of the letter `x` in state `s`. -/
def gam (a b : ℤ) (s : List Bool) (x : Bool) : ℤ := gw a b (Wf [x] s)

/-- A level table: coded `Bf [c] u` and the gain of `Wf [c] u`, at index `c + 2·enc u`. -/
structure Lv where
  G : Array ℕ
  γ : Array ℤ

/-- Level `0`: `Wf [c] [] = [c]`. -/
def lv0 (a b : ℤ) : Lv := ⟨#[0, 0], #[b - a, -a]⟩

/-- One level up: `Bf [c] (u₀ :: u') = ¬u₀ :: Bf [u₀]^{val c} u'`, and the gain adds up along
`Wf [c] (u₀ :: u') = Wf [u₀] u' ++ (Wf [u₀] (Bf [u₀] u') if c = 2)`. -/
def lvStep (k : ℕ) (p : Lv) : Lv :=
  ⟨Array.ofFn (n := 2 ^ (k + 2)) fun i =>
      if i.1 % 2 = 0 then (1 - i.1 / 2 % 2) + 2 * p.G[i.1 / 2]!
      else (1 - i.1 / 2 % 2) + 2 * p.G[i.1 / 2 % 2 + 2 * p.G[i.1 / 2]!]!,
   Array.ofFn (n := 2 ^ (k + 2)) fun i =>
      if i.1 % 2 = 0 then p.γ[i.1 / 2]!
      else p.γ[i.1 / 2]! + p.γ[i.1 / 2 % 2 + 2 * p.G[i.1 / 2]!]!⟩

/-- The tables at depth `k`. -/
def lev (a b : ℤ) : ℕ → Lv
  | 0 => lv0 a b
  | k + 1 => lvStep k (lev a b k)

/-- The tables are right. -/
def Good (a b : ℤ) (k : ℕ) (p : Lv) : Prop :=
  ∀ (c : Bool) (u : List Bool), u.length = k →
    p.G[c.toNat + 2 * enc u]! = enc (Bf [c] u) ∧ p.γ[c.toNat + 2 * enc u]! = gam a b u c

lemma good_zero (a b : ℤ) : Good a b 0 (lv0 a b) := by
  intro c u hu
  rw [length_eq_zero_iff] at hu; subst hu
  cases c <;> simp [lv0, enc, Bf, gam, gw, Wf]

lemma ofFn_get! {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, h⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using h), Array.getElem_ofFn]

lemma Bf_single_cons (c u0 : Bool) (u' : List Bool) :
    Bf [c] (u0 :: u') = (!u0) :: (if c then Bf [u0] (Bf [u0] u') else Bf [u0] u') := by
  cases c
  · simp [Bf, E, val]
  · have : Bf [true] (u0 :: u') = (!u0) :: Bf ([u0] ++ [u0]) u' := by simp [Bf, E, val]
    rw [this, Bf_append]; rfl

lemma Wf_single_cons (c u0 : Bool) (u' : List Bool) :
    Wf [c] (u0 :: u') = if c then Wf [u0] u' ++ Wf [u0] (Bf [u0] u') else Wf [u0] u' := by
  cases c
  · rfl
  · show Wf ([u0] ++ [u0]) u' = _
    rw [Wf_append]; rfl

lemma good_succ (a b : ℤ) (k : ℕ) (p : Lv) (hp : Good a b k p) :
    Good a b (k + 1) (lvStep k p) := by
  intro c u hu
  obtain ⟨u0, u', rfl⟩ : ∃ u0 u', u = u0 :: u' := by
    cases u with
    | nil => simp at hu
    | cons x w => exact ⟨x, w, rfl⟩
  have hu' : u'.length = k := by simpa using hu
  have hlt : c.toNat + 2 * enc (u0 :: u') < 2 ^ (k + 2) := by
    have := enc_lt (u0 :: u'); rw [hu] at this
    have : c.toNat ≤ 1 := Bool.toNat_le c
    rw [pow_succ]; omega
  have hc : (c.toNat + 2 * enc (u0 :: u')) % 2 = c.toNat := by
    have : c.toNat ≤ 1 := Bool.toNat_le c
    omega
  have hd : (c.toNat + 2 * enc (u0 :: u')) / 2 = u0.toNat + 2 * enc u' := by
    have : c.toNat ≤ 1 := Bool.toNat_le c
    simp only [enc]; omega
  have hd0 : (u0.toNat + 2 * enc u') % 2 = u0.toNat := by
    have : u0.toNat ≤ 1 := Bool.toNat_le u0
    omega
  obtain ⟨hG1, hγ1⟩ := hp u0 u' hu'
  have hlen : (Bf [u0] u').length = k := by rw [length_Bf, hu']
  obtain ⟨hG2, hγ2⟩ := hp u0 (Bf [u0] u') hlen
  have hnot : 1 - u0.toNat = (!u0).toNat := by cases u0 <;> rfl
  constructor
  · rw [lvStep, ofFn_get! _ hlt]
    have hd' : (c.toNat + 2 * enc (u0 :: u')) / 2 % 2 = u0.toNat := by rw [hd, hd0]
    rw [hd', hnot, hd, hG1, Bf_single_cons]
    simp only [hG2]
    cases c
    · simp [enc]
    · simp [enc]
  · rw [lvStep, ofFn_get! _ hlt]
    simp only [hc, hd, hd0, hG1, hγ1, hγ2, gam, Wf_single_cons]
    cases c <;> simp [gw_append]

lemma lev_good (a b : ℤ) : ∀ k, Good a b k (lev a b k)
  | 0 => good_zero a b
  | k + 1 => good_succ a b k _ (lev_good a b k)

/-! ### The checker -/

/-- One Bellman–Ford pass over the `m` edges (in place). -/
def relax (p : Lv) (m : ℕ) (π0 : Array ℤ) : Array ℤ × Bool := Id.run do
  let mut π := π0
  let mut ch := false
  for i in [0:m] do
    let v := π[i / 2]! + p.γ[i]!
    let t := p.G[i]!
    if π[t]! < v then
      π := π.set! t v
      ch := true
  return (π, ch)

/-- Bellman–Ford with fuel (longest paths from `0`). -/
def bf (p : Lv) (m : ℕ) : ℕ → Array ℤ → Array ℤ
  | 0, π => π
  | f + 1, π => let r := relax p m π; if r.2 then bf p m f r.1 else r.1

/-- The certificate check at depth `D`: every edge inequality holds for the computed potential,
and the potential lies in `[0, R]`. -/
def check (D : ℕ) (a b R : ℤ) : Bool :=
  let p := lev a b D
  let π := bf p (2 ^ (D + 1)) 1000 (Array.replicate (2 ^ D) 0)
  (List.range (2 ^ (D + 1))).all (fun i => decide (π[i / 2]! + p.γ[i]! ≤ π[p.G[i]!]!)) &&
    (List.range (2 ^ D)).all (fun j => decide (0 ≤ π[j]! ∧ π[j]! ≤ R))

/-- Gain of reading the word `w` from the state `s` at the bottom level. -/
def gainW (a b : ℤ) (s w : List Bool) : ℤ := gw a b (Wf w s)

lemma gainW_eq (a b : ℤ) : ∀ (w s : List Bool),
    gainW a b s w = PotentialBound.gainSum (fun s x => Bf [x] s) (gam a b) s w
  | [], s => by simp [gainW, Wf_nil, gw]
  | x :: w, s => by
    rw [PotentialBound.gainSum_cons, ← gainW_eq a b w, gainW, gainW, gam,
      show x :: w = [x] ++ w from rfl, Wf_append, gw_append]

lemma foldl_Bf : ∀ (w s : List Bool), w.foldl (fun s x => Bf [x] s) s = Bf w s
  | [], s => by simp [Bf_nil]
  | x :: w, s => by
    rw [foldl_cons, foldl_Bf w, show x :: w = [x] ++ w from rfl, Bf_append]

/-- **Correctness of the checker.** From every state of length `D`, every input word gains at
most `R`. -/
theorem bound_of_check {D : ℕ} {a b R : ℤ} (h : check D a b R = true) (s : List Bool)
    (hs : s.length = D) (w : List Bool) : gainW a b s w ≤ R := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨hE, hR⟩ := h
  set p := lev a b D
  set π := bf p (2 ^ (D + 1)) 1000 (Array.replicate (2 ^ D) 0)
  have hp := lev_good a b D
  have key := PotentialBound.gainSum_le (fun s x => Bf [x] s) (gam a b) (fun s => π[enc s]!)
    (fun s => s.length = D) (fun s x hs => by simp [length_Bf, hs])
    (fun s x hs => by
      have hi : x.toNat + 2 * enc s < 2 ^ (D + 1) := by
        have := enc_lt s; rw [hs] at this
        have : x.toNat ≤ 1 := Bool.toNat_le x
        rw [pow_succ]; omega
      have e := hE _ hi
      obtain ⟨hG, hγ⟩ := hp x s hs
      have hd : (x.toNat + 2 * enc s) / 2 = enc s := by
        have : x.toNat ≤ 1 := Bool.toNat_le x
        omega
      rw [hd, hG, hγ] at e
      exact e)
    (m := 0) (M := R)
    (fun s hs => (hR _ (by have := enc_lt s; rwa [hs] at this)).1)
    (fun s hs => (hR _ (by have := enc_lt s; rwa [hs] at this)).2) w hs
  rw [gainW_eq]; simpa using key

/-! ### The certificate and the counts -/

/-- The checker in the kernel, at depth 4 (density `5/9`). -/
theorem check_small : check 4 5 9 100 = true := by decide +kernel

/-- **The certificate** (Chvátal's `u₂₂`, through the depth-21 machine): from every state, every
input gains `25000·#₁ − 12521·length ≤ 800000`. **Flagged: `native_decide`** (the tables have
`2^22` entries; see the module doc). -/
theorem cert : check 21 12521 25000 800000 = true := by native_decide

/-- `K` reads itself: expanding `pre n` along `D` phases `false` gives `pre (P^[D] n)`. -/
lemma Wf_rep (n : ℕ) : ∀ D, Wf (pre n) (replicate D false) = pre (P^[D] n)
  | 0 => by simp
  | D + 1 => by
    rw [replicate_succ, Wf, E_pre, Wf_rep (P n) D, Function.iterate_succ_apply]

/-- With the last phase flipped the output is the complement. -/
lemma Wf_rep_comp (n D : ℕ) :
    Wf (pre n) (replicate D false ++ [true]) = comp (pre (P^[D + 1] n)) := by
  rw [Wf_snoc, Wf_rep, show true = !false from rfl, E_not, E_pre, ← Function.iterate_succ_apply' P]

lemma count_comp (x : Bool) (w : List Bool) : (comp w).count x = w.count (!x) := by
  induction w with
  | nil => rfl
  | cons y w ih => cases x <;> cases y <;> simp_all [comp]

/-- The certificate along `K` at the cuts `P^[21] n`, for both letters. -/
lemma count_iter (x : Bool) (n : ℕ) :
    25000 * ((pre (P^[21] n)).count x : ℤ) ≤ 12521 * (P^[21] n : ℤ) + 800000 := by
  have hlen := length_pre (P^[21] n)
  cases x
  · have h := bound_of_check cert (replicate 21 false) (by simp) (pre n)
    simp only [gainW, gw, Wf_rep, hlen] at h
    linarith
  · have h := bound_of_check cert (replicate 20 false ++ [true]) (by simp) (pre n)
    simp only [gainW, gw, Wf_rep_comp, length_comp, hlen, count_comp, Bool.not_false] at h
    linarith

/-- Between consecutive cuts: every `N` has a cut `P^[21] n` in `[N, N + 2^21]`. -/
lemma exists_cut (N : ℕ) : ∃ n, N ≤ P^[21] n ∧ P^[21] n ≤ N + 2 ^ 21 := by
  have hex : ∃ n, N ≤ P^[21] n := ⟨N, le_P_iter 21 N⟩
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, N ≤ P^[21] n ∧ ∀ m < n, ¬ N ≤ P^[21] m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  refine ⟨n, hn, ?_⟩
  rcases n with _ | m
  · have : P^[21] 0 = 0 := Function.iterate_fixed P_zero 21
    rw [this]; omega
  · have hlt := hmin m (Nat.lt_succ_self m)
    have h3 : P^[21] (m + 1) - P^[21] m ≤ 2 ^ 21 := by
      simpa using iter_sub_le 21 (Nat.le_succ m)
    omega

/-- **Chvátal's counts.** In every prefix of `K` of length `N`, each letter occurs at most
`(12521·N + C)/25000` times, `C = 12521·2^21 + 800000`. -/
theorem count_le (x : Bool) (N : ℕ) :
    25000 * ((pre N).count x : ℤ) ≤ 12521 * N + (12521 * 2 ^ 21 + 800000) := by
  obtain ⟨n, h1, h2⟩ := exists_cut N
  have hpre : (pre N).count x ≤ (pre (P^[21] n)).count x := by
    rw [pre_take h1]; exact (take_sublist _ _).count_le x
  have := count_iter x n
  have h1' : ((pre N).count x : ℤ) ≤ (pre (P^[21] n)).count x := by exact_mod_cast hpre
  have h2' : (P^[21] n : ℤ) ≤ N + 2 ^ 21 := by exact_mod_cast h2
  linarith

end Kol.Ch

namespace Kol.NAT

open Filter

/-- **[Ch] proved** (via `Kol.Ch.cert`, flagged `native_decide`). -/
theorem chvatalBound : ChvatalBound := by
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, ((12521 * 2 ^ 21 + 800000 : ℕ) : ℝ) / 25000 ≤ ε * n := by
    obtain ⟨M, hM⟩ := exists_nat_gt (((12521 * 2 ^ 21 + 800000 : ℕ) : ℝ) / 25000 / ε)
    refine eventually_atTop.2 ⟨M, fun n hn => ?_⟩
    rw [div_lt_iff₀ hε] at hM
    have : (M : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  filter_upwards [hev] with n hn
  have hv := valsum_eq (pre n)
  have hc := List.count_true_add_count_false (pre n)
  rw [length_pre] at hv hc
  have hP : (P n : ℝ) = n + (pre n).count true := by
    rw [P, hv]; push_cast; ring
  have hc' : ((pre n).count true : ℝ) + (pre n).count false = n := by exact_mod_cast hc
  have ht := Kol.Ch.count_le true n
  have hf := Kol.Ch.count_le false n
  have ht' : (25000 : ℝ) * (pre n).count true ≤ 12521 * n + (12521 * 2 ^ 21 + 800000 : ℕ) := by
    exact_mod_cast ht
  have hf' : (25000 : ℝ) * (pre n).count false ≤ 12521 * n + (12521 * 2 ^ 21 + 800000 : ℕ) := by
    exact_mod_cast hf
  have hK := (div_le_iff₀ (by norm_num : (0 : ℝ) < 25000)).1 hn
  have he : (0.50084 + ε) * (n : ℝ) = 12521 / 25000 * n + ε * n := by norm_num; ring
  rw [he]
  constructor
  · rw [hP]; linarith
  · rw [hP]; linarith

/-- **no-affine-trend, Theorem 1**, with no hypotheses: [Ch] is `chvatalBound` and [HM] is
`Kol.HM.no_pisot_in_band`. -/
theorem thm1' (β C : ℝ) : ¬ ∀ n : ℕ, |(P n : ℝ) - β * n| ≤ C :=
  thm1 chvatalBound β C

end Kol.NAT
