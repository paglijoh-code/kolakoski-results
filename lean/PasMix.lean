import PasThree
import MixBound

/-!
# density/passage-complete: the alphabets {1,b} with 8 ∣ b

Public note `results/density/passage-complete/NOTE.md`, the sentence after Corollary 2, the third
remark on the first table of §5 and the remark on the multiples of 8. The smooth sequence with a
uniform frequency below 1/2 is from `relatives/mixed-alphabets` (`MixBound.lean`).

* `sm_of_smooth`: all prefixes of a smooth sequence are smooth words.
* `low_of_freq`: a uniform letter frequency f in a smooth sequence gives β* ≥ |1 − 2f|.
* `mixed_low`, `not_balanced`, `mixed_values`: β* ≥ 1 − 2f > 0 over {1,8k}, with values for k ≤ 4.
-/

namespace Kol.Pas
open List Kol.Oa Kol.Bc

variable {b k d r : ℕ} {g : Bool} {β : ℝ}

/-- A sequence over {1,b} in letters true (b) and false. -/
def lt (b : ℕ) (x : ℕ → ℕ) (n : ℕ) : Bool := x n == b

lemma px_runs (hb : 1 < b) {x y : ℕ → ℕ} (hx : ∀ n, x n = 1 ∨ x n = b) (hy : ∀ n, y n = 1 ∨ y n = b)
    (h : MA.IsD x y) (n : ℕ) : lt b x (MA.Su y n) = (lt b x 0 ^^ n.bodd) ∧
    px (lt b x) (MA.Su y n) = ex 1 b (lt b x 0) (px (lt b y) n) := by
  induction n with
  | zero => exact ⟨by simp [MA.Su],by simp [MA.Su,px,ex,wr]⟩
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := h n
    have v : vl 1 b (lt b y n) = y n := by
      rcases hy n with e | e <;> simp [lt,vl,e,hb.ne]
    constructor
    · rw [Nat.bodd_succ]
      have : lt b x (MA.Su y (n+1)) = !lt b x (MA.Su y n) := by
        unfold lt
        rcases hx (MA.Su y (n+1)) with e | e <;> rcases hx (MA.Su y n) with f | f <;>
          rw [e,f] at h2 ⊢ <;> simp [hb.ne] at h2 ⊢
      rw [this,ih.1]; cases lt b x 0 <;> cases n.bodd <;> rfl
    · rw [px_succ (lt b y),ex_app,ex_one,px_length,← ih.1,← ih.2,v,MA.Su_succ]
      unfold px
      rw [range_add,map_append,map_map]
      congr 1
      rw [eq_replicate_iff]
      refine ⟨by simp,fun c hc => ?_⟩
      obtain ⟨j,hj,rfl⟩ := mem_map.1 hc
      simp only [Function.comp,lt,h1 j (mem_range.1 hj)]

lemma px_prefix (y : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : px y m <+: px y n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_,by unfold px; rw [range_add,map_append]⟩

/-- All prefixes of a smooth sequence are smooth words. -/
theorem sm_of_smooth (hb : 1 < b) {x : ℕ → ℕ} (h : MA.Smooth b x) (n : ℕ) : Sm 1 b (px (lt b x) n) := by
  obtain ⟨R,rfl,h1,h2⟩ := h
  have key (j : ℕ) : ∀ i, ∃ s : List Bool, s.length = j ∧
      px (lt b (R i)) n <+: Ex 1 b (px (lt b (R (i+j))) n) s := by
    induction j with
    | zero => exact fun i => ⟨[],rfl,prefix_rfl⟩
    | succ j ih =>
      intro i
      obtain ⟨s,hs,t,ht⟩ := ih (i+1)
      refine ⟨s++[lt b (R i) 0],by simp [hs],?_⟩
      have e := (px_runs hb (h1 i) (h1 (i+1)) (h2 i) n).2
      rw [show i+(j+1) = i+1+j by ring,Ex_snoc,← ht,ex_app,← e]
      exact (px_prefix _ (MA.le_Su (fun n => (h2 i n).1) n)).trans (prefix_append _ _)
  obtain ⟨s,hs,hp⟩ := key n 0
  exact deep le_rfl hb s hp.isInfix (by rw [px_length,hs])

lemma count_px (x : ℕ → ℕ) (n : ℕ) : (px (lt b x) n).count true =
    ((Finset.range n).filter fun j => x j = b).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [px_succ,count_append,ih,Finset.range_add_one,Finset.filter_insert]
    by_cases e : x n = b <;> simp [lt,e]

/-- A uniform frequency f of the letter b in one smooth sequence gives β* ≥ |1 − 2f|. -/
theorem low_of_freq (hb : 1 < b) {x : ℕ → ℕ} {f : ℝ} (h : MA.Smooth b x) (hf : MA.UFreq b x f) :
    |1-2*f| ≤ bs 1 b := by
  by_contra no
  push Not at no
  obtain ⟨β,b1,b2⟩ := exists_between no
  obtain ⟨N,hN⟩ := bs_upper le_rfl hb b1
  obtain ⟨M,hM⟩ := hf ((|1-2*f|-β)/2) (by linarith)
  set n := max N M+1 with hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := hN _ (sm_of_smooth hb h n) (by rw [px_length]; omega)
  have h2 := hM n (by omega) 0
  simp only [zero_add] at h2
  rw [← count_px] at h2
  have e : 2*((px (lt b x) n).count true : ℝ) = n+Oa.sc (px (lt b x) n) := by
    have := sc_count true (px (lt b x) n)
    rw [px_length] at this
    simp only [eps,ite_true,one_mul] at this
    exact_mod_cast this
  rw [px_length,div_lt_iff₀ n0] at h1
  have h3 : |(1-2*f)*n| ≤ |(Oa.sc (px (lt b x) n) : ℝ)|+2*|((px (lt b x) n).count true : ℝ)-f*n| := by
    have : (1-2*f)*n = -(Oa.sc (px (lt b x) n) : ℝ)+2*(((px (lt b x) n).count true : ℝ)-f*n) := by
      linarith
    rw [this]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_neg,abs_mul,abs_two]
  rw [abs_mul,abs_of_pos n0] at h3
  nlinarith

/-- Over {1,b} with b = 8k: β* ≥ 1 − 2f, f the frequency of `mixed-alphabets`, Theorem 1. -/
theorem mixed_low (hk : 1 ≤ k) : 1-2*MA.fb hk ≤ bs 1 (8*k) :=
  (le_abs_self _).trans (low_of_freq (by omega) (MA.x_smooth hk) (MA.x_freq hk))

/-- Uniform balance fails over {1,b} if 8 ∣ b. -/
theorem not_balanced (hk : 1 ≤ k) : 0 < bs 1 (8*k) := by
  have := mixed_low hk
  have := (MA.fb_bounds hk).2
  linarith

/-- The four values: β*/2 is above 0.0350, 0.0244, 0.0178, 0.0140 for b = 8, 16, 24, 32. -/
theorem mixed_values : 0.0350 < bs 1 8/2 ∧ 0.0244 < bs 1 16/2 ∧ 0.0178 < bs 1 24/2 ∧
    0.0140 < bs 1 32/2 := by
  obtain ⟨⟨_,h1⟩,⟨_,h2⟩,⟨_,h3⟩,⟨_,h4⟩⟩ := MA.decimals_four
  have l1 := mixed_low (le_refl 1)
  have l2 := mixed_low (show 1 ≤ 2 by omega)
  have l3 := mixed_low (show 1 ≤ 3 by omega)
  have l4 := mixed_low (show 1 ≤ 4 by omega)
  norm_num at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- Over {1,8} the test with one counted row closes for no β ≤ 0.07, at any number of levels. -/
theorem open_eight (h : 1 ≤ d) (hb : β ≤ 0.07) : ¬Closes 1 8 d 1 g β := by
  refine (theorem_one_b le_rfl (by norm_num) le_rfl h).2 _ ?_
  rw [bt_one le_rfl (by norm_num)]
  have := mixed_values.1
  norm_num at *; linarith

#print axioms mixed_values
#print axioms open_eight
end Kol.Pas
