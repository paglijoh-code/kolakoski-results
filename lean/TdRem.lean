import TdOne
import MorIff

/-!
# `structure/two-decays`, §1: when the condition on p_t fails

`column_low`: a column of upper density d gives p_t ≥ d²/2. `morphic_low`: a morphic K has p_t bounded below.
`odd_low`: p_t ≥ 1/4 for every sequence of odd run lengths, in particular over {1, 3}.
-/
namespace Kol.Td
open Kol Filter Topology Finset
open Kol.Hist (Col)
variable {t N : ℕ}

lemma phs_col (t x : ℕ) : phs t x = (List.range t).map (Col x) := rfl

lemma ps_nn (t N : ℕ) : 0 ≤ ps t N := sum_nonneg fun _ _ => sq_nonneg _

open Classical in
/-- The share of the cuts below N with the column c. -/
noncomputable def cs' (c : ℕ → Bool) (N : ℕ) : ℝ := (((range N).filter fun x => Col x = c).card:ℝ)/N

lemma cs'_one (c : ℕ → Bool) (N : ℕ) : cs' c N ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have := card_filter_le (range N) fun x => Col x = c
  rw [card_range] at this
  exact_mod_cast this

/-- A column of upper density d gives p_t ≥ d²/2 for all t. -/
theorem column_low (c : ℕ → Bool) (t : ℕ) : (limsup (cs' c) atTop)^2/2 ≤ pt t := by
  classical
  have key (N : ℕ) : cs' c N^2/2 ≤ ps t N := by
    have h := cs (t := t) (filter_subset (fun x => Col x = c) (range N))
    have h2 : (((range N).filter fun x => Col x = c).image (ty t)).card ≤ 2 := by
      refine (card_le_card (t := univ.image fun b : Bool => (b,(List.range t).map c)) fun u hu => ?_).trans
        (card_image_le.trans (by simp))
      obtain ⟨x,hx,rfl⟩ := mem_image.1 hu
      exact mem_image.2 ⟨Kol.k x,mem_univ _,by rw [ty,phs_col,(mem_filter.1 hx).2]⟩
    have h3 : ((((range N).filter fun x => Col x = c).image (ty t)).card:ℝ) ≤ 2 := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_right h3 (ps_nn t N)
    unfold cs'; linarith
  have d0 : 0 ≤ limsup (cs' c) atTop := le_ls (cs'_one c) (Frequently.of_forall fun N => by unfold cs'; positivity)
  rcases d0.eq_or_lt with e | d1
  · have h1 := pt_low t
    have h2 : (0:ℝ) < 1/2^(t+1) := by positivity
    rw [← e]; linarith
  have main : ∀ s < limsup (cs' c) atTop, 0 ≤ s → s^2/2 ≤ pt t := fun s hs s0 =>
    le_ls (ps_one t) ((frequently_lt_of_lt_limsup (down (c := 0) fun N => by unfold cs'; positivity) hs).mono fun N hN => by
      have := pow_le_pow_left₀ s0 hN.le 2
      linarith [key N])
  have lim : Tendsto (fun s : ℝ => s^2/2) (𝓝[<] (limsup (cs' c) atTop)) (𝓝 ((limsup (cs' c) atTop)^2/2)) :=
    (show Continuous fun s : ℝ => s^2/2 by fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT d1] with s hs
  exact main s hs.2 hs.1.le

/-- If K is morphic, p_t stays above a positive constant. -/
theorem morphic_low (h : PL.Morphic Kol.k) : ∃ δ : ℝ, 0 < δ ∧ ∀ t, δ ≤ pt t := by
  classical
  have fin := Mor.columns_iff.1 h
  set S := fin.toFinset
  have S0 : 0 < S.card := card_pos.2 ⟨PL.col 0,fin.mem_toFinset.2 ⟨0,rfl⟩⟩
  have S0' : (0:ℝ) < S.card := Nat.cast_pos.2 S0
  refine ⟨1/(2*S.card),by positivity,fun t => le_ls (ps_one t) (Eventually.frequently ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  have N0 : (0:ℝ) < N := Nat.cast_pos.2 hN
  have h1 := cs (t := t) (Subset.refl (range N))
  rw [card_range,div_self N0.ne',one_pow] at h1
  have h2 : ((range N).image (ty t)).card ≤ 2*S.card := by
    refine (card_le_card (t := (univ ×ˢ S).image fun u : Bool × (ℕ → Bool) => (u.1,(List.range t).map u.2)) fun u hu => ?_).trans
      (card_image_le.trans (by rw [card_product]; simp))
    obtain ⟨x,-,rfl⟩ := mem_image.1 hu
    exact mem_image.2 ⟨(Kol.k x,PL.col x),mem_product.2 ⟨mem_univ _,fin.mem_toFinset.2 ⟨x,rfl⟩⟩,rfl⟩
  have h3 : (((range N).image (ty t)).card:ℝ) ≤ 2*S.card := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_right h3 (ps_nn t N)
  rw [div_le_iff₀ (by positivity)]; linarith

/-- So no exponential bound holds, not even for infinitely many t. -/
theorem morphic_fails (h : PL.Morphic Kol.k) {r C : ℝ} (hr : 0 < r) :
    ¬∃ᶠ t : ℕ in atTop, pt t ≤ C*Real.exp (-r*t) := by
  obtain ⟨δ,d0,hδ⟩ := morphic_low h
  have l : Tendsto (fun t : ℕ => C*Real.exp (-r*t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => r*(t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hr
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    simpa [Function.comp_def] using h2
  rw [not_frequently]
  filter_upwards [l.eventually_lt_const d0] with t ht
  exact not_le.2 (ht.trans_le (hδ t))

/-! ### Odd run lengths -/

section odd
variable (f : ℕ → ℕ)

/-- The sum of the first x letters. -/
def Pf (x : ℕ) : ℕ := ∑ i ∈ range x, f i
/-- The type with t digits. -/
def tf (t x : ℕ) : ℕ × List ℕ := (f x,(List.range t).map fun j => (Pf f)^[j] x % 2)
/-- The sum of the squared shares of the types below N. -/
noncomputable def pf (t N : ℕ) : ℝ := ∑ u ∈ (range N).image (tf f t), ((((range N).filter fun x => tf f t x = u).card:ℝ)/N)^2

variable {f}

/-- P(x) ≡ x mod 2. -/
lemma Pf_mod (h : ∀ i, f i % 2 = 1) (x : ℕ) : Pf f x % 2 = x % 2 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have := h x
    unfold Pf at *
    rw [sum_range_succ]; omega

lemma Pf_iter (h : ∀ i, f i % 2 = 1) (x j : ℕ) : (Pf f)^[j] x % 2 = x % 2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Pf_mod h,ih]

/-- Over an alphabet of two odd letters, p_t ≥ 1/4, at every N. -/
theorem odd_low {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (h : ∀ i, f i = a ∨ f i = b) (t : ℕ) (hN : 0 < N) :
    1/4 ≤ pf f t N := by
  have o : ∀ i, f i % 2 = 1 := fun i => by rcases h i with e | e <;> rw [e] <;> assumption
  have N0 : (0:ℝ) < N := Nat.cast_pos.2 hN
  have c : ((range N).image (tf f t)).card ≤ 4 := by
    refine (card_le_card (t := (({a,b} : Finset ℕ) ×ˢ range 2).image fun u => (u.1,(List.range t).map fun _ => u.2))
      fun u hu => ?_).trans (card_image_le.trans ?_)
    · obtain ⟨x,-,rfl⟩ := mem_image.1 hu
      refine mem_image.2 ⟨(f x,x % 2),mem_product.2 ⟨by simpa using h x,mem_range.2 (Nat.mod_lt _ (by norm_num))⟩,?_⟩
      unfold tf
      simp only [Pf_iter o]
    · rw [card_product,card_range]
      have := card_le_two (a := a) (b := b)
      omega
  have s : ∑ u ∈ (range N).image (tf f t), (((range N).filter fun x => tf f t x = u).card:ℝ)/N = 1 := by
    rw [← sum_div,← Nat.cast_sum,← card_eq_sum_card_image,card_range,div_self N0.ne']
  have q := sq_sum_le_card_mul_sum_sq (s := (range N).image (tf f t))
    (f := fun u => (((range N).filter fun x => tf f t x = u).card:ℝ)/N)
  rw [s] at q
  have c' : (((range N).image (tf f t)).card:ℝ) ≤ 4 := by exact_mod_cast c
  have p0 : 0 ≤ pf f t N := sum_nonneg fun _ _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_right c' p0
  unfold pf at *
  linarith
end odd

end Kol.Td
