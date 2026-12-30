import XbPair

/-! exact-birth, Step 2: the mean numbers of partners. The type of the m-cell, the type of the
d-cell m rows up and the place in it have an explicit law, and every estimate is a finite sum. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.Es (LS mem_LS)
variable {x y : ℤ → Bool}

/-- A type of height m, a type of height d and a place in its tile. -/
noncomputable def Cd (m d : ℕ) : Finset (List Bool × List Bool × ℕ) :=
  KS m ×ˢ (KS d ×ˢ Finset.range (2^(d+1))) |>.filter fun q => q.2.2 < Lty q.2.1

lemma mem_Cd {m d : ℕ} {q : List Bool × List Bool × ℕ} :
    q ∈ Cd m d ↔ q.1 ∈ KS m ∧ q.2.1 ∈ KS d ∧ q.2.2 < Lty q.2.1 := by
  unfold Cd
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  constructor
  · tauto
  · rintro ⟨a,b,c⟩
    have := Sr.Lty_two q.2.1
    rw [mem_KS.1 b] at this
    exact ⟨⟨a,b,by omega⟩,c⟩

lemma sum_Cd (m d : ℕ) (f : List Bool → List Bool → ℕ → ℝ) :
    ∑ q ∈ Cd m d, f q.1 q.2.1 q.2.2 =
      ∑ v ∈ KS m, ∑ u ∈ KS d, ∑ j ∈ Finset.range (Lty u), f v u j := by
  unfold Cd
  rw [Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Sr.Lty_two u
  rw [mem_KS.1 hu] at this
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

/-- The code of a point. -/
noncomputable def cd (m d : ℕ) (x : ℤ → Bool) : List Bool × List Bool × ℕ :=
  (kz m x,kz d (DD^[m] x),(-tl d (DD^[m] x)).toNat)

lemma cd_mem (m d : ℕ) (hx : x ∈ Xs) : cd m d x ∈ Cd m d := by
  have hy : DD^[m] x ∈ Xs := Es.it_Xs' m hx
  have := tl_nonpos_th_pos d hy
  have := ln_int d hy
  exact mem_Cd.2 ⟨kz_mem_KS m x,kz_mem_KS d _,by unfold cd; dsimp only; omega⟩

lemma cd_le {m d : ℕ} {q : List Bool × List Bool × ℕ} (hq : q ∈ Cd m d) :
    nu.real {x | cd m d x = q} ≤ Lty q.1/3^m*(1/(2*3^d)) := by
  obtain ⟨a,b,c⟩ := mem_Cd.1 hq
  have s : nu.real {x | cd m d x = q} ≤ nu.real ({x | kz m x = q.1} ∩ DD^[m] ⁻¹' Of d q.2.1 q.2.2) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem] with x hx h
    have h : cd m d x = q := h
    have := tl_nonpos_th_pos d (Es.it_Xs' m hx)
    subst h
    exact ⟨rfl,rfl,by change tl d (DD^[m] x) = -(((-tl d (DD^[m] x)).toNat:ℕ):ℤ); omega⟩
  refine s.trans ?_
  rw [type_row m a (measurableSet_Of _ _ _),← offset_mass d b c]
  exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left (measure_ne_top _ _))
    (by positivity)

open Classical in
/-- Markov's inequality for the code: K is a finite count, W its mean. -/
lemma markov (m d : ℕ) (f : List Bool → List Bool → ℕ → ℝ) (f0 : ∀ v u j, 0 ≤ f v u j)
    {W t : ℝ} (ht : 0 < t) (hW : ∑ v ∈ KS m, ∑ u ∈ KS d, ∑ j ∈ Finset.range (Lty u),
      (Lty v/3^m*(1/(2*3^d)))*f v u j ≤ W) :
    nu.real {x | t ≤ f (kz m x) (kz d (DD^[m] x)) (-tl d (DD^[m] x)).toNat} ≤ W/t := by
  set B := (Cd m d).filter fun q => t ≤ f q.1 q.2.1 q.2.2
  have s : nu.real {x | t ≤ f (kz m x) (kz d (DD^[m] x)) (-tl d (DD^[m] x)).toNat} ≤
      nu.real (⋃ q ∈ B, {x | cd m d x = q}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem] with x hx h
    exact Set.mem_biUnion (x := cd m d x) (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨cd_mem m d hx,h⟩)) rfl
  refine s.trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [le_div_iff₀ ht,Finset.sum_mul]
  refine le_trans ?_ hW
  rw [← sum_Cd m d fun v u j => (Lty v/3^m*(1/(2*3^d)))*f v u j]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
      mul_nonneg (by positivity) (f0 ..))
  obtain ⟨a,b⟩ := Finset.mem_filter.1 hq
  exact (mul_le_mul_of_nonneg_right (cd_le a) ht.le).trans
    (mul_le_mul_of_nonneg_left b (by positivity))

lemma sum_L (d : ℕ) : ∑ u ∈ KS d, (Lty u:ℝ) = 2*3^d := by
  have e : keysF d = KS d := by ext y; rw [mem_keysF,mem_KS]
  rw [← e]; exact_mod_cast sum_Lty d

/-- **Partners with many forced letters** in the tiles with at most L letters. -/
theorem forced_partners (m d : ℕ) {b L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t) :
    nu.real {x | (Lty (kz d (DD^[m] x)):ℝ) ≤ L ∧
      t ≤ (G1 b (ps m x) (kz d (DD^[m] x)) (-tl d (DD^[m] x)).toNat).card} ≤
      L*(8/3)*(2/3)^b/t := by
  classical
  have z := markov m d (fun v u j => if (Lty u:ℝ) ≤ L then ((G1 b v.tail u j).card:ℝ) else 0)
    (fun v u j => by split_ifs <;> positivity) (W := L*(8/3)*(2/3)^b) ht ?_
  · refine le_trans (measureReal_mono (fun x h => ?_) (measure_ne_top _ _)) z
    change t ≤ if _ then _ else _
    rw [ite_eq_left h.1]; exact h.2
  · have a (u : List Bool) (j : ℕ) : ∑ v ∈ KS m, (Lty v:ℝ)*(if (Lty u:ℝ) ≤ L then
        ((G1 b v.tail u j).card:ℝ) else 0) ≤ L*(2*((2/3)^b*(4/3*3^m))) := by
      split_ifs with h
      swap
      · simp only [mul_zero,Finset.sum_const_zero]; positivity
      have e (v : List Bool) : (Lty v:ℝ)*((G1 b v.tail u j).card:ℝ) =
          ∑ i ∈ Finset.range (Lty u), if Fx (VV u j i) v.tail ∧
            b < fc (Fx (VV u j i)) v.tail then (Lty v:ℝ) else 0 := by
        rw [G1,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun v _ => e v,Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ (2*((2/3)^b*(4/3*3^m))) fun i _ => ?_).trans ?_
      · have k : KS m = Es.LS (m+1) := by ext y; rw [mem_KS,mem_LS]
        rw [k,LS_cons,two_mul]
        exact add_le_add (forced_rare _ false m) (forced_rare _ true m)
      · rw [Finset.card_range,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h (by positivity)
    rw [Finset.sum_comm]
    have b' (u : List Bool) : ∑ v ∈ KS m, ∑ j ∈ Finset.range (Lty u), (Lty v/3^m*(1/(2*3^d)))*
        (if (Lty u:ℝ) ≤ L then ((G1 b v.tail u j).card:ℝ) else 0) ≤
        Lty u*(1/3^m*(1/(2*3^d))*(L*(2*((2/3)^b*(4/3*3^m))))) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans
        (by rw [Finset.card_range,nsmul_eq_mul])
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a u j) (by positivity))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    refine (Finset.sum_le_sum fun u _ => b' u).trans (le_of_eq ?_)
    rw [← Finset.sum_mul,sum_L]
    field_simp; ring

/-- The places of one word give at most twice as many pairs of partners. -/
lemma G2_sum {N d : ℕ} (hN : ∀ d (w : List Bool), w ≠ [] → Born d w → (places d w).card ≤ N)
    {Vs : Set (List Bool)} (f : Vs.Finite) {c : List Bool} (cn : c ≠ [])
    (hb : ∀ V ∈ Vs, Born d (V++c)) :
    ∑ u ∈ KS d, ∑ j ∈ Finset.range (Lty u), ((G2 Vs c u j).card:ℝ) ≤ 2*N*Vs.ncard := by
  classical
  -- a pair of partners is a word, the order of the two and a place of the word
  let T : Finset (List Bool × Bool × List Bool × ℕ) := f.toFinset.sigma
    (fun V => (Finset.univ : Finset Bool) ×ˢ places d (V++c)) |>.image fun q => (q.1,q.2)
  have hT : T.card ≤ 2*N*Vs.ncard := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sigma,Set.ncard_eq_toFinset_card Vs f,mul_comm (2*N)]
    refine Finset.sum_le_card_nsmul _ _ _ fun V hV => ?_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (hN d _ (by simp [cn]) (hb V (f.mem_toFinset.1 hV)))
  let P : Finset (List Bool × ℕ × ℕ) := (KS d).sigma
    (fun u => (Finset.range (Lty u)).sigma fun j => G2 Vs c u j) |>.image
      fun q => (q.1,q.2.1,q.2.2)
  have hP : ∑ u ∈ KS d, ∑ j ∈ Finset.range (Lty u), (G2 Vs c u j).card = P.card := by
    rw [Finset.card_image_of_injective,Finset.card_sigma]
    · exact Finset.sum_congr rfl fun u _ => (Finset.card_sigma _ _).symm
    · rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h; rfl
  have le : P.card ≤ T.card := by
    let φ : List Bool × Bool × List Bool × ℕ → List Bool × ℕ × ℕ := fun q =>
      (q.2.2.1,if q.2.1 then (q.2.2.2,q.2.2.2+q.1.length) else (q.2.2.2+q.1.length,q.2.2.2))
    refine (Finset.card_le_card (t := T.image φ) fun p hp => ?_).trans Finset.card_image_le
    obtain ⟨⟨u,j,i⟩,hq,rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hu,h⟩ := Finset.mem_sigma.1 hq
    obtain ⟨hj,hi⟩ := Finset.mem_sigma.1 h
    obtain ⟨hi,V,hV,pr,mx⟩ := Finset.mem_filter.1 hi
    simp only [Finset.mem_range] at hj hi
    refine Finset.mem_image.2 ⟨(V,decide (j ≤ i),u,min j i),?_,?_⟩
    · refine Finset.mem_image.2 ⟨⟨V,decide (j ≤ i),u,min j i⟩,?_,rfl⟩
      refine Finset.mem_sigma.2 ⟨f.mem_toFinset.2 hV,Finset.mem_product.2 ⟨Finset.mem_univ _,?_⟩⟩
      have := Sr.Lty_two u
      rw [mem_KS.1 hu] at this
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu,Finset.mem_range.2 (by dsimp only; omega)⟩,pr⟩
    · by_cases h : j ≤ i
      · simp only [φ,h,decide_true,ite_true,Prod.mk.injEq,true_and]; dsimp only at *; omega
      · simp only [φ,h,decide_false,Bool.false_eq_true,ite_false,Prod.mk.injEq,true_and]; dsimp only at *; omega
  have := hP.trans_le (le.trans hT)
  exact_mod_cast this

/-- **Partners with a word in 𝒱**, for the columns with at most B such words. -/
theorem few_partners {N : ℕ} (hN : ∀ d (w : List Bool), w ≠ [] → Born d w → (places d w).card ≤ N)
    (m d : ℕ) (Vs : List Bool → Set (List Bool)) (f : ∀ v, (Vs v).Finite)
    (hb : ∀ v, ∀ V ∈ Vs v, Born d (V++v.take 1)) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 < t) :
    nu.real {x | ((Vs (kz m x)).ncard:ℝ) < B ∧
      t ≤ (G2 (Vs (kz m x)) ((kz m x).take 1) (kz d (DD^[m] x)) (-tl d (DD^[m] x)).toNat).card} ≤
      2*N*B/3^d/t := by
  classical
  have z := markov m d (fun v u j => if ((Vs v).ncard:ℝ) < B then
      ((G2 (Vs v) (v.take 1) u j).card:ℝ) else 0)
    (fun v u j => by split_ifs <;> positivity) (W := 2*N*B/3^d) ht ?_
  · refine le_trans (measureReal_mono (fun x h => ?_) (measure_ne_top _ _)) z
    change t ≤ if _ then _ else _
    rw [ite_eq_left h.1]; exact h.2
  · have a : ∀ v ∈ KS m, ∑ u ∈ KS d, ∑ j ∈ Finset.range (Lty u), (Lty v/3^m*(1/(2*3^d)))*
        (if ((Vs v).ncard:ℝ) < B then ((G2 (Vs v) (v.take 1) u j).card:ℝ) else 0) ≤
        Lty v*(1/3^m*(1/(2*3^d))*(2*N*B)) := fun v hv => by
      split_ifs with h
      swap
      · simp only [mul_zero,Finset.sum_const_zero]; positivity
      have vn : v.take 1 ≠ [] := by
        have := mem_KS.1 hv
        rcases v with _ | ⟨c,s⟩ <;> simp at *
      have g := (G2_sum hN (f v) vn (hb v)).trans
        (mul_le_mul_of_nonneg_left h.le (show (0:ℝ) ≤ 2*N by positivity))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g
        (show (0:ℝ) ≤ Lty v/3^m*(1/(2*3^d)) by positivity)) |>.trans (le_of_eq (by ring))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    refine (Finset.sum_le_sum a).trans (le_of_eq ?_)
    rw [← Finset.sum_mul,sum_L]
    field_simp

end Kol.Xb
#print axioms Kol.Xb.forced_partners
#print axioms Kol.Xb.few_partners
