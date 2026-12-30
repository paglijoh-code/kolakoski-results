import DkTile
import XbRare

/-!
# structure/self-reading-model, proof of Theorem 2 (iii): Dekking's mass of a word from the h-tiles

`Fk n w y`: the number of places of w (n letters) inside the tile word of the key y.
`mass_tiles`: μ[w] lies between (Σ_y Fk)/(2·3^h) and that number plus n(2/3)^h.
-/

namespace Kol.Wm
open Finset MeasureTheory Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk

/-- The number of places of the word w of n letters in the tile word of y. -/
def Fk (n : ℕ) (w y : List Bool) : ℕ := #{j ∈ range (Lty y) | j+n ≤ Lty y ∧ ((Wty y).drop j).take n = w}

lemma cell_in {h j : ℕ} {w y : List Bool} (hy : y ∈ KS h) (hj : j < Lty y) (l : j+w.length ≤ Lty y) :
    nu.real (cyl w ∩ Of h y j) = if ((Wty y).drop j).take w.length = w then 1/(2*3^h) else 0 := by
  have key : ∀ x ∈ Xs, x ∈ Of h y j → (wd x 0 w.length = ((Wty y).drop j).take w.length) := by
    rintro x hx ⟨a,b⟩
    have a : kz h x = y := a
    have b : tl h x = -(j:ℤ) := b
    have t := wd_tile h hx
    have q := ln_int h hx
    rw [a] at t q
    rw [q,b,Int.toNat_natCast] at t
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le l
    rw [← t,hr,add_assoc,OM.wd_drop,OM.wd_take _ _ (by omega)]
    simp
  have ae := ae_Xs nu_mem
  split
  · rename_i e
    rw [← offset_mass h hy hj]
    refine measureReal_congr ?_
    filter_upwards [ae] with x hx
    constructor
    · exact fun f => f.2
    · exact fun f => ⟨(key x hx f).trans e,f⟩
  · rename_i e
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (show _ ⊆ Xsᶜ from ?_) (ae_iff.1 ae)
    rintro x ⟨a,b⟩ hx
    exact e ((key x hx b).symm.trans a)

/-- One key. -/
lemma key_mass {h : ℕ} {w y : List Bool} (hy : y ∈ KS h) :
    (Fk w.length w y : ℝ)*(1/(2*3^h)) ≤ nu.real (cyl w ∩ {x | kz h x = y}) ∧
    nu.real (cyl w ∩ {x | kz h x = y}) ≤ (Fk w.length w y+w.length)*(1/(2*3^h)) := by
  have c0 : (0:ℝ) ≤ 1/(2*3^h) := by positivity
  rw [sum_Of nu_mem]
  have e : (Fk w.length w y : ℝ)*(1/(2*3^h)) =
      ∑ j ∈ range (Lty y), if j+w.length ≤ Lty y ∧ ((Wty y).drop j).take w.length = w then (1/(2*3^h):ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  constructor
  · rw [e]
    refine sum_le_sum fun j hj => ?_
    by_cases l : j+w.length ≤ Lty y
    · rw [cell_in hy (mem_range.1 hj) l]; simp only [l,true_and]; exact le_rfl
    · simp only [l,false_and,ite_false]; exact measureReal_nonneg
  · have b : ∑ j ∈ range (Lty y), (if ¬ j+w.length ≤ Lty y then (1/(2*3^h):ℝ) else 0) ≤ w.length*(1/(2*3^h)) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ c0
      have : {j ∈ range (Lty y) | ¬ j+w.length ≤ Lty y} ⊆ Ico (Lty y-w.length) (Lty y) := by
        intro j hj
        simp only [mem_filter,mem_range,mem_Ico] at hj ⊢; omega
      have := card_le_card this
      rw [Nat.card_Ico] at this
      exact_mod_cast this.trans (by omega)
    rw [add_mul,e]
    refine le_trans ?_ (add_le_add_right b _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    by_cases l : j+w.length ≤ Lty y
    · rw [cell_in hy (mem_range.1 hj) l]; simp only [l,true_and,not_true_eq_false,ite_false,add_zero]; exact le_rfl
    · simp only [l,false_and,not_false_eq_true,ite_false,ite_true,zero_add]
      rw [← offset_mass h hy (mem_range.1 hj)]
      exact measureReal_mono Set.inter_subset_right

/-- The mass of w under Dekking's law, from the uniform triples (letter, first letters, offset). -/
theorem mass_tiles (h : ℕ) (w : List Bool) :
    (∑ y ∈ KS h, (Fk w.length w y : ℝ))/(2*3^h) ≤ m w ∧
    m w ≤ (∑ y ∈ KS h, (Fk w.length w y : ℝ))/(2*3^h)+w.length*(2/3)^h := by
  have e : m w = ∑ y ∈ KS h, nu.real (cyl w ∩ {x | kz h x = y}) := by
    have := measureReal_biUnion_finset (μ := nu) (s := KS h) (f := fun y => cyl w ∩ {x | kz h x = y})
      (fun a _ b _ hab => Set.disjoint_left.2 fun x p q => hab (p.2.symm.trans q.2))
      (fun y _ => (meas_cyl w).inter (measurableSet_kz_eq h y))
    rw [← this,m]
    congr 1
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun a => ⟨kz h x,kz_mem_KS h x,a,rfl⟩,fun ⟨_,_,a,_⟩ => a⟩
  rw [e]
  constructor
  · rw [sum_div]
    exact sum_le_sum fun y hy => le_trans (le_of_eq (by ring)) (key_mass hy).1
  · refine (sum_le_sum fun y hy => (key_mass hy).2).trans (le_of_eq ?_)
    rw [← sum_mul,sum_add_distrib,sum_const,card_KS,nsmul_eq_mul,div_pow,pow_succ]
    push_cast; field_simp

lemma sum_len (h : ℕ) : ∑ y ∈ KS h, (Lty y:ℝ) = 2*3^h := Xb.sum_L h

end Kol.Wm
