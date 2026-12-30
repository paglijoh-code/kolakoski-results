import KolakoskiCore.BlockDiscLemma2
import KolakoskiCore.DensityBound
import KolakoskiCore.DZRate
import KolakoskiCore.FGHalf
import KolakoskiCore.MarkedRepPatch

/-! The 15-row inequality along a whole tower with free choices, in the two-orientation form. -/
namespace Kol.Sr
open Kol.FG List

/-- The sum of the discrepancies of all rows of the tower of the type t. -/
def OO (t : List Bool) : ℤ := ∑ i ∈ Finset.range t.length, d (Wty (t.take (i+1)))
/-- The sum of the lengths of all rows of the tower of the type t. -/
def SL (t : List Bool) : ℤ := ∑ i ∈ Finset.range t.length, (Lty (t.take (i+1)) : ℤ)

lemma sum_snoc (f : List Bool → ℤ) (t : List Bool) (c : Bool) :
    ∑ i ∈ Finset.range (t++[c]).length, f ((t++[c]).take (i+1)) =
      (∑ i ∈ Finset.range t.length, f (t.take (i+1)))+f (t++[c]) := by
  rw [length_append,length_singleton,Finset.sum_range_succ]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      rw [take_append_of_le_length (Finset.mem_range.1 hi)]
  · rw [take_of_length_le (by simp)]

lemma OO_snoc (t : List Bool) (c : Bool) : OO (t++[c]) = OO t+d (Wty (t++[c])) :=
  sum_snoc (fun u => d (Wty u)) t c
lemma SL_snoc (t : List Bool) (c : Bool) : SL (t++[c]) = SL t+Lty (t++[c]) :=
  sum_snoc (fun u => (Lty u:ℤ)) t c

lemma two_len {t : List Bool} (h : t ≠ []) (c : Bool) :
    2*(Lty (t++[c]):ℤ) = 3*Lty t+d (Wty t) := by
  rw [Lty_snoc h,Lty]
  have a := BD.d_add_length (Wty t)
  have b := BD.d_eq (Wty t)
  omega

/-- The length identity along the tower. -/
lemma len_id {t : List Bool} (h : t ≠ []) (c : Bool) : SL t+OO t = 2*(Lty (t++[c]):ℤ)-2 := by
  induction t using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton t a ih =>
    have := two_len h c
    by_cases k : t = []
    · subst k
      cases a <;> cases c <;> decide
    · have := ih k
      have e : Lty (t++[a]) = Lty (t++[c]) := by rw [Lty_snoc k,Lty_snoc k]
      rw [OO_snoc,SL_snoc]
      omega

lemma abs_d (w : List Bool) : |d w| ≤ w.length := by
  have := BD.d_eq w
  have := List.count_le_length (a := true) (l := w)
  rw [abs_le]; omega

lemma OO_le (t : List Bool) : |OO t| ≤ SL t :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_d _)

lemma SL_nonneg (t : List Bool) : 0 ≤ SL t := (abs_nonneg _).trans (OO_le t)

lemma Lty_two (t : List Bool) : Lty t ≤ 2^t.length := by
  induction t using List.reverseRecOn with
  | nil => simp [Lty,Wty]
  | append_singleton t a ih =>
    by_cases k : t = []
    · subst k; simp [Lty_single]
    · have := two_len k a
      have := (abs_le.1 (abs_d (Wty t))).2
      have : (d (Wty t):ℤ) ≤ Lty t := this
      rw [length_append,length_singleton,pow_succ]; omega

lemma SL_two (t : List Bool) : SL t ≤ 2^(t.length+1) := by
  induction t using List.reverseRecOn with
  | nil => simp [SL]
  | append_singleton t a ih =>
    have : (Lty (t++[a]):ℤ) ≤ 2^(t++[a]).length := by exact_mod_cast Lty_two (t++[a])
    rw [SL_snoc]
    simp only [length_append,length_singleton] at this ⊢
    rw [pow_succ _ (t.length+1)]; omega

lemma smooth_Wty {t : List Bool} (h : t ≠ []) : DB.Smooth (Wty t) := by
  cases t with
  | nil => exact (h rfl).elim
  | cons c s => exact DZ.smooth_W c s

lemma Wty_app {s : List Bool} (h : s ≠ []) (t : List Bool) : Wty (s++t) = Wf (Wty s) t := by
  cases s with
  | nil => exact (h rfl).elim
  | cons c s => exact DZ.Ray.Wf_app [c] s t

lemma sum_split (f : List Bool → ℤ) (u v : List Bool) :
    ∑ i ∈ Finset.range (u++v).length, f ((u++v).take (i+1)) =
      (∑ i ∈ Finset.range u.length, f (u.take (i+1)))+
        ∑ i ∈ Finset.range v.length, f (u++v.take (i+1)) := by
  rw [length_append,Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      rw [take_append_of_le_length (Finset.mem_range.1 hi)]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [add_assoc,take_length_add_append]

/-- One block of 15 rows. -/
lemma block {σ B : ℤ} (hA : DB.ThmA σ B) {u v : List Bool} (hu : 14 ≤ u.length) (hv : v.length = 15) :
    1000000*(σ*(OO (u++v)-OO u))-50*(SL (u++v)-SL u) ≤ B := by
  obtain ⟨a,b,rfl,hb⟩ : ∃ a b, u = a++b ∧ b.length = 13 :=
    ⟨u.take (u.length-13),u.drop (u.length-13),(take_append_drop _ _).symm,by
      rw [length_drop]; omega⟩
  have ha : a ≠ [] := by rintro rfl; simp at hu; omega
  have key := DB.lemma2 hA (b++v) (by simp [hb,hv]) (Wty a) (smooth_Wty ha)
  have e : DB.cost σ (b++v) (Wty a) = ∑ i ∈ Finset.range 15,
      (1000000*σ*d (Wty ((a++b)++v.take (i+1)))-50*(Lty ((a++b)++v.take (i+1)):ℤ)) := by
    rw [DB.cost,Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have q : (b++v).take (14+i) = b++v.take (i+1) := by
      rw [show 14+i = b.length+(i+1) by omega,take_length_add_append]
    rw [q,append_assoc,Lty,Wty_app ha]
  rw [e,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at key
  have o : OO ((a++b)++v)-OO (a++b) = ∑ i ∈ Finset.range 15, d (Wty ((a++b)++v.take (i+1))) := by
    rw [OO,sum_split (fun u => d (Wty u)),hv]; exact add_sub_cancel_left _ _
  have s : SL ((a++b)++v)-SL (a++b) = ∑ i ∈ Finset.range 15, (Lty ((a++b)++v.take (i+1)):ℤ) := by
    rw [SL,sum_split (fun u => (Lty u:ℤ)),hv]; exact add_sub_cancel_left _ _
  rw [o,s,← mul_assoc]
  exact key

/-- **The inequality for all rows** of any tower. -/
lemma all_rows {σ B : ℤ} (hσ : |σ| = 1) (hA : DB.ThmA σ B) (n : ℕ) : ∀ t : List Bool, t.length = n →
    1000000*(σ*OO t) ≤ 50*SL t+(|B|+1000000*2^30)*(n+1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    have hB := abs_nonneg B
    by_cases h : n < 29
    · have a : σ*OO t ≤ SL t := (le_abs_self _).trans (by rw [abs_mul,hσ,one_mul]; exact OO_le t)
      have b : SL t ≤ 2^30 := (SL_two t).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have c := SL_nonneg t
      have : (0:ℤ) ≤ (|B|+1000000*2^30)*n := by positivity
      nlinarith
    · have l : (t.take (n-15)).length = n-15 := by rw [length_take]; omega
      have r : (t.drop (n-15)).length = 15 := by rw [length_drop]; omega
      have := block hA (u := t.take (n-15)) (v := t.drop (n-15)) (by omega) r
      rw [take_append_drop] at this
      have q := ih (n-15) (by omega) _ l
      have m : ((n-15:ℕ):ℤ) = n-15 := by omega
      rw [m] at q
      have := le_abs_self B
      nlinarith

/-- **The two-orientation inequality** for the last rows of a tower. -/
theorem two_rows {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : List Bool, u ≠ [] → ∀ p q : Bool,
      |(d (Wty (u++[p]++[q])):ℝ)|+|(d (Wty (u++[p])):ℝ)|+|(OO u:ℝ)| ≤
        1/20000*(SL (u++[p]++[q]):ℝ)+1/20000*|(d (Wty (u++[p])):ℝ)|+K*(u.length+3) := by
  set M : ℝ := ((|B₁|:ℤ):ℝ)+((|B₂|:ℤ):ℝ)+1000000*2^30 with hM
  have b1 : (0:ℝ) ≤ ((|B₁|:ℤ):ℝ) := by exact_mod_cast abs_nonneg B₁
  have b2 : (0:ℝ) ≤ ((|B₂|:ℤ):ℝ) := by exact_mod_cast abs_nonneg B₂
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M/1000000+1,by positivity,fun u hu p q => ?_⟩
  have e1 (p : Bool) : Wty (u++[p]) = E p (Wty u) := Wty_snoc hu p
  have e2 (p q : Bool) : Wty (u++[p]++[q]) = E q (E p (Wty u)) := by
    rw [Wty_snoc (by simp),e1]
  have o (p q : Bool) : (OO (u++[p]++[q]):ℝ) = d (E q (E p (Wty u)))+d (E p (Wty u))+OO u := by
    rw [OO_snoc,OO_snoc,e1,e2]; push_cast; ring
  have s (p q : Bool) : (SL (u++[p]++[q]):ℝ) =
      (E q (E p (Wty u))).length+(E p (Wty u)).length+SL u := by
    rw [SL_snoc,SL_snoc,Lty,Lty,e1,e2]; push_cast; ring
  have key := BD.lemma2 (1/20000) (M/1000000*(u.length+3)) (OO u) (SL u) (by norm_num) (Wty u) p q ?_
  · rw [e1,e2,s]
    have : (0:ℝ) ≤ u.length := Nat.cast_nonneg _
    nlinarith
  · intro q1 q0 σ hσ
    rw [← o,← s]
    have l : (u++[q1]++[q0]).length = u.length+2 := by simp
    have n0 : (0:ℝ) ≤ u.length+3 := by positivity
    rcases hσ with rfl | rfl
    · have := all_rows (by norm_num) h₁ _ _ l
      have : (1000000*(1*OO (u++[q1]++[q0])):ℝ) ≤ 50*SL (u++[q1]++[q0])+
          (((|B₁|:ℤ):ℝ)+1000000*2^30)*(((u.length+2:ℕ):ℝ)+1) := by exact_mod_cast this
      push_cast at this b1 b2 hM
      have : (|(B₂:ℝ)|)*(u.length+3) ≥ 0 := by positivity
      rw [hM]
      linarith
    · have := all_rows (by norm_num) h₂ _ _ l
      have : (1000000*(-1*OO (u++[q1]++[q0])):ℝ) ≤ 50*SL (u++[q1]++[q0])+
          (((|B₂|:ℤ):ℝ)+1000000*2^30)*(((u.length+2:ℕ):ℝ)+1) := by exact_mod_cast this
      push_cast at this b1 b2 hM
      have : (|(B₁:ℝ)|)*(u.length+3) ≥ 0 := by positivity
      rw [hM]
      linarith

/-- The two rows with the last letter changed. -/
lemma d_flip {t : List Bool} (h : t ≠ []) : d (Wty (t++[true])) = -d (Wty (t++[false])) := by
  rw [Wty_snoc h,Wty_snoc h,← d_map_not,← E_not_map]; rfl

#print axioms two_rows
