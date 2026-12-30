import XbWord
import SrWord
import OdSec
import ScaleMass

/-! exact-birth, Step 2: strings with many forced letters are rare. -/
namespace Kol.Xb
open Kol.FG Kol.Es List

/-- No string of the same length in A agrees with s in the first i letters and differs from s in
the next one. -/
def Fcd (A : List Bool → Prop) (s : List Bool) (i : ℕ) : Prop :=
  ¬∃ t : List Bool, t.length = s.length ∧ s.take i++[!s.getD i false] <+: t ∧ A t

open Classical in
/-- The number of forced letters of s. -/
noncomputable def fc (A : List Bool → Prop) (s : List Bool) : ℕ :=
  ((Finset.range s.length).filter (Fcd A s)).card

lemma Fcd_zero {A : List Bool → Prop} {a : Bool} {s : List Bool} :
    Fcd A (a::s) 0 ↔ ¬∃ t : List Bool, t.length = s.length ∧ A ((!a)::t) := by
  unfold Fcd
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨t,h,p,i⟩
    rcases t with _ | ⟨b,t⟩
    · simp at h
    · simp only [take_zero,getD_cons_zero,nil_append,cons_prefix_cons] at p
      rw [← p.1] at i
      exact ⟨t,by simpa using h,i⟩
  · rintro ⟨t,h,i⟩
    exact ⟨_,by simp [h],by simp,i⟩

lemma Fcd_succ {A : List Bool → Prop} {a : Bool} {s : List Bool} {i : ℕ} :
    Fcd A (a::s) (i+1) ↔ Fcd (fun t => A (a::t)) s i := by
  unfold Fcd
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨t,h,p,k⟩
    rcases t with _ | ⟨b,t⟩
    · simp at h
    · rw [take_succ_cons,cons_append,cons_prefix_cons,getD_cons_succ] at p
      rw [← p.1] at k
      exact ⟨t,by simpa using h,p.2,k⟩
  · rintro ⟨t,h,p,k⟩
    exact ⟨a::t,by simp [h],by
      rw [take_succ_cons,cons_append,cons_prefix_cons,getD_cons_succ]; exact ⟨rfl,p⟩,k⟩

open Classical in
lemma fc_cons (A : List Bool → Prop) (a : Bool) (s : List Bool) :
    fc A (a::s) = (if Fcd A (a::s) 0 then 1 else 0)+fc (fun t => A (a::t)) s := by
  unfold fc
  rw [length_cons,Finset.card_filter,Finset.sum_range_succ',Finset.card_filter,add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => if_congr Fcd_succ rfl rfl

lemma LS_cons (n : ℕ) (f : List Bool → ℝ) :
    ∑ y ∈ LS (n+1), f y = ∑ y ∈ LS n, f (false::y)+∑ y ∈ LS n, f (true::y) := by
  have e : LS (n+1) = (LS n).image (cons false) ∪ (LS n).image (cons true) := by
    ext y
    simp only [Finset.mem_union,Finset.mem_image,mem_LS]
    constructor
    · intro h
      rcases y with _ | ⟨a,s⟩
      · simp at h
      · replace h : s.length = n := by simpa using h
        cases a
        · exact .inl ⟨s,h,rfl⟩
        · exact .inr ⟨s,h,rfl⟩
    · rintro (⟨s,h,rfl⟩ | ⟨s,h,rfl⟩) <;> simp [h]
  rw [e,Finset.sum_union,Finset.sum_image (by simp),Finset.sum_image (by simp)]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_image,not_exists,not_and]
  rintro _ ⟨s,_,rfl⟩ t _ h
  simp at h

/-- The lengths of all rows r below w, added up. -/
noncomputable def TT' (w : List Bool) : ℕ → ℝ
  | 0 => w.length
  | r+1 => 2*3^r*valsum w

lemma TT_step (w : List Bool) (r : ℕ) (c : Bool) : TT' (Kol.E c w) r ≤ 2/3*TT' w (r+1) := by
  have h2 : valsum (Kol.E c w) ≤ 2*valsum w := by
    have := valsum_eq (Kol.E c w)
    have t := count_le_length (a := true) (l := Kol.E c w)
    rw [length_E] at this t
    omega
  have h2 : (valsum (Kol.E c w):ℝ) ≤ 2*valsum w := by exact_mod_cast h2
  have p : (0:ℝ) ≤ valsum w := Nat.cast_nonneg _
  rcases r with _ | r
  · simp only [TT',length_E]; norm_num; linarith
  · simp only [TT']
    have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2*3^r by positivity)
    rw [pow_succ]; linarith

lemma TT_add (w : List Bool) (r : ℕ) :
    TT' (Kol.E false w) r+TT' (Kol.E true w) r = TT' w (r+1) := by
  rcases r with _ | r
  · simp only [TT',length_E]; norm_num; ring
  · simp only [TT']
    have : (valsum (Kol.E false w):ℝ)+valsum (Kol.E true w) = 3*valsum w := by
      exact_mod_cast Scale.two_readings w
    rw [pow_succ,← mul_add,this]; ring

open Classical in
/-- Each forced letter gains the factor 3/2: the sum over a set A of strings of r letters. -/
theorem forced_sum (r : ℕ) : ∀ (A : List Bool → Prop) (w : List Bool),
    ∑ s ∈ LS r, (if A s then (3/2:ℝ)^fc A s*(Wf w s).length else 0) ≤ TT' w r := by
  induction r with
  | zero =>
    intro A w
    have : LS 0 = {[]} := by ext y; rw [mem_LS]; simp
    rw [this,Finset.sum_singleton]
    split_ifs
    · simp [fc,TT',Wf]
    · exact Nat.cast_nonneg _
  | succ r ih =>
    intro A w
    have P (c : Bool) (h : ∀ s ∈ LS r, A (c::s) → ¬Fcd A (c::s) 0) :
        ∑ s ∈ LS r, (if A (c::s) then (3/2:ℝ)^fc A (c::s)*(Wf w (c::s)).length else 0) ≤
          TT' (Kol.E c w) r := by
      refine le_trans (Finset.sum_le_sum fun s hs => ?_) (ih (fun s => A (c::s)) (Kol.E c w))
      by_cases a : A (c::s)
      · rw [ite_eq_left a,ite_eq_left a,fc_cons,ite_eq_right (h s hs a),zero_add]; rfl
      · rw [ite_eq_right a,ite_eq_right a]
    have Q (c : Bool) : ∑ s ∈ LS r, (if A (c::s) then (3/2:ℝ)^fc A (c::s)*(Wf w (c::s)).length
        else 0) ≤ TT' w (r+1) := by
      have t := mul_le_mul_of_nonneg_left ((ih (fun s => A (c::s)) (Kol.E c w)).trans
        (TT_step w r c)) (show (0:ℝ) ≤ 3/2 by norm_num)
      rw [Finset.mul_sum] at t
      refine le_trans (Finset.sum_le_sum fun s _ => ?_) (t.trans (by linarith))
      by_cases a : A (c::s)
      · rw [ite_eq_left a,ite_eq_left a,fc_cons,pow_add,mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        split_ifs <;> norm_num
      · rw [ite_eq_right a,ite_eq_right a,mul_zero]
    have Z (c : Bool) (h : ¬∃ s ∈ LS r, A (c::s)) : ∑ s ∈ LS r,
        (if A (c::s) then (3/2:ℝ)^fc A (c::s)*(Wf w (c::s)).length else 0) = 0 :=
      Finset.sum_eq_zero fun s hs => ite_eq_right fun a => h ⟨s,hs,a⟩
    rw [LS_cons]
    by_cases h0 : ∃ s ∈ LS r, A (false::s)
    · by_cases h1 : ∃ s ∈ LS r, A (true::s)
      · rw [← TT_add]
        refine add_le_add (P false fun s hs _ => ?_) (P true fun s hs _ => ?_)
        · rw [Fcd_zero,not_not]
          obtain ⟨t,ht,a⟩ := h1
          exact ⟨t,(mem_LS.1 ht).trans (mem_LS.1 hs).symm,a⟩
        · rw [Fcd_zero,not_not]
          obtain ⟨t,ht,a⟩ := h0
          exact ⟨t,(mem_LS.1 ht).trans (mem_LS.1 hs).symm,a⟩
      · rw [Z true h1,add_zero]; exact Q false
    · rw [Z false h0,zero_add]; exact Q true

open Classical in
/-- The strings with more than b forced letters: the sum of the lengths of their tiles. -/
theorem forced_rare (A : List Bool → Prop) (c : Bool) (m : ℕ) {b : ℝ} :
    ∑ s ∈ LS m, (if A s ∧ b < fc A s then (Lty (c::s):ℝ) else 0) ≤ (2/3:ℝ)^b*(4/3*3^m) := by
  have f := forced_sum m A [c]
  have t : TT' [c] m ≤ 4/3*3^m := by
    rcases m with _ | m
    · simp only [TT']; norm_num
    · simp only [TT',pow_succ]
      have : (valsum [c]:ℝ) ≤ 2 := by cases c <;> simp [valsum,val]
      have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2*3^m by positivity)
      linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (f.trans t) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : A s
  · by_cases k : b < fc A s
    · rw [ite_eq_left ⟨h,k⟩,ite_eq_left h,← mul_assoc]
      refine le_mul_of_one_le_left (Nat.cast_nonneg _) ?_
      rw [show (2/3:ℝ)^b = (3/2:ℝ)^(-b) by
        rw [Real.rpow_neg (by norm_num),← Real.inv_rpow (by norm_num)]; norm_num,
        ← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    · rw [ite_eq_right (fun h => k h.2)]; positivity
  · rw [ite_eq_right (fun k => h k.1),ite_eq_right h,mul_zero]

end Kol.Xb
#print axioms Kol.Xb.forced_rare
