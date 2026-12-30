import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! entropy/window-entropy: the entropy of a function at a uniform place, and bounds for it. Codes are
replaced by weights with sum at most 1 (Gibbs' inequality). -/
namespace Kol.We
open Finset
variable {β D T : Type*} {n m N : ℕ}

/-- The probability that f takes the value w at a uniform place among 0, …, N−1. -/
noncomputable def pr (N : ℕ) (f : ℕ → β) (w : β) : ℝ := by
  classical exact (((range N).filter fun x => f x = w).card:ℝ)/N

/-- The Shannon entropy (natural logarithm) of f at a uniform place among 0, …, N−1. -/
noncomputable def ent (N : ℕ) (f : ℕ → β) : ℝ := by
  classical exact -∑ w ∈ (range N).image f, pr N f w*Real.log (pr N f w)

lemma pr_pos (f : ℕ → β) {x : ℕ} (hx : x < N) : 0 < pr N f (f x) := by
  classical
  unfold pr
  have : 0 < ((range N).filter fun y => f y = f x).card :=
    card_pos.2 ⟨x,mem_filter.2 ⟨mem_range.2 hx,rfl⟩⟩
  have : 0 < N := by omega
  positivity

/-- A sum over places, grouped by values. -/
lemma group [DecidableEq β] (f : ℕ → β) (g : β → ℝ) (hN : 0 < N) :
    ∑ x ∈ range N, g (f x) = N*∑ w ∈ (range N).image f, pr N f w*g w := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := (range N).image f)
    fun x hx => mem_image_of_mem f hx,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2],sum_const,nsmul_eq_mul]
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : pr N f w*N = (((range N).filter fun x => f x = w).card:ℝ) := by
    unfold pr
    rw [div_mul_cancel₀ _ this]
    congr!
  rw [← e]
  ring

lemma ent_eq (f : ℕ → β) (hN : 0 < N) :
    N*ent N f = ∑ x ∈ range N, -Real.log (pr N f (f x)) := by
  classical
  rw [group f (fun w => -Real.log (pr N f w)) hN]
  unfold ent
  rw [← sum_neg_distrib]
  congr 1
  convert sum_congr rfl fun w _ => ?_ using 2
  ring

/-- Weights with sum at most 1. -/
def Sub (q : D → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∀ S : Finset D, ∑ a ∈ S, q a ≤ 1

/-- Gibbs' inequality: if f is a function of the data d, and q is a weight on the data. -/
theorem gibbs (f : ℕ → β) (d : ℕ → D) (φ : D → β) {q : D → ℝ} (hq : Sub q) (hN : 0 < N)
    (hf : ∀ x < N, f x = φ (d x)) (pos : ∀ x < N, 0 < q (d x)) :
    N*ent N f ≤ ∑ x ∈ range N, -Real.log (q (d x)) := by
  classical
  rw [ent_eq f hN,← sub_nonpos,← sum_sub_distrib]
  let r : β → ℝ := fun w => ∑ e ∈ (range N).image d with φ e = w, q e
  have h1 : ∀ x ∈ range N, -Real.log (pr N f (f x))-(-Real.log (q (d x))) ≤
      r (f x)/pr N f (f x)-1 := fun x hx => by
    have hx' := mem_range.1 hx
    have p := pr_pos f hx'
    have l : q (d x) ≤ r (f x) := by
      refine single_le_sum (f := q) (fun e _ => hq.1 e) (mem_filter.2 ⟨mem_image_of_mem d hx,?_⟩)
      exact (hf x hx').symm
    have g := Real.log_le_sub_one_of_pos (div_pos ((pos x hx').trans_le l) p)
    rw [Real.log_div ((pos x hx').trans_le l).ne' p.ne'] at g
    have := Real.log_le_log (pos x hx') l
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_sub_distrib,group f (fun w => r w/pr N f w) hN]
  have h2 : ∑ w ∈ (range N).image f, pr N f w*(r w/pr N f w) = ∑ w ∈ (range N).image f, r w := by
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hw
    exact mul_div_cancel₀ _ (pr_pos f (mem_range.1 hx)).ne'
  have h3 : ∑ w ∈ (range N).image f, r w ≤ 1 := by
    refine (sum_fiberwise_of_maps_to (g := φ) (f := q) fun e he => ?_).trans_le ?_
    · obtain ⟨x,hx,rfl⟩ := mem_image.1 he
      rw [← hf x (mem_range.1 hx)]
      exact mem_image_of_mem f hx
    · exact hq.2 _
  rw [h2]
  have : (0:ℝ) < N := by exact_mod_cast hN
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  nlinarith

/-- If no value has probability more than c, the entropy is at least −log c. -/
theorem ent_ge (f : ℕ → β) {c : ℝ} (hN : 0 < N) (h : ∀ x < N, pr N f (f x) ≤ c) :
    -Real.log c ≤ ent N f := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  refine le_of_mul_le_mul_left ?_ this
  rw [ent_eq f hN]
  calc (N:ℝ)*(-Real.log c) = ∑ _x ∈ range N, -Real.log c := by simp
    _ ≤ _ := sum_le_sum fun x hx => neg_le_neg
      (Real.log_le_log (pr_pos f (mem_range.1 hx)) (h x (mem_range.1 hx)))

/-- The entropy is at most the logarithm of the number of values. -/
theorem ent_le_card (f : ℕ → β) (A : Finset β) (hN : 0 < N) (h : ∀ x < N, f x ∈ A) :
    ent N f ≤ Real.log A.card := by
  classical
  have p : (0:ℝ) < N := by exact_mod_cast hN
  have c : 0 < A.card := card_pos.2 ⟨_,h 0 hN⟩
  have c' : (0:ℝ) < A.card := by exact_mod_cast c
  refine le_of_mul_le_mul_left ?_ p
  refine (gibbs f f id (q := fun a => if a ∈ A then 1/(A.card:ℝ) else 0) ⟨fun a => ?_,fun B => ?_⟩ hN
    (fun _ _ => rfl) fun x hx => ?_).trans_eq ?_
  · dsimp only; split_ifs <;> positivity
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div,div_le_one c']
    exact_mod_cast card_le_card fun x hx => (mem_filter.1 hx).2
  · rw [ite_eq_left (h x hx)]; positivity
  · rw [sum_congr rfl fun x hx => by rw [ite_eq_left (h x (mem_range.1 hx)),one_div,Real.log_inv,neg_neg]]
    simp

/-- The entropy is at most log N. -/
theorem ent_le_log (f : ℕ → β) (hN : 0 < N) : ent N f ≤ Real.log N := by
  classical
  have p : (0:ℝ) < N := by exact_mod_cast hN
  refine le_of_mul_le_mul_left ?_ p
  rw [ent_eq f hN]
  calc _ ≤ ∑ _x ∈ range N, Real.log N := sum_le_sum fun x hx => by
        rw [neg_le,← Real.log_inv]
        refine Real.log_le_log (by positivity) ?_
        unfold pr
        rw [inv_eq_one_div]
        have : 0 < ((range N).filter fun y => f y = f x).card := card_pos.2 ⟨x,mem_filter.2 ⟨hx,rfl⟩⟩
        have : (1:ℝ) ≤ ((range N).filter fun y => f y = f x).card := by exact_mod_cast this
        convert div_le_div_of_nonneg_right this p.le
    _ = _ := by simp

/-! ### Weights on lists and on the data of a window -/

/-- The weight of a list: each entry costs its own weight and a factor 2, the end a factor 2. -/
noncomputable def wt (q : T → ℝ) : List T → ℝ
  | [] => 1/2
  | a :: l => q a/2*wt q l

lemma wt_nonneg {q : T → ℝ} (hq : Sub q) (l : List T) : 0 ≤ wt q l := by
  induction l with
  | nil => norm_num [wt]
  | cons a l ih => exact mul_nonneg (div_nonneg (hq.1 a) (by norm_num)) ih

lemma wt_pos {q : T → ℝ} (l : List T) (h : ∀ a ∈ l, 0 < q a) : 0 < wt q l := by
  induction l with
  | nil => norm_num [wt]
  | cons a l ih =>
    exact mul_pos (half_pos (h a (by simp))) (ih fun b hb => h b (by simp [hb]))

lemma wt_log {q : T → ℝ} (l : List T) (h : ∀ a ∈ l, 0 < q a) :
    -Real.log (wt q l) = Real.log 2+(l.map fun a => -Real.log (q a)+Real.log 2).sum := by
  induction l with
  | nil => simp [wt]
  | cons a l ih =>
    have h' : ∀ b ∈ l, 0 < q b := fun b hb => h b (by simp [hb])
    have p := h a (by simp)
    have ih := ih h'
    rw [wt,Real.log_mul (half_pos p).ne' (wt_pos l h').ne',Real.log_div p.ne' (by norm_num),
      List.map_cons,List.sum_cons]
    linarith

theorem wt_sub {q : T → ℝ} (hq : Sub q) : Sub (wt q) := by
  classical
  refine ⟨wt_nonneg hq,fun S => ?_⟩
  suffices h : ∀ n, ∀ S : Finset (List T), (∀ l ∈ S, l.length ≤ n) → ∑ l ∈ S, wt q l ≤ 1 from
    h (S.sup List.length) S fun l hl => le_sup (f := List.length) hl
  intro n
  induction n with
  | zero =>
    intro S hS
    have : S ⊆ {[]} := fun l hl => by simpa using hS l hl
    refine (sum_le_sum_of_subset_of_nonneg this fun l _ _ => wt_nonneg hq l).trans ?_
    norm_num [wt]
  | succ n ih =>
    intro S hS
    let A := S.biUnion fun l => l.head?.toFinset
    let B := (S.image List.tail)
    have sub : S ⊆ insert [] ((A ×ˢ B).image fun p => p.1 :: p.2) := by
      intro l hl
      cases l with
      | nil => simp
      | cons a l =>
        refine mem_insert_of_mem (mem_image.2 ⟨(a,l),mem_product.2 ⟨?_,?_⟩,rfl⟩)
        · exact mem_biUnion.2 ⟨_,hl,by simp⟩
        · exact mem_image.2 ⟨_,hl,rfl⟩
    refine (sum_le_sum_of_subset_of_nonneg sub fun l _ _ => wt_nonneg hq l).trans ?_
    rw [sum_insert (by simp),sum_image fun p _ p' _ e => by
      simp only [List.cons.injEq] at e; exact Prod.ext e.1 e.2,sum_product]
    have hB : ∑ l ∈ B, wt q l ≤ 1 := ih B fun l hl => by
      obtain ⟨l',hl',rfl⟩ := mem_image.1 hl
      have := hS l' hl'
      rw [List.length_tail]; omega
    have e : ∑ a ∈ A, ∑ l ∈ B, wt q (a :: l) = (∑ a ∈ A, q a)/2*∑ l ∈ B, wt q l := by
      rw [sum_div,sum_mul]
      exact sum_congr rfl fun a _ => by rw [mul_sum]; rfl
    rw [e]
    have hA := hq.2 A
    have a0 : 0 ≤ ∑ a ∈ A, q a := sum_nonneg fun a _ => hq.1 a
    have b0 : 0 ≤ ∑ l ∈ B, wt q l := sum_nonneg fun l _ => wt_nonneg hq l
    have : wt q [] = 1/2 := rfl
    rw [this]
    nlinarith

/-- The weight of the data of a window: a bit; the first block, the place in it, the later blocks. -/
noncomputable def full (q₁ q₂ : T → ℝ) (len : T → ℕ) : Option (T × ℕ × List T) → ℝ
  | none => 1/2
  | some (t,i,l) => 1/2*(q₁ t*((if i < len t then 1/(len t:ℝ) else 0)*wt q₂ l))

lemma sub_mul {A B : Type*} {p : A → ℝ} {q : A → B → ℝ} (hp : Sub p) (hq : ∀ a, Sub (q a)) :
    Sub fun x : A × B => p x.1*q x.1 x.2 := by
  classical
  refine ⟨fun x => mul_nonneg (hp.1 _) ((hq _).1 _),fun S => ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg (subset_product (s := S)) fun x _ _ =>
    mul_nonneg (hp.1 _) ((hq _).1 _)).trans ?_
  rw [sum_product]
  refine (sum_le_sum fun a _ => ?_).trans (hp.2 (S.image Prod.fst))
  dsimp only
  rw [← mul_sum]
  exact mul_le_of_le_one_right (hp.1 a) ((hq a).2 _)

lemma sub_place (L : ℕ) : Sub fun i : ℕ => if i < L then 1/(L:ℝ) else 0 := by
  classical
  refine ⟨fun i => by dsimp only; split_ifs <;> positivity,fun S => ?_⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have : (S.filter fun i => i < L).card ≤ L := by
    calc _ ≤ (range L).card := card_le_card fun i hi => mem_range.2 (mem_filter.1 hi).2
      _ = L := card_range L
  rcases Nat.eq_zero_or_pos L with rfl | h
  · simp
  · rw [mul_one_div,div_le_one (by exact_mod_cast h)]; exact_mod_cast this

theorem full_sub {q₁ q₂ : T → ℝ} (h₁ : Sub q₁) (h₂ : Sub q₂) (len : T → ℕ) :
    Sub (full q₁ q₂ len) := by
  classical
  have h := sub_mul h₁ fun t => sub_mul (sub_place (len t)) fun _ => wt_sub h₂
  refine ⟨fun a => ?_,fun S => ?_⟩
  · rcases a with _ | ⟨t,i,l⟩
    · norm_num [full]
    · exact mul_nonneg (by norm_num) (h.1 (t,i,l))
  · have sub : S ⊆ insertNone S.eraseNone := fun a ha => by
      rw [insertNone_eraseNone]; exact mem_insert_of_mem ha
    have nn : ∀ a, 0 ≤ full q₁ q₂ len a := fun a => by
      rcases a with _ | ⟨t,i,l⟩
      · norm_num [full]
      · exact mul_nonneg (by norm_num) (h.1 (t,i,l))
    refine (sum_le_sum_of_subset_of_nonneg sub fun a _ _ => nn a).trans ?_
    rw [sum_insertNone]
    have := h.2 S.eraseNone
    have e : ∑ x ∈ S.eraseNone, full q₁ q₂ len (some x) = 1/2*∑ x ∈ S.eraseNone,
        q₁ x.1*((if x.2.1 < len x.1 then 1/(len x.1:ℝ) else 0)*wt q₂ x.2.2) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => rfl
    rw [e]
    have : full q₁ q₂ len none = 1/2 := rfl
    linarith

end Kol.We
