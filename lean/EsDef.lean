import SrCross

/-! even-stretches, Sections 1 and 2: the counts F(n,d) and Z(n,d), the types of the places of a
word, and formula (2.1).

The rule that expands a word is an argument `st`: `st c w` is the next word with first letter c.
For the note's tiles it is `E`, which is the map `X val` of odometer-dichotomy. The other rules are
the controls of Section 5. A tile is given by its string `r :: a`. -/
namespace Kol.Es
open Kol.Sr Finset Kol.FG

section defs
variable (st : Bool → List Bool → List Bool)

/-- The tile with the string (r; a₁, …, a_d). -/
def tile : List Bool → List Bool
  | [] => []
  | r :: a => run st [r] a

/-- Even_n(w): the probability that w⁰, …, w^{n−1} all have even length, for fair first letters. -/
noncomputable def ev (n : ℕ) (w : List Bool) : ℝ :=
  pr n fun s => ∀ m < n, 2 ∣ (run st w (s.take m)).length

/-- The stretch from the first of the two places (included) to the second (excluded). -/
def str (w : List Bool) (i j : ℕ) : List Bool := (w.take (max i j)).drop (min i j)

/-- The sum over the pairs of places with equal letters. -/
noncomputable def prs (w : List Bool) (f : List Bool → ℝ) : ℝ :=
  ∑ i ∈ range w.length, ∑ j ∈ range w.length,
    if w.getD i false = w.getD j false then f (str w i j) else 0

/-- The total length of the 2^{d+1} tiles of height d. -/
def tot (d : ℕ) : ℕ := ∑ t ∈ KS d, (tile st t).length

/-- F(n,d). -/
noncomputable def F (n d : ℕ) : ℝ :=
  1/tot st d*∑ t ∈ KS d, 1/((tile st t).length:ℝ)*prs (tile st t) (ev st n)

/-- Z(n,d), for n ≥ 1. -/
noncomputable def Z (n d : ℕ) : ℝ :=
  2^n/tot st d*∑ t ∈ KS d, 1/((tile st t).length:ℝ)*
    prs (tile st t) fun w => 2*ev st n w-ev st (n-1) w

lemma ev_zero (w : List Bool) : ev st 0 w = 1 := by
  classical
  unfold ev; rw [pr_zero]; simp

lemma prs_add (w : List Bool) (f g : List Bool → ℝ) (a b : ℝ) :
    prs w (fun u => a*f u-b*g u) = a*prs w f-b*prs w g := by
  unfold prs
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- The recursion 2^{n+1}F(n,d) = 2ⁿF(n−1,d) + Z(n,d). -/
theorem F_succ (n d : ℕ) : 2^(n+2)*F st (n+1) d = 2^(n+1)*F st n d+Z st (n+1) d := by
  unfold Z F
  have : ∀ t, prs (tile st t) (fun w => 2*ev st (n+1) w-ev st (n+1-1) w) =
      2*prs (tile st t) (ev st (n+1))-prs (tile st t) (ev st n) := fun t => by
    have := prs_add (tile st t) (ev st (n+1)) (ev st n) 2 1
    simpa only [one_mul,Nat.add_sub_cancel] using this
  simp only [this,mul_sub,sum_sub_distrib]
  have a : ∑ t ∈ KS d, 1/((tile st t).length:ℝ)*(2*prs (tile st t) (ev st (n+1))) =
      2*∑ t ∈ KS d, 1/((tile st t).length:ℝ)*prs (tile st t) (ev st (n+1)) := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  rw [a]; ring
end defs

/-! ### Means over fair columns -/
/-- The words of length n. -/
def LS (n : ℕ) : Finset (List Bool) := univ.image fun s : Fin n → Bool => List.ofFn s
lemma mem_LS {n : ℕ} {y : List Bool} : y ∈ LS n ↔ y.length = n := by
  unfold LS
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨s,rfl⟩; simp
  · rintro rfl; exact ⟨fun i => y[i],List.ofFn_getElem ..⟩
lemma sum_LS (n : ℕ) (f : List Bool → ℝ) : ∑ y ∈ LS n, f y = ∑ s : Fin n → Bool, f (List.ofFn s) :=
  sum_image fun _ _ _ _ h => List.ofFn_injective h

/-- The mean over a fair word of length n. -/
noncomputable def av (n : ℕ) (f : List Bool → ℝ) : ℝ := (∑ y ∈ LS n, f y)/2^n

lemma card_LS (n : ℕ) : (LS n).card = 2^n := by
  unfold LS; rw [card_image_of_injective _ List.ofFn_injective]; simp

lemma pr_av (n : ℕ) (E : List Bool → Prop) [DecidablePred E] :
    pr n E = av n fun y => if E y then 1 else 0 := by
  classical
  unfold pr av
  rw [sum_LS,card_filter]; push_cast; congr!

lemma av_congr {n : ℕ} {f g : List Bool → ℝ} (h : ∀ y, y.length = n → f y = g y) : av n f = av n g := by
  unfold av; rw [sum_congr rfl fun y hy => h y (mem_LS.1 hy)]
lemma av_mono {n : ℕ} {f g : List Bool → ℝ} (h : ∀ y, y.length = n → f y ≤ g y) : av n f ≤ av n g := by
  unfold av; exact div_le_div_of_nonneg_right (sum_le_sum fun y hy => h y (mem_LS.1 hy)) (by positivity)
lemma av_const (n : ℕ) (c : ℝ) : av n (fun _ => c) = c := by
  unfold av; rw [sum_const,card_LS,nsmul_eq_mul]; push_cast; field_simp
lemma av_add (n : ℕ) (f g : List Bool → ℝ) : av n (fun y => f y+g y) = av n f+av n g := by
  unfold av; rw [sum_add_distrib,add_div]
lemma av_mul (n : ℕ) (c : ℝ) (f : List Bool → ℝ) : av n (fun y => c*f y) = c*av n f := by
  unfold av; rw [← mul_sum,mul_div_assoc]
lemma av_sum {ι : Type*} (n : ℕ) (S : Finset ι) (f : ι → List Bool → ℝ) :
    av n (fun y => ∑ i ∈ S, f i y) = ∑ i ∈ S, av n (f i) := by
  unfold av; rw [sum_comm,sum_div]

/-- A bijection of columns carries fair columns to fair columns. -/
lemma av_inv {n : ℕ} {φ : List Bool → List Bool} (hl : ∀ y, (φ y).length = y.length)
    (hi : Function.Injective φ) (f : List Bool → ℝ) : av n (fun y => f (φ y)) = av n f := by
  unfold av
  congr 1
  have m : Set.MapsTo φ (LS n) (LS n) := fun y hy => mem_coe.2 (mem_LS.2 ((hl y).trans (mem_LS.1 (mem_coe.1 hy))))
  exact sum_nbij φ m hi.injOn (surjOn_of_injOn_of_card_le φ m hi.injOn le_rfl) fun _ _ => rfl

lemma LS_succ (n : ℕ) (f : List Bool → ℝ) :
    ∑ y ∈ LS (n+1), f y = ∑ y ∈ LS n, (f (y++[false])+f (y++[true])) := by
  have e : LS (n+1) = (LS n ×ˢ (univ : Finset Bool)).image fun p => p.1++[p.2] := by
    ext y; simp only [mem_image,mem_product,mem_univ,and_true,mem_LS,Prod.exists]
    constructor
    · intro hy
      have : y ≠ [] := by rintro rfl; simp at hy
      exact ⟨y.dropLast,y.getLast this,by simp [hy],List.dropLast_append_getLast _⟩
    · rintro ⟨p,b,h,rfl⟩; simp [h]
  rw [e,sum_image,sum_product]
  · exact sum_congr rfl fun y _ => by rw [Fintype.sum_bool,add_comm]
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    have := List.append_inj' h rfl
    exact Prod.ext this.1 (List.cons.inj this.2).1

lemma av_succ (n : ℕ) (f : List Bool → ℝ) :
    av (n+1) f = av n fun y => (f (y++[false])+f (y++[true]))/2 := by
  unfold av; rw [LS_succ,← sum_div,pow_succ]; field_simp

/-- The strings of the tiles of height n+d: the string of the tile above and the column below. -/
lemma sum_KS_add (d n : ℕ) (f : List Bool → ℝ) :
    ∑ T ∈ KS (n+d), f T = ∑ t ∈ KS d, ∑ y ∈ LS n, f (t++y) := by
  induction n generalizing f with
  | zero =>
    rw [zero_add]
    refine sum_congr rfl fun t _ => ?_
    have : LS 0 = {[]} := by decide
    rw [this,sum_singleton,List.append_nil]
  | succ n ih =>
    rw [show n+1+d = n+d+1 by omega,sum_KS_succ,ih]
    refine sum_congr rfl fun t _ => ?_
    rw [LS_succ]; simp only [List.append_assoc]

/-! ### Types -/
section types
variable (v : Bool → ℕ)

/-- The type u_i of the place i of w, when y is the column at the start of w. -/
def ty (w y : List Bool) (i : ℕ) : List Bool := w.getD i false :: Od.g v (w.take i) y
/-- N_u: the number of places of the type u. -/
def ct (w y u : List Bool) : ℕ := ((range w.length).filter fun i => ty v w y i = u).card

variable {v}
lemma ty_mem {n : ℕ} {y : List Bool} (hy : y.length = n) (w : List Bool) (i : ℕ) : ty v w y i ∈ KS n := by
  rw [mem_KS]; simp [ty,hy]

lemma ct_sum {n : ℕ} {y : List Bool} (hy : y.length = n) (w : List Bool) :
    ∑ u ∈ KS n, ct v w y u = w.length := by
  unfold ct
  rw [← card_eq_sum_card_fiberwise fun i _ => ty_mem hy w i,card_range]

lemma ct_sq {n : ℕ} {y : List Bool} (hy : y.length = n) (w : List Bool) :
    ∑ u ∈ KS n, (ct v w y u:ℝ)^2 =
      ∑ i ∈ range w.length, ∑ j ∈ range w.length, if ty v w y i = ty v w y j then (1:ℝ) else 0 := by
  have c (u : List Bool) : (ct v w y u:ℝ) = ∑ i ∈ range w.length, if ty v w y i = u then (1:ℝ) else 0 := by
    unfold ct; rw [card_filter]; push_cast; rfl
  simp only [c,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem _ (ty_mem hy w i)]
  · rw [ite_eq_left rfl,one_mul]
    exact if_congr eq_comm rfl rfl
  · intro u _ hu; rw [ite_eq_right fun h => hu h.symm,zero_mul]

lemma ev_eq (n : ℕ) (w : List Bool) : ev (Od.X v) n w = fixn v n w := (fixn_eq n w).symm

/-- Two places with the same letter have equal types exactly if the stretch between them stays
even; for a fair column this has the probability Even_n. -/
lemma pair_ev (n : ℕ) (w : List Bool) (i j : ℕ) :
    av n (fun y => if ty v w y i = ty v w y j then (1:ℝ) else 0) =
      if w.getD i false = w.getD j false then ev (Od.X v) n (str w i j) else 0 := by
  classical
  wlog h : i ≤ j generalizing i j
  · have := this j i (by omega)
    rw [show str w i j = str w j i by unfold str; rw [max_comm,min_comm]]
    rw [if_congr (eq_comm (a := w.getD i false)) rfl rfl,← this]
    exact av_congr fun y _ => if_congr eq_comm rfl rfl
  by_cases e : w.getD i false = w.getD j false
  · rw [ite_eq_left e,ev_eq,fixn,pr_av]
    refine Eq.trans ?_ (av_inv (φ := Od.g v (w.take i)) (fun y => Od.length_g _ _)
      (fun _ _ => Od.g_inj _) fun s => if Od.g v (str w i j) s = s then (1:ℝ) else 0)
    refine av_congr fun y _ => if_congr ?_ rfl rfl
    have s : w.take j = w.take i++str w i j := by
      unfold str
      rw [max_eq_right h,min_eq_left h]
      have := List.take_append_drop i (w.take j)
      rwa [List.take_take,min_eq_left h,eq_comm] at this
    unfold ty
    rw [s,Od.g_append,List.cons.injEq,and_iff_right e]
    exact eq_comm
  · rw [ite_eq_right e]
    exact (av_congr fun y _ => ite_eq_right fun k => e (List.cons.inj k).1).trans (av_const n 0)

/-- **(2.1)** for one word, before division by |t|². -/
theorem prs_eq (n : ℕ) (w : List Bool) :
    prs w (ev (Od.X v) n) = av n fun y => ∑ u ∈ KS n, (ct v w y u:ℝ)^2 := by
  rw [av_congr fun y hy => ct_sq hy w,av_sum]
  unfold prs
  refine sum_congr rfl fun i _ => ?_
  rw [av_sum]
  exact sum_congr rfl fun j _ => (pair_ev n w i j).symm

lemma ty_snoc (w y : List Bool) (c : Bool) (i : ℕ) : ∃ b, ty v w (y++[c]) i = ty v w y i++[b] := by
  have h := Od.g_take (v := v) (w.take i) (y++[c]) y.length
  rw [List.take_left] at h
  have l : (Od.g v (w.take i) (y++[c])).length = y.length+1 := by simp
  have ne : Od.g v (w.take i) (y++[c]) ≠ [] := by intro q; rw [q] at l; simp at l
  refine ⟨(Od.g v (w.take i) (y++[c])).getLast ne,?_⟩
  unfold ty
  rw [List.cons_append,← h]
  congr 1
  conv_lhs => rw [← List.dropLast_append_getLast ne]
  rw [List.dropLast_eq_take,l,Nat.add_sub_cancel]

/-- The two twins together. -/
lemma ct_twin (w y u : List Bool) (c : Bool) :
    ct v w (y++[c]) (u++[false])+ct v w (y++[c]) (u++[true]) = ct v w y u := by
  unfold ct
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union,mem_filter]
    obtain ⟨b,hb⟩ := ty_snoc (v := v) w y c i
    rw [hb,List.append_singleton_inj,List.append_singleton_inj]
    cases b <;> simp
  · refine disjoint_left.2 fun i a b => ?_
    have := (mem_filter.1 a).2.symm.trans (mem_filter.1 b).2
    simp at this

/-- **(2.1)**, the signed form, for one word. -/
theorem prs_signed (n : ℕ) (w : List Bool) :
    prs w (fun u => 2*ev (Od.X v) (n+1) u-ev (Od.X v) n u) =
      av (n+1) fun y => ∑ u ∈ KS n, ((ct v w y (u++[false]):ℝ)-ct v w y (u++[true]))^2 := by
  have a := prs_add w (ev (Od.X v) (n+1)) (ev (Od.X v) n) 2 1
  simp only [one_mul] at a
  rw [a,prs_eq,prs_eq]
  have b : av n (fun y => ∑ u ∈ KS n, (ct v w y u:ℝ)^2) =
      av (n+1) fun y => ∑ u ∈ KS n, ((ct v w y (u++[false]):ℝ)+ct v w y (u++[true]))^2 := by
    rw [av_succ]
    refine av_congr fun y _ => ?_
    have h (c : Bool) (u : List Bool) : (ct v w (y++[c]) (u++[false]):ℝ)+ct v w (y++[c]) (u++[true]) =
        ct v w y u := by exact_mod_cast ct_twin w y u c
    simp only [h]; ring
  rw [b,← av_mul,sub_eq_add_neg,← neg_one_mul,← av_mul,← av_add]
  refine av_congr fun y _ => ?_
  rw [sum_KS_succ,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring
end types

end Kol.Es
#print axioms Kol.Es.F_succ
#print axioms Kol.Es.prs_signed
