import Mathlib

/-! `results/measures/matched-share`, optimal matchings of a finite list of tiles: the matched length
is decided, up to a bounded error per type, by the numbers of tiles of each type. -/
namespace Kol.Mh
open Finset
variable {α : Type*} [DecidableEq α]

/-- A matching of the tiles of the list `l`, as an involution whose fixed points are the unmatched
tiles. The first and the last four tiles are not matched, and matched tiles have types `y` and `J y`
or `J (ρ y)`. -/
structure Mtch (J ρ : α → α) (l : List α) (σ : Equiv.Perm (Fin l.length)) : Prop where
  inv : ∀ i, σ (σ i) = i
  low : ∀ i, σ i ≠ i → 4 ≤ i.1
  high : ∀ i, σ i ≠ i → i.1+4 < l.length
  ok : ∀ i, σ i ≠ i → l[σ i] = J l[i] ∨ l[σ i] = J (ρ l[i])

/-- The total length of the matched tiles. -/
def mlen (wt : α → ℕ) (l : List α) (σ : Equiv.Perm (Fin l.length)) : ℕ :=
  ∑ i, if σ i ≠ i then wt l[i] else 0

open Classical in
/-- The largest matched length. -/
noncomputable def best (J ρ : α → α) (wt : α → ℕ) (l : List α) : ℕ :=
  (univ.filter fun σ => Mtch J ρ l σ).sup (mlen wt l)

/-- The share of an optimal matching. -/
noncomputable def share (J ρ : α → α) (wt : α → ℕ) (l : List α) : ℝ :=
  (best J ρ wt l:ℝ)/((l.map wt).sum : ℕ)

/-- The two involutions of the types commute and keep the length. -/
structure Sy (J ρ : α → α) (wt : α → ℕ) (K : Finset α) : Prop where
  JJ : ∀ y, J (J y) = y
  rr : ∀ y, ρ (ρ y) = y
  comm : ∀ y, J (ρ y) = ρ (J y)
  wJ : ∀ y, wt (J y) = wt y
  wr : ∀ y, wt (ρ y) = wt y
  KJ : ∀ y ∈ K, J y ∈ K
  Kr : ∀ y ∈ K, ρ y ∈ K

variable {J ρ : α → α} {wt : α → ℕ} {K : Finset α} {l : List α} {σ : Equiv.Perm (Fin l.length)}

lemma count_fin (l : List α) (y : α) : l.count y = (univ.filter fun i : Fin l.length => l[i] = y).card := by
  rw [card_filter]
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem l (fun z => if z = y then 1 else 0)).symm
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.count_cons,List.map_cons,List.sum_cons,ih,add_comm]; simp

/-- The number of matched tiles of a type. -/
def ma (l : List α) (σ : Equiv.Perm (Fin l.length)) (y : α) : ℕ :=
  (univ.filter fun i : Fin l.length => σ i ≠ i ∧ l[i] = y).card

lemma ma_le (y : α) : ma l σ y ≤ l.count y := by
  rw [count_fin]
  exact card_le_card fun i h => by simp only [mem_filter] at h ⊢; exact ⟨h.1,h.2.2⟩

lemma mlen_eq (hl : ∀ y ∈ l, y ∈ K) : mlen wt l σ = ∑ y ∈ K, wt y*ma l σ y := by
  have : mlen wt l σ = ∑ i ∈ univ.filter fun i : Fin l.length => σ i ≠ i, wt l[i] := by
    rw [sum_filter]; rfl
  rw [this,← sum_fiberwise_of_maps_to (t := K) (g := fun i : Fin l.length => l[i])
    fun i _ => hl _ (List.getElem_mem _)]
  refine sum_congr rfl fun y _ => ?_
  rw [filter_filter,sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2.2],sum_const,smul_eq_mul,mul_comm]
  rfl

omit [DecidableEq α] in
lemma refl_sum (h : Sy J ρ wt K) (f : α → ℕ) : ∑ y ∈ K, wt y*f (ρ y) = ∑ y ∈ K, wt y*f y :=
  sum_nbij' ρ ρ (fun y hy => h.Kr y hy) (fun y hy => h.Kr y hy) (fun y _ => h.rr y) (fun y _ => h.rr y)
    fun y _ => by rw [h.wr]

lemma two_mlen (h : Sy J ρ wt K) (hl : ∀ y ∈ l, y ∈ K) :
    2*mlen wt l σ = ∑ y ∈ K, wt y*(ma l σ y+ma l σ (ρ y)) := by
  simp only [mul_add]
  rw [sum_add_distrib,refl_sum h (ma l σ),← mlen_eq hl,two_mul]

/-- The numbers of matched tiles in an orbit and in its partner. -/
lemma ma_orbit (h : Sy J ρ wt K) (m : Mtch J ρ l σ) (y : α) :
    ma l σ y+ma l σ (ρ y) ≤ ma l σ (J y)+ma l σ (J (ρ y)) := by
  have key : (univ.filter fun i : Fin l.length => σ i ≠ i ∧ (l[i] = y ∨ l[i] = ρ y)).card ≤
      (univ.filter fun i : Fin l.length => σ i ≠ i ∧ (l[i] = J y ∨ l[i] = J (ρ y))).card := by
    refine card_le_card_of_injOn σ (fun i hi => ?_) σ.injective.injOn
    simp only [coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hi ⊢
    refine ⟨fun e => hi.1 (σ.injective e),?_⟩
    rcases m.ok i hi.1 with e | e <;> rcases hi.2 with q | q <;> rw [e,q]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · rw [h.rr]; exact Or.inl rfl
  by_cases e : ρ y = y
  · simp only [e,or_self] at key ⊢
    exact Nat.add_le_add key key
  · have e' : J y ≠ J (ρ y) := fun q => e (by rw [← h.JJ (ρ y),← q,h.JJ])
    have s (u v : α) (d : u ≠ v) : (univ.filter fun i : Fin l.length => σ i ≠ i ∧ (l[i] = u ∨ l[i] = v)).card =
        ma l σ u+ma l σ v := by
      rw [ma,ma,← card_union_of_disjoint]
      · congr 1; ext i; simp only [mem_filter,mem_union,mem_univ,true_and]; tauto
      · rw [disjoint_filter]; rintro i _ ⟨_,a⟩ ⟨_,b⟩; exact d (a.symm.trans b)
    rwa [s _ _ (Ne.symm e),s _ _ e'] at key

/-- **The upper bound of the matched length.** -/
theorem mlen_le (h : Sy J ρ wt K) (hl : ∀ y ∈ l, y ∈ K) (m : Mtch J ρ l σ) :
    2*mlen wt l σ ≤ ∑ y ∈ K, wt y*min (l.count y+l.count (ρ y)) (l.count (J y)+l.count (J (ρ y))) := by
  rw [two_mlen h hl]
  refine sum_le_sum fun y _ => ?_
  refine Nat.mul_le_mul_left _ (le_min ?_ ?_)
  · exact Nat.add_le_add (ma_le _) (ma_le _)
  · exact (ma_orbit h m y).trans (Nat.add_le_add (ma_le _) (ma_le _))

/-- The unmatched tiles of a type away from the margins. -/
def un (l : List α) (σ : Equiv.Perm (Fin l.length)) (y : α) : Finset (Fin l.length) :=
  univ.filter fun i => (4 ≤ i.1 ∧ i.1+4 < l.length) ∧ σ i = i ∧ l[i] = y

omit [DecidableEq α] in
lemma margin (l : List α) : (univ.filter fun i : Fin l.length => ¬(4 ≤ i.1 ∧ i.1+4 < l.length)).card ≤ 8 := by
  have : ((univ.filter fun i : Fin l.length => ¬(4 ≤ i.1 ∧ i.1+4 < l.length)).image Fin.val) ⊆
      range 4 ∪ Ico (l.length-4) l.length := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hj
    have := (mem_filter.1 hi).2
    have := i.2
    simp only [mem_union,mem_range,mem_Ico]; omega
  have c := card_le_card this
  rw [card_image_of_injective _ Fin.val_injective] at c
  refine c.trans ((card_union_le _ _).trans ?_)
  rw [card_range,Nat.card_Ico]; omega

lemma count_le (y : α) : l.count y ≤ ma l σ y+(un l σ y).card+8 := by
  rw [count_fin]
  refine (card_le_card (t := (univ.filter fun i : Fin l.length => σ i ≠ i ∧ l[i] = y) ∪ un l σ y ∪
    univ.filter fun i : Fin l.length => ¬(4 ≤ i.1 ∧ i.1+4 < l.length)) fun i hi => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (margin l)))
  simp only [mem_filter,mem_union,un,mem_univ,true_and] at hi ⊢
  tauto

omit [DecidableEq α] in
/-- Adding a pair to a matching. -/
lemma add_pair (m : Mtch J ρ l σ) {i j : Fin l.length} (hij : i ≠ j) (hi : σ i = i) (hj : σ j = j)
    (i4 : 4 ≤ i.1 ∧ i.1+4 < l.length) (j4 : 4 ≤ j.1 ∧ j.1+4 < l.length)
    (e : l[j] = J l[i] ∨ l[j] = J (ρ l[i])) (e' : l[i] = J l[j] ∨ l[i] = J (ρ l[j])) :
    Mtch J ρ l (σ*Equiv.swap i j) ∧ (univ.filter fun k => σ k ≠ k).card <
      (univ.filter fun k => (σ*Equiv.swap i j) k ≠ k).card := by
  have vi : (σ*Equiv.swap i j) i = j := by rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left,hj]
  have vj : (σ*Equiv.swap i j) j = i := by rw [Equiv.Perm.mul_apply,Equiv.swap_apply_right,hi]
  have vk (k) (a : k ≠ i) (b : k ≠ j) : (σ*Equiv.swap i j) k = σ k := by
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne a b]
  constructor
  · refine ⟨fun k => ?_,fun k h => ?_,fun k h => ?_,fun k h => ?_⟩
    all_goals
      by_cases a : k = i
      · subst a
        first
        | rw [vi,vj]
        | exact i4.1
        | exact i4.2
        | (simp only [vi]; exact e)
      by_cases b : k = j
      · subst b
        first
        | rw [vj,vi]
        | exact j4.1
        | exact j4.2
        | (simp only [vj]; exact e')
    · rw [vk k a b,vk _ (fun q => a (σ.injective (q.trans hi.symm))) (fun q => b (σ.injective (q.trans hj.symm))),
        m.inv]
    · rw [vk k a b] at h; exact m.low k h
    · rw [vk k a b] at h; exact m.high k h
    · rw [vk k a b] at h; simp only [vk k a b]; exact m.ok k h
  · refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨i,?_,?_⟩)
    · have hk := (mem_filter.1 hk).2
      refine mem_filter.2 ⟨mem_univ _,?_⟩
      rw [vk k (fun q => hk (by rw [q,hi])) (fun q => hk (by rw [q,hj]))]; exact hk
    · exact mem_filter.2 ⟨mem_univ _,by rw [vi]; exact hij.symm⟩
    · simp [hi]

omit [DecidableEq α] in
lemma one_match (J ρ : α → α) (l : List α) : Mtch J ρ l 1 :=
  ⟨fun _ => rfl,fun _ h => absurd rfl h,fun _ h => absurd rfl h,fun _ h => absurd rfl h⟩

/-- **A matching that loses at most a bounded number of tiles per type.** -/
theorem exists_match (h : Sy J ρ wt K) (hl : ∀ y ∈ l, y ∈ K) : ∃ σ, Mtch J ρ l σ ∧
    ∑ y ∈ K, wt y*min (l.count y+l.count (ρ y)) (l.count (J y)+l.count (J (ρ y))) ≤
      2*mlen wt l σ+18*∑ y ∈ K, wt y := by
  classical
  obtain ⟨σ,hσ,mx⟩ := exists_max_image (univ.filter fun σ => Mtch J ρ l σ)
    (fun σ => (univ.filter fun k => σ k ≠ k).card) ⟨1,mem_filter.2 ⟨mem_univ _,one_match J ρ l⟩⟩
  have m := (mem_filter.1 hσ).2
  refine ⟨σ,m,?_⟩
  rw [two_mlen h hl,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [mul_comm 18,← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have same (i j) (hi : i ∈ un l σ y ∪ un l σ (ρ y)) (hj : j ∈ un l σ (J y) ∪ un l σ (J (ρ y))) : i = j := by
    by_contra q
    simp only [un,mem_union,mem_filter,mem_univ,true_and] at hi hj
    have i4 : 4 ≤ i.1 ∧ i.1+4 < l.length := by tauto
    have j4 : 4 ≤ j.1 ∧ j.1+4 < l.length := by tauto
    have fi : σ i = i := by tauto
    have fj : σ j = j := by tauto
    have li : l[i] = y ∨ l[i] = ρ y := by tauto
    have lj : l[j] = J y ∨ l[j] = J (ρ y) := by tauto
    have := add_pair m q fi fj i4 j4
      (by rcases li with e | e <;> rcases lj with e' | e' <;> rw [e,e'] <;> simp [h.rr])
      (by rcases li with e | e <;> rcases lj with e' | e' <;> rw [e,e'] <;> simp [h.rr,h.JJ,← h.comm])
    exact absurd (mx _ (mem_filter.2 ⟨mem_univ _,this.1⟩)) (not_le.2 this.2)
  have c1 := count_le (l := l) (σ := σ) y
  have c2 := count_le (l := l) (σ := σ) (ρ y)
  have c3 := count_le (l := l) (σ := σ) (J y)
  have c4 := count_le (l := l) (σ := σ) (J (ρ y))
  have o := ma_orbit h m (J y)
  rw [← h.comm,h.JJ,h.JJ] at o
  rcases (un l σ (J y) ∪ un l σ (J (ρ y))).eq_empty_or_nonempty with z | ⟨j,hj⟩
  · obtain ⟨z1,z2⟩ := union_eq_empty.1 z
    rw [z1,card_empty] at c3
    rw [z2,card_empty] at c4
    exact (min_le_right _ _).trans (by omega)
  · have u (v : α) (hv : un l σ v ⊆ un l σ y ∪ un l σ (ρ y)) : (un l σ v).card ≤ 1 :=
      card_le_one.2 fun a ha b hb => (same a j (hv ha) hj).trans (same b j (hv hb) hj).symm
    have u1 := u y subset_union_left
    have u2 := u (ρ y) subset_union_right
    exact (min_le_left _ _).trans (by omega)

/-- **The largest matched length** up to a bounded number of tiles per type. -/
theorem best_bounds (h : Sy J ρ wt K) (hl : ∀ y ∈ l, y ∈ K) :
    2*best J ρ wt l ≤ ∑ y ∈ K, wt y*min (l.count y+l.count (ρ y)) (l.count (J y)+l.count (J (ρ y))) ∧
    ∑ y ∈ K, wt y*min (l.count y+l.count (ρ y)) (l.count (J y)+l.count (J (ρ y))) ≤
      2*best J ρ wt l+18*∑ y ∈ K, wt y := by
  classical
  constructor
  · obtain ⟨σ,hσ,e⟩ := exists_mem_eq_sup (univ.filter fun σ => Mtch J ρ l σ)
      ⟨1,mem_filter.2 ⟨mem_univ _,one_match J ρ l⟩⟩ (mlen wt l)
    have : best J ρ wt l = mlen wt l σ := by unfold best; convert e
    rw [this]; exact mlen_le h hl (mem_filter.1 hσ).2
  · obtain ⟨σ,m,e⟩ := exists_match h hl
    have : mlen wt l σ ≤ best J ρ wt l := by
      unfold best; exact le_sup (f := mlen wt l) (mem_filter.2 ⟨mem_univ _,m⟩)
    omega

/-- The same with any lawful equality test in the counts. -/
theorem best_bounds' (h : Sy J ρ wt K) (hl : ∀ y ∈ l, y ∈ K) (b : BEq α) [LawfulBEq α] :
    2*best J ρ wt l ≤ ∑ y ∈ K, wt y*min (@List.count α b y l+@List.count α b (ρ y) l)
      (@List.count α b (J y) l+@List.count α b (J (ρ y)) l) ∧
    ∑ y ∈ K, wt y*min (@List.count α b y l+@List.count α b (ρ y) l)
      (@List.count α b (J y) l+@List.count α b (J (ρ y)) l) ≤ 2*best J ρ wt l+18*∑ y ∈ K, wt y := by
  have e : b = instBEqOfDecidableEq := lawful_beq_subsingleton _ _
  subst e
  exact best_bounds h hl

end Kol.Mh
