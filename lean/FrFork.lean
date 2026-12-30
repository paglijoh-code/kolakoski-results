import FrBase
import MorIff

/-! first-repeats, Theorem 2: branching columns; the pair lemma. -/
namespace Kol.Fr
open List Function Filter Kol.Hist
variable {n m t x y p q : ℕ}

/-- F(x) = P(x)+1. -/
def F (x : ℕ) : ℕ := P x+1

lemma F_lt (h : x < y) : F x < F y := Nat.succ_lt_succ (RO.P_lt_iff.2 h)
lemma F_col (h : Col x = Col y) : Col (F x) = Col (F y) := by
  refine (cross ?_).2 (col_P h)
  rw [k_P,k_P]; exact congrFun h 0
lemma F_big (x : ℕ) : x < F x := Nat.lt_succ_of_le (le_P x)
lemma F_pos (x : ℕ) : 1 ≤ F x := Nat.succ_pos _

lemma F_iter_lt (h : x < y) (j : ℕ) : F^[j] x < F^[j] y := by
  induction j with
  | zero => exact h
  | succ j ih => rw [iterate_succ_apply',iterate_succ_apply']; exact F_lt ih
lemma F_iter_col (h : Col x = Col y) (j : ℕ) : Col (F^[j] x) = Col (F^[j] y) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [iterate_succ_apply',iterate_succ_apply']; exact F_col ih
lemma F_iter_big (x j : ℕ) : x+j ≤ F^[j] x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    have := F_big (F^[j] x)
    omega

/-- 𝓘: the columns at two positive cuts followed by different letters. -/
def II : Set (ℕ → Bool) := {c | ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ Col x = c ∧ Col y = c ∧ k x ≠ k y}

/-- The strings counted by B_t. -/
def Bt (t : ℕ) : Set (List Bool) := {u | ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ (x : ℕ∞) < ft t ∧ (y : ℕ∞) < ft t ∧
  phs t x = u ∧ phs t y = u ∧ k x ≠ k y}

lemma Bt_finite (t : ℕ) : (Bt t).Finite := (words_finite t).subset fun u hu => by
  obtain ⟨x,-,-,-,-,-,e,-⟩ := hu
  rw [← e]; exact length_phs t x

/-- Step 4: if (DC) fails, some two positive cuts with one column have different next letters. -/
theorem branch_pair (nd : ¬ DC) : ∃ p q, 1 ≤ p ∧ p < q ∧ Col p = Col q ∧ k p ≠ k q := by
  obtain ⟨x,y,l,e⟩ := not_DC.1 nd
  obtain ⟨x,y,hx,l,e⟩ : ∃ x y, 1 ≤ x ∧ x < y ∧ Col x = Col y :=
    ⟨F x,F y,F_pos x,F_lt l,F_col e⟩
  by_contra! no
  have all : ∀ i, Col (x+i) = Col (y+i) := by
    intro i
    induction i with
    | zero => exact e
    | succ i ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact (cross (no _ _ (by omega) (by omega) ih)).2 ih
  refine Restart.aperiodic (y-x) (by omega) x fun i hi => ?_
  have := no (x+(i-x)) (y+(i-x)) (by omega) (by omega) (all _)
  rw [show x+(i-x) = i by omega,show y+(i-x) = i+(y-x) by omega] at this
  exact this.symm

/-- The pair lemma: both properties persist under F. -/
theorem pair_persist (e : Col p = Col q) (h : k p ≠ k q) :
    ∀ j, Col (F^[j] p) = Col (F^[j] q) ∧ k (F^[j] p) ≠ k (F^[j] q) := by
  intro j
  induction j with
  | zero => exact ⟨e,h⟩
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    generalize F^[j] p = p at ih ⊢
    generalize F^[j] q = q at ih ⊢
    refine ⟨F_col ih.1,?_⟩
    have b : p.bodd = q.bodd := congrFun ih.1 0
    have c := ih.2
    change k (P p+1) ≠ k (P q+1)
    rw [Restart.second,Restart.second,b]
    revert c
    cases k p <;> cases k q <;> cases q.bodd <;> simp

lemma II_empty (dc : DC) : II = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro c ⟨x,y,-,-,e,e',ne⟩
  exact ne (by rw [dc x y (e.trans e'.symm)])

/-- Step 3: without (DC) and without morphicity there are infinitely many branching columns. -/
theorem II_infinite (hm : ¬ PL.Morphic k) (nd : ¬ DC) : II.Infinite := by
  set mk : ℕ → Prop := fun y => ∀ x, 1 ≤ x → x < y → Col x ≠ Col y with hmk
  have inf : ∀ N, ∃ y ≥ N, mk y := by
    by_contra! c
    obtain ⟨N,hN⟩ := c
    refine hm (Mor.columns_iff.2 ?_)
    refine ((Set.finite_Iio (N+1)).image Col).subset ?_
    rintro _ ⟨y,rfl⟩
    change Col y ∈ _
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      by_cases h : y < N+1
      · exact ⟨y,h,rfl⟩
      · have := hN y (by omega)
        rw [hmk] at this
        push Not at this
        obtain ⟨x,-,l,e⟩ := this
        rw [← e]; exact ih x l
  obtain ⟨p,q,hp,l,e,-⟩ := branch_pair nd
  have start : ∀ N, ∃ y ≥ N, ¬ mk y ∧ mk (y+1) := by
    classical
    intro N
    have u : ¬ mk (F^[N] q) := fun h =>
      h (F^[N] p) (by have := F_iter_big p N; omega) (F_iter_lt l N) (F_iter_col e N)
    have big := F_iter_big q N
    generalize F^[N] q = z at u big
    have ex : ∃ i, mk (z+i) := by
      obtain ⟨y,hy,h⟩ := inf z
      exact ⟨y-z,by rwa [show z+(y-z) = y by omega]⟩
    have h1 := Nat.find_spec ex
    have h2 := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
    generalize Nat.find ex = i at h1 h2
    rcases i with _ | i
    · exact absurd h1 u
    · exact ⟨z+i,by omega,h2 i (Nat.lt_succ_self i),h1⟩
  have wit : ∀ y, ¬ mk y ∧ mk (y+1) → ∃ x, 1 ≤ x ∧ x < y ∧ Col x = Col y ∧ k x ≠ k y := by
    rintro y ⟨h1,h2⟩
    rw [hmk] at h1
    push Not at h1
    obtain ⟨x,h,l,e⟩ := h1
    exact ⟨x,h,l,e,fun z => h2 (x+1) (by omega) (by omega) ((cross z).2 e)⟩
  have dist : ∀ y y', y < y' → (¬ mk y ∧ mk (y+1)) → (¬ mk y' ∧ mk (y'+1)) → Col y ≠ Col y' := by
    intro y y' l h h' e
    obtain ⟨x,hx,lx,ex,ne⟩ := wit y h
    by_cases z : k y = k y'
    · exact h'.2 (y+1) (by omega) (by omega) ((cross z).2 e)
    · refine h'.2 (x+1) (by omega) (by omega) ((cross ?_).2 (ex.trans e))
      revert ne z
      cases k x <;> cases k y <;> cases k y' <;> simp
  have A : {y | ¬ mk y ∧ mk (y+1)}.Infinite := 
    Set.infinite_of_forall_exists_gt fun N => (start (N+1)).imp fun _ h => ⟨h.2,h.1⟩
  refine (A.image (f := Col) ?_).mono ?_
  · intro y hy y' hy' e
    rcases lt_trichotomy y y' with g | g | g
    · exact absurd e (dist y y' g hy hy')
    · exact g
    · exact absurd e.symm (dist y' y g hy' hy)
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,lx,ex,ne⟩ := wit y hy
    exact ⟨x,y,hx,by omega,ex,rfl,ne⟩

/-- Step 1: finitely many branching columns give as many strings, for large t. -/
theorem Bt_ge {S : Finset (ℕ → Bool)} (hS : (S : Set (ℕ → Bool)) ⊆ II) :
    ∀ᶠ t in atTop, S.card ≤ (Bt t).ncard := by
  choose! x y hx hy ex ey ne using fun c (h : c ∈ S) => hS h
  have h1 : ∀ᶠ t in atTop, ∀ c ∈ S, (x c : ℕ∞) < ft t ∧ (y c : ℕ∞) < ft t :=
    (Finset.eventually_all S).2 fun c _ => (ft_large (x c)).and (ft_large (y c))
  have h2 : ∀ᶠ t in atTop, ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → phs t (x c) ≠ phs t (x c') := by
    refine (Finset.eventually_all S).2 fun c hc => (Finset.eventually_all S).2 fun c' hc' => ?_
    by_cases e : c = c'
    · exact Eventually.of_forall fun _ g => absurd e g
    · have : ∃ t, phs t (x c) ≠ phs t (x c') := by
        by_contra! z
        exact e ((ex c hc).symm.trans ((col_iff.2 z).trans (ex c' hc')))
      obtain ⟨s,hs⟩ := this
      filter_upwards [eventually_ge_atTop s] with t ht _ g
      exact hs (phs_le ht g)
  filter_upwards [h1,h2] with t a b
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun c => phs t (x c)) ?_ ?_ (Bt_finite t)
  · intro c hc
    exact ⟨x c,y c,hx c hc,hy c hc,(a c hc).1,(a c hc).2,rfl,
      col_iff.1 ((ey c hc).trans (ex c hc).symm) t,ne c hc⟩
  · intro c hc c' hc' e
    by_contra g
    exact b c hc c' hc' g e

/-- ρ_t = f_t leaves no string with two next letters. -/
theorem Bt_empty (h : (rho t : ℕ∞) = ft t) : Bt t = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro u ⟨x,y,-,-,hx,hy,e,e',ne⟩
  rw [← h,Nat.cast_lt] at hx hy
  have e := e.trans e'.symm
  rcases lt_trichotomy x y with l | l | l
  · have := rho_le l e; omega
  · exact ne (by rw [l])
  · have := rho_le l e.symm; omega

/-- first-repeats, Theorem 2, last sentence. -/
theorem Bt_tendsto (hm : ¬ PL.Morphic k) (nd : ¬ DC) :
    Tendsto (fun t => (Bt t).ncard) atTop atTop := by
  rw [tendsto_atTop]
  intro n
  obtain ⟨S,hS,c⟩ := (II_infinite hm nd).exists_subset_card_eq n
  filter_upwards [Bt_ge hS] with t ht
  omega

lemma II_iff : II.encard = 0 ↔ DC := by
  rw [Set.encard_eq_zero]
  refine ⟨fun h => ?_,II_empty⟩
  by_contra nd
  obtain ⟨p,q,hp,l,e,ne⟩ := branch_pair nd
  have : Col p ∈ II := ⟨p,q,hp,by omega,rfl,e.symm,ne⟩
  rw [h] at this
  exact this

/-- first-repeats, Theorem 2. -/
theorem theorem_two (hm : ¬ PL.Morphic k) :
    liminf (fun t => ((Bt t).ncard : ℕ∞)) atTop = II.encard ∧
    (II.encard = 0 ∨ II.encard = ⊤) ∧ (II.encard = 0 ↔ DC) ∧
    (¬ DC → Tendsto (fun t => (Bt t).ncard) atTop atTop) := by
  refine ⟨?_,?_,II_iff,Bt_tendsto hm⟩
  · by_cases dc : DC
    · rw [II_iff.2 dc]
      refine le_antisymm (liminf_le_of_frequently_le' ?_) bot_le
      refine (theorem_one.1 dc).mono fun t ht => ?_
      rw [Bt_empty ht]; simp
    · rw [(II_infinite hm dc).encard_eq]
      refine Tendsto.liminf_eq ?_
      rw [ENat.tendsto_nhds_top_iff_natCast_lt]
      intro n
      filter_upwards [(tendsto_atTop.1 (Bt_tendsto hm dc)) (n+1)] with t ht
      exact Nat.cast_lt.2 ht
  · by_cases dc : DC
    · exact Or.inl (II_iff.2 dc)
    · exact Or.inr (II_infinite hm dc).encard_eq

end Kol.Fr
