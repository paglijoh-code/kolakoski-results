import StripFive

/-! ordinary-strip-tests: from one later witness to arbitrarily late witnesses. The finite
separation table is `separate` (`native_decide`). -/
namespace Kol.StripTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Pairs Kol.One
variable {a b c d p q u v w x y z r s t n m N L j i M h T : ℕ}

/-- The cuts below the T-th image of a whose intervals of width h lie in none of the first T
images of [a,b]. -/
def pool (a b T h : ℕ) : List ℕ :=
  let U := (List.range T).map fun i => (left^[i] a,right^[i] b)
  (List.range (left^[T] a)).filter fun y =>
    U.all fun u => !(decide (u.1 ≤ y) && decide (y+h ≤ u.2))

/-- Equal word of width h, equal parity marks of depth eleven, and both exterior letters
different. -/
def clash (h t y : ℕ) : Bool :=
  decide (t < y) && (t.bodd == y.bodd) && decide (seg t (t+h) = seg y (y+h)) &&
    (k (t-1) != k (y-1)) && (k (t+h) != k (y+h)) && decide (phs 11 t = phs 11 y)

/-- No clash between two uncovered starts, nor between a root and an uncovered start. -/
def separated (e : ℕ × ℕ × ℕ) : Bool :=
  (List.range 2).all fun h =>
    let L := pool e.1 e.2.1 e.2.2 h
    ((if 6 ≤ e.1 then L.filter fun t => decide (6 ≤ t) else []) ++
      (if e.1+h = e.2.1 then [e.1] else [])).all fun t => L.all fun y => !clash h t y

/-- The eight listed roots and the three roots with supply at cut 5, with the first level from
which each image meets the next one. -/
def roots11 : List (ℕ × ℕ × ℕ) :=
  [(6,6,2),(7,7,3),(7,8,1),(8,8,3),(8,9,2),(9,9,11),(10,11,3),(11,12,4),(5,5,1),(4,4,1),(4,5,0)]

/-- The finite separation test. -/
theorem separate : ∀ e ∈ roots11, separated e = true := by native_decide

/-- The largest separating iterate: cuts 12 and 196 differ first after ten steps, at 11218. -/
theorem largest : phs 10 12 = phs 10 196 ∧ phs 11 12 ≠ phs 11 196 ∧ P^[10] 196 = 11218 := by
  native_decide

lemma meets : ∀ e ∈ roots11, left^[e.2.2] (left e.1) ≤ right^[e.2.2] e.2.1 := by
  have key : (∀ e ∈ roots11.take 5, left^[e.2.2] (left e.1) ≤ right^[e.2.2] e.2.1) ∧
      left^[11] (left 9) ≤ right^[11] 9 ∧
      (∀ e ∈ roots11.drop 6, left^[e.2.2] (left e.1) ≤ right^[e.2.2] e.2.1) := by
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  intro e m
  simp only [roots11,List.take,List.drop,List.mem_cons,List.not_mem_nil,or_false] at key m
  obtain ⟨h1,h2,h3⟩ := key
  rcases m with m | m | m | m | m | m | m | m | m | m | m
  · exact h1 e (by simp [m])
  · exact h1 e (by simp [m])
  · exact h1 e (by simp [m])
  · exact h1 e (by simp [m])
  · exact h1 e (by simp [m])
  · rw [m]; exact h2
  · exact h3 e (by simp [m])
  · exact h3 e (by simp [m])
  · exact h3 e (by simp [m])
  · exact h3 e (by simp [m])
  · exact h3 e (by simp [m])

/-- The start y with width h lies in some image of [a,b]. -/
def Covered (a b h y : ℕ) := ∃ i, left^[i] a ≤ y ∧ y+h ≤ right^[i] b

section
variable (A : ¬ Supply 3 3)
include A

lemma mem_pool (J : Mx Supply a b) (e : left^[T] (left a) ≤ right^[T] b) (h1 : h ≤ 1)
    (o : ¬ Covered a b h y) : y ∈ pool a b T h := by
  have a4 := J.1
  unfold pool
  rw [List.mem_filter,List.mem_range]
  constructor
  · by_contra! l
    have := left_iter_ge (show 3 ≤ a by omega) T
    obtain ⟨t,_,l1,l2⟩ := layer a4 (show a ≤ y by omega)
    have Tt : T ≤ t := by
      by_contra! g
      have q := left_iter_ge (show 3 ≤ left^[t+1] a by
        have := left_iter_ge (show 3 ≤ a by omega) (t+1); omega) (T-(t+1))
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel g] at q
      rw [Function.iterate_succ_apply] at q
      omega
    have s := surplus e (t-T)
    rw [Nat.add_sub_of_le Tt] at s
    have := ((J.pad A sup_supply).iter A sup_supply t).1
    exact o ⟨t,l1,by omega⟩
  · rw [List.all_eq_true]
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    rw [Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_contra! g
    exact o ⟨i,g⟩

/-- A maximal interval of width zero or one outside the images has later copies at every
precision as far out as desired. -/
theorem upgrade (m : (a,b,T) ∈ roots11) (J : Mx Supply a b) (R : Mx Supply t (t+h)) (h1 : h ≤ 1)
    (side : (t = a ∧ a+h = b) ∨ (6 ≤ a ∧ 6 ≤ t ∧ ¬ Covered a b h t)) : Strong t (t+h) := by
  have t4 := R.1
  have no1 : ¬ ∀ r, Hit r (t-1) (t+h) := fun g => by
    have g := (hit_supply (by omega)).mp g
    by_cases t5 : 5 ≤ t
    · have := R.2.2.2 (t-1) (t+h) (by omega) (by omega) le_rfl g; omega
    · exact A (supply_sub g (by omega) le_rfl (by omega))
  have no2 : ¬ ∀ r, Hit r t (t+h+1) := fun g => by
    have := R.2.2.2 t (t+h+1) t4 le_rfl (by omega) ((hit_supply (by omega)).mp g); omega
  push Not at no1 no2
  obtain ⟨r1,no1⟩ := no1
  obtain ⟨r2,no2⟩ := no2
  have step : ∀ r, 11+r1+r2 ≤ r → ∀ y ≥ t, At r t (t+h) y → ∃ z > y, At r t (t+h) z := by
    intro r hr y hy g
    rcases hy.eq_or_lt with e | ty
    · subst e; exact (hit_supply (by omega)).mpr R.2.2.1 r
    by_cases cov : Covered a b h y
    · obtain ⟨i,l,u⟩ := cov
      have U := J.iter A sup_supply i
      obtain ⟨c,lc,hc⟩ := (hit_supply U.2.1).mpr U.2.2.1 r
      refine ⟨c+(y-left^[i] a),by omega,g.trans ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact hc.sub l (by omega) u
    · exfalso
      have e1 : k (y-1) ≠ k (t-1) := fun e =>
        no1 (Hit.weaken ⟨y-1,by omega,g.left (by omega) (by omega) (by omega) e⟩ (by omega))
      have e2 : k (y+h) ≠ k (t+h) := fun e =>
        no2 (Hit.weaken ⟨y,ty,g.right (by omega) (by rwa [Nat.add_sub_cancel_left])⟩ (by omega))
      have w := g.word
      rw [Nat.add_sub_cancel_left] at w
      have b11 := (g.weaken (show 11 ≤ r by omega)).bits
      have b1 := (g.weaken (show 1 ≤ r by omega)).bits
      have par : t.bodd = y.bodd := by
        have := congrArg List.head? b1
        simpa [phs] using this.symm
      have cl : clash h t y = true := by
        unfold clash
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne]
        exact ⟨⟨⟨⟨⟨ty,par⟩,w.symm⟩,e1.symm⟩,e2.symm⟩,b11.symm⟩
      have s := separate _ m
      unfold separated at s
      rw [List.all_eq_true] at s
      have s := s h (List.mem_range.mpr (by omega))
      dsimp only at s
      rw [List.all_eq_true] at s
      have mt : t ∈ (if 6 ≤ a then (pool a b T h).filter fun t => decide (6 ≤ t) else []) ++
          (if a+h = b then [a] else []) := by
        rw [List.mem_append]
        rcases side with ⟨rfl,e⟩ | ⟨a6,t6,o⟩
        · right; rw [ite_eq_left e]; exact List.mem_singleton_self _
        · left
          rw [ite_eq_left a6,List.mem_filter]
          exact ⟨mem_pool A J (meets _ m) h1 o,decide_eq_true t6⟩
      have s := s t mt
      rw [List.all_eq_true] at s
      have s := s y (mem_pool A J (meets _ m) h1 cov)
      rw [cl] at s
      exact Bool.false_ne_true s
  refine (far_strong (by omega)).mp fun q => ?_
  refine Far.weaken (r := q+(11+r1+r2)) ?_ (by omega)
  intro M
  induction M with
  | zero => exact ⟨t,Nat.zero_le _,⟨by rw [Nat.add_sub_cancel_left],rfl⟩⟩
  | succ M ih =>
    obtain ⟨c,l,g⟩ := ih
    by_cases ct : t ≤ c
    · obtain ⟨z,hz,g⟩ := step _ (by omega) c ct g
      exact ⟨z,by omega,g⟩
    · obtain ⟨z,hz,g⟩ := (hit_supply (by omega)).mpr R.2.2.1 (q+(11+r1+r2))
      exact ⟨z,by omega,g⟩

/-- Every root is strong. -/
lemma root_strong (L : Listed) (R : Mx Supply p q) (pq : q ≤ p+1) : Strong p q := by
  have pq' := R.2.1
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le pq'
  by_cases F : Supply 5 5
  · have key {a b x z T : ℕ} (C : Pairs.Chain a b x z) (m : (a,b,T) ∈ roots11) :
        Strong p (p+h) := by
      have J : Mx Supply a b := (C.list a b).mpr ⟨0,rfl,rfl⟩
      obtain ⟨t,e1,e2⟩ := (C.list p (p+h)).mp R
      have t0 : t = 0 := by
        by_contra g
        exact not_root A sup_supply J (show 1 ≤ t by omega) ⟨p+h,e1 ▸ R,by omega⟩
      subst t0
      change p = a at e1
      change p+h = b at e2
      exact upgrade A m J R (by omega) (Or.inl ⟨e1,by omega⟩)
    rcases Pairs.five A F with ⟨_,c⟩ | ⟨_,c⟩ | ⟨_,c⟩
    · exact key (T := 1) c (by decide)
    · exact key (T := 1) c (by decide)
    · exact key (T := 0) c (by decide)
  · obtain ⟨⟨a,b⟩,m,J⟩ := L.resolve_left F
    dsimp only at J
    have : ∀ e ∈ left8, ∃ T, (e.1,e.2,T) ∈ roots11 := by
      intro e he
      simp only [left8,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2,by decide⟩
      · exact ⟨3,by decide⟩
      · exact ⟨1,by decide⟩
      · exact ⟨3,by decide⟩
      · exact ⟨2,by decide⟩
      · exact ⟨11,by decide⟩
      · exact ⟨3,by decide⟩
      · exact ⟨4,by decide⟩
    obtain ⟨T,m'⟩ := this _ m
    refine upgrade A m' J R (by omega) ?_
    by_cases cov : Covered a b h p
    · obtain ⟨i,l,u⟩ := cov
      have U := J.iter A sup_supply i
      have e := R.2.2.2 _ _ U.1 l u U.2.2.1
      have i0 : i = 0 := by
        by_contra g
        exact not_root A sup_supply J (show 1 ≤ i by omega) ⟨p+h,e.1 ▸ R,by omega⟩
      subst i0
      exact Or.inl ⟨e.1.symm,by have e1 : a = p := e.1; have e2 : b = p+h := e.2; omega⟩
    · exact Or.inr ⟨root_six F J,root_six F R,cov⟩

/-- Every supplied interval has arbitrarily late copies at every precision. -/
theorem supply_strong (L : Listed) (s4 : 4 ≤ s) (st : s ≤ t) (S : Supply s t) : Strong s t := by
  obtain ⟨c,d,l,u,m⟩ := cover A sup_supply s4 st S
  obtain ⟨j,p,q,R,pq,rfl,rfl⟩ := from_root A c d m
  have := (root_strong A L R pq)
  have key : ∀ j, Strong (left^[j] p) (right^[j] q) := fun j => by
    induction j with
    | zero => exact this
    | succ j ih =>
      have e := R.iter A sup_supply j
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ih.pad (by have := e.1; omega) e.2.1
  exact (key j).sub l st u

/-- Later copies, arbitrarily late copies, and copies anywhere else are the same condition. -/
theorem late_witnesses (L : Listed) (s4 : 4 ≤ s) (st : s ≤ t) :
    (Supply s t ↔ Strong s t) ∧ (Pairs.Other s t ↔ Strong s t) := by
  have fwd := supply_strong A L s4 st
  refine ⟨⟨fwd,Strong.forward⟩,⟨fun o => ?_,fun g r => ?_⟩⟩
  · by_contra no
    obtain ⟨R,M,f⟩ := finite_full st no
    obtain ⟨c,ne,g⟩ := o R
    have g := (f c g).2
    rcases lt_or_gt_of_ne ne with l | l
    · have c4 := g.late A s4
      have S : Supply c (c+(t-s)) := (hit_supply (by omega)).mp fun r => ⟨s,l,(g r).symm st⟩
      exact no (strong_at st g (supply_strong A L c4 (by omega) S))
    · exact no (fwd ((hit_supply st).mp fun r => ⟨c,l,g r⟩))
  · obtain ⟨c,l,g⟩ := (hit_supply st).mpr g.forward r
    exact ⟨c,by omega,g⟩

end

#print axioms separate
#print axioms late_witnesses
end Kol.StripTest
