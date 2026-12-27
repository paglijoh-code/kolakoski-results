import KolakoskiCore.RangeF4
import KolakoskiCore.Squares
import KolakoskiCore.FCThmB
import KolakoskiCore.DensityBound
import KolakoskiCore.SwitchRate

/-! prefix-restart: restarting comparisons with the beginning of K. -/
namespace Kol.Restart
open List Function
variable {x y z i j c n m s p N u v : ℕ}

lemma P_one (h : k x = false) : P (x+1) = P x+1 := by rw [P_succ,h]; rfl
lemma P_two (h : k x = true) : P (x+1) = P x+2 := by rw [P_succ,h]; rfl

/-- The colour just after the first letter of a run tells its length. -/
lemma second (c : ℕ) : k (P c+1) = (c.bodd ^^ !k c) := by
  cases h : k c
  · rw [← P_one h,k_P,Nat.bodd_succ]; cases c.bodd <;> rfl
  · rw [k_P_succ h]; cases c.bodd <;> rfl

lemma start (hx : 1 ≤ x) (h : k (x-1) ≠ k x) : ∃ c, P c = x := by
  obtain ⟨c,a,b⟩ := exists_run x
  refine ⟨c,?_⟩
  by_contra ne
  exact h ((k_run (by omega) (by omega)).trans (k_run a b).symm)

lemma before (hc : 1 ≤ c) : k (P c-1) ≠ k (P c) := by
  obtain ⟨d,rfl⟩ : ∃ d, c = d+1 := ⟨c-1,by omega⟩
  have a : P d < P (d+1) := P_lt_succ d
  rw [k_run (show P d ≤ P (d+1)-1 by omega) (by omega),k_P,Nat.bodd_succ]
  cases d.bodd <;> decide

/-- K is not eventually periodic. -/
theorem aperiodic (p : ℕ) : 0 < p → ∀ N, ¬ ∀ i ≥ N, k (i+p) = k i := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp N per
  obtain ⟨c,hc,two⟩ : ∃ c ≥ N+1, k c = true := by
    rcases no_111 (N+1) with h|h|h
    · exact ⟨_,le_rfl,h⟩
    · exact ⟨_,by omega,h⟩
    · exact ⟨_,by omega,h⟩
  have big := le_P c
  obtain ⟨e,he⟩ : ∃ e, P e = P c+p := by
    refine start (by omega) ?_
    have := before (c := c) (by omega)
    rwa [show P c+p-1 = P c-1+p by omega,per _ (by omega),per _ (by omega)]
  have ce : c < e := by
    by_contra! l
    have := P_mono l
    omega
  have run (t : ℕ) : P (e+t) = P (c+t)+p ∧ k (e+t) = k (c+t) := by
    have look (t : ℕ) (h : P (e+t) = P (c+t)+p) : k (e+t) = k (c+t) := by
      have mo := P_mono (Nat.le_add_right c t)
      have a := second (e+t)
      have b := second (c+t)
      have a' := k_P (e+t)
      have b' := k_P (c+t)
      rw [h,show P (c+t)+p+1 = P (c+t)+1+p by omega,per _ (by omega),b] at a
      rw [h,per _ (by omega),b'] at a'
      rw [a'] at a
      revert a
      cases (e+t).bodd <;> cases k (e+t) <;> cases k (c+t) <;> decide
    induction t with
    | zero => exact ⟨he,look 0 he⟩
    | succ t ih =>
      have h : P (e+(t+1)) = P (c+(t+1))+p := by
        rw [← Nat.add_assoc,← Nat.add_assoc,P_succ,P_succ,ih.1,ih.2]; omega
      exact ⟨h,look _ h⟩
  have small : e-c < p := by
    have a : P (c+1) = P c+2 := P_two two
    have b := SQ.P_add_ge (show c+1 ≤ e by omega)
    omega
  refine ih _ small (by omega) c fun i hi => ?_
  have := (run (i-c)).2
  rwa [show e+(i-c) = i+(e-c) by omega,show c+(i-c) = i by omega] at this

/-- The first mismatch, after n letters, between K read from cut y and K or its exchange. -/
def Mis (y n : ℕ) := (∀ m < n, k (y+m) = (k m ^^ k y)) ∧ k (y+n) ≠ (k n ^^ k y)

/-- The cut before the first mismatch. -/
noncomputable def F (y : ℕ) : ℕ := by
  classical exact if h : ∃ n, k (y+n) ≠ (k n ^^ k y) then y+Nat.find h else y

lemma F_eq (h : Mis y n) : F y = y+n := by
  classical
  have ex : ∃ n, k (y+n) ≠ (k n ^^ k y) := ⟨n,h.2⟩
  have e : F y = y+Nat.find ex := by unfold F; rw [dite_eq_left ex]
  rw [e]
  congr 1
  exact (Nat.find_eq_iff ex).2 ⟨h.2,fun m hm => not_not.2 (h.1 m hm)⟩

/-- Comparison at two run starts: equal run lengths for c runs, then different ones. -/
lemma follow (h : ∀ t < c, k (u+t) = k (v+t)) (ne : k (u+c) ≠ k (v+c)) :
    P (u+c)+P v = P (v+c)+P u ∧
    (∀ m ≤ P (v+c)-P v, k (P u+m) = (k (P v+m) ^^ (u.bodd ^^ v.bodd))) ∧
    k (P u+(P (v+c)-P v+1)) ≠ (k (P v+(P (v+c)-P v+1)) ^^ (u.bodd ^^ v.bodd)) := by
  have sums : ∀ t ≤ c, P (u+t)+P v = P (v+t)+P u := by
    intro t
    induction t with
    | zero => intro _; exact Nat.add_comm _ _
    | succ t ih =>
      intro ht
      have := ih (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc,P_succ,P_succ,h t (by omega)]
      omega
  have par (t : ℕ) : (u+t).bodd = ((v+t).bodd ^^ (u.bodd ^^ v.bodd)) := by
    rw [Nat.bodd_add,Nat.bodd_add]
    cases u.bodd <;> cases v.bodd <;> cases t.bodd <;> rfl
  have mv := P_mono (Nat.le_add_right v c)
  have mu := P_mono (Nat.le_add_right u c)
  have sc := sums c le_rfl
  refine ⟨sc,fun m hm => ?_,?_⟩
  · obtain ⟨w,a,b⟩ := exists_run (P v+m)
    have w1 : v ≤ w := by
      by_contra! l
      have := P_mono (show w+1 ≤ v by omega)
      omega
    have w2 : w ≤ v+c := by
      by_contra! l
      have a1 := P_mono (show v+c+1 ≤ w by omega)
      have a2 := P_lt_succ (v+c)
      omega
    obtain ⟨t,rfl⟩ : ∃ t, w = v+t := ⟨w-v,by omega⟩
    have st := sums t (by omega)
    have up : P u+m < P (u+t+1) := by
      by_cases tc : t < c
      · have := sums (t+1) (by omega)
        rw [← Nat.add_assoc,← Nat.add_assoc] at this
        omega
      · have tc' : t = c := by omega
        subst tc'
        have := P_lt_succ (u+t)
        omega
    rw [k_run a b,k_run (show P (u+t) ≤ P u+m by omega) up,par]
  · rw [show P u+(P (v+c)-P v+1) = P (u+c)+1 by omega,
      show P v+(P (v+c)-P v+1) = P (v+c)+1 by omega,second,second,par]
    revert ne
    cases (v+c).bodd <;> cases k (u+c) <;> cases k (v+c) <;> cases u.bodd <;> cases v.bodd <;>
      decide

/-- The cut one site past the start of run i+1. -/
def D (i : ℕ) := P i+1
def U (z : ℕ) := P (P z)+1

/-- From a positive run boundary: compare the run lengths themselves. -/
lemma from_boundary (hi : 1 ≤ i) (h : ∀ t < c, k (i+t) = k t) (ne : k (i+c) ≠ k c) :
    Mis (P i) (P c+1) ∧ F (P i) = D (i+c) := by
  have q := follow (u := i) (v := 0) (c := c) (by simpa using h) (by simpa using ne)
  simp only [P_zero,Nat.zero_add,Nat.add_zero,Nat.sub_zero,Nat.bodd_zero,Bool.xor_false] at q
  obtain ⟨a,b,d⟩ := q
  have _ := hi
  have m : Mis (P i) (P c+1) := by
    refine ⟨fun m hm => ?_,?_⟩
    · rw [k_P]; exact b m (by omega)
    · rw [k_P]; exact d
  exact ⟨m,by rw [F_eq m]; unfold D; omega⟩

/-- From D i, comparing the later run lengths with K from its site a_i. -/
lemma from_D (h : ∀ t < c, k (i+1+t) = k ((k i).toNat+t))
    (ne : k (i+1+c) ≠ k ((k i).toNat+c)) : F (D i) = D (i+1+c) := by
  cases e : k i
  · rw [e] at h ne
    simp only [Bool.toNat_false,Nat.zero_add] at h ne
    have := (from_boundary (i := i+1) (by omega) h ne).2
    rwa [P_one e] at this
  · rw [e] at h ne
    simp only [Bool.toNat_true] at h ne
    obtain ⟨a,b,d⟩ := follow (u := i+1) (v := 1) (c := c) h ne
    have p1 : P 1 = 1 := by decide +kernel
    have pi := P_two e
    have col : k (D i) = i.bodd := k_P_succ e
    have mv := P_mono (Nat.le_add_right 1 c)
    rw [p1] at a b d mv
    rw [pi] at a b d
    have par : ((i+1).bodd ^^ Nat.bodd 1) = i.bodd := by
      rw [Nat.bodd_succ]; cases i.bodd <;> rfl
    rw [par] at b d
    have m : Mis (D i) (P (1+c)+1) := by
      refine ⟨fun m hm => ?_,?_⟩
      · rw [col]
        rcases Nat.eq_zero_or_pos m with rfl|pos
        · rw [Nat.add_zero,col]; have : k 0 = false := by decide +kernel
          rw [this]; simp
        · have := b (m-1) (by omega)
          rwa [show P i+2+(m-1) = D i+m by unfold D; omega,show 1+(m-1) = m by omega] at this
      · rw [col]
        rwa [show P i+2+(P (1+c)-1+1) = D i+(P (1+c)+1) by unfold D; omega,
          show 1+(P (1+c)-1+1) = P (1+c)+1 by omega] at d
    rw [F_eq m]
    unfold D
    omega

lemma k0 : k 0 = false := by decide +kernel
lemma k1 : k 1 = true := by decide +kernel
lemma k2 : k 2 = true := by decide +kernel
lemma k3 : k 3 = false := by decide +kernel
lemma k4 : k 4 = false := by decide +kernel

/-! The table, by its first entries. -/
lemma row12 (a : k i = false) (b : k (i+1) = true) : F (D i) = D (i+1) :=
  from_D (c := 0) (fun t ht => absurd ht (Nat.not_lt_zero _))
    (by rw [a]; simp [b,k0])
lemma row21 (a : k i = true) (b : k (i+1) = false) : F (D i) = D (i+1) :=
  from_D (c := 0) (fun t ht => absurd ht (Nat.not_lt_zero _))
    (by rw [a]; simp [b,k1])
lemma row22 (a : k i = true) (b : k (i+1) = true) (c : k (i+2) = false) :
    F (D i) = D (i+2) := by
  refine from_D (c := 1) (fun t ht => ?_) ?_
  · obtain rfl : t = 0 := by omega
    rw [a]; exact b.trans k1.symm
  · rw [a]; change k (i+2) ≠ k 2; rw [c,k2]; decide
lemma row1121 (a : k i = false) (b : k (i+1) = false) (c : k (i+2) = true)
    (d : k (i+3) = false) : F (D i) = D (i+3) := by
  refine from_D (c := 2) (fun t ht => ?_) ?_
  · rw [a]
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    · exact b.trans k0.symm
    · exact c.trans k1.symm
  · rw [a]; change k (i+3) ≠ k 2; rw [d,k2]; decide
lemma row112212 (a : k i = false) (b : k (i+1) = false) (c : k (i+2) = true)
    (d : k (i+3) = true) (e : k (i+4) = false) (f : k (i+5) = true) : F (D i) = D (i+5) := by
  refine from_D (c := 4) (fun t ht => ?_) ?_
  · rw [a]
    obtain rfl|rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    · exact b.trans k0.symm
    · exact c.trans k1.symm
    · exact d.trans k2.symm
    · exact e.trans k3.symm
  · rw [a]; change k (i+5) ≠ k 4; rw [f,k4]; decide

/-- The map on run indices. -/
def H (z : ℕ) : ℕ :=
  if z.bodd = false ∧ k z = true then (if k (z+1) = true then z+3 else z+2) else z+1

/-- The letters around the start of run z+1, z not at an exceptional place. -/
lemma letters (z : ℕ) : k (P z) = z.bodd ∧ k (P z+1) = (z.bodd ^^ !k z) := ⟨k_P z,second z⟩

lemma flipB {b : Bool} : (b ^^ true) = !b := by cases b <;> rfl

/-- Statement 1, the recursion on run indices. -/
theorem step (z : ℕ) : F (U z) = U (H z) := by
  change F (D (P z)) = D (P (H z))
  have a := k_P z
  have a' := second z
  have b := k_P (z+1)
  have b' := second (z+1)
  have c := k_P (z+2)
  have c' := second (z+2)
  have d := k_P (z+3)
  rw [Nat.bodd_succ] at b b'
  rw [show z+2 = z+1+1 by omega,Nat.bodd_succ,Nat.bodd_succ] at c c'
  rw [show z+3 = z+1+1+1 by omega,Nat.bodd_succ,Nat.bodd_succ,Nat.bodd_succ] at d
  have t := FC.no_222 z
  unfold H
  cases o : z.bodd <;> cases h : k z <;> rw [o] at a a' b b' c c' d <;> rw [h] at a' <;>
    simp only [Bool.not_true,Bool.not_false,Bool.xor_false,Bool.xor_true] at a a' b b' c c' d
  · -- a single 1
    rw [ite_eq_right (by simp),P_one h]; exact row12 a a'
  · -- a double 1
    have p1 := P_two h
    rw [p1] at b b'
    rw [ite_eq_left ⟨rfl,rfl⟩]
    cases g : k (z+1) <;> rw [g] at b' <;>
      simp only [Bool.not_true,Bool.not_false,Bool.xor_false,Bool.xor_true] at b'
    · have p2 : P (z+2) = P z+3 := by rw [show z+2 = z+1+1 by omega,P_one g,p1]
      rw [ite_eq_right (by simp),p2]
      exact row1121 a a' b b'
    · have p2 : P (z+1+1) = P z+4 := by rw [P_two g,p1]
      have g2 : k (z+1+1) = false := by
        rcases t with t|t|t
        · rw [h] at t; exact absurd t (by decide)
        · rw [g] at t; exact absurd t (by decide)
        · exact t
      have p3 : P (z+3) = P z+5 := by rw [show z+3 = z+1+1+1 by omega,P_one g2,p2]
      rw [p2] at c
      rw [show z+1+1+1 = z+3 by omega,p3] at d
      rw [ite_eq_left rfl,p3]
      exact row112212 a a' b b' c d
  · rw [ite_eq_right (by simp),P_one h]; exact row21 a a'
  · have p1 := P_two h
    rw [p1] at b
    rw [ite_eq_right (by simp),p1]; exact row22 a a' b

/-- Statement 1, the displayed form of H(z)-z. -/
theorem H_values (z : ℕ) : (z.bodd = false → k z = true → k (z+1) = false → H z = z+2) ∧
    (z.bodd = false → k z = true → k (z+1) = true → H z = z+3) ∧
    (¬ (z.bodd = false ∧ k z = true) → H z = z+1) := by
  unfold H
  refine ⟨fun a b c => ?_,fun a b c => ?_,fun a => ite_eq_right a⟩ <;>
    rw [ite_eq_left ⟨a,b⟩,c] <;> rfl

lemma H_gt (z : ℕ) : z < H z := by unfold H; split_ifs <;> omega

/-- From D i at most one application reaches some U s. -/
lemma reach_D (i : ℕ) : ∃ s, D i = U s ∨ F (D i) = U s := by
  obtain ⟨s,a,b⟩ := exists_run i
  by_cases e : P s = i
  · exact ⟨s,Or.inl (by unfold U D; rw [e])⟩
  have two : k s = true := by
    by_contra h
    have := P_one (by simpa using h)
    omega
  have ps := P_two two
  have ei : i = P s+1 := by omega
  have l1 := k_P_succ two
  have l2 := k_P (s+1)
  rw [ps,Nat.bodd_succ] at l2
  refine ⟨s+1,Or.inr ?_⟩
  unfold U
  rw [ei,ps]
  change F (D (P s+1)) = D (P s+1+1)
  cases o : s.bodd <;> rw [o] at l1 l2
  · exact row12 l1 l2
  · exact row21 l1 l2

/-- One application at a positive cut gives a cut D j. -/
lemma to_D (hy : 1 ≤ y) : ∃ j, F y = D j := by
  obtain ⟨i,a,b⟩ := exists_run y
  by_cases e : P i = y
  · subst e
    have hi : 1 ≤ i := by
      by_contra! l
      obtain rfl : i = 0 := by omega
      rw [P_zero] at hy; omega
    classical
    have ex : ∃ c, k (i+c) ≠ k c := by
      by_contra! g
      exact aperiodic i hi 0 fun c _ => by rw [Nat.add_comm]; exact g c
    exact ⟨_,(from_boundary hi (fun t ht => not_not.1 (Nat.find_min ex ht))
      (Nat.find_spec ex)).2⟩
  · have two : k i = true := by
      by_contra h
      have := P_one (by simpa using h)
      omega
    have := P_two two
    have ey : y = D i := by unfold D; omega
    obtain ⟨s,h|h⟩ := reach_D i
    · exact ⟨P (H s),by rw [ey,h,step]; rfl⟩
    · exact ⟨P s,by rw [ey,h]; rfl⟩

/-- Statement 1: at most two applications of F reach a cut U(s). -/
theorem reach (hy : 1 ≤ y) : ∃ n ≤ 2, ∃ s, F^[n] y = U s := by
  obtain ⟨j,h⟩ := to_D hy
  obtain ⟨s,g|g⟩ := reach_D j
  · exact ⟨1,by omega,s,by rw [iterate_one,h,g]⟩
  · exact ⟨2,le_rfl,s,by change F (F y) = _; rw [h,g]⟩

lemma orbit (s n : ℕ) : F^[n] (U s) = U (H^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,step]

/-- Statement 2: the index orbit visits every even z ≥ s with a_z = 2. -/
theorem visits (e : z.bodd = false) (two : k z = true) (h : s ≤ z) : ∃ n, H^[n] s = z := by
  induction g : z-s using Nat.strong_induction_on generalizing s with
  | _ g ih =>
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact ⟨0,rfl⟩
  have le : H s ≤ z := by
    unfold H
    split_ifs with a b
    · have n1 : z ≠ s+1 := by rintro rfl; rw [Nat.bodd_succ,a.1] at e; exact absurd e (by decide)
      have n2 : z ≠ s+2 := by
        rintro rfl
        rcases FC.no_222 s with t|t|t
        · rw [a.2] at t; exact absurd t (by decide)
        · rw [b] at t; exact absurd t (by decide)
        · rw [two] at t; exact absurd t (by decide)
      omega
    · have n1 : z ≠ s+1 := by rintro rfl; rw [Nat.bodd_succ,a.1] at e; exact absurd e (by decide)
      omega
    · omega
  obtain ⟨n,hn⟩ := ih (z-H s) (by have := H_gt s; omega) le rfl
  exact ⟨n+1,hn⟩

/-- Statement 2: consecutive even indices with letter 2 differ by at most six. -/
theorem gap_six (e : z.bodd = false) : ∃ w, z < w ∧ w ≤ z+6 ∧ w.bodd = false ∧ k w = true := by
  by_contra! h
  have par (t : ℕ) (ht : t.bodd = false) : (z+t).bodd = false := by rw [Nat.bodd_add,e,ht]; rfl
  have a := h (z+2) (by omega) (by omega) (par 2 rfl)
  have b := h (z+4) (by omega) (by omega) (par 4 rfl)
  have c := h (z+6) (by omega) (by omega) (par 6 rfl)
  simp only [ne_eq,Bool.not_eq_true] at a b c
  have d : k (z+3) = true := by
    have := no_111 (z+2); rw [show z+2+1 = z+3 by omega,show z+2+2 = z+4 by omega,a,b] at this
    simpa using this
  have f : k (z+5) = true := by
    have := no_111 (z+4); rw [show z+4+1 = z+5 by omega,show z+4+2 = z+6 by omega,b,c] at this
    simpa using this
  have sm := DB.smooth_seg (z+2) (z+7)
  have w : seg (z+2) (z+7) = [false,true,false,true,false] := by
    rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
      seg_cons (by omega),show z+2+1+1+1+1+1 = z+7 by omega,seg_self,a,
      show z+2+1 = z+3 by omega,d,show z+3+1 = z+4 by omega,b,show z+4+1 = z+5 by omega,f,
      show z+5+1 = z+6 by omega,c]
  rw [w] at sm
  exact absurd (sm 1 3 (by decide)) (by decide)

/-- Statement 2: any two parses eventually meet (and then agree forever). -/
theorem meet {y' : ℕ} (hy : 1 ≤ y) (hy' : 1 ≤ y') : ∃ n n', ∀ t, F^[n+t] y = F^[n'+t] y' := by
  obtain ⟨a,-,s,ha⟩ := reach hy
  obtain ⟨b,-,s',hb⟩ := reach hy'
  obtain ⟨z,z1,-,z2,z3⟩ := gap_six (z := 2*(s+s')) (by rw [Nat.bodd_mul]; rfl)
  obtain ⟨n,hn⟩ := visits z2 z3 (show s ≤ z by omega)
  obtain ⟨m,hm⟩ := visits z2 z3 (show s' ≤ z by omega)
  refine ⟨n+a,m+b,fun t => ?_⟩
  rw [Nat.add_comm,Nat.add_comm _ t,iterate_add_apply,iterate_add_apply,iterate_add_apply,
    iterate_add_apply _ m,ha,hb,orbit s n,hn,orbit s' m,hm]

end Kol.Restart
#print axioms Kol.Restart.aperiodic
#print axioms Kol.Restart.step
#print axioms Kol.Restart.reach
#print axioms Kol.Restart.visits
#print axioms Kol.Restart.gap_six
#print axioms Kol.Restart.meet
