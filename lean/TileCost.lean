import RestartParse

/-! whole-tile-matching, last part: the absolute error of weights placed on the pairs of sites at
the run boundaries of a prefix. -/
namespace Kol.Tile
open Finset Filter
variable {x y a b m n N : ℕ} {u w : ℕ → ℝ}

/-- The weight received by site y from weights w on the pairs {P(x)-1, P(x)} inside [0,N). -/
noncomputable def got (N : ℕ) (w : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ x ∈ (range N).filter fun x => 1 ≤ x ∧ P x < N,
    w x*((if P x = y then 1 else 0)+if P x-1 = y then 1 else 0)
/-- The absolute error of the received weights. -/
noncomputable def cost (N : ℕ) (w : ℕ → ℝ) : ℝ := ∑ y ∈ range N, |1-got N w y|

/-- [a,b) is a maximal alternating block of the first N letters. -/
def Block (N a b : ℕ) : Prop := a < b ∧ b ≤ N ∧ (∀ i, a < i → i < b → k (i-1) ≠ k i) ∧
  (a = 0 ∨ k (a-1) = k a) ∧ (b = N ∨ k (b-1) = k b)
open Classical in
/-- The number of maximal alternating blocks of odd length. -/
noncomputable def oddBlocks (N : ℕ) : ℕ :=
  ((range (N+1) ×ˢ range (N+1)).filter fun p => Block N p.1 p.2 ∧ Odd (p.2-p.1)).card

/-- The length of the alternating block that ends at cut b. -/
def len : ℕ → ℕ
  | 0 => 0
  | b+1 => if 1 ≤ b ∧ k (b-1) ≠ k b then len b+1 else 1
/-- The odd blocks closed by a repeated letter before cut N. -/
def closed (N : ℕ) : ℕ := ((range N).filter fun b => 1 ≤ b ∧ k (b-1) = k b ∧ Odd (len b)).card

lemma closed_succ (N : ℕ) : closed (N+1) =
    closed N+if 1 ≤ N ∧ k (N-1) = k N ∧ Odd (len N) then 1 else 0 := by
  unfold closed
  rw [range_add_one,filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma len_edge (h : 1 ≤ b) (e : k (b-1) ≠ k b) : len (b+1) = len b+1 := by
  rw [len,ite_eq_left ⟨h,e⟩]
lemma len_flat (e : k (b-1) = k b) : len (b+1) = 1 := by
  rw [len,ite_eq_right fun h => h.2 e]
lemma closed_edge (e : k (b-1) ≠ k b) : closed (b+1) = closed b := by
  rw [closed_succ,ite_eq_right fun h => e h.2.1,Nat.add_zero]

/-! ### Blocks and the running length -/

lemma len_spec : ∀ b, 1 ≤ b → 1 ≤ len b ∧ len b ≤ b ∧
    (∀ i, b-len b < i → i < b → k (i-1) ≠ k i) ∧ (b-len b = 0 ∨ k (b-len b-1) = k (b-len b)) := by
  intro b
  induction b with
  | zero => omega
  | succ b ih =>
    intro _
    by_cases h : 1 ≤ b ∧ k (b-1) ≠ k b
    · obtain ⟨i1,i2,i3,i4⟩ := ih h.1
      rw [len_edge h.1 h.2,show b+1-(len b+1) = b-len b by omega]
      refine ⟨by omega,by omega,fun i l r => ?_,i4⟩
      obtain e|e : i < b ∨ i = b := by omega
      · exact i3 i l e
      · rw [e]; exact h.2
    · have e : len (b+1) = 1 := by rw [len,ite_eq_right h]
      rw [e,Nat.add_sub_cancel]
      refine ⟨le_rfl,by omega,fun i l r => by omega,?_⟩
      by_cases z : b = 0
      · exact .inl z
      · right; by_contra g; exact h ⟨by omega,g⟩

lemma block_len (h : Block N a b) : len b = b-a := by
  obtain ⟨ab,_,run,st,_⟩ := h
  obtain ⟨i1,i2,i3,i4⟩ := len_spec b (by omega)
  obtain g|g|g := lt_trichotomy a (b-len b)
  · obtain e|e := i4
    · omega
    · exact absurd e (run _ g (by omega))
  · omega
  · obtain e|e := st
    · omega
    · exact absurd e (i3 _ g ab)

theorem odd_eq (N : ℕ) : oddBlocks N = closed N+if Odd (len N) then 1 else 0 := by
  classical
  have e : oddBlocks N = ((range (N+1)).filter fun b => 1 ≤ b ∧ (b = N ∨ k (b-1) = k b) ∧
      Odd (len b)).card := by
    unfold oddBlocks
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      simp only [mem_filter,mem_product,mem_range] at h ⊢
      obtain ⟨h1,h2,h3⟩ := h
      rw [block_len h2]
      exact ⟨h1.2,by have := h2.1; omega,h2.2.2.2.2,h3⟩
    · rintro ⟨a,b⟩ h ⟨c,d⟩ g e
      simp only [mem_filter] at h g e
      subst e
      have p := block_len h.2.1
      have q := block_len g.2.1
      have := h.2.1.1
      have := g.2.1.1
      exact Prod.ext (by simp only at *; omega) rfl
    · intro b h
      simp only [mem_filter,mem_range] at h
      obtain ⟨h1,h2,h3,h4⟩ := h
      obtain ⟨i1,i2,i3,i4⟩ := len_spec b h2
      refine ⟨(b-len b,b),?_,rfl⟩
      simp only [mem_filter,mem_product,mem_range]
      refine ⟨by omega,⟨by omega,by omega,i3,i4,h3⟩,?_⟩
      rwa [show b-(b-len b) = len b by omega]
  rw [e,range_add_one,filter_insert]
  have same : (range N).filter (fun b => 1 ≤ b ∧ (b = N ∨ k (b-1) = k b) ∧ Odd (len b)) =
      (range N).filter fun b => 1 ≤ b ∧ k (b-1) = k b ∧ Odd (len b) := by
    refine filter_congr fun b h => ?_
    have := mem_range.mp h
    have : b ≠ N := by omega
    simp [this]
  rw [same]
  by_cases o : Odd (len N)
  · have : 1 ≤ N := by
      by_contra! g
      rw [show N = 0 by omega] at o
      exact absurd o (by decide)
    rw [ite_eq_left ⟨this,.inl rfl,o⟩,ite_eq_left o,card_insert_of_notMem (by simp)]
    rfl
  · rw [ite_eq_right fun h => o h.2.2,ite_eq_right o]
    rfl

/-! ### The least cost -/

/-- The weight on the edge {y-1,y}, with zero off the run boundaries. -/
noncomputable def on (N : ℕ) (w : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ x ∈ (range N).filter fun x => 1 ≤ x ∧ P x < N, if P x = y then w x else 0

lemma got_eq (N : ℕ) (w : ℕ → ℝ) (y : ℕ) : got N w y = on N w y+on N w (y+1) := by
  unfold got on
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x h => ?_
  have h1 := (mem_filter.mp h).2.1
  have := le_P x
  have e : (P x-1 = y) = (P x = y+1) := propext (by omega)
  simp only [e]
  split_ifs <;> ring

lemma on_zero (h : k (y-1) = k y ∨ y = 0 ∨ N ≤ y) : on N w y = 0 := by
  refine sum_eq_zero fun x hx => ite_eq_right fun e => ?_
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
  have := le_P x
  obtain h|h|h := h
  · exact Restart.before h1 (by rwa [e])
  · omega
  · omega

lemma on_val (h1 : 1 ≤ y) (h2 : k (y-1) ≠ k y) (h3 : y < N) (f : ℕ → ℝ) :
    on N (fun x => f (P x)) y = f y := by
  obtain ⟨c,hc⟩ := Restart.start h1 h2
  have := le_P c
  have c1 : 1 ≤ c := by
    by_contra! g
    rw [show c = 0 by omega,P_zero] at hc
    omega
  unfold on
  rw [sum_eq_single c]
  · rw [ite_eq_left hc]
    change f (P c) = f y
    rw [hc]
  · intro x _ ne
    exact ite_eq_right fun e => ne (RO.P_inj (e.trans hc.symm))
  · intro g
    exact absurd (mem_filter.mpr ⟨mem_range.mpr (by omega),c1,by omega⟩) g

/-- The least error of an open block whose last site still expects v. -/
noncomputable def rest (n : ℕ) (v : ℝ) : ℝ := if Odd n then |1-v| else |v|

lemma rest_step (n : ℕ) (u v : ℝ) : rest (n+1) v ≤ rest n u+|1-u-v| := by
  unfold rest
  by_cases o : Odd n
  · rw [ite_eq_right (by rw [Nat.not_odd_iff_even]; exact o.add_one),ite_eq_left o]
    calc |v| = |(1-u)-(1-u-v)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  · rw [ite_eq_left ((Nat.not_odd_iff_even.mp o).add_one),ite_eq_right o]
    calc |1-v| = |u+(1-u-v)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _

theorem lower (h0 : u 0 = 0) (hu : ∀ y, k (y-1) = k y → u y = 0) (N : ℕ) :
    closed N+rest (len N) (u N) ≤ ∑ y ∈ range N, |1-u y-u (y+1)| := by
  induction N with
  | zero => simp [closed,rest,len,h0]
  | succ N ih =>
    rw [sum_range_succ]
    by_cases h : 1 ≤ N ∧ k (N-1) ≠ k N
    · rw [closed_edge h.2,len_edge h.1 h.2]
      have := rest_step (len N) (u N) (u (N+1))
      linarith
    · have z : u N = 0 := by
        by_cases g : N = 0
        · rw [g,h0]
        · exact hu N (by by_contra e; exact h ⟨by omega,e⟩)
      have l : len (N+1) = 1 := by rw [len,ite_eq_right h]
      have c : (closed (N+1) : ℝ) ≤ closed N+rest (len N) 0 := by
        rw [closed_succ,Nat.cast_add]
        unfold rest
        split_ifs with p q q <;> simp_all
      rw [l,z]
      rw [z] at ih
      have : rest 1 (u (N+1)) = |1-0-u (N+1)| := by unfold rest; simp
      linarith

/-- Weight one on every other edge from the left end of each block. -/
noncomputable def best (y : ℕ) : ℝ := if 1 ≤ y ∧ k (y-1) ≠ k y ∧ Odd (len y) then 1 else 0

lemma best_step (N : ℕ) (v : ℝ) :
    closed N+rest (len N) (best N)+|1-best N-v| = closed (N+1)+rest (len (N+1)) v := by
  by_cases h : 1 ≤ N ∧ k (N-1) ≠ k N
  · rw [closed_edge h.2,len_edge h.1 h.2]
    unfold rest
    by_cases o : Odd (len N)
    · have e : ¬ Odd (len N+1) := by rw [Nat.not_odd_iff_even]; exact o.add_one
      have b : best N = 1 := ite_eq_left ⟨h.1,h.2,o⟩
      rw [b,ite_eq_left o,ite_eq_right e]
      simp
    · have e : Odd (len N+1) := (Nat.not_odd_iff_even.mp o).add_one
      have b : best N = 0 := ite_eq_right fun g => o g.2.2
      rw [b,ite_eq_right o,ite_eq_left e]
      simp
  · have l : len (N+1) = 1 := by rw [len,ite_eq_right h]
    have b : best N = 0 := ite_eq_right fun g => h ⟨g.1,g.2.1⟩
    have c : (closed (N+1) : ℝ) = closed N+rest (len N) 0 := by
      rw [closed_succ,Nat.cast_add]
      unfold rest
      by_cases o : Odd (len N)
      · have : 1 ≤ N := by
          by_contra! g
          rw [show N = 0 by omega] at o
          exact absurd o (by decide)
        have e : k (N-1) = k N := by by_contra e; exact h ⟨this,e⟩
        rw [ite_eq_left ⟨this,e,o⟩,ite_eq_left o]; simp
      · rw [ite_eq_right fun g => o g.2.2,ite_eq_right o]; simp
    rw [l,b,c]
    unfold rest
    simp

lemma best_sum (N : ℕ) :
    ∑ y ∈ range N, |1-best y-best (y+1)| = closed N+rest (len N) (best N) := by
  induction N with
  | zero => simp [closed,rest,len,best]
  | succ N ih => rw [sum_range_succ,ih,best_step]

lemma rest_zero (N : ℕ) : (closed N+rest (len N) 0 : ℝ) = oddBlocks N := by
  rw [odd_eq,Nat.cast_add]
  unfold rest
  split_ifs <;> simp

/-- The least absolute error is the number of odd maximal alternating blocks, and it is attained. -/
theorem least_cost (N : ℕ) :
    IsLeast {c | ∃ w : ℕ → ℝ, (∀ x, 0 ≤ w x) ∧ c = cost N w} (oddBlocks N) := by
  constructor
  · refine ⟨fun x => best (P x),fun x => by change 0 ≤ best (P x); unfold best; split_ifs <;> norm_num,?_⟩
    have at_ : ∀ y < N, on N (fun x => best (P x)) y = best y := by
      intro y hy
      by_cases h : 1 ≤ y ∧ k (y-1) ≠ k y
      · exact on_val h.1 h.2 hy best
      · rw [on_zero (by by_contra g; push Not at g; exact h ⟨by omega,g.1⟩)]
        exact (ite_eq_right fun g => h ⟨g.1,g.2.1⟩).symm
    unfold cost
    rcases N with _|N
    · rw [odd_eq]; simp [closed,len]
    · rw [sum_range_succ,got_eq,at_ N (by omega),on_zero (.inr (.inr le_rfl)),← rest_zero,
        ← best_step,← best_sum]
      congr 1
      · refine sum_congr rfl fun y hy => ?_
        have := mem_range.mp hy
        rw [got_eq,at_ y (by omega),at_ (y+1) (by omega)]
        congr 1; ring
      · congr 1; ring
  · rintro c ⟨w,_,rfl⟩
    have l := lower (u := on N w) (on_zero (.inr (.inl rfl))) (fun y h => on_zero (.inl h)) N
    rw [on_zero (.inr (.inr le_rfl)),rest_zero] at l
    refine l.trans (le_of_eq (sum_congr rfl fun y _ => ?_))
    rw [got_eq]; congr 1; ring

/-! ### The count of odd blocks -/

lemma pass_single (hx : 1 ≤ x) (h : k x = false) :
    P (x+1) = P x+1 ∧ len (P (x+1)) = len (P x)+1 ∧ closed (P (x+1)) = closed (P x) := by
  have p : P (x+1) = P x+1 := by rw [P_succ,h]; rfl
  have b := Restart.before hx
  have := le_P x
  rw [p]
  exact ⟨rfl,len_edge (by omega) b,closed_edge b⟩

lemma pass_double (hx : 1 ≤ x) (h : k x = true) :
    P (x+1) = P x+2 ∧ len (P (x+1)) = 1 ∧
    closed (P (x+1)) = closed (P x)+if Odd (len (P x)+1) then 1 else 0 := by
  have p := Restart.P_two h
  have b := Restart.before hx
  have := le_P x
  have e : k (P x+1-1) = k (P x+1) := by rw [Nat.add_sub_cancel,k_P,k_P_succ h]
  rw [p]
  refine ⟨rfl,len_flat e,?_⟩
  rw [show P x+2 = P x+1+1 by omega,closed_succ,closed_edge b,len_edge (by omega) b]
  simp only [e,true_and,show 1 ≤ P x+1 by omega]

/-- The complete runs of even number and length one among the first 2m runs. -/
def ones (m : ℕ) : ℕ := ((range m).filter fun i => k (2*i) = false).card

lemma ones_succ (m : ℕ) : ones (m+1) = ones m+if k (2*m) = false then 1 else 0 := by
  unfold ones
  rw [range_add_one,filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma block_count (m : ℕ) : len (P (P (2*(m+1)))) = 1 ∧ closed (P (P (2*(m+1))))+1 = ones (m+1) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    obtain ⟨l,c⟩ := ih
    rw [ones_succ (m+1),← c]
    set n := 2*(m+1) with hn
    have e0 : n.bodd = false := by rw [hn]; simp
    have e1 : (n+1).bodd = true := by rw [Nat.bodd_succ,e0]; rfl
    have g := le_P n
    have g' := le_P (n+1)
    have k0 := k_P n
    have k1 := k_P (n+1)
    rw [e0] at k0
    rw [e1] at k1
    have first : len (P (P (n+1))) = (if k n = false then 2 else 3) ∧
        closed (P (P (n+1))) = closed (P (P n)) := by
      obtain ⟨_,q2,q3⟩ := pass_single (by omega) k0
      cases h : k n
      · have p : P (n+1) = P n+1 := by rw [P_succ,h]; rfl
        rw [p,q2,q3,l]; simp
      · have t := k_P_succ h
        rw [e0] at t
        obtain ⟨_,r2,r3⟩ := pass_single (by omega) t
        rw [Restart.P_two h,show P n+2 = P n+1+1 by omega,r2,r3,q2,q3,l]; simp
    have second : len (P (P (n+1+1))) = 1 ∧ closed (P (P (n+1+1))) =
        closed (P (P (n+1)))+if Odd (len (P (P (n+1)))+1) then 1 else 0 := by
      obtain ⟨_,q2,q3⟩ := pass_double (by omega) k1
      cases h : k (n+1)
      · have p : P (n+1+1) = P (n+1)+1 := by rw [P_succ,h]; rfl
        rw [p]; exact ⟨q2,q3⟩
      · have t := k_P_succ h
        rw [e1] at t
        obtain ⟨_,r2,r3⟩ := pass_double (by omega) t
        rw [Restart.P_two h,show P (n+1)+2 = P (n+1)+1+1 by omega]
        refine ⟨r2,?_⟩
        rw [r3,q3,q2,ite_eq_right (show ¬ Odd (1+1) by decide),Nat.add_zero]
    rw [show 2*(m+1+1) = n+1+1 by omega]
    refine ⟨second.1,?_⟩
    rw [second.2,first.1,first.2]
    cases k n
    · rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left (by decide)]
    · simp only [Bool.true_eq_false,ite_false]
      rw [ite_eq_right (by decide)]

/-- Counting the first 2m runs by their lengths and by their total. -/
lemma ones_eq (m : ℕ) : P (P (2*m))+2*m = 2*P (2*m)+ones m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [ones_succ,show 2*(m+1) = 2*m+1+1 by omega]
    set n := 2*m with hn
    have e0 : n.bodd = false := by rw [hn]; simp
    have e1 : (n+1).bodd = true := by rw [Nat.bodd_succ,e0]; rfl
    have k0 := k_P n
    have k1 := k_P (n+1)
    rw [e0] at k0
    rw [e1] at k1
    have v0 : val false = 1 := rfl
    have v1 : val true = 2 := rfl
    have first : P (P (n+1)) = P (P n)+val (k n) := by
      have a := P_succ (P n)
      rw [k0] at a
      cases h : k n
      · rw [P_succ n,h]; exact a
      · have t := k_P_succ h
        rw [e0] at t
        have b : P (P n+2) = P (P n+1)+val (k (P n+1)) := P_succ _
        rw [t] at b
        rw [Restart.P_two h,v1]
        omega
    have second : P (P (n+1+1)) = P (P (n+1))+2*val (k (n+1)) := by
      have a := P_succ (P (n+1))
      rw [k1] at a
      cases h : k (n+1)
      · rw [P_succ (n+1),h]; exact a
      · have t := k_P_succ h
        rw [e1] at t
        have b : P (P (n+1)+2) = P (P (n+1)+1)+val (k (P (n+1)+1)) := P_succ _
        rw [t] at b
        rw [Restart.P_two h,v1]
        omega
    rw [second,first,P_succ (n+1),P_succ n]
    cases h : k n
    · rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right (by decide)]; omega

lemma closed_add (N j : ℕ) : closed N ≤ closed (N+j) ∧ closed (N+j) ≤ closed N+j := by
  induction j with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    rw [← Nat.add_assoc,closed_succ]
    split_ifs <;> omega

lemma P_step (x : ℕ) : P x+1 ≤ P (x+1) ∧ P (x+1) ≤ P x+2 := by
  rw [P_succ]; cases k x <;> simp [val]

/-- Up to a bounded error, the odd blocks are counted by the first 2m runs. -/
lemma sandwich (hN : 5 ≤ N) : ∃ m ≥ 1, P (P (2*m)) ≤ N ∧ N ≤ P (P (2*m))+8 ∧
    oddBlocks N+2*P (2*m) ≤ P (P (2*m))+2*m+9 ∧ P (P (2*m))+2*m ≤ oddBlocks N+2*P (2*m)+1 := by
  have ex : ∃ m, N < P (P (2*(m+1))) :=
    ⟨N,by have := le_P (P (2*(N+1))); have := le_P (2*(N+1)); omega⟩
  classical
  obtain ⟨m,hm,min⟩ : ∃ m, N < P (P (2*(m+1))) ∧ ∀ i < m, ¬ N < P (P (2*(i+1))) :=
    ⟨Nat.find ex,Nat.find_spec ex,fun i h => Nat.find_min ex h⟩
  have m1 : 1 ≤ m := by
    by_contra! g
    rw [show m = 0 by omega,show P (P (2*(0+1))) = 5 by decide] at hm
    omega
  have lo := min (m-1) (by omega)
  rw [Nat.sub_add_cancel m1] at lo
  have w : P (2*(m+1)) ≤ P (2*m)+4 := by
    have := P_step (2*m)
    have := P_step (2*m+1)
    rw [show 2*(m+1) = 2*m+1+1 by omega]; omega
  have w' : P (P (2*(m+1))) ≤ P (P (2*m))+8 := by
    have := P_mono w
    have := P_step (P (2*m))
    have : P (P (2*m)+2) ≤ P (P (2*m)+1)+2 := (P_step (P (2*m)+1)).2
    have : P (P (2*m)+3) ≤ P (P (2*m)+2)+2 := (P_step (P (2*m)+2)).2
    have : P (P (2*m)+4) ≤ P (P (2*m)+3)+2 := (P_step (P (2*m)+3)).2
    omega
  have c := (block_count (m-1)).2
  rw [Nat.sub_add_cancel m1] at c
  have o := ones_eq m
  have j := closed_add (P (P (2*m))) (N-P (P (2*m)))
  rw [show P (P (2*m))+(N-P (P (2*m))) = N by omega] at j
  have q := odd_eq N
  refine ⟨m,m1,by omega,by omega,?_⟩
  split_ifs at q <;> omega

/-- If P(n)/n tends to l then the least error per site tends to (l-1)²/l². -/
theorem cost_limit {l : ℝ} (h : Tendsto (fun n : ℕ => (P n : ℝ)/n) atTop (nhds l)) :
    Tendsto (fun N : ℕ => (oddBlocks N : ℝ)/N) atTop (nhds ((l-1)^2/l^2)) := by
  have l1 : 1 ≤ l := by
    refine ge_of_tendsto h ((eventually_ge_atTop 1).mono fun n hn => ?_)
    rw [le_div_iff₀ (by exact_mod_cast hn),one_mul]
    exact_mod_cast le_P n
  have ex : ∀ N, ∃ m, 5 ≤ N → 1 ≤ m ∧ P (P (2*m)) ≤ N ∧ N ≤ P (P (2*m))+8 ∧
      oddBlocks N+2*P (2*m) ≤ P (P (2*m))+2*m+9 ∧
      P (P (2*m))+2*m ≤ oddBlocks N+2*P (2*m)+1 := fun N => by
    by_cases g : 5 ≤ N
    · obtain ⟨m,h⟩ := sandwich g
      exact ⟨m,fun _ => h⟩
    · exact ⟨0,fun h => absurd h g⟩
  choose M hM using ex
  have up : ∀ N ≥ 5, N ≤ 8*M N+8 := fun N hN => by
    obtain ⟨_,_,h3,_⟩ := hM N hN
    have two : ∀ x, P x ≤ 2*x := fun x => by
      induction x with
      | zero => decide
      | succ x ih => have := P_step x; omega
    have := two (P (2*M N))
    have := two (2*M N)
    omega
  have big : Tendsto (fun N => 2*M N) atTop atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    filter_upwards [eventually_ge_atTop (8*B+13)] with N hN
    have := up N (by omega)
    omega
  have bigR : Tendsto (fun N => ((2*M N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp big
  have small : ∀ c : ℝ, Tendsto (fun N => c/((2*M N : ℕ) : ℝ)) atTop (nhds 0) := fun c =>
    tendsto_const_nhds.div_atTop bigR
  have one := h.comp big
  have Pinf : Tendsto P atTop atTop := tendsto_atTop_mono le_P tendsto_id
  have two : Tendsto (fun N => (P (P (2*M N)) : ℝ)/((2*M N : ℕ) : ℝ)) atTop (nhds (l*l)) := by
    refine ((h.comp (Pinf.comp big)).mul one).congr' ?_
    filter_upwards [eventually_ge_atTop 5] with N hN
    have m1 := (hM N hN).1
    have := le_P (2*M N)
    have : (P (2*M N) : ℝ) ≠ 0 := by
      have : P (2*M N) ≠ 0 := by omega
      exact_mod_cast this
    simp only [Function.comp_apply]
    field_simp
  -- the numerator and the denominator, both divided by 2m
  have num : Tendsto (fun N => (oddBlocks N : ℝ)/((2*M N : ℕ) : ℝ)) atTop (nhds (l*l+1-2*l)) := by
    have base := (two.add_const 1).sub (one.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by have := base.sub (small 1); rwa [sub_zero] at this)
      (by have := base.add (small 9); rwa [add_zero] at this) ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 5] with N hN
      obtain ⟨h1,_,_,h4,h5⟩ := hM N hN
      have pos : (0 : ℝ) < ((2*M N : ℕ) : ℝ) := by
        have : 0 < 2*M N := by omega
        exact_mod_cast this
      have h4' : (oddBlocks N : ℝ)+2*P (2*M N) ≤ P (P (2*M N))+((2*M N : ℕ) : ℝ)+9 := by
        exact_mod_cast h4
      have h5' : (P (P (2*M N)) : ℝ)+((2*M N : ℕ) : ℝ) ≤ oddBlocks N+2*P (2*M N)+1 := by
        exact_mod_cast h5
      simp only [Function.comp_apply]
      generalize ((2*M N : ℕ) : ℝ) = t at *
    · rw [show (P (P (2*M N)) : ℝ)/t+1-2*(P (2*M N)/t)-1/t = (P (P (2*M N))+t-2*P (2*M N)-1)/t by
        field_simp]
      gcongr; linarith
    · rw [show (P (P (2*M N)) : ℝ)/t+1-2*(P (2*M N)/t)+9/t = (P (P (2*M N))+t-2*P (2*M N)+9)/t by
        field_simp]
      gcongr; linarith
  have den : Tendsto (fun N : ℕ => (N : ℝ)/((2*M N : ℕ) : ℝ)) atTop (nhds (l*l)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' two (by have := two.add (small 8); rwa [add_zero] at this) ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 5] with N hN
      obtain ⟨_,h2,h3,_⟩ := hM N hN
    · gcongr
    · rw [← add_div]
      gcongr
      exact_mod_cast h3
  have q := num.div den (by positivity)
  rw [show (l-1)^2/l^2 = (l*l+1-2*l)/(l*l) by congr 1 <;> ring]
  refine q.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with N hN
  have : ((2*M N : ℕ) : ℝ) ≠ 0 := by
    have := (hM N hN).1
    have : 2*M N ≠ 0 := by omega
    exact_mod_cast this
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ this _ _

/-- At l = 3/2 the cost is 1/9 per site. -/
theorem cost_balanced (h : Tendsto (fun n : ℕ => (P n : ℝ)/n) atTop (nhds (3/2))) :
    Tendsto (fun N : ℕ => (oddBlocks N : ℝ)/N) atTop (nhds (1/9)) := by
  have := cost_limit h
  norm_num at this
  exact this

end Kol.Tile

#print axioms Kol.Tile.least_cost
#print axioms Kol.Tile.cost_limit
#print axioms Kol.Tile.cost_balanced
