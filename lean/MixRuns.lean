import MixTable

/-! mixed-alphabets, the derivative of a sequence and the solution of 𝒟²(x) = x. -/
namespace Kol.MA
open Finset
variable {α β : Type*} {b k n m i j : ℕ}

/-- Sum of the first n terms. -/
def Su (y : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, y i

lemma Su_succ (y : ℕ → ℕ) (n : ℕ) : Su y (n+1) = Su y n+y n := sum_range_succ _ _

/-- y is the sequence of lengths of the maximal runs of x. -/
def IsD (x : ℕ → α) (y : ℕ → ℕ) : Prop := ∀ n, 0 < y n ∧
  (∀ j < y n, x (Su y n+j) = x (Su y n)) ∧ x (Su y (n+1)) ≠ x (Su y n)

lemma le_Su {y : ℕ → ℕ} (h : ∀ n, 0 < y n) (n : ℕ) : n ≤ Su y n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := h n; rw [Su_succ]; omega

lemma Su_ex {y : ℕ → ℕ} (h : ∀ n, 0 < y n) (m : ℕ) : ∃ n j, j < y n ∧ m = Su y n+j := by
  induction m with
  | zero => exact ⟨0,0,h 0,rfl⟩
  | succ m ih =>
    obtain ⟨n,j,hj,e⟩ := ih
    rcases Nat.lt_or_ge (j+1) (y n) with l | l
    · exact ⟨n,j+1,l,by omega⟩
    · exact ⟨n+1,0,h _,by rw [Su_succ]; omega⟩

lemma Su_congr {y y' : ℕ → ℕ} (h : ∀ i < n, y i = y' i) : Su y n = Su y' n :=
  sum_congr rfl fun i hi => h i (mem_range.mp hi)

/-- The derivative is unique. -/
theorem IsD.unique {x : ℕ → α} {y y' : ℕ → ℕ} (h : IsD x y) (h' : IsD x y') : y = y' := by
  have go : ∀ n, ∀ i < n, y i = y' i := by
    intro n
    induction n with
    | zero => exact fun i hi => absurd hi (by omega)
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge i n with l | l
      · exact ih i l
      · obtain rfl : i = n := by omega
        have e := Su_congr ih
        obtain ⟨-,a,b⟩ := h i
        obtain ⟨-,a',b'⟩ := h' i
        rw [Su_succ] at b b'
        rcases lt_trichotomy (y i) (y' i) with g | g | g
        · exact absurd (by rw [e]; exact a' _ g) b
        · exact g
        · exact absurd (by rw [← e]; exact a _ g) b'
  exact funext fun i => go (i+1) i (by omega)

/-- Over two letters the first letter and the first n run lengths determine x through the first
letter of the next run. -/
lemma determ {p q : α} {x x' : ℕ → α} {y y' : ℕ → ℕ} (h : IsD x y) (h' : IsD x' y')
    (two : ∀ n, x n = p ∨ x n = q) (two' : ∀ n, x' n = p ∨ x' n = q) (h0 : x 0 = x' 0) (n : ℕ)
    (ag : ∀ i < n, y i = y' i) : ∀ m ≤ Su y n, x m = x' m := by
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact h0
  | succ n ih =>
    intro m hm
    have ih := ih fun i hi => ag i (by omega)
    have e : Su y n = Su y' n := Su_congr fun i hi => ag i (by omega)
    have e' := ag n (by omega)
    obtain ⟨-,a,b⟩ := h n
    obtain ⟨-,a',b'⟩ := h' n
    have st := ih _ le_rfl
    rcases Nat.lt_or_ge m (Su y n) with l | l
    · exact ih m l.le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Su_succ] at hm b b'
    rcases Nat.lt_or_ge j (y n) with g | g
    · rw [a j g,st,e,a' j (by omega)]
    · obtain rfl : j = y n := by omega
      rw [st] at b
      rw [← e,← e'] at b'
      rcases two (Su y n+y n) with c | c <;> rcases two' (Su y n+y n) with d | d <;>
        rcases two' (Su y n) with f | f <;> simp_all

/-- At most one pair of sequences over {p,q} has given first letters and derivatives each other. -/
theorem pair_unique {p q : ℕ} {x x' y y' : ℕ → ℕ} (h : IsD x y) (g : IsD y x) (h' : IsD x' y')
    (g' : IsD y' x') (hx : ∀ n, x n = p ∨ x n = q) (hx' : ∀ n, x' n = p ∨ x' n = q)
    (hy : ∀ n, y n = p ∨ y n = q) (hy' : ∀ n, y' n = p ∨ y' n = q) (e : x 0 = x' 0)
    (f : y 0 = y' 0) : x = x' ∧ y = y' := by
  have go : ∀ n, ∀ m ≤ n, x m = x' m ∧ y m = y' m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      exact ⟨e,f⟩
    | succ n ih =>
      intro m hm
      exact ⟨determ h h' hx hx' e (n+1) (fun i hi => (ih i (by omega)).2) m
          (hm.trans (le_Su (fun i => (h i).1) _)),
        determ g g' hy hy' f (n+1) (fun i hi => (ih i (by omega)).1) m
          (hm.trans (le_Su (fun i => (g i).1) _))⟩
  exact ⟨funext fun m => (go m m le_rfl).1,funext fun m => (go m m le_rfl).2⟩

/-- x is smooth over {1,b}: the derivative can be taken for ever. -/
def Smooth (b : ℕ) (x : ℕ → ℕ) : Prop := ∃ r : ℕ → ℕ → ℕ, r 0 = x ∧
  (∀ i n, r i n = 1 ∨ r i n = b) ∧ ∀ i, IsD (r i) (r (i+1))

/-! Blocks of the two limit sequences. -/

lemma block (g : α → List β) (l : List α) (a : ℕ → α) (c : ℕ → β)
    (h : ∀ i < l.length, l[i]? = some (a i))
    (d : ∀ i < (l.flatMap g).length, (l.flatMap g)[i]? = some (c i)) (i : ℕ) (hi : i < l.length)
    (j : ℕ) (hj : j < (g (a i)).length) :
    (g (a i))[j]? = some (c (Su (fun m => (g (a m)).length) i+j)) := by
  induction l generalizing a c i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x l ih =>
    have hx : x = a 0 := Option.some.inj (h 0 (Nat.zero_lt_succ _))
    cases i with
    | zero =>
      have := d j (by rw [List.flatMap_cons,List.length_append,hx]; omega)
      rw [List.flatMap_cons,hx,List.getElem?_append_left hj] at this
      rw [this]
      congr 2
      exact (Nat.zero_add j).symm
    | succ i =>
      have := ih (fun m => a (m+1)) (fun m => c ((g x).length+m))
        (fun m hm => h (m+1) (Nat.succ_lt_succ hm))
        (fun m hm => by
          have := d ((g x).length+m) (by rw [List.flatMap_cons,List.length_append]; omega)
          rw [List.flatMap_cons,List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left] at this
          exact this)
        i (Nat.lt_of_succ_lt_succ hi) hj
      rw [this]
      congr 2
      unfold Su
      rw [sum_range_succ',hx]
      ring

lemma Pre.at {l : List α} {s : ℕ → α} (h : Pre l s) : ∀ i < l.length, l[i]? = some (s i) :=
  fun i hi => by rw [List.getElem?_eq_getElem hi,h i hi]

/-- The sequence x = π(u). -/
def xs (k n : ℕ) : ℕ := pi k (u k n)
/-- The sequence y = π(v). -/
def ys (k n : ℕ) : ℕ := pi k (v k n)

lemma v_block (hk : 1 ≤ k) (i j : ℕ) (hj : j < xs k i) :
    (sigma k (u k i))[j]? = some (v k (Su (xs k) i+j)) := by
  have := block (sigma k) (f k i) (u k) (v k) (pre_u hk i).at (pre_v hk i).at i
    (lt_length_f hk i) j (by rw [sigma_length]; exact hj)
  simp only [sigma_length] at this
  exact this

lemma u_block (hk : 1 ≤ k) (i j : ℕ) (hj : j < ys k i) :
    (tau k (v k i))[j]? = some (u k (Su (ys k) i+j)) := by
  have p : Pre ((sigW k (f k i)).flatMap (tau k)) (u k) := by
    have := pre_u hk (i+1)
    rwa [f_succ] at this
  have := block (tau k) (sigW k (f k i)) (v k) (u k) (pre_v hk i).at p.at i
    (lt_length_sf hk i) j (by rw [tau_length]; exact hj)
  simp only [tau_length] at this
  exact this

lemma y_block (hk : 1 ≤ k) (i j : ℕ) (hj : j < xs k i) :
    ys k (Su (xs k) i+j) = lt k (hB (u k i)) := by
  have := List.mem_of_getElem? (v_block hk i j hj)
  unfold ys pi
  rw [tab_h _ _ ((sigma_mem hk _ _).mp this)]

lemma x_block (hk : 1 ≤ k) (i j : ℕ) (hj : j < ys k i) :
    xs k (Su (ys k) i+j) = lt k (hB (v k i)) := by
  have := List.mem_of_getElem? (u_block hk i j hj)
  unfold tau at this
  unfold xs pi
  rw [tab_h _ _ ((sigma_mem hk _ _).mp (List.mem_reverse.mp this))]

lemma lt_ne {c d : Bool} (h : c ≠ d) : lt k c ≠ lt k d := by
  intro e
  unfold lt at e
  apply h
  cases c <;> cases d <;> first | rfl | (exfalso; norm_num at e; done) | (exfalso; norm_num at e; omega)

theorem x_D (hk : 1 ≤ k) : IsD (xs k) (ys k) := fun n => by
  have p (n) : 0 < ys k n := pi_pos hk _
  have z (n) := x_block hk n 0 (p n)
  simp only [Nat.add_zero] at z
  exact ⟨p n,fun j hj => by rw [x_block hk n j hj,z],
    by rw [z,z]; exact lt_ne (v_hB hk n)⟩

theorem y_D (hk : 1 ≤ k) : IsD (ys k) (xs k) := fun n => by
  have p (n) : 0 < xs k n := pi_pos hk _
  have z (n) := y_block hk n 0 (p n)
  simp only [Nat.add_zero] at z
  exact ⟨p n,fun j hj => by rw [y_block hk n j hj,z],
    by rw [z,z]; exact lt_ne (u_hB hk n).symm⟩

lemma lt_two (k : ℕ) (c : Bool) : lt k c = 1 ∨ lt k c = 8*k := by
  cases c <;> simp [lt]

/-- Theorem 1, existence and uniqueness. -/
theorem solution (hk : 1 ≤ k) :
    (∀ n, xs k n = 1 ∨ xs k n = 8*k) ∧ (∀ n, ys k n = 1 ∨ ys k n = 8*k) ∧
    IsD (xs k) (ys k) ∧ IsD (ys k) (xs k) ∧ xs k 0 = 8*k ∧ ys k 0 = 1 ∧
    ∀ x y : ℕ → ℕ, (∀ n, x n = 1 ∨ x n = 8*k) → (∀ n, y n = 1 ∨ y n = 8*k) →
      IsD x y → IsD y x → x 0 = 8*k → y 0 = 1 → x = xs k ∧ y = ys k := by
  have x0 : xs k 0 = 8*k := by unfold xs; rw [u_zero hk]; rfl
  have y0 : ys k 0 = 1 := by unfold ys; rw [v_zero hk]; rfl
  exact ⟨fun n => lt_two _ _,fun n => lt_two _ _,x_D hk,y_D hk,x0,y0,
    fun x y hx hy h g a b => pair_unique h g (x_D hk) (y_D hk) hx (fun n => lt_two _ _) hy
      (fun n => lt_two _ _) (a.trans x0.symm) (b.trans y0.symm)⟩

theorem x_smooth (hk : 1 ≤ k) : Smooth (8*k) (xs k) :=
  ⟨fun i => if i%2 = 0 then xs k else ys k,rfl,fun i n => by
    dsimp only
    split
    · exact lt_two _ _
    · exact lt_two _ _,fun i => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · simp only [h,show (i+1)%2 = 1 by omega,ite_true,one_ne_zero,ite_false]
      exact x_D hk
    · simp only [h,show (i+1)%2 = 0 by omega,ite_true,one_ne_zero,ite_false]
      exact y_D hk⟩

/-- The two letters exchanged. -/
def bar (b n : ℕ) : ℕ := if n = 1 then b else 1

lemma IsD.bar {x y : ℕ → ℕ} (h : IsD x y) (hb : b ≠ 1) (two : ∀ n, x n = 1 ∨ x n = b) :
    IsD (fun n => MA.bar b (x n)) y := fun n => by
  obtain ⟨p,q,r⟩ := h n
  refine ⟨p,fun j hj => by simp only [q j hj],?_⟩
  dsimp only
  unfold MA.bar
  rcases two (Su y (n+1)) with e | e <;> rcases two (Su y n) with e' | e' <;>
    simp_all [Ne.symm hb]

/-- The exchange of the letters keeps smoothness. -/
theorem Smooth.bar {x : ℕ → ℕ} (h : Smooth b x) (hb : b ≠ 1) :
    Smooth b (fun n => MA.bar b (x n)) := by
  obtain ⟨r,e,two,d⟩ := h
  refine ⟨fun i => if i = 0 then fun n => MA.bar b (x n) else r i,rfl,fun i n => ?_,fun i => ?_⟩
  · cases i with
    | zero =>
      show MA.bar b (x n) = 1 ∨ MA.bar b (x n) = b
      unfold MA.bar; split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | succ i => exact two (i+1) n
  · cases i with
    | zero =>
      have := (d 0).bar hb (two 0)
      rw [e] at this
      exact this
    | succ i => exact d (i+1)

#print axioms solution
#print axioms x_smooth
#print axioms Smooth.bar
end Kol.MA
