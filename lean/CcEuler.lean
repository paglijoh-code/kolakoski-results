import CcBase

/-!
# The free number is really free

Closed Euler walks on the graph of the columns give two words with the same data whose later images differ in length
by exactly the numbers of Theorem 1 (c).
-/

namespace Kol.Cc

open List

/-- The counts of the sites stay below `N`. -/
def Fits (N : List Bool → Bool → ℕ) (W c : List Bool) : Prop := ∀ x a, (sites W c).count (x, a) ≤ N x a

/-- As many edges enter a column as leave it. -/
def Balanced (k : ℕ) (N : List Bool → Bool → ℕ) : Prop := ∀ y : List Bool, y.length = k →
  N y false + N y true = N (ginv false y) false + N (ginv true y) true

lemma back_gen (L : List (List Bool × Bool)) (y : List Bool) :
    back L y = (L.count (ginv false y, false) : ℤ) + L.count (ginv true y, true) := by
  unfold back
  induction L with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨x, a⟩ := s
    simp only [map_cons, count_cons, Nat.cast_add, ih]
    have key : ((if g a x == y then 1 else 0 : ℕ) : ℤ) =
        ((if (x, a) == (ginv false y, false) then 1 else 0 : ℕ) : ℤ) +
        ((if (x, a) == (ginv true y, true) then 1 else 0 : ℕ) : ℤ) := by
      cases a <;> simp [g_eq]
    linear_combination key

/-- What enters and what leaves a column on a walk. -/
lemma flow (W c y : List Bool) :
    (sites W c).count (ginv false y, false) + (sites W c).count (ginv true y, true) + (if c = y then 1 else 0) =
    (sites W c).count (y, false) + (sites W c).count (y, true) + (if Bf W c = y then 1 else 0) := by
  have h := back_front W c y
  rw [back_gen, front_eq] at h
  unfold tab at h
  split_ifs at h ⊢ <;> omega

lemma sites_snoc (W c : List Bool) (a : Bool) : sites (W ++ [a]) c = sites W c ++ [(Bf W c, a)] := by
  rw [sites_append]; rfl

/-- A longest word with a property that bounds the length. -/
lemma longest {Q : List Bool → Prop} {W : List Bool} (h : Q W) {B : ℕ} (hB : ∀ V, Q V → V.length ≤ B) :
    ∃ V, Q V ∧ ∀ V', Q V' → V'.length ≤ V.length := by
  classical
  have ex : ∃ n, ∃ V, Q V ∧ B - V.length = n := ⟨_, W, h, rfl⟩
  obtain ⟨V, h1, h2⟩ := Nat.find_spec ex
  refine ⟨V, h1, fun V' h' => ?_⟩
  have := Nat.find_min' ex ⟨V', h', rfl⟩
  have := hB V' h'
  have := hB V h1
  omega

/-- The length of a word that fits is bounded. -/
lemma Fits.bound {N : List Bool → Bool → ℕ} (c : List Bool) : ∃ B, ∀ V, Fits N V c → V.length ≤ B := by
  refine ⟨∑ y : List.Vector Bool c.length, (N y.1 false + N y.1 true), fun V h => ?_⟩
  have e := length_eq_sum (sites V c) (sites_fst V c)
  have l : ∀ y : List.Vector Bool c.length, tab (sites V c) false y.1 + tab (sites V c) true y.1 ≤
      ((N y.1 false + N y.1 true : ℕ) : ℤ) := fun y => by
    have h1 := h y.1 false
    have h2 := h y.1 true
    unfold tab; omega
  have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => l y
  rw [← e, length_sites, ← Nat.cast_sum] at this
  exact_mod_cast this

/-- From a column with a free edge a closed walk starts. -/
lemma closed {k : ℕ} {R : List Bool → Bool → ℕ} (bal : Balanced k R) {x : List Bool} (hx : x.length = k) {b : Bool}
    (hb : 0 < R x b) : ∃ V, V ≠ [] ∧ Fits R V x ∧ Bf V x = x := by
  obtain ⟨B, hB⟩ := Fits.bound (N := R) x
  obtain ⟨V, hV, hm⟩ := longest (Q := fun V => Fits R V x) (W := []) (fun _ _ => Nat.zero_le _) hB
  have full : ∀ a, (sites V x).count (Bf V x, a) = R (Bf V x) a := by
    intro a
    by_contra q
    have lt : (sites V x).count (Bf V x, a) < R (Bf V x) a := lt_of_le_of_ne (hV _ _) q
    have := hm (V ++ [a]) fun y b' => by
      rw [sites_snoc, count_append, count_singleton]
      by_cases e : (y, b') = (Bf V x, a)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp only [beq_self_eq_true, ite_true]; omega
      · have := hV y b'
        have ne : ((Bf V x, a) == (y, b')) = false := beq_eq_false_iff_ne.2 fun q => e q.symm
        rw [ne]; simpa using this
    simp at this
  have ret : Bf V x = x := by
    by_contra q
    have f := flow V x (Bf V x)
    rw [ite_eq_right fun h => q h.symm, ite_eq_left rfl, full, full, bal _ (by rw [Bf_length, hx])] at f
    have := hV (ginv false (Bf V x)) false
    have := hV (ginv true (Bf V x)) true
    omega
  refine ⟨V, ?_, hV, ret⟩
  rintro rfl
  have := full b
  rw [ret] at this
  simp only [sites, count_nil] at this
  omega

/-- A visited column splits the word. -/
lemma split_at (W : List Bool) : ∀ c, ∀ s ∈ sites W c, ∃ A B, W = A ++ B ∧ Bf A c = s.1 := by
  induction W with
  | nil => intro c s hs; exact absurd hs not_mem_nil
  | cons a W ih =>
    intro c s hs
    rcases mem_cons.1 hs with rfl | hs
    · exact ⟨[], a :: W, rfl, Bf_nil_left c⟩
    · obtain ⟨A, B, rfl, h⟩ := ih _ s hs
      refine ⟨a :: A, B, rfl, ?_⟩
      rw [← h, ← singleton_append, Bf_append]; rfl

/-- **Euler walks.** Balanced positive multiplicities of the edges are the counts of a closed walk. -/
theorem euler {k : ℕ} {N : List Bool → Bool → ℕ} (bal : Balanced k N) (pos : ∀ y a, y.length = k → 0 < N y a)
    {c : List Bool} (hc : c.length = k) :
    ∃ W, Bf W c = c ∧ ∀ y a, y.length = k → (sites W c).count (y, a) = N y a := by
  obtain ⟨B, hB⟩ := Fits.bound (N := N) c
  obtain ⟨W, ⟨hr, hf⟩, hm⟩ := longest (Q := fun V => Bf V c = c ∧ Fits N V c) (W := [])
    ⟨Bf_nil_left c, fun _ _ => Nat.zero_le _⟩ fun V h => hB V h.2
  refine ⟨W, hr, ?_⟩
  have fl : ∀ y, (sites W c).count (ginv false y, false) + (sites W c).count (ginv true y, true) =
      (sites W c).count (y, false) + (sites W c).count (y, true) := fun y => by
    have := flow W c y
    rw [hr] at this; omega
  -- every visited column has all its edges in the walk
  have all : ∀ x, x.length = k → (x = c ∨ ∃ a, 0 < (sites W c).count (x, a)) →
      ∀ a, (sites W c).count (x, a) = N x a := by
    intro x hx hv a
    by_contra q
    have lt : (sites W c).count (x, a) < N x a := lt_of_le_of_ne (hf _ _) q
    obtain ⟨A, A', rfl, hA⟩ : ∃ A B, W = A ++ B ∧ Bf A c = x := by
      rcases hv with rfl | ⟨b, hb⟩
      · exact ⟨[], W, rfl, Bf_nil_left x⟩
      · exact split_at W c (x, b) (count_pos_iff.1 hb)
    have balR : Balanced k fun y b => N y b - (sites (A ++ A') c).count (y, b) := by
      intro y hy
      have h1 := bal y hy
      have h2 := fl y
      have i1 := hf y false
      have i2 := hf y true
      have i3 := hf (ginv false y) false
      have i4 := hf (ginv true y) true
      change N y false - _ + (N y true - _) = N (ginv false y) false - _ + (N (ginv true y) true - _)
      omega
    obtain ⟨V, hV, h1, h2⟩ := closed balR hx (b := a) (Nat.sub_pos_of_lt lt)
    have l := hm (A ++ V ++ A') ⟨by rw [Bf_append, Bf_append, hA, h2, ← hA, ← Bf_append, hr], fun y b => by
      have i1 : (sites V x).count (y, b) ≤ N y b - (sites (A ++ A') c).count (y, b) := h1 y b
      have i2 := hf y b
      rw [sites_append, count_append, hA] at i1 i2
      rw [sites_append, sites_append, Bf_append, hA, h2, count_append, count_append]
      omega⟩
    have := length_pos_iff.2 hV
    simp only [length_append] at l
    omega
  have step : ∀ a z, z.length = k → (g a z = c ∨ ∃ b, 0 < (sites W c).count (g a z, b)) =
      (z = c ∨ ∃ b, 0 < (sites W c).count (z, b)) := by
    intro a z hz
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have hg : (g a z).length = k := by rw [length_g, hz]
      have e := fl (g a z)
      rw [all _ hg h, all _ hg h, bal _ hg] at e
      have i1 := hf (ginv false (g a z)) false
      have i2 := hf (ginv true (g a z)) true
      refine Or.inr ⟨a, ?_⟩
      have p := pos z a hz
      cases a
      · rw [ginv_g] at i1 e; omega
      · rw [ginv_g] at i2 e; omega
    · have p := pos z a hz
      rw [← all z hz h] at p
      have e := fl (g a z)
      have : 0 < (sites W c).count (g a z, false) + (sites W c).count (g a z, true) := by
        rw [← e]
        cases a
        · rw [ginv_g]; omega
        · rw [ginv_g]; omega
      rcases Nat.eq_zero_or_pos ((sites W c).count (g a z, false)) with q | q
      · exact Or.inr ⟨true, by omega⟩
      · exact Or.inr ⟨false, q⟩
  intro y a hy
  have e := const_of_step (D := fun z => z = c ∨ ∃ b, 0 < (sites W c).count (z, b)) step hy hc
  exact all y hy (e.mpr (Or.inl rfl)) a

/-- The two flows: multiplicity 2 everywhere, or 3 and 1. -/
def flowA (_ : List Bool) (_ : Bool) : ℕ := 2
/-- The second flow. -/
def flowB (x : List Bool) (a : Bool) : ℕ := if x.head? = some a then 3 else 1

lemma head_ginv (a e : Bool) (z : List Bool) : (ginv a (e :: z)).head? = some (!e) := by
  have h : g a (ginv a (e :: z)) = e :: z := g_ginv _ _
  cases q : ginv a (e :: z) with
  | nil => rw [q, g_nil] at h; exact absurd h (by simp)
  | cons f w =>
    rw [q, g_cons] at h
    rw [← (cons.inj h).1]; simp

lemma balB (k : ℕ) : Balanced (k + 1) flowB := by
  intro y hy
  obtain ⟨e, z, rfl⟩ := exists_cons_of_length_eq_add_one hy
  unfold flowB
  rw [head_ginv, head_ginv]
  cases e <;> rfl

/-- **Remark 2.** For every `k ≥ 1` and every start column of `k` digits there are two words with the same data and the
same end column whose `j`-th images differ in length by exactly `2^(k-j+1) * 3^(j-2)`, for all `2 ≤ j ≤ k`. -/
theorem remark_2 {c : List Bool} (hc : c ≠ []) : ∃ W W' : List Bool, Same W W' c ∧ ∀ j, 2 ≤ j → j ≤ c.length →
    (Wf W' (c.take j)).length = (Wf W (c.take j)).length + 2 ^ (c.length - j + 1) * 3 ^ (j - 2) := by
  obtain ⟨k, hk⟩ : ∃ k, c.length = k + 1 := ⟨c.length - 1, by have := length_pos_iff.2 hc; omega⟩
  obtain ⟨W, r1, t1⟩ := euler (N := flowA) (k := k + 1) (fun _ _ => rfl) (fun _ _ _ => Nat.zero_lt_two) hk
  obtain ⟨W', r2, t2⟩ := euler (N := flowB) (k := k + 1) (balB k)
    (fun _ _ _ => by unfold flowB; split_ifs <;> omega) hk
  have zero : ∀ (V y : List Bool) (a : Bool), y.length ≠ k + 1 → (sites V c).count (y, a) = 0 := fun V y a hy =>
    count_eq_zero.2 fun h => hy (by rw [← hk]; exact sites_fst V c _ h)
  have fr : ∀ x, front (sites W' c) x = front (sites W c) x := by
    intro x
    rw [front_eq, front_eq]; unfold tab
    by_cases hx : x.length = k + 1
    · obtain ⟨e, z, rfl⟩ := exists_cons_of_length_eq_add_one hx
      rw [t1 _ _ hx, t1 _ _ hx, t2 _ _ hx, t2 _ _ hx]
      cases e <;> rfl
    · rw [zero W _ _ hx, zero W _ _ hx, zero W' _ _ hx, zero W' _ _ hx]
  have bk : ∀ x, back (sites W' c) x = back (sites W c) x := fun x => by
    have a1 := back_front W c x
    have a2 := back_front W' c x
    rw [r2, fr] at a2; rw [r1] at a1
    linear_combination a2 - a1
  have im : ∀ z, dm W' c z = dm W c z := by
    intro z
    have k1 := (word_sol W c z.length).known rfl
    have k2 := (word_sol W' c z.length).known rfl
    unfold db at k1 k2
    rw [bk, bk] at k2
    have us : tu W' c false z + tu W' c true z = tu W c false z + tu W c true z := by
      unfold tu tab
      by_cases hz : z.length = k
      · have l : ∀ e : Bool, (e :: z).length = k + 1 := fun e => by rw [length_cons, hz]
        rw [t1 _ _ (l _), t1 _ _ (l _), t2 _ _ (l _), t2 _ _ (l _)]; rfl
      · have l : ∀ e : Bool, (e :: z).length ≠ k + 1 := fun e => by rw [length_cons]; omega
        rw [zero W _ _ (l _), zero W _ _ (l _), zero W' _ _ (l _), zero W' _ _ (l _)]
    linear_combination k1 - k2 + us
  have S : Same W W' c := ⟨fr, by rw [r1, r2], im⟩
  obtain ⟨d, h1, h2⟩ := theorem_1bc S
  have d1 : d = 1 := by
    have h := h1 true (replicate k false) (by rw [length_replicate, hk])
    have l : (true :: replicate k false).length = k + 1 := by simp
    unfold tu tab at h
    rw [t1 _ _ l, t2 _ _ l] at h
    simp only [flowA, flowB, sg, head?_cons, ite_true] at h
    push_cast at h
    linarith
  refine ⟨W, W', S, fun j j2 jk => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' j2
  have := (h2 i jk).2
  rw [d1, mul_one] at this
  rw [Nat.add_sub_cancel]
  exact_mod_cast this

end Kol.Cc

#print axioms Kol.Cc.euler
#print axioms Kol.Cc.remark_2
