import WmNext

/-!
# structure/self-reading-model, Section 2 (Marks) and the sizes of the levels

(21)^7 occurs only at the beginnings of repaired blocks, from one letter before the block.
-/

namespace Kol.Wm

variable {p : Par} {X X' : St} {n : ℕ}

/-- The largest length of a block of the level j+1. -/
def hi (p : Par) (j : ℕ) : ℕ := 2*mm p (rd p (j+1))*2^(j+1-J p (rd p (j+1)))

lemma hi_pos (p : Par) (j : ℕ) : 0 < hi p j := by
  have := mm_ge (p := p) (rd p (j+1)); unfold hi; positivity

section
variable (h : Pre p X n)
include h

/-- Every boundary behind the start begins a repaired block. -/
lemma Pre.blk_at {b : ℕ} (hb : X.B b) (h0 : 384 ≤ b) (h1 : b < A X.W (n+1)) :
    ∃ b' s, Nx X.B b b' ∧ b' ≤ A X.W (n+1) ∧ Blk X.W (X.β b) b b' s := by
  obtain ⟨i,i1,i2,i3⟩ := find_level (by omega) h1
  rcases i with _ | i
  · rw [h.1.A1] at i3; omega
  · obtain ⟨c,c',k,k1,k2,k3,k4⟩ := h.nx i1 i2 i3
    have e : c = b := by
      by_contra e
      exact k.2.2.2 b (by omega) k3 hb
    subst e
    obtain ⟨s,hs⟩ := (h.2 i (by omega)).blk c c' k k1 k4
    exact ⟨c',s,k,k4.trans (A_mono _ (by omega)),hs⟩

/-- Marks: fourteen alternating letters stand only one letter before a boundary. -/
lemma Pre.mark {x : ℕ} (hx : x+14 ≤ A X.W (n+1)) (al : ∀ i < 13, X.W (x+i) ≠ X.W (x+i+1)) :
    X.B (x+1) ∧ 384 ≤ x+1 := by
  have st1 : ∀ y < 383, y+13 ≤ 383 ∨ 369 ≤ y → ∃ i < 13, y+i+1 < 384 ∧ st (y+i) = st (y+i+1) := by
    decide +kernel
  have f : 383 ≤ x := by
    by_contra f
    obtain ⟨i,i1,i2,i3⟩ := st1 x (by omega) (by omega)
    apply al i i1
    rw [h.1.w _ (by omega),h.1.w _ i2,i3]
  refine ⟨?_,by omega⟩
  by_contra nb
  obtain ⟨i,i1,i2,i3⟩ := find_level (x := x+1) (by omega) (show x+1 < A X.W (n+1) by omega)
  rcases i with _ | i
  · rw [h.1.A1] at i3
    have := (h.1.b 384 le_rfl).2 (Or.inr rfl)
    omega
  obtain ⟨c,c',k,k1,k2,k3,k4⟩ := h.nx i1 i2 i3
  obtain ⟨s,hs⟩ := (h.2 i (by omega)).blk c c' k k1 k4
  have cx : c ≤ x := by
    rcases k2.eq_or_lt with e | e
    · exact absurd (e ▸ k.1) nb
    · omega
  have s1 := hs.s1; have s2 := hs.s2
  rcases Nat.lt_or_ge x (c+13) with g | g
  · refine al (c+12-x) (by omega) ?_
    rw [show x+(c+12-x) = c+12 by omega,hs.begin2.1,hs.begin2.2]
  · rcases Nat.lt_or_ge c' (x+8) with g' | g'
    · refine al (c'-2-x) (by omega) ?_
      rw [show x+(c'-2-x)+1 = c'-1 by omega,show x+(c'-2-x) = c'-2 by omega,hs.last.1,hs.last.2]
    · obtain ⟨j,j1,j2,j3⟩ := hs.alt x (by omega) g'
      exact al (j-x) (by omega) (by rw [show x+(j-x) = j by omega,j3])

/-- The mark itself. -/
lemma Pre.mark' {b : ℕ} (hb : X.B b) (h0 : 384 ≤ b) (h1 : b < A X.W (n+1)) :
    ∀ i < 13, X.W (b-1+i) ≠ X.W (b-1+i+1) := by
  obtain ⟨b',s,k,k1,hs⟩ := h.blk_at hb h0 h1
  intro i hi
  rcases i with _ | i
  · have a := h.before hb (by omega) h1.le
    have c := hs.begin 0 (by omega)
    rw [add_zero] at c
    rw [add_zero,show b-1+1 = b by omega,a.1,c]; decide
  · have hi' : i < 12 := by omega
    rcases Nat.lt_or_ge i 11 with g | g
    · rw [show b-1+(i+1) = b+i by omega,show b+i+1 = b+(i+1) by ring,hs.begin i hi',hs.begin (i+1) (by omega),
        Nat.bodd_succ]
      simp
    · have : i = 11 := by omega
      subst this
      rw [show b-1+(11+1) = b+11 by omega,show b+11+1 = b+12 by ring,hs.begin 11 (by omega),hs.begin2.1]
      decide

/-- A copy of the first 22 letters behind a mark: the bits agree. -/
lemma Pre.copy {b e : ℕ} (hb : X.B b) (h0 : 384 ≤ b) (h1 : b < A X.W (n+1)) (he : e+1 ≤ b)
    (hc : ∀ i < 22, X.W (b-1+i) = X.W (b-1-e+i)) : X.B (b-e) ∧ 384 ≤ b-e ∧ X.β b = X.β (b-e) := by
  obtain ⟨b',s,k,k1,hs⟩ := h.blk_at hb h0 h1
  have s1 := hs.s1; have s2 := hs.s2
  have m := h.mark (x := b-1-e) (by omega) (fun i hi => by
    rw [← hc i (by omega),add_assoc,← hc (i+1) (by omega)]; exact h.mark' hb h0 h1 i hi)
  rw [show b-1-e+1 = b-e by omega] at m
  obtain ⟨d',t,l,l1,ht⟩ := h.blk_at m.1 m.2 (by omega)
  refine ⟨m.1,m.2,?_⟩
  rw [← hs.coin,← ht.coin,ws_ext (q := b-e+12) fun i hi => by
    have := hc (13+i) (by omega)
    rwa [show b-1+(13+i) = b+12+i by omega,show b-1-e+(13+i) = b-e+12+i by omega] at this]

omit h in
lemma A_le (W : ℕ → Bool) (j : ℕ) : A W j ≤ 2^(j+8) := by
  have := it_le (W := W) j 256
  rw [pow_add]; exact this

lemma Pre.A_grow {j : ℕ} (hj : j ≤ n+1) : 4^j ≤ 3^j*A X.W j := by
  have g := grow_it h.noTr (p := 0) (q := 256) (g := 254) (by norm_num) j
    (fun i hi => A_mono _ (by omega))
  have := Nat.mul_le_mul_left (3^j) (Nat.sub_le (it X.W j 256) (it X.W j 0))
  change _ ≤ 3^j*it X.W j 256
  omega

lemma Pre.A_grow' {j : ℕ} (hj : j ≤ n+1) : ((4:ℝ)/3)^j ≤ A X.W j := by
  rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast h.A_grow hj

end

end Kol.Wm
