import LastCross
import FiveTurn

/-! results/returns/last-crossing, Section "Testing one more bit at cut 5". Here n is the number h of the
note, so cut 5 has depth n+1. The letter of site s is `k (s-1)`. -/
namespace Kol.Cross
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs
variable {a b c d x y z r n m i j : ℕ}

lemma at_cut : At r a a c ↔ phs r c = phs r a :=
  ⟨fun h => h.bits,fun h => ⟨by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],h⟩⟩

lemma pads_at (ha : 3 ≤ a) (hc : 3 ≤ c) (ab : a ≤ b) (n : ℕ) : ∀ r, At (r+n) a b c →
    At r (left^[n] a) (right^[n] b) (left^[n] c) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro r h
    have h1 := left_iter_ge ha n
    have h2 := left_iter_ge hc n
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact pad_at (by omega) (pads_le ab n) (by omega) (ih (r+1) (by rwa [show r+1+n = r+(n+1) by omega]))

/-! ### One hit -/

/-- A cut with one more bit of cut 5 has the depth of cut 5. -/
theorem hit_depth (d : Depth (n+1) 5 5) (e : phs (n+1) z = phs (n+1) 5) : Depth (n+1) z z := by
  apply depth_of
  · intro M
    obtain ⟨c,l,p⟩ := (d n).mpr (Nat.lt_succ_self n) M
    exact ⟨c,l,at_cut.mpr (p.bits.trans (truncBits (Nat.le_succ n) e).symm)⟩
  · intro f
    apply mt (d (n+1)).mp (lt_irrefl _)
    intro M
    obtain ⟨c,l,p⟩ := f M
    exact ⟨c,l,at_cut.mpr (p.bits.trans e)⟩

/-- The n-fold pad of a hit starts no later than the last exception. -/
theorem Last.hit (h : Last x y) (d : Depth (n+1) 5 5) (hz : 5 < z)
    (e : phs (n+1) z = phs (n+1) 5) : left^[n] z ≤ x := by
  by_contra! l
  have dz := hit_depth d e
  have f := (full_far (show 3 ≤ z by omega) le_rfl n 0).mpr
    (by rw [Nat.zero_add]; exact (dz n).mpr (Nat.lt_succ_self n))
  have s := (strong_full (by omega) le_rfl n).mp (h.after _ _ l (pads_le le_rfl n) f)
  exact lt_irrefl _ ((dz (n+1)).mp ((far_strong le_rfl).mpr s _))

/-- In the crossing case no later cut carries one more bit of cut 5. -/
theorem Crossing.no_hit (h : Crossing i x y) (hz : 5 < z) : phs (i+1) z ≠ phs (i+1) 5 := by
  intro e
  have a1 := h.last.hit h.five hz e
  have a2 := h.start'
  have a3 := left_iter_ge (show 3 ≤ 6 by omega) i
  rcases (show z = 6 ∨ 6 < z by omega) with rfl | l
  · omega
  · have := left_iter_mono (show 3 ≤ 6 by omega) l i
    omega

/-- The direct contradiction: the n-fold pad of cut 5 cannot contain W if there is a hit. -/
theorem Last.no_hit (h : Last x y) (hz : 5 < z) (l : left^[n] 5 ≤ x) (r : y ≤ right^[n] 5) :
    phs (n+1) z ≠ phs (n+1) 5 := by
  intro e
  have p := pads_at (r := 1) (show 3 ≤ 5 by omega) (show 3 ≤ z by omega) le_rfl n
    (at_cut.mpr (by rwa [Nat.add_comm 1 n]))
  have := left_iter_mono (show 3 ≤ 5 by omega) hz n
  exact h.opposite (by omega) (p.sub l h.le r)

/-- Recurrence of the tail from site 3 gives cut 5 strong supply. -/
theorem tail_five (h : TailRec) : Strong 5 5 := Five.tail_strong h (by omega) le_rfl

/-! ### The first boundary -/

/-- The word 212 follows the cut y. -/
def Context (y : ℕ) := k y = true ∧ k (y+1) = false ∧ k (y+2) = true

lemma last_letter (m : ℕ) : k (P (m+1)-1) = m.bodd := by
  rw [P_succ]
  cases e : k m
  · simp only [val,Bool.false_eq_true,ite_false]; exact k_P m
  · simp only [val,ite_true]
    rw [show P m+2-1 = P m+1 by omega]; exact k_P_succ e

lemma cross_two (e : phs n y = phs n 5) (h1 : k y = true) (h2 : k (y+1) = false) :
    At n 5 7 y := by
  have q := (at_cut.mpr e).right le_rfl (by rw [Nat.sub_self,Nat.add_zero,h1]; decide)
  exact q.right (by omega) (by rw [show y+(5+1-5) = y+1 by omega,h2]; decide)

/-- After 212 the cut y+2 carries the bits of cut 7. -/
theorem context_seven (e : phs n y = phs n 5) (h : Context y) : phs n (y+2) = phs n 7 :=
  ((cross_two e h.1 h.2.1).sub (show 5 ≤ 7 by omega) le_rfl le_rfl).bits

theorem context_hit (hy : 5 < y) (e : phs n y = phs n 5) (h : Context y) :
    ∃ z > 5, P z = y+2 ∧ phs (n+1) z = phs (n+1) 5 ∧ k (z-1) = false := by
  obtain ⟨z,hz⟩ := change_cut (z := y+1) (by rw [h.2.1,h.2.2]; simp)
  change P z = y+2 at hz
  have z5 : 5 < z := by
    by_contra! l
    have := P_mono l
    rw [show P 5 = 7 by decide] at this
    omega
  refine ⟨z,z5,hz,?_,?_⟩
  · rw [phs_succ,phs_succ,hz,context_seven e h,← k_P,hz,h.2.2]; rfl
  · by_contra g
    have g : k (z-1) = true := by simpa using g
    have p := P_succ (z-1)
    rw [show z-1+1 = z by omega,g,hz] at p
    simp only [val,ite_true] at p
    have := (next_double (z-1)).mp g
    rw [show P (z-1) = y by omega,h.1,h.2.1] at this
    simp at this

lemma odd_of (e : phs (n+1) z = phs (n+1) 5) : z.bodd = true := by
  rw [phs_succ,phs_succ] at e
  exact (List.cons.inj e).1

lemma tail_of (e : phs (n+1) z = phs (n+1) 5) : phs n (P z) = phs n 7 := by
  rw [phs_succ,phs_succ] at e
  exact (List.cons.inj e).2

lemma around (hz : 5 < z) (o : z.bodd = true) : k (P z) = true ∧ k (P z-1) = false := by
  refine ⟨by rw [k_P,o],?_⟩
  have := last_letter (z-1)
  rw [show z-1+1 = z by omega] at this
  rw [this]
  have q : (z-1+1).bodd = z.bodd := by rw [Nat.sub_add_cancel (by omega)]
  rw [Nat.bodd_succ,o] at q
  simpa using q

theorem hit_context (hz : 5 < z) (e : phs (n+1) z = phs (n+1) 5) (g : k (z-1) = false) :
    5 < P z-2 ∧ phs n (P z-2) = phs n 5 ∧ Context (P z-2) := by
  have hP := P_mono (show 6 ≤ z by omega)
  rw [show P 6 = 9 by decide] at hP
  have o := odd_of e
  obtain ⟨l0,l1⟩ := around hz o
  have p := P_succ (z-1)
  rw [show z-1+1 = z by omega,g] at p
  simp only [val,Bool.false_eq_true,ite_false] at p
  have l2 : k (P z-2) = true := by
    have a1 := last_letter (z-2)
    rw [show z-2+1 = z-1 by omega] at a1
    rw [show P z-2 = P (z-1)-1 by omega,a1]
    have q : (z-2+1+1).bodd = z.bodd := by rw [show z-2+1+1 = z by omega]
    rw [Nat.bodd_succ,Nat.bodd_succ,o] at q
    simpa using q
  have q := (at_cut.mpr (tail_of e)).left (by omega) (by omega) le_rfl
    (by rw [l1]; decide)
  have q := q.left (by omega) (by omega) (by omega)
    (by rw [show P z-1-1 = P z-2 by omega,l2]; decide)
  exact ⟨by omega,q.bits,l2,by rw [show P z-2+1 = P z-1 by omega,l1],
    by rw [show P z-2+2 = P z by omega,l0]⟩

/-- The solutions with a letter 1 at their last site correspond to the cuts with 212 after them. -/
theorem solutions (n : ℕ) : Set.BijOn (fun z => P z-2)
    {z | 5 < z ∧ phs (n+1) z = phs (n+1) 5 ∧ k (z-1) = false}
    {y | 5 < y ∧ phs n y = phs n 5 ∧ Context y} := by
  refine ⟨fun z h => hit_context h.1 h.2.1 h.2.2,fun a ha b hb e => ?_,fun y h => ?_⟩
  · have h1 := le_P a
    have h2 := le_P b
    have := ha.1
    have := hb.1
    exact P_strictMono.injective (by dsimp only at e; omega)
  · obtain ⟨z,h1,h2,h3,h4⟩ := context_hit h.1 h.2.1 h.2.2
    exact ⟨z,⟨h1,h3,h4⟩,by dsimp only; omega⟩

/-- If the last site of a solution has letter 2, the boundary at P(z) reads 11|2. -/
theorem double_side (hz : 5 < z) (e : phs (n+1) z = phs (n+1) 5) (g : k (z-1) = true) :
    k (P z-2) = false ∧ k (P z-1) = false ∧ k (P z) = true := by
  obtain ⟨l0,l1⟩ := around hz (odd_of e)
  have p := P_succ (z-1)
  rw [show z-1+1 = z by omega,g] at p
  simp only [val,ite_true] at p
  have := (next_double (z-1)).mp g
  rw [show P (z-1)+1 = P z-1 by omega,show P (z-1) = P z-2 by omega,l1] at this
  exact ⟨this.symm,l1,l0⟩

/-- After 21 the change at y+1 decodes to a cut with the bits of cut 4. Its next letter is 1 after 212
and 2 after 211. -/
theorem second_change (e : phs n y = phs n 5) (h1 : k y = true) (h2 : k (y+1) = false) :
    ∃ w, P w = y+1 ∧ phs (n+1) w = phs (n+1) 4 ∧ (k w = true ↔ k (y+2) = false) ∧
      (k (y+2) = true → P (w+1) = y+2) := by
  obtain ⟨w,hw⟩ := change_cut (z := y) (by rw [h1,h2]; simp)
  have b := ((cross_two e h1 h2).sub (x := 6) (z := 6) (by omega) le_rfl (by omega)).bits
  have t : k w = true ↔ k (y+2) = false := by rw [next_double w,hw,h2]
  refine ⟨w,hw,?_,t,fun g => ?_⟩
  · rw [phs_succ,phs_succ,hw,← k_P,hw,h2]
    exact congrArg (false :: ·) b
  · have : k w = false := by
      by_contra f
      have := t.mp (by simpa using f)
      rw [g] at this; simp at this
    rw [P_succ,hw,this]; rfl

/-- After 22 the letter before y is 1 and the change there decodes to a cut with the bits of cut 3 and
next letter 2. -/
theorem double_change (hy : 5 < y) (e : phs n y = phs n 5) (h1 : k y = true)
    (h2 : k (y+1) = true) : k (y-1) = false ∧
    ∃ w, P w = y ∧ phs (n+1) w = phs (n+1) 3 ∧ k w = true := by
  have k0 : k (y-1) = false := by
    have := no_222 (y-1)
    rw [show y-1+1 = y by omega,show y-1+2 = y+1 by omega,h1,h2] at this
    simpa using this
  obtain ⟨w,hw⟩ := change_cut (z := y-1) (by rw [show y-1+1 = y by omega,k0,h1]; simp)
  rw [show y-1+1 = y by omega] at hw
  refine ⟨k0,w,hw,?_,(next_double w).mpr (by rw [hw,h1,h2])⟩
  rw [phs_succ,phs_succ,hw,← k_P,hw,h1,e]; rfl

/-! ### Nearby solutions -/

lemma walk (r y d : ℕ) : Bf ((List.range d).map fun i => k (y+i)) (phs r y) = phs r (y+d) := by
  rw [← SQ.seg_eq_map]; exact Bf_seg r (Nat.le_add_right y d)

lemma two_letters : ∀ a b : Bool, Bf [a,b] (phs 3 5) = phs 3 7 → a = true ∧ b = false := by
  decide +kernel

/-- A hit at exactly y+2 cannot avoid 212. -/
theorem exact_context (hn : 3 ≤ n) (e : phs n y = phs n 5) (f : phs (n+1) z = phs (n+1) 5)
    (hz : P z = y+2) : Context y := by
  have w := walk 3 y 2
  rw [truncBits hn e,← hz,truncBits hn (tail_of f)] at w
  obtain ⟨h1,h2⟩ := two_letters (k y) (k (y+1)) w
  exact ⟨h1,h2,by rw [← hz,k_P,odd_of f]⟩

lemma tests1 : (phs 5 5 ≠ phs 5 7) ∧ (∀ a, Bf [a] (phs 5 5) ≠ phs 5 7) ∧
    (∀ a b c, Bf [a,b,c] (phs 5 5) ≠ phs 5 7) ∧ (∀ a b c d, (a = true ∨ b = true ∨ c = true) →
      Bf [a,b,c,d] (phs 5 5) ≠ phs 5 7) ∧
    (∀ a, Bf [a] (phs 5 7) ≠ phs 5 5) ∧ (∀ a b, Bf [a,b] (phs 5 7) ≠ phs 5 5) ∧
    (∀ a b c, Bf [a,b,c] (phs 5 7) ≠ phs 5 5) ∧
    ∀ a b c d, Bf [a,b,c,d] (phs 5 7) ≠ phs 5 5 := by decide +kernel

/-- One step: a solution with |P(z)-y| at most 4 has P(z)=y+2, and 212 follows y. -/
theorem one_step (hn : 5 ≤ n) (e : phs n y = phs n 5) (f : phs (n+1) z = phs (n+1) 5)
    (l1 : P z ≤ y+4) (l2 : y ≤ P z+4) : P z = y+2 ∧ Context y := by
  obtain ⟨t0,t1,t3,t4,s1,s2,s3,s4⟩ := tests1
  have ey := truncBits hn e
  have ez := truncBits hn (tail_of f)
  suffices h : P z = y+2 from ⟨h,exact_context (by omega) e f h⟩
  generalize P z = p at *
  have fw : ∀ d, p = y+d → Bf ((List.range d).map fun i => k (y+i)) (phs 5 5) = phs 5 7 := by
    intro d hd
    rw [← ey,← ez,hd]; exact walk 5 y d
  have bw : ∀ d, y = p+d → Bf ((List.range d).map fun i => k (p+i)) (phs 5 7) = phs 5 5 := by
    intro d hd
    rw [← ey,← ez,hd]; exact walk 5 p d
  by_contra no
  rcases (show p = y ∨ p = y+1 ∨ p = y+3 ∨ p = y+4 ∨ y = p+1 ∨ y = p+2 ∨ y = p+3 ∨ y = p+4 by omega)
    with h | h | h | h | h | h | h | h
  · exact t0 (by rw [← ey,← ez,h])
  · exact t1 _ (fw 1 h)
  · exact t3 _ _ _ (fw 3 h)
  · exact t4 _ _ _ _ (no_111 y) (fw 4 h)
  · exact s1 _ (bw 1 h)
  · exact s2 _ _ (bw 2 h)
  · exact s3 _ _ _ (bw 3 h)
  · exact s4 _ _ _ _ (bw 4 h)

lemma tests2 : phs 4 9 ≠ phs 4 5 ∧ phs 4 11 ≠ phs 4 5 ∧ phs 4 13 ≠ phs 4 5 ∧
    (∀ a, Bf [a] (phs 4 5) ≠ phs 4 8) ∧ (∀ a b, Bf [a,b] (phs 4 13) ≠ phs 4 5) ∧
    ∀ a b c, Bf [a,b,c] (phs 4 5) = phs 4 8 → a = true ∧ b = false ∧ c = true := by
  decide +kernel

/-- Two steps: a solution with |P(P(z))-y| at most 5 has P(P(z))=y+5, and 212 follows y. -/
theorem two_step (hn : 5 ≤ n) (hz : 5 < z) (e : phs n y = phs n 5)
    (f : phs (n+1) z = phs (n+1) 5) (l1 : P (P z) ≤ y+5) (l2 : y ≤ P (P z)+5) :
    P (P z) = y+5 ∧ Context y := by
  obtain ⟨t9,t11,t13,t1,t2,t3⟩ := tests2
  have ey := truncBits (show 4 ≤ n by omega) e
  have q := pads_at (r := 4) (show 3 ≤ 5 by omega) (show 3 ≤ z by omega) le_rfl 2
    (at_cut.mpr (truncBits (show 4+2 ≤ n+1 by omega) f))
  have hP := le_P z
  have hPP := P_mono (show 6 ≤ P z by omega)
  rw [show P 6 = 9 by decide] at hPP
  have c : left^[2] z = P (P z)-2 := by
    change P (P z-1)-1 = _
    have p := P_succ (P z-1)
    rw [show P z-1+1 = P z by omega,(around hz (odd_of f)).2] at p
    simp only [val,Bool.false_eq_true,ite_false] at p
    omega
  rw [c,show left^[2] 5 = 8 by decide,show right^[2] 5 = 13 by decide] at q
  generalize P (P z) = p at *
  have b (s : ℕ) (h1 : 8 ≤ s) (h2 : s ≤ 13) : phs 4 (p-2+(s-8)) = phs 4 s :=
    (q.sub h1 le_rfl h2).bits
  have b8 := b 8 (by omega) (by omega)
  have b9 := b 9 (by omega) (by omega)
  have b10 := b 10 (by omega) (by omega)
  have b11 := b 11 (by omega) (by omega)
  have b13 := b 13 (by omega) (by omega)
  have yo : y.bodd = true := by
    rw [phs_succ,phs_succ] at ey; exact (List.cons.inj ey).1
  have po : (p-2+(10-8)).bodd = false := by
    rw [phs_succ,phs_succ] at b10; exact (List.cons.inj b10).1
  have y1 := Nat.mod_two_of_bodd y
  have p1 := Nat.mod_two_of_bodd (p-2+(10-8))
  rw [yo] at y1
  rw [po] at p1
  simp only [Bool.toNat_true,Bool.toNat_false] at y1 p1
  rcases (show y+1 = p ∨ y = p+1 ∨ y+3 = p ∨ y = p+3 ∨ y+5 = p ∨ y = p+5 by omega)
    with h | h | h | h | h | h
  · exact (t9 (by rw [← ey,← b9]; congr 1; omega)).elim
  · exact (t11 (by rw [← ey,← b11]; congr 1; omega)).elim
  · refine (t1 (k y) ?_).elim
    rw [← ey,← b8,show p-2+(8-8) = y+1 by omega]; exact walk 4 y 1
  · exact (t13 (by rw [← ey,← b13]; congr 1; omega)).elim
  · refine ⟨h.symm,t3 (k y) (k (y+1)) (k (y+2)) ?_⟩
    rw [← ey,← b8,show p-2+(8-8) = y+3 by omega]; exact walk 4 y 3
  · refine (t2 (k (p+3)) (k (p+3+1)) ?_).elim
    rw [← ey,← b13,show p-2+(13-8) = p+3 by omega,show y = p+3+2 by omega]; exact walk 4 (p+3) 2

#print axioms Last.hit
#print axioms Crossing.no_hit
#print axioms Last.no_hit
#print axioms solutions
#print axioms second_change
#print axioms double_change
#print axioms one_step
#print axioms two_step
#print axioms tail_five
end Kol.Cross
