import DescShare
import GapChain
import Mathlib.Analysis.MeanInequalities

/-! descendant-shares: in a persistent gap of four bad sites the even 2 carries an atom, and its two
neighbours lose all relative weight, summably. -/
namespace Kol.Desc
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Filter Topology
variable {i j m n s s₀ t x y M : ℕ} {C : ℝ} {ω a : ℕ → ℕ} {c : ℕ → ℕ → ℝ}

/-- An infinite chain of gaps `(a s, a s+4]` of four bad sites, one at each level from `s₀` on.
The words are X or Y, with the prescribed first colour, at every second level. -/
structure Chain (s₀ : ℕ) (a : ℕ → ℕ) : Prop where
  next : ∀ s ≥ s₀, a (s+1) = right (a s) ∧ a (s+1)+4 = left (a s+4)
  bad : ∀ s ≥ s₀, ∀ i < 4, ¬ Supply (a s+i) (a s+i+1)
  good : ∀ L, ∃ S, ∀ s ≥ S, ∀ x, (x < a s ∧ a s ≤ x+L) ∨ (a s+4 ≤ x ∧ x < a s+4+L) →
    Supply x (x+1)
  word : ∀ j, (seg (a (s₀+2*j)) (a (s₀+2*j)+4) = Gap.X ∧ a (s₀+2*j)%2 = 0) ∨
    (seg (a (s₀+2*j)) (a (s₀+2*j)+4) = Gap.Y ∧ a (s₀+2*j)%2 = 1)
  idx : Kol.u s₀ ≤ a s₀+1+a s₀%2 ∧ a s₀+1+a s₀%2 < Kol.u (s₀+1)

/-- The cut before the even 2 of a gap that starts at the cut `a`. -/
def cen (a : ℕ) : ℕ := a+1+a%2

lemma letters {a : ℕ} {p q r z : Bool} (h : seg a (a+4) = [p,q,r,z]) :
    k a = p ∧ k (a+1) = q ∧ k (a+2) = r ∧ k (a+3) = z := by
  have h0 := RO.seg_get a 4 0 (by omega)
  have h1 := RO.seg_get a 4 1 (by omega)
  have h2 := RO.seg_get a 4 2 (by omega)
  have h3 := RO.seg_get a 4 3 (by omega)
  rw [h] at h0 h1 h2 h3
  exact ⟨(Option.some.inj h0).symm,(Option.some.inj h1).symm,(Option.some.inj h2).symm,
    (Option.some.inj h3).symm⟩

lemma bodd_even {n : ℕ} (h : n%2 = 0) : n.bodd = false := by
  have := Nat.mod_two_of_bodd n
  cases e : n.bodd
  · rfl
  · rw [e,h] at this; exact absurd this (by decide)
lemma bodd_odd {n : ℕ} (h : n%2 = 1) : n.bodd = true := by
  have := Nat.mod_two_of_bodd n
  cases e : n.bodd
  · rw [e,h] at this; exact absurd this (by decide)
  · rfl
lemma P_two' (h : k x = true) : P (x+1) = P x+2 := by rw [P_succ,h]; rfl
lemma P_one' (h : k x = false) : P (x+1) = P x+1 := by rw [P_succ,h]; rfl

namespace Chain
variable (h : Chain s₀ a)
include h

lemma step_word (hs : s₀ ≤ s) :
    seg (a (s+1)) (a (s+1)+4) = Gap.step (a s).bodd (seg (a s) (a s+4)) := by
  obtain ⟨p,q⟩ := h.next s hs
  rw [q,p]
  exact gap_step (by omega)

/-- Between two visits to X or Y the word is U. -/
lemma mid (j : ℕ) : seg (a (s₀+2*j+1)) (a (s₀+2*j+1)+4) = Gap.D := by
  rw [h.step_word (by omega)]
  rcases h.word j with ⟨w,e⟩ | ⟨w,e⟩
  · rw [w,bodd_even e]; decide
  · rw [w,bodd_odd e]; decide

/-- The even 2 is the only even site with letter 2 in its gap. -/
theorem unique_even (hs : s₀ ≤ s) (hi : i < 4) :
    (k (a s+i) = true ∧ (a s+i+1)%2 = 0) ↔ a s+i = cen (a s) := by
  have key : (k (a s) = true ∧ k (a s+1) = true ∧ k (a s+2) = false ∧ k (a s+3) = false ∧
        a s%2 = 0) ∨
      (k (a s) = false ∧ k (a s+1) = false ∧ k (a s+2) = true ∧ k (a s+3) = true ∧ a s%2 = 1) ∨
      (k (a s) = false ∧ k (a s+1) = true ∧ k (a s+2) = true ∧ k (a s+3) = false) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨j,rfl | rfl⟩ : ∃ j, d = 2*j ∨ d = 2*j+1 := ⟨d/2,by omega⟩
    · rcases h.word j with ⟨w,e⟩ | ⟨w,e⟩
      · obtain ⟨p,q,r,z⟩ := letters w; exact .inl ⟨p,q,r,z,e⟩
      · obtain ⟨p,q,r,z⟩ := letters w; exact .inr (.inl ⟨p,q,r,z,e⟩)
    · exact .inr (.inr (letters (h.mid j)))
  unfold cen
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    rcases key with ⟨p,q,r,z,e⟩ | ⟨p,q,r,z,e⟩ | ⟨p,q,r,z⟩ <;>
      simp only [Nat.add_zero,p,q,r,z,true_and,Bool.false_eq_true,false_and,false_iff] <;> omega

lemma cen_two (hs : s₀ ≤ s) : k (cen (a s)) = true := by
  have e : a s+(1+a s%2) = cen (a s) := by unfold cen; omega
  rw [← e]
  exact ((h.unique_even hs (i := 1+a s%2) (by omega)).mpr e).1

/-- The address at a visit to X or Y: the four grandchildren of the even 2 are the whole gap two
levels later, and the two steps select opposite children. -/
lemma pair (j : ℕ) :
    P (P (cen (a (s₀+2*j)))) = a (s₀+2*j+2) ∧
    P (P (cen (a (s₀+2*j))+1)) = a (s₀+2*j+2)+4 ∧
    ((cen (a (s₀+2*j+1)) = P (cen (a (s₀+2*j))) ∧
        cen (a (s₀+2*j+2)) = P (cen (a (s₀+2*j+1)))+1) ∨
      (cen (a (s₀+2*j+1)) = P (cen (a (s₀+2*j)))+1 ∧
        cen (a (s₀+2*j+2)) = P (cen (a (s₀+2*j+1))))) := by
  have two := h.cen_two (s := s₀+2*j) (by omega)
  have n1 := (h.next (s₀+2*j) (by omega)).1
  have n2 : a (s₀+2*j+2) = right (a (s₀+2*j+1)) := (h.next (s₀+2*j+1) (by omega)).1
  obtain ⟨p,q,r,-⟩ := letters (h.mid j)
  have e1 : P (cen (a (s₀+2*j))) = a (s₀+2*j+1)+1 := by
    unfold right at n1
    unfold cen
    rcases h.word j with ⟨w,e⟩ | ⟨w,e⟩
    · have := P_two' (letters w).1
      rw [e,Nat.add_zero]; omega
    · have := P_one' (letters w).1
      have := P_one' (letters w).2.1
      rw [e]; omega
  have g0 := P_one' p
  have g1 : P (a (s₀+2*j+1)+2) = P (a (s₀+2*j+1)+1)+2 := P_two' q
  have g2 : P (a (s₀+2*j+1)+3) = P (a (s₀+2*j+1)+2)+2 := P_two' r
  have e2 := P_two' two
  unfold right at n2
  have par : a (s₀+2*j+2)%2 = a (s₀+2*j+1)%2 := by
    have w := h.step_word (s := s₀+2*j+1) (by omega)
    rw [h.mid j] at w
    have w' := h.word (j+1)
    rw [show s₀+2*(j+1) = s₀+2*j+1+1 by ring,w] at w'
    change a (s₀+2*j+1+1)%2 = _
    rcases Nat.mod_two_eq_zero_or_one (a (s₀+2*j+1)) with z | z
    · rw [bodd_even z] at w'
      rw [z]
      rcases w' with ⟨_,e⟩ | ⟨e,_⟩
      · exact e
      · exact absurd e (by decide)
    · rw [bodd_odd z] at w'
      rw [z]
      rcases w' with ⟨e,_⟩ | ⟨_,e⟩
      · exact absurd e (by decide)
      · exact e
  refine ⟨by rw [e1]; omega,by
    rw [e2,e1]; change P (a (s₀+2*j+1)+3) = _; omega,?_⟩
  rcases Nat.mod_two_eq_zero_or_one (a (s₀+2*j+1)) with z | z
  · refine .inl ⟨by rw [e1]; unfold cen; omega,?_⟩
    rw [show cen (a (s₀+2*j+1)) = a (s₀+2*j+1)+1 by unfold cen; omega]
    unfold cen; omega
  · refine .inr ⟨by rw [e1]; unfold cen; omega,?_⟩
    rw [show cen (a (s₀+2*j+1)) = a (s₀+2*j+1)+2 by unfold cen; omega]
    unfold cen; omega

/-- The even 2s form a path. -/
lemma child (hs : s₀ ≤ s) : P (cen (a s)) ≤ cen (a (s+1)) ∧ cen (a (s+1)) < P (cen (a s)+1) := by
  have two := P_two' (h.cen_two hs)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨j,rfl | rfl⟩ : ∃ j, d = 2*j ∨ d = 2*j+1 := ⟨d/2,by omega⟩
  · obtain ⟨-,-,⟨p,-⟩ | ⟨p,-⟩⟩ := h.pair j <;> omega
  · rw [← Nat.add_assoc] at two ⊢
    change _ ≤ cen (a (s₀+2*j+2)) ∧ cen (a (s₀+2*j+2)) < _
    obtain ⟨-,-,⟨-,p⟩ | ⟨-,p⟩⟩ := h.pair j <;> omega

/-- `v_{s+1} = 2⌊P(v_s)/2⌋` for the sites `v_s = cen (a s)+1`. -/
theorem even_child (hs : s₀ ≤ s) : cen (a (s+1))+1 = 2*(P (cen (a s)+1)/2) := by
  have := h.child hs
  have := P_two' (h.cen_two hs)
  have : cen (a (s+1))%2 = 1 := by unfold cen; omega
  omega

/-- The even 2 of level `s` lies in the row `I_s`. -/
lemma row (hs : s₀ ≤ s) : Kol.u s ≤ cen (a s) ∧ cen (a s) < Kol.u (s+1) := by
  induction s, hs using Nat.le_induction with
  | base => exact h.idx
  | succ s hs ih =>
    obtain ⟨p,q⟩ := h.child hs
    have e (i : ℕ) : P (Kol.u i) = Kol.u (i+1) := by
      have := row_iter i 1; rwa [Function.iterate_one] at this
    exact ⟨by rw [← e]; exact (P_mono ih.1).trans p,by rw [← e]; exact q.trans_le (P_mono ih.2)⟩

/-- The parent of a site of a later gap lies in the preceding gap. -/
lemma parent (hω : Path 2 ω) (hs : s₀ ≤ s)
    (g : a (s+1) ≤ ω (s+1) ∧ ω (s+1) < a (s+1)+4) : a s ≤ ω s ∧ ω s < a s+4 := by
  obtain ⟨p,q⟩ := h.next s hs
  obtain ⟨-,l,r⟩ := hω s
  unfold right at p
  unfold left at q
  constructor
  · have := RO.P_lt_iff.mp (show P (a s) < P (ω s+1) by omega)
    omega
  · exact RO.P_lt_iff.mp (show P (ω s) < P (a s+4) by omega)

/-- **No other path stays in the chain.** -/
theorem unique_path (hω : Path 2 ω) {S : ℕ}
    (g : ∀ N, ∃ s ≥ N, a s ≤ ω s ∧ ω s < a s+4) (hS : s₀ ≤ S) : ω S = cen (a S) := by
  have all (s : ℕ) (hs : s₀ ≤ s) : a s ≤ ω s ∧ ω s < a s+4 := by
    obtain ⟨r,hr,b⟩ := g s
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
    clear hr
    induction d with
    | zero => exact b
    | succ d ih => exact ih (h.parent hω (by omega) b)
  have ev (j : ℕ) : ω (s₀+2*j) = cen (a (s₀+2*j)) := by
    obtain ⟨p,q,-⟩ := h.pair j
    obtain ⟨l,r⟩ := all (s₀+2*j+2) (by omega)
    obtain ⟨-,l1,r1⟩ := hω (s₀+2*j)
    obtain ⟨-,l2,r2⟩ := hω (s₀+2*j+1)
    have x1 := RO.P_lt_iff.mp (show P (P (cen (a (s₀+2*j)))) < P (ω (s₀+2*j+1)+1) by
      change _ ≤ ω (s₀+2*j+1+1) at l; omega)
    have x2 := RO.P_lt_iff.mp (show P (ω (s₀+2*j+1)) < P (P (cen (a (s₀+2*j))+1)) by
      change ω (s₀+2*j+1+1) < _ at r; omega)
    have y1 := RO.P_lt_iff.mp (show P (cen (a (s₀+2*j))) < P (ω (s₀+2*j)+1) by omega)
    have y2 := RO.P_lt_iff.mp (show P (ω (s₀+2*j)) < P (cen (a (s₀+2*j))+1) by omega)
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hS
  obtain ⟨j,rfl | rfl⟩ : ∃ j, d = 2*j ∨ d = 2*j+1 := ⟨d/2,by omega⟩
  · exact ev j
  · have e := ev (j+1)
    obtain ⟨-,l,r⟩ := hω (s₀+(2*j+1))
    obtain ⟨l',r'⟩ := h.child (s := s₀+(2*j+1)) (by omega)
    rw [show s₀+2*(j+1) = s₀+(2*j+1)+1 by ring] at e
    rw [e] at l r
    have := RO.P_lt_iff.mp (l.trans_lt r')
    have := RO.P_lt_iff.mp (l'.trans_lt r)
    omega

end Chain

/-! ### The atom on the even 2 -/

/-- A child has at most the share of its parent. -/
lemma Prof.child {T : ℕ → ℕ} {e : ℕ} (h : Prof T e c) (hx : x < Kol.u (s+e)) (l : P x ≤ y)
    (r : y < P (x+1)) : share c (s+1) y ≤ share c s x := by
  have := h.next hx.le
  have := h.next (s := s) (x := x+1) hx
  have q := cut_le (s := s) (x := x+1) hx
  have := h.mono (s := s+1) l (by omega)
  have := h.mono (s := s+1) (x := y+1) r q
  unfold share
  linarith

/-- The limiting share of the even 2 at level `s`. -/
noncomputable def α (c : ℕ → ℕ → ℝ) (a : ℕ → ℕ) (s : ℕ) : ℝ := share c s (cen (a s))

/-- The limit of the ratio of the note. -/
noncomputable def Rl (c : ℕ → ℕ → ℝ) (a : ℕ → ℕ) (s : ℕ) : ℝ :=
  (share c s (cen (a s)-1)+share c s (cen (a s)+1))/α c a s

/-- The number of descendants of the site `x+1` after `t` generations. -/
noncomputable def W (t x : ℕ) : ℝ := (P^[t] (x+1):ℝ)-P^[t] x

/-- `[W_t(v-1)+W_t(v+1)]/W_t(v)`, for the site `v = x+1`. -/
noncomputable def Rt (t x : ℕ) : ℝ := (W t (x-1)+W t (x+1))/W t x

lemma iter_strict (t : ℕ) : StrictMono P^[t] := by
  induction t with
  | zero => exact strictMono_id
  | succ t ih =>
    rw [Function.iterate_succ']
    exact (strictMono_nat_of_lt_succ P_lt_succ).comp ih

lemma W_pos (t x : ℕ) : 0 < W t x :=
  sub_pos.mpr (by exact_mod_cast iter_strict t (Nat.lt_succ_self x))

lemma Rt_pos (t x : ℕ) : 0 < Rt t x := div_pos (add_pos (W_pos _ _) (W_pos _ _)) (W_pos _ _)

section
variable {n : ℕ → ℕ} (h : Profile C M n c) (hM : 2*C+2 < M) (g : Chain s₀ a)
include h g

omit h in
lemma cen_lt (hs : s₀ ≤ s) : cen (a s)+3 ≤ Kol.u (s+2) := by
  have l := (g.row hs).2
  have d := row_iter (s+1) 1
  rw [Function.iterate_one] at d
  change _ ≤ Kol.u (s+1+1)
  rw [← d]
  have b := u_ge (s+1)
  have e := P_extra (Kol.u (s+1))
  generalize Kol.u (s+1) = q at *
  have two : q+2 ≤ P q := by
    by_cases z : 6 ≤ q
    · omega
    · have : 3 ≤ q := by omega
      interval_cases q <;> decide +kernel
  omega

include hM in
/-- **The even 2 carries an atom of mass at least `δ/7`.** -/
theorem atom_even (hs : s₀ ≤ s) : δ M/7 ≤ α c a s := by
  classical
  obtain ⟨Ω,hΩ,S,bl,cov⟩ := bad_paths h hM
  obtain ⟨S',good⟩ := g.good 4
  have near (r : ℕ) (hr : r ≥ s₀+S+S') : ∃ ω ∈ Ω, a r ≤ ω r ∧ ω r < a r+4 := by
    obtain ⟨l,u⟩ := g.row (s := r) (by omega)
    have b := g.bad r (by omega) (1+a r%2) (by omega)
    rw [show a r+(1+a r%2) = cen (a r) by unfold cen; omega] at b
    obtain ⟨ω,hω,p,q⟩ := cov r (by omega) _ l u b
    have bb := bl ω hω r (by omega)
    refine ⟨ω,hω,?_,?_⟩
    · by_contra! z
      exact bb (good r (by omega) _ (.inl ⟨z,by unfold cen at p; omega⟩))
    · by_contra! z
      exact bb (good r (by omega) _ (.inr ⟨z,by unfold cen at q; omega⟩))
  have : ∃ ω ∈ Ω, ∀ N, ∃ r ≥ N, a r ≤ ω r ∧ ω r < a r+4 := by
    by_contra! z
    have ex (ω : ℕ → ℕ) : ∃ N, ω ∈ Ω → ∀ r ≥ N, a r ≤ ω r → a r+4 ≤ ω r := by
      by_cases hω : ω ∈ Ω
      · obtain ⟨N,hN⟩ := z ω hω; exact ⟨N,fun _ => hN⟩
      · exact ⟨0,fun y => absurd y hω⟩
    choose N hN using ex
    obtain ⟨ω,hω,p,q⟩ := near (Ω.sup N+(s₀+S+S')) (by omega)
    have := hN ω hω _ ((Finset.le_sup (f := N) hω).trans (Nat.le_add_right _ _)) p
    omega
  obtain ⟨ω,hω,v⟩ := this
  obtain ⟨p,q⟩ := hΩ ω hω
  have e := g.unique_path p v hs
  unfold α
  rw [← e]
  exact q.trans (mass_le p h.prof s)

lemma α_step (hs : s₀ ≤ s) : α c a (s+1) ≤ α c a s := by
  obtain ⟨p,q⟩ := g.child hs
  exact h.prof.child (by have := cen_lt g hs; omega) p q

/-- The unselected child of `v_s` has share `α_s-α_{s+1}`. -/
theorem sibling (hs : s₀ ≤ s) :
    share c (s+1) (2*P (cen (a s))+1-cen (a (s+1))) = α c a s-α c a (s+1) := by
  have b := cen_lt g hs
  obtain ⟨p,q⟩ := g.child hs
  have two := P_two' (g.cen_two hs)
  have e0 := h.prof.next (s := s) (x := cen (a s)) (by omega)
  have e1 := h.prof.next (s := s) (x := cen (a s)+1) (by omega)
  rw [two] at e1
  unfold α share
  obtain z | z : cen (a (s+1)) = P (cen (a s)) ∨ cen (a (s+1)) = P (cen (a s))+1 := by omega
  · rw [z,show 2*P (cen (a s))+1-P (cen (a s)) = P (cen (a s))+1 by omega,← e0,← e1]
    ring
  · rw [z,show 2*P (cen (a s))+1-(P (cen (a s))+1) = P (cen (a s)) by omega,← e0,← e1]
    ring

/-- The share lost to the unselected siblings is summable over all levels. -/
theorem sibling_summable : Summable fun i =>
    share c (s₀+i+1) (2*P (cen (a (s₀+i)))+1-cen (a (s₀+i+1))) := by
  have e (i : ℕ) := sibling h g (s := s₀+i) (by omega)
  simp only [e]
  refine summable_of_sum_range_le (c := α c a s₀)
    (fun i => sub_nonneg.mpr (α_step h g (by omega))) fun N => ?_
  have t := Finset.sum_range_sub' (fun i => α c a (s₀+i)) N
  simp only [← Nat.add_assoc,Nat.add_zero] at t
  rw [t]
  have := h.prof.share_nonneg (s := s₀+N) (x := cen (a (s₀+N)))
    (by have := cen_lt g (s := s₀+N) (by omega); omega)
  unfold α at this ⊢
  linarith

lemma Rl_nonneg (hs : s₀ ≤ s) : 0 ≤ Rl c a s := by
  have b := cen_lt g hs
  exact div_nonneg (add_nonneg (h.prof.share_nonneg (by omega)) (h.prof.share_nonneg (by omega)))
    (h.prof.share_nonneg (by omega))

include hM in
/-- The actual ratios converge to `Rl` along the terminal levels. -/
theorem ratio_lim (hs : s₀ ≤ s) :
    Tendsto (fun j => Rt (Tn M (n j)-s) (cen (a s))) atTop (𝓝 (Rl c a s)) := by
  have b := cen_lt g hs
  have pos : 0 < α c a s :=
    lt_of_lt_of_le (by have := δ_pos M; positivity) (atom_even h hM g hs)
  refine (((h.prof.share_lim (s := s) (x := cen (a s)-1) (by omega)).add
    (h.prof.share_lim (s := s) (x := cen (a s)+1) (by omega))).div
    (h.prof.share_lim (s := s) (x := cen (a s)) (by omega)) pos.ne').congr fun j => ?_
  change (W _ _/_+W _ _/_)/(W _ _/_) = _
  rw [← add_div,div_div_div_cancel_right₀ (u_pos _).ne']
  rfl

include hM in
/-- `lim R_s ≤ (α_{s-2}-α_s)/η` at a visit to X or Y. -/
theorem ratio_le (j : ℕ) : Rl c a (s₀+2*j+2) ≤
    (α c a (s₀+2*j)-α c a (s₀+2*j+2))/(δ M/7) := by
  have b0 := cen_lt g (s := s₀+2*j) (by omega)
  have b1 := cut_le (e := 2) (s := s₀+2*j) (x := cen (a (s₀+2*j))+1) (by omega)
  have b2 : P (P (cen (a (s₀+2*j))+1)) ≤ Kol.u (s₀+2*j+2+2) := cut_le b1
  obtain ⟨p,q,-⟩ := g.pair j
  have e0 := h.prof.next (s := s₀+2*j) (x := cen (a (s₀+2*j))) (by omega)
  have e1 := h.prof.next (s := s₀+2*j) (x := cen (a (s₀+2*j))+1) (by omega)
  have f0 := h.prof.next (s := s₀+2*j+1) (x := P (cen (a (s₀+2*j))))
    ((P_mono (Nat.le_succ _)).trans b1)
  have f1 := h.prof.next b1
  rw [p,e0] at f0
  rw [q,e1] at f1
  rw [q] at b2
  change c (s₀+2*j+2) _ = _ at f0 f1
  have m0 := h.prof.mono (s := s₀+2*j+2) (x := a (s₀+2*j+2)) (y := cen (a (s₀+2*j+2))-1)
    (by unfold cen; omega) (by unfold cen; omega)
  have m1 := h.prof.mono (s := s₀+2*j+2) (x := cen (a (s₀+2*j+2))+2) (y := a (s₀+2*j+2)+4)
    (by unfold cen; omega) b2
  have at2 := atom_even h hM g (s := s₀+2*j+2) (by omega)
  have η0 : 0 < δ M/7 := by have := δ_pos M; positivity
  have num : share c (s₀+2*j+2) (cen (a (s₀+2*j+2))-1)+
      share c (s₀+2*j+2) (cen (a (s₀+2*j+2))+1) ≤ α c a (s₀+2*j)-α c a (s₀+2*j+2) := by
    unfold α share
    rw [show cen (a (s₀+2*j+2))-1+1 = cen (a (s₀+2*j+2)) by unfold cen; omega,
      Nat.add_assoc _ 1 1]
    linarith
  have nn := α_step h g (s := s₀+2*j) (by omega)
  have nn' := α_step h g (s := s₀+2*j+1) (by omega)
  exact div_le_div₀ (by change α c a (s₀+2*j+2) ≤ _ at nn'; linarith) num η0 at2

include hM in
/-- **The limiting ratios are summable over the visits to X or Y.** -/
theorem ratio_summable : Summable fun j => Rl c a (s₀+2*j) := by
  have η0 : 0 < δ M/7 := by have := δ_pos M; positivity
  refine (summable_nat_add_iff 1).mp ?_
  refine summable_of_sum_range_le (c := α c a s₀/(δ M/7))
    (fun j => Rl_nonneg h g (by omega)) fun N => ?_
  refine (Finset.sum_le_sum fun j _ => ratio_le h hM g j).trans ?_
  rw [← Finset.sum_div]
  have t := Finset.sum_range_sub' (fun j => α c a (s₀+2*j)) N
  have e : ∑ j ∈ Finset.range N, (α c a (s₀+2*j)-α c a (s₀+2*j+2)) =
      α c a s₀-α c a (s₀+2*N) := t
  rw [e]
  have := h.prof.share_nonneg (s := s₀+2*N) (x := cen (a (s₀+2*N)))
    (by have := cen_lt g (s := s₀+2*N) (by omega); omega)
  refine div_le_div_of_nonneg_right ?_ η0.le
  unfold α at this ⊢
  linarith

end

/-- **Consequence for a finite family of chains.** On every late finite list of visits, on all the
chains at once and in the same terminal rows, the selected site has more than `A` times the
descendants of its two neighbours together. -/
theorem finite_lists {n : ℕ → ℕ} (h : Profile C M n c) (hM : 2*C+2 < M) {ι : Type*} [Finite ι]
    {s₀ : ι → ℕ} {a : ι → ℕ → ℕ} (g : ∀ i, Chain (s₀ i) (a i)) {A : ℝ} (hA : 0 < A) :
    ∃ J₀, ∀ J ≥ J₀, ∀ m, ∀ᶠ j in atTop, ∀ i, ∀ l < m,
      A*(W (Tn M (n j)-(s₀ i+2*(J+l))) (cen (a i (s₀ i+2*(J+l)))-1)+
        W (Tn M (n j)-(s₀ i+2*(J+l))) (cen (a i (s₀ i+2*(J+l)))+1)) <
      W (Tn M (n j)-(s₀ i+2*(J+l))) (cen (a i (s₀ i+2*(J+l)))) := by
  have small : ∀ᶠ J in atTop, ∀ i, Rl c (a i) (s₀ i+2*J) < 1/A := eventually_all.mpr fun i =>
    (ratio_summable h hM (g i)).tendsto_atTop_zero.eventually_lt_const (by positivity)
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp small
  refine ⟨J₀,fun J hJ' m => eventually_all.mpr fun i => ?_⟩
  have fin := (Finset.range m).eventually_all (l := atTop) (p := fun l j =>
    Rt (Tn M (n j)-(s₀ i+2*(J+l))) (cen (a i (s₀ i+2*(J+l)))) < 1/A) |>.mpr fun l _ =>
      (ratio_lim h hM (g i) (by omega)).eventually_lt_const (hJ (J+l) (by omega) i)
  filter_upwards [fin] with j hj l hl
  have := hj l (Finset.mem_range.mpr hl)
  rw [Rt,div_lt_div_iff₀ (W_pos _ _) hA] at this
  linarith

/-! ### Shares of 2s and the logarithmic form -/

/-- The share of 2s among the descendants of the site `x+1` after `t` generations. -/
noncomputable def dt (t x : ℕ) : ℝ :=
  (((Finset.Ico (P^[t] x) (P^[t] (x+1))).filter fun y => k y = true).card:ℝ)/W t x

lemma P_count (x d : ℕ) :
    P (x+d) = P x+d+((Finset.Ico x (x+d)).filter fun y => k y = true).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← Finset.insert_Ico_right_eq_Ico_add_one (by omega : x ≤ x+d),
      Finset.filter_insert]
    cases q : k (x+d)
    · rw [P_one' q,ih,ite_eq_right (by decide)]; omega
    · rw [P_two' q,ih,ite_eq_left (rfl : true = true),Finset.card_insert_of_notMem (by simp)]
      omega

lemma W_succ (t x : ℕ) : W (t+1) x = W t x*(1+dt t x) := by
  have l := (iter_strict t (Nat.lt_succ_self x)).le
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le l
  have c := P_count (P^[t] x) d
  rw [← hd] at c
  have p := (W_pos t x).ne'
  rw [mul_add,mul_one,dt,mul_div_cancel₀ _ p]
  unfold W
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  have c' : (P (P^[t] (x+1)):ℝ) = P (P^[t] x)+d+
      (((Finset.Ico (P^[t] x) (P^[t] (x+1))).filter fun y => k y = true).card:ℝ) := by
    exact_mod_cast c
  have hd' : (P^[t] (x+1):ℝ) = P^[t] x+d := by exact_mod_cast hd
  linarith

lemma dt_nonneg (t x : ℕ) : 0 ≤ dt t x := div_nonneg (Nat.cast_nonneg _) (W_pos _ _).le

/-- The logarithmic identity. -/
theorem log_sum (t x y : ℕ) :
    ∑ i ∈ Finset.range t, Real.log ((1+dt i x)/(1+dt i y)) = Real.log (W t x/W t y) := by
  induction t with
  | zero => simp [W]
  | succ t ih =>
    have a := dt_nonneg t x
    have b := dt_nonneg t y
    have p := W_pos t x
    have q := W_pos t y
    rw [Finset.sum_range_succ,ih,← Real.log_mul (by positivity) (by positivity),W_succ,W_succ]
    congr 1
    field_simp

/-- Both neighbours lose at least `-log R` in total. -/
theorem log_ge (t : ℕ) (hx : y = x-1 ∨ y = x+1) :
    -Real.log (Rt t x) ≤ ∑ i ∈ Finset.range t, Real.log ((1+dt i x)/(1+dt i y)) := by
  rw [log_sum,← Real.log_inv]
  refine Real.log_le_log (inv_pos.mpr (Rt_pos _ _)) ?_
  rw [Rt,inv_div]
  have a := W_pos t (x-1)
  have b := W_pos t (x+1)
  refine div_le_div_of_nonneg_left (W_pos t x).le (W_pos t y) ?_
  rcases hx with rfl | rfl <;> linarith

/-- The inequality of means for a stretch of a summable sequence. -/
theorem prod_le {r : ℕ → ℝ} (r0 : ∀ i, 0 ≤ r i) (hr : Summable r) (k : ℕ) (hm : 1 ≤ m) :
    ∏ l ∈ Finset.range m, r (k+l) ≤ ((∑' i, r (i+k))/m)^m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have am := Real.geom_mean_le_arith_mean_weighted (Finset.range m) (fun _ => (m:ℝ)⁻¹)
    (fun l => r (k+l)) (fun _ _ => by positivity)
    (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_inv_cancel₀ m0.ne'])
    fun l _ => r0 _
  have s := ((summable_nat_add_iff k).mpr hr).sum_le_tsum (Finset.range m) fun i _ => r0 _
  have e : ∏ l ∈ Finset.range m, r (k+l) =
      (∏ l ∈ Finset.range m, r (k+l)^((m:ℝ)⁻¹))^m := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun l _ => (Real.rpow_inv_natCast_pow (r0 _) (by omega)).symm
  rw [e]
  refine pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (r0 _) _)
    (am.trans ?_) m
  rw [← Finset.mul_sum,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) s) (by positivity)
  exact Finset.sum_congr rfl fun l _ => by rw [Nat.add_comm]

/-- The logarithmic form, when no ratio of the stretch vanishes. -/
theorem mean_log {r : ℕ → ℝ} (r0 : ∀ i, 0 ≤ r i) (hr : Summable r) (k : ℕ) (hm : 1 ≤ m)
    (pos : ∀ l < m, 0 < r (k+l)) :
    Real.log m-Real.log (∑' i, r (i+k)) ≤ (∑ l ∈ Finset.range m, -Real.log (r (k+l)))/m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have s0 : 0 < ∑' i, r (i+k) := ((summable_nat_add_iff k).mpr hr).tsum_pos (fun i => r0 _) 0
    (by have := pos 0 hm; rwa [Nat.add_comm] at this)
  have a := Real.log_le_log (Finset.prod_pos fun l hl => pos l (Finset.mem_range.mp hl))
    (prod_le r0 hr k hm)
  rw [Real.log_prod fun l hl => (pos l (Finset.mem_range.mp hl)).ne',Real.log_pow,
    Real.log_div s0.ne' m0.ne'] at a
  rw [le_div_iff₀ m0,Finset.sum_neg_distrib]
  linarith

/-- The excess over `log m` tends to infinity: for every `H`, from some visit on, the mean of
`-log r` over any `m` consecutive visits is at least `log m+H`. Written with the product, so that
vanishing ratios are allowed. -/
theorem excess {r : ℕ → ℝ} (r0 : ∀ i, 0 ≤ r i) (hr : Summable r) (H : ℝ) :
    ∃ K, ∀ k ≥ K, ∀ m ≥ 1, ∏ l ∈ Finset.range m, r (k+l) ≤ (Real.exp (-H)/m)^m := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_sum_nat_add r).eventually_lt_const (Real.exp_pos (-H)))
  refine ⟨K,fun k hk m hm => (prod_le r0 hr k hm).trans ?_⟩
  refine pow_le_pow_left₀ (div_nonneg (tsum_nonneg fun i => r0 _) (Nat.cast_nonneg _)) ?_ m
  exact div_le_div_of_nonneg_right (hK k hk).le (Nat.cast_nonneg _)

/-- The means for the limiting ratios of a chain. -/
theorem ratio_excess {n : ℕ → ℕ} (h : Profile C M n c) (hM : 2*C+2 < M) (g : Chain s₀ a)
    (H : ℝ) : ∃ K, ∀ k ≥ K, ∀ m ≥ 1,
      ∏ l ∈ Finset.range m, Rl c a (s₀+2*(k+l)) ≤ (Real.exp (-H)/m)^m :=
  excess (r := fun j => Rl c a (s₀+2*j)) (fun j => Rl_nonneg h g (by omega))
    (ratio_summable h hM g) H

#print axioms Chain.unique_path
#print axioms atom_even
#print axioms sibling_summable
#print axioms ratio_lim
#print axioms ratio_summable
#print axioms finite_lists
#print axioms log_ge
#print axioms mean_log
#print axioms ratio_excess
end Kol.Desc
