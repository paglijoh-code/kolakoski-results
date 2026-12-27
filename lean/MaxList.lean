import RowCore

/-! signed-gaps: inclusion-maximal supplied intervals for one abstract supply relation. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N t i j u v : ℕ} {S : ℕ → ℕ → Prop}

/-- What the maximal interval argument uses. Strong supply, supply from another cut, later supply
and m placements all satisfy it once cut 3 has no later match at some precision. -/
structure Sup (S : ℕ → ℕ → Prop) : Prop where
  strong : ∀ a b, a ≤ b → Strong a b → S a b
  sub : ∀ a b x y, S a b → a ≤ x → x ≤ y → y ≤ b → S x y
  pad : ∀ a b, 4 ≤ a → a ≤ b → S a b → S (left a) (right b)
  reduce : ∀ x z u v, 4 ≤ x → x+2 ≤ z → Decoded x z u v → S x z → S u v
  other : ∀ a b, a ≤ b → S a b → Other a b

/-- Decoded parents exist. -/
lemma decoded_ex (hx : 1 ≤ x) : ∃ u v, Decoded x z u v := by
  classical
  have e1 : ∃ i, x+1 < P (i+1) := ⟨x+1,by have := le_P (x+1+1); omega⟩
  have e2 : ∃ i, z-1 ≤ P i := ⟨z,by have := le_P z; omega⟩
  refine ⟨Nat.find e1,Nat.find e2,?_,Nat.find_spec e1,Nat.find_spec e2,fun i h => ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find e1) with e | e
    · rw [e,show P 0 = 0 by decide]; omega
    · have := Nat.find_min e1 (show Nat.find e1-1 < Nat.find e1 by omega)
      rw [Nat.sub_add_cancel e] at this
      omega
  · have := Nat.find_min e2 h
    omega

def Mx (S : ℕ → ℕ → Prop) (a b : ℕ) := 4 ≤ a ∧ a ≤ b ∧ S a b ∧
  ∀ u v, 4 ≤ u → u ≤ a → b ≤ v → S u v → u = a ∧ v = b

lemma Mx.first (h : Mx S a b) (g : Mx S a c) : b = c := by
  rcases Nat.le_total b c with l | l
  · exact (h.2.2.2 a c h.1 le_rfl l g.2.2.1).2.symm
  · exact (g.2.2.2 a b g.1 le_rfl l h.2.2.1).2

lemma Mx.last (h : Mx S a c) (g : Mx S b c) : a = b := by
  rcases Nat.le_total a b with l | l
  · exact (g.2.2.2 a c h.1 l le_rfl h.2.2.1).1
  · exact (h.2.2.2 b c g.1 l le_rfl g.2.2.1).1.symm

lemma Mx.lt (h : Mx S a b) (g : Mx S c d) (l : a < c) : b < d := by
  by_contra! e
  have := (g.2.2.2 a b h.1 l.le e h.2.2.1).1
  omega

lemma P_three (h : 5 ≤ P u) : 3 ≤ u := by
  by_contra! g
  have := P_mono (show u ≤ 2 by omega)
  rw [show P 2 = 3 by decide] at this
  omega

section
variable (A : ¬ Supply 3 3) (H : Sup S)

include A in
lemma no_three (_hb : 3 ≤ b) : ¬ Other 3 b := by
  intro o
  obtain ⟨R,h⟩ := settle 3 3
  have none (c : ℕ) (e : ceq c 3) (l : c < 3) : False := by
    interval_cases c
    · exact absurd (e 0) (by decide)
    · exact absurd (e 3) (by decide)
    · exact absurd (e 0) (by decide)
  apply A
  intro r
  obtain ⟨c,ne,p⟩ := o (R+r)
  have : 3 < c := by
    by_contra! l
    exact none c (h c l (truncBits (by omega) p.bits)) (by omega)
  refine ⟨c-3,by omega,by simp [seg_self],?_⟩
  rw [Nat.add_sub_of_le this.le]
  exact (truncBits (by omega) p.bits).symm

include A H

lemma Sup.three (hb : 3 ≤ b) : ¬ S 3 b := fun h => no_three A hb (H.other 3 b hb h)

lemma Sup.parent (hx : 4 ≤ x) (xz : x+2 ≤ z) (h : S x z) :
    ∃ u v, 4 ≤ u ∧ u ≤ v ∧ S u v ∧ P u ≤ x+1 ∧ z-1 ≤ P v ∧ x+1 < P (u+1) ∧
      ∀ i < v, P i < z-1 := by
  obtain ⟨u,v,d⟩ := decoded_ex (z := z) (show 1 ≤ x by omega)
  have s := H.reduce x z u v hx xz d h
  have uv := (reduce_at (r := 0) (by omega) xz d).2.1
  have u3 : 3 ≤ u := by
    by_contra! l
    have := d.next
    have := P_mono (show u+1 ≤ 3 by omega)
    rw [show P 3 = 5 by decide] at this
    omega
  have : u ≠ 3 := by rintro rfl; exact H.three A uv s
  exact ⟨u,v,by omega,uv,s,d.first,d.last,d.next,d.prev⟩

theorem cover (ha : 4 ≤ a) (ab : a ≤ b) (h : S a b) : ∃ c d, c ≤ a ∧ b ≤ d ∧ Mx S c d := by
  classical
  have ex : ∃ c, 4 ≤ c ∧ c ≤ a ∧ ∃ d ≥ b, S c d := ⟨a,ha,le_rfl,b,le_rfl,h⟩
  obtain ⟨c4,ca,d₀,hd₀,s₀⟩ := Nat.find_spec ex
  let c := Nat.find ex
  obtain ⟨B,hB⟩ := lengths A c c4
  have dB : d₀ ≤ B := hB d₀ (by omega) (H.other c d₀ (by omega) s₀)
  have ex' : ∃ j, b ≤ B-j ∧ S c (B-j) :=
    ⟨B-d₀,by omega,by rw [show B-(B-d₀) = d₀ by omega]; exact s₀⟩
  obtain ⟨be,se⟩ := Nat.find_spec ex'
  refine ⟨c,B-Nat.find ex',ca,be,c4,by omega,se,fun u v hu uc ev s => ?_⟩
  have uc' : u = c := by
    by_contra ne
    exact Nat.find_min ex (show u < c by omega) ⟨hu,by omega,v,by omega,s⟩
  rw [uc'] at s
  refine ⟨uc',?_⟩
  by_contra ne
  have vB := hB v (by omega) (H.other c v (by omega) s)
  exact Nat.find_min ex' (show B-v < Nat.find ex' by omega)
    ⟨by omega,by rw [show B-(B-v) = v by omega]; exact s⟩

theorem Mx.pad (h : Mx S a b) : Mx S (left a) (right b) := by
  obtain ⟨a4,ab,s,g⟩ := h
  have := left_grows (show 3 ≤ a by omega)
  have pp := P_mono ab
  have pa := le_P a
  refine ⟨by omega,by unfold left right; omega,H.pad a b a4 ab s,fun u v hu ua bv t => ?_⟩
  unfold left at ua ⊢
  unfold right at bv ⊢
  obtain ⟨c,d,c4,cd,w,f,l,n,p⟩ := H.parent A hu (by omega) t
  have ca : c ≤ a := P_le_iff.mp (by omega)
  have bd : b ≤ d := P_le_iff.mp (by omega)
  obtain ⟨rfl,rfl⟩ := g c d c4 ca bd w
  omega

theorem Mx.parent (h : Mx S x z) (xz : x+2 ≤ z) :
    ∃ u v, Mx S u v ∧ left u = x ∧ right v = z := by
  obtain ⟨x4,_,s,g⟩ := h
  obtain ⟨u,v,u4,uv,w,f,l,_,_⟩ := H.parent A x4 xz s
  have lu := left_grows (show 3 ≤ u by omega)
  obtain ⟨e1,e2⟩ := g (left u) (right v) (by omega) (by unfold left; omega)
    (by unfold right; omega) (H.pad u v u4 uv w)
  refine ⟨u,v,⟨u4,uv,w,fun c d c4 cu vd t => ?_⟩,e1,e2⟩
  have lc := left_grows (show 3 ≤ c by omega)
  have a := P_mono cu
  have b := P_mono vd
  have q := le_P c
  have cd : c ≤ d := by omega
  obtain ⟨e3,e4⟩ := g (left c) (right d) (by omega) (by rw [← e1]; unfold left; omega)
    (by rw [← e2]; unfold right; omega) (H.pad c d c4 cd t)
  have q' := le_P u
  exact ⟨left_inj (by omega) (by omega) (e3.trans e1.symm),
    P_strictMono.injective (by rw [← e2] at e4; unfold right at e4; omega)⟩

/-- Entries seven apart are at least six sites apart. -/
theorem seven (f g : ℕ → ℕ) (h : ∀ i ≤ 7, Mx S (f i) (g i)) (inc : ∀ i < 7, f i < f (i+1)) :
    g 0+6 ≤ f 7 := by
  induction hn : f 0 using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  subst hn
  have far (d : ℕ) : ∀ i, i+d ≤ 7 → f i+d ≤ f (i+d) ∧ g i+d ≤ g (i+d) := by
    induction d with
    | zero => intro i _; exact ⟨le_rfl,le_rfl⟩
    | succ d ihd =>
      intro i l
      have a := ihd i (by omega)
      have b := inc (i+d) (by omega)
      have c := (h (i+d) (by omega)).lt (h (i+d+1) (by omega)) b
      rw [show i+(d+1) = i+d+1 by omega]
      omega
  by_cases root : ∃ j ≤ 7, g j ≤ f j+1
  · obtain ⟨j,hj,l⟩ := root
    have a := (far (7-j) j (by omega)).1
    have b := (far j 0 (by omega)).2
    rw [Nat.zero_add] at b
    rw [show j+(7-j) = 7 by omega] at a
    omega
  push Not at root
  have ex (i : ℕ) : ∃ u v, i ≤ 7 → Mx S u v ∧ left u = f i ∧ right v = g i := by
    by_cases hi : i ≤ 7
    · obtain ⟨u,v,p⟩ := (h i hi).parent A H (by have := root i hi; omega)
      exact ⟨u,v,fun _ => p⟩
    · exact ⟨0,0,fun e => (hi e).elim⟩
  choose f' g' p using ex
  have p0 := p 0 (by omega)
  have lt := left_grows (show 3 ≤ f' 0 by have := p0.1.1; omega)
  have := ih (f' 0) (by rw [← p0.2.1]; omega) f' g' (fun i hi => (p i hi).1) (fun i hi => by
    have a := p i (by omega)
    have b := p (i+1) (by omega)
    have c := inc i hi
    rw [← a.2.1,← b.2.1] at c
    by_contra! l
    have := P_mono l
    unfold left at c
    omega) rfl
  have w := pad_gap this 1
  have p7 := p 7 le_rfl
  rw [Function.iterate_one,Function.iterate_one,p0.2.2,p7.2.1] at w
  exact w
end

#print axioms cover
#print axioms Mx.pad
#print axioms Mx.parent
#print axioms seven
end Kol.Pairs
