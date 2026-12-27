import InteriorTest

/-! Disjoint families in one P-row, shared by the row bounds. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset
variable {a b c x y z r q n m N t i j k : ℕ}

/-- Finitely many pairwise site-disjoint nonempty intervals inside (lo,hi], all with property F. -/
structure Family (F : ℕ → ℕ → Prop) (lo hi : ℕ) (S : Finset (ℕ × ℕ)) : Prop where
  lt : ∀ p ∈ S, p.1 < p.2
  lo : ∀ p ∈ S, lo ≤ p.1
  hi : ∀ p ∈ S, p.2 ≤ hi
  bad : ∀ p ∈ S, F p.1 p.2
  apart : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1

/-- m members with margins and gaps of at least six sites. -/
structure Spaced (F : ℕ → ℕ → Prop) (lo hi m : ℕ) (f g : ℕ → ℕ) : Prop where
  lt : ∀ q < m, f q < g q
  lo : ∀ q < m, lo+6 ≤ f q
  hi : ∀ q < m, g q+6 ≤ hi
  bad : ∀ q < m, F (f q) (g q)
  gap : ∀ q < m, ∀ s < m, q < s → g q+6 ≤ f s

theorem Family.spaced {F : ℕ → ℕ → Prop} {lo hi : ℕ} {S : Finset (ℕ × ℕ)}
    (h : Family F lo hi S) : ∃ m f g, S.card ≤ 7*m+12 ∧ Spaced F lo hi m f g := by
  classical
  let T := S.image Prod.fst
  have inj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    intro p hp q hq e
    by_contra ne
    have := h.apart p hp q hq ne
    have := h.lt p hp
    have := h.lt q hq
    omega
  have card : T.card = S.card := card_image_of_injOn inj
  let o := T.orderEmbOfFin card
  have mem (v : Fin S.card) : ∃ w, (o v,w) ∈ S := by
    obtain ⟨p,hp,e⟩ := mem_image.mp (T.orderEmbOfFin_mem card v)
    exact ⟨p.2,by rw [show o v = p.1 from e.symm]; exact hp⟩
  choose w hw using mem
  have sep {u v : Fin S.card} (l : u < v) : w u ≤ o v := by
    have lt : o u < o v := o.lt_iff_lt.mpr l
    have := h.apart _ (hw u) _ (hw v) (fun e => by
      have := (Prod.mk.injEq _ _ _ _).mp e; omega)
    have := h.lt _ (hw v)
    simp only at *
    omega
  have far (d : ℕ) : ∀ u v : Fin S.card, u.1+d+1 = v.1 → w u+d ≤ o v := by
    induction d with
    | zero => intro u v e; exact sep (Fin.lt_def.mpr (by omega))
    | succ d ih =>
      intro u v e
      let s : Fin S.card := ⟨v.1-1,by omega⟩
      have a := ih u s (by simp only [s]; omega)
      have b := sep (show s < v from Fin.lt_def.mpr (by simp only [s]; omega))
      have := h.lt _ (hw s)
      simp only at this
      omega
  by_cases small : S.card ≤ 12
  · exact ⟨0,id,id,by omega,by constructor <;> intro q l <;> omega⟩
  let m := (S.card-13)/7+1
  have bound {q : ℕ} (l : q < m) : 6+7*q+6 < S.card := by unfold m at l; omega
  let e (q : ℕ) : Fin S.card := if l : q < m then ⟨6+7*q,by have := bound l; omega⟩ else ⟨0,by omega⟩
  have ev {q : ℕ} (l : q < m) : (e q).1 = 6+7*q := by unfold e; rw [dite_eq_left l]
  refine ⟨m,fun q => o (e q),fun q => w (e q),by unfold m; omega,?_,?_,?_,?_,?_⟩
  · intro q l; exact h.lt _ (hw (e q))
  · intro q l
    have a := far 5 ⟨0,by omega⟩ (e q)
    have := ev l
    let s : Fin S.card := ⟨(e q).1-6,by omega⟩
    have a := far 5 s (e q) (by simp only [s]; omega)
    have b := h.lo _ (hw s)
    have c := h.lt _ (hw s)
    simp only at *
    omega
  · intro q l
    have := ev l
    have := bound l
    let s : Fin S.card := ⟨(e q).1+6,by omega⟩
    have a := far 5 (e q) s (by simp only [s])
    have b := h.hi _ (hw s)
    have c := h.lt _ (hw s)
    simp only at *
    omega
  · intro q l; exact h.bad _ (hw (e q))
  · intro q hq s hs l
    have a := ev hq
    have b := ev hs
    let v : Fin S.card := ⟨(e s).1-7,by omega⟩
    have c := far 6 v (e s) (by simp only [v]; omega)
    by_cases g : q+1 = s
    · have : e q = v := Fin.ext (by simp only [v]; omega)
      rwa [this]
    have d := sep (show e q < v from Fin.lt_def.mpr (by simp only [v]; omega))
    have := h.lt _ (hw v)
    simp only at *
    omega

/-! Padding keeps the margins. -/

lemma six_gain (x : ℕ) : P x+8 ≤ P (x+6) := by
  have := SQ.P_add3 x
  have := SQ.P_add3 (x+3)
  rw [show x+3+3 = x+6 by omega] at this
  omega

lemma pad_margin {lo : ℕ} (h : lo+6 ≤ x) (t : ℕ) : P^[t] lo+6 ≤ left^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := six_gain (P^[t] lo)
    have := P_mono ih
    show _ ≤ P (left^[t] x)-1
    omega

lemma pad_end {hi : ℕ} (h : z+6 ≤ hi) (t : ℕ) : right^[t] z+6 ≤ P^[t] hi := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := six_gain (right^[t] z)
    have := P_mono ih
    show P (right^[t] z)+1+6 ≤ _
    omega

lemma pad_gap (h : z+6 ≤ x) (t : ℕ) : right^[t] z+6 ≤ left^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := six_gain (right^[t] z)
    have := P_mono ih
    show P (right^[t] z)+1+6 ≤ P (left^[t] x)-1
    omega

lemma row_mono : Monotone Kol.u := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Kol.u,Kol.u,Function.iterate_succ_apply']
  exact le_P _

lemma row_iter (i t : ℕ) : P^[t] (Kol.u i) = Kol.u (i+t) := by
  unfold Kol.u
  rw [← Function.iterate_add_apply,Nat.add_comm]

/-- Images of a spaced family at any depths are disjoint. -/
theorem Spaced.disjoint {F : ℕ → ℕ → Prop} {f g : ℕ → ℕ}
    (h : Spaced F (Kol.u i) (Kol.u (i+1)) m f g) {q s t v : ℕ} (hq : q < m) (hs : s < m)
    (ne : ¬ (q = s ∧ t = v)) :
    right^[t] (g q) ≤ left^[v] (f s) ∨ right^[v] (g s) ≤ left^[t] (f q) := by
  have lo {q : ℕ} (hq : q < m) (t : ℕ) := pad_margin (h.lo q hq) t
  have hi {q : ℕ} (hq : q < m) (t : ℕ) := pad_end (h.hi q hq) t
  simp only [row_iter] at lo hi
  rcases lt_trichotomy t v with l | rfl | l
  · left
    have := hi hq t
    have := lo hs v
    have := row_mono (show i+1+t ≤ i+v by omega)
    omega
  · rcases Nat.lt_or_gt_of_ne (fun e => ne ⟨e,rfl⟩) with l | l
    · left; have := pad_gap (h.gap q hq s hs l) t; omega
    · right; have := pad_gap (h.gap s hs q hq l) t; omega
  · right
    have := hi hs v
    have := lo hq t
    have := row_mono (show i+1+v ≤ i+t by omega)
    omega

/-! Widths of images. -/

def width (x z t : ℕ) := right^[t] z-left^[t] x

lemma width_step (hx : 3 ≤ x) (xz : x < z) (t : ℕ) :
    width x z t+2 ≤ width x z (t+1) ∧ width x z (t+1) ≤ 2*width x z t+2 := by
  have h := pads_le xz.le t
  have g := grows hx t
  have a := SQ.P_add_ge h
  have b := le_P (left^[t] x)
  have c : P (right^[t] z) ≤ P (left^[t] x)+2*(right^[t] z-left^[t] x) := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
    rw [e,Nat.add_sub_cancel_left]
    clear e
    induction d with
    | zero => simp
    | succ d ih => have := P_next (left^[t] x+d); rw [← Nat.add_assoc]; omega
  unfold width
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  show _ ≤ (P (right^[t] z)+1)-(P (left^[t] x)-1) ∧ (P (right^[t] z)+1)-(P (left^[t] x)-1) ≤ _
  omega

lemma width_ge (hx : 3 ≤ x) (xz : x < z) (t : ℕ) : 2*t+1 ≤ width x z t := by
  induction t with
  | zero => unfold width; simp only [Function.iterate_zero_apply]; omega
  | succ t ih => have := (width_step hx xz t).1; omega

lemma width_mono (hx : 3 ≤ x) (xz : x < z) : Monotone (width x z) :=
  monotone_nat_of_le_succ fun t => by have := (width_step hx xz t).1; omega

lemma width_le (hx : 3 ≤ x) (xz : x < z) (t : ℕ) : width x z t+2 ≤ (z-x+2)*2^t := by
  induction t with
  | zero => unfold width; simp
  | succ t ih => have := (width_step hx xz t).2; rw [pow_succ,← Nat.mul_assoc]; omega

/-- The first depth at which eight times the width reaches n. -/
theorem stopping (hx : 3 ≤ x) (xz : x < z) (T n : ℕ) (big : 8*width x z T < n) :
    ∃ t ≥ T, n ≤ 8*width x z t ∧ 4*width x z t ≤ n+8 := by
  have ex : ∃ t, n ≤ 8*width x z t := ⟨n,by have := width_ge hx xz n; omega⟩
  classical
  let t := Nat.find ex
  have a := Nat.find_spec ex
  have tT : T < t := by
    by_contra! l
    have := width_mono hx xz l
    have : n ≤ 8*width x z t := a
    omega
  have b := Nat.find_min ex (show t-1 < t by omega)
  have c := (width_step hx xz (t-1)).2
  rw [Nat.sub_add_cancel (by omega)] at c
  exact ⟨t,tT.le,a,by omega⟩

/-- A greedy deletion. Its size is the size of a disjoint family of failures. -/
theorem greedy (F : ℕ → ℕ → Prop) (lo hi : ℕ) : ∃ (D : Finset ℕ) (S : Finset (ℕ × ℕ)),
    Family F lo hi S ∧ D.card = S.card ∧ D ⊆ Ioc lo hi ∧
    ∀ x z, lo ≤ x → x < z → z ≤ hi → (∀ d ∈ D, d ≤ x ∨ z < d) → ¬ F x z := by
  classical
  induction e : hi-lo using Nat.strong_induction_on generalizing lo with
  | ind s ih =>
    by_cases h : ∃ z ≤ hi, ∃ x, lo ≤ x ∧ x < z ∧ F x z
    swap
    · refine ⟨∅,∅,by constructor <;> simp,rfl,by simp,?_⟩
      intro x z l xz u _ f
      exact h ⟨z,u,x,l,xz,f⟩
    let z := Nat.find h
    obtain ⟨zh,x,lx,xz,f⟩ := Nat.find_spec h
    change z ≤ hi at zh
    change x < z at xz
    change F x z at f
    obtain ⟨D,S,s1,s2,s3,s4⟩ := ih (hi-z) (by omega) z rfl
    have nd : z ∉ D := fun g => by have := mem_Ioc.mp (s3 g); omega
    have ns : (x,z) ∉ S := fun g => by have := s1.lo _ g; simp only at this; omega
    refine ⟨insert z D,insert (x,z) S,?_,?_,?_,?_⟩
    · constructor
      · intro p hp
        rcases mem_insert.mp hp with rfl | g
        · exact xz
        · exact s1.lt p g
      · intro p hp
        rcases mem_insert.mp hp with rfl | g
        · exact lx
        · have := s1.lo p g; omega
      · intro p hp
        rcases mem_insert.mp hp with rfl | g
        · exact zh
        · exact s1.hi p g
      · intro p hp
        rcases mem_insert.mp hp with rfl | g
        · exact f
        · exact s1.bad p g
      · intro p hp q hq ne
        rcases mem_insert.mp hp with rfl | g <;> rcases mem_insert.mp hq with rfl | g'
        · exact (ne rfl).elim
        · exact Or.inl (s1.lo q g')
        · exact Or.inr (s1.lo p g)
        · exact s1.apart p g q g' ne
    · rw [card_insert_of_notMem nd,card_insert_of_notMem ns,s2]
    · intro d hd
      rcases mem_insert.mp hd with rfl | g
      · exact mem_Ioc.mpr ⟨by omega,zh⟩
      · have := mem_Ioc.mp (s3 g)
        exact mem_Ioc.mpr ⟨by omega,this.2⟩
    · intro x' z' l xz' u d f'
      have min : z ≤ z' := Nat.find_min' h ⟨u,x',l,xz',f'⟩
      have := d z (mem_insert_self _ _)
      exact s4 x' z' (by omega) xz' u (fun d' hd => d d' (mem_insert_of_mem hd)) f'

lemma row_two (hi : 1 ≤ i) : 3 ≤ Kol.u i :=
  (show 3 ≤ Kol.u 1 by decide).trans (row_mono hi)

lemma P_extra (x : ℕ) : x+x/3 ≤ P x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases s : x < 3
    · have := le_P x; omega
    have := ih (x-3) (by omega)
    have := SQ.P_add3 (x-3)
    rw [show x-3+3 = x by omega] at this
    omega

lemma u_ge (i : ℕ) : i+2 ≤ Kol.u i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have e : Kol.u (i+1) = P (Kol.u i) := Function.iterate_succ_apply' _ _ _
    rw [e]
    by_cases s : i = 0
    · subst s; decide
    have := P_extra (Kol.u i)
    omega

lemma row_length (i : ℕ) : i/3 ≤ Kol.u (i+1)-Kol.u i := by
  have e : Kol.u (i+1) = P (Kol.u i) := Function.iterate_succ_apply' _ _ _
  have := P_extra (Kol.u i)
  have := u_ge i
  rw [e]
  omega

/-- The first row consists of the single site 3. -/
lemma first_row {G : ℕ → ℕ → Prop} {S : Finset (ℕ × ℕ)}
    (h : Family G (Kol.u 0) (Kol.u (0+1)) S) : S.card ≤ 12 := by
  have : S ⊆ {(2,3)} := by
    intro p hp
    have a := h.lt p hp
    have b := h.lo p hp
    have c := h.hi p hp
    rw [show Kol.u 0 = 2 by decide] at b
    rw [show Kol.u (0+1) = 3 by decide] at c
    exact mem_singleton.mpr (Prod.ext (by simp only; omega) (by simp only; omega))
  have := card_le_card this
  rw [card_singleton] at this
  omega

#print axioms Family.spaced
#print axioms Spaced.disjoint
#print axioms greedy
end Kol.Pairs
