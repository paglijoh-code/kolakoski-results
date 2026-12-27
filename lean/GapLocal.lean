import GapBare

/-! signed-gaps, conclusion 3 when cut 3 lacks supply. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
open Finset
variable {a b c d x y z r q n m N M B K L t i j s u v a' b' c' d' : ℕ} {S : ℕ → ℕ → Prop}

/-- The copy at c differs from the word [a,b] at one of the L sites on either side. -/
def Differ (L a b c : ℕ) := (∃ i, 1 ≤ i ∧ i ≤ L ∧ i ≤ a ∧ i ≤ c ∧ k (a-i) ≠ k (c-i)) ∨
  ∃ j < L, k (b+j) ≠ k (c+(b-a)+j)

lemma origin (A : ¬ Supply 3 3) (H : Sup S) (hN : ∀ a, Root S a → a ≤ N) (h : Mx S a b) :
    ∃ t c d, c ≤ N ∧ Mx S c d ∧ left^[t] c = a ∧ right^[t] d = b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
  by_cases l : a ≤ N
  · exact ⟨0,a,b,l,h,rfl,rfl⟩
  have len : a+2 ≤ b := by
    by_contra! g
    have := hN a ⟨b,h,by omega⟩
    omega
  obtain ⟨c,d,g,e,f⟩ := h.parent A H len
  have := left_grows (show 3 ≤ c by have := g.1; omega)
  obtain ⟨t,p,q,hp,m,x,y⟩ := ih c (by omega) g
  exact ⟨t+1,p,q,hp,m,by rw [Function.iterate_succ_apply',x,e],
    by rw [Function.iterate_succ_apply',y,f]⟩

lemma grow_pad (H : Sup S) (hx : 4 ≤ x) (h : S x x) (s : ℕ) :
    S (left^[s] x) (right^[s] x) ∧ left^[s] x+2*s ≤ right^[s] x := by
  induction s with
  | zero => exact ⟨h,le_rfl⟩
  | succ s ih =>
    have g := left_iter_ge (show 3 ≤ x by omega) s
    simp only [Function.iterate_succ_apply']
    refine ⟨H.pad _ _ (by omega) (by omega) ih.1,?_⟩
    have p := SQ.P_add_ge (show left^[s] x ≤ right^[s] x by omega)
    have q := le_P (left^[s] x)
    unfold left right at *
    omega

/-- Late maximal intervals of another list have strong bare cuts near both ends. -/
theorem ends_strong (A : ¬ Supply 3 3) (H : Sup S) (R : Rows S B) (G : Good Strong M) (L : ℕ) :
    ∃ Z, ∀ a b, Mx S a b → Z ≤ a → (∀ y, a ≤ y → y ≤ a+L → Strong y y) ∧
      ∀ y, b ≤ y+L → y ≤ b → Strong y y := by
  classical
  obtain ⟨N,hN⟩ := roots A H R
  have ex (c : ℕ) : ∃ I, ∀ d, Mx S c d → ∀ i ≥ I,
      Strong (left^[i] c) (left^[i] c) ∧ Strong (right^[i] d) (right^[i] d) := by
    by_cases e : ∃ d, Mx S c d
    · obtain ⟨d,h⟩ := e
      obtain ⟨I,p⟩ := bare_left A sup_strong G (show 3 ≤ c by have := h.1; omega)
      obtain ⟨J,q⟩ := bare_right A sup_strong G (show 3 ≤ d by have := h.1; have := h.2.1; omega)
      refine ⟨I+J,fun d' h' i hi => ?_⟩
      rw [← h.first h']
      exact ⟨p i (by omega),q i (by omega)⟩
    · exact ⟨0,fun d h => (e ⟨d,h⟩).elim⟩
  choose I hI using ex
  let J := ∑ c ∈ range (N+1), I c
  refine ⟨left^[J+L] (N+4)+1,fun a b h l => ?_⟩
  obtain ⟨t,c,d,hc,g,e,f⟩ := origin A H hN h
  have c4 := g.1
  have cd := g.2.1
  have IJ : I c ≤ J := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have tR : J+L ≤ t := by
    by_contra! lt
    have p := lam_add (show 3 ≤ c by omega) (show c ≤ N+4 by omega) t
    have q := left_iter_ge (show 3 ≤ left^[t] (N+4) by
      have := left_iter_ge (show 3 ≤ N+4 by omega) t; omega) (J+L-t)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le] at q
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le tR
  have st := hI c d g J IJ
  have p := grow_pad sup_strong (by have := left_iter_ge (show 3 ≤ c by omega) J; omega) st.1 (L+s)
  have q := grow_pad sup_strong (by have := right_far' d J; omega) st.2 (L+s)
  rw [← Function.iterate_add_apply,show L+s+J = J+L+s by omega,e] at p
  rw [← Function.iterate_add_apply right,show L+s+J = J+L+s by omega,f] at q
  exact ⟨fun y lo hi => p.1.sub lo le_rfl (by omega),
    fun y lo hi => q.1.sub (by omega) le_rfl hi⟩

/-- Late neighbours in the list are separated by a four-letter gap or overlap in L cuts. -/
theorem overlap (A : ¬ Supply 3 3) (H : Sup S) (R : Rows S B) (L : ℕ) :
    ∃ Z, ∀ a b a' b', Nx S a b a' b' → Z ≤ a → a' ≤ b → a'+L ≤ b := by
  obtain ⟨N,hN⟩ := roots A H R
  refine uniform A H hN (fun _ b a' _ => a' ≤ b → a'+L ≤ b) fun c d c' d' _ => ?_
  by_cases e : ∃ t, left^[t] c' ≤ right^[t] d
  · obtain ⟨t,h⟩ := e
    refine ⟨t+L,fun u hu _ => ?_⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ u by omega)
    have go (s : ℕ) : left^[t+s] c'+s ≤ right^[t+s] d := by
      induction s with
      | zero => exact h
      | succ s ih =>
        change left^[(t+s)+1] c'+(s+1) ≤ right^[(t+s)+1] d
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        have p := SQ.P_add_ge (show left^[t+s] c' ≤ right^[t+s] d by omega)
        show P _-1+(s+1) ≤ P _+1
        omega
    have := go s
    omega
  · push Not at e
    exact ⟨0,fun u _ l => (not_le.mpr (e u) l).elim⟩

/-- A late short interval without strong supply contains such a bare cut. -/
theorem bad_inside (A : ¬ Supply 3 3) (R : Rows Strong B) (G : Good Strong M) (L : ℕ) :
    ∃ Z, ∀ a b, Z ≤ a → a ≤ b → b ≤ a+L → ¬ Strong a b → ∃ x, a ≤ x ∧ x ≤ b ∧ ¬ Strong x x := by
  obtain ⟨W,hW⟩ := G.between
  obtain ⟨V,hV⟩ := overlap A sup_strong R (L+1)
  obtain ⟨T,hT⟩ := lengths_upto A (V+M)
  refine ⟨W+T+1,fun a b l ab bL ns => ?_⟩
  obtain ⟨p,q,p',q',g,m,lo,hi⟩ := hW a (by omega)
  have hq := g.1.2.1
  by_cases aq : q < a
  · exact ⟨a,le_rfl,ab,g.cut sup_strong A le_rfl aq hi (g.1.1.trans lo)⟩
  have qb : q < b := by
    by_contra! w
    exact ns (g.1.2.2.1.sub lo ab w)
  have pV : V ≤ p := by
    by_contra! w
    have := hT p g.1.1 (by omega) q hq (strong_other hq g.1.2.2.1)
    omega
  by_cases w : p' ≤ q
  · have := hV p q p' q' g pV w
    omega
  · have f := (kinds ((G.shape g m).resolve_left w)).1
    have := g.1.1
    exact ⟨q+1,by omega,by omega,g.cut sup_strong A le_rfl (by omega) (by omega) (by omega)⟩

/-- Conclusion 3 when cut 3 lacks supply. -/
theorem local_test (A : ¬ Supply 3 3) (R : Rows Strong B) (L : ℕ) :
    ∃ Z, ∀ a b, Z ≤ a → a ≤ b → b ≤ a+L → (∀ r, ∃ c, At r a b c ∧ Differ L a b c) →
      Strong a b := by
  classical
  obtain ⟨M,G⟩ := good A sup_strong R
  obtain ⟨K,hK⟩ := few A R
  obtain ⟨V,hV⟩ := bad_inside A R G L
  have ex (m : ℕ) : ∃ T, 2 ≤ m → ∀ p q, Mx (Multi m) p q → T < q →
      (∀ y, p ≤ y → y ≤ p+2*L → Strong y y) ∧ ∀ y, q ≤ y+2*L → y ≤ q → Strong y y := by
    by_cases hm : 2 ≤ m
    · have H := sup_multi A hm
      have R' : Rows (Multi m) B := fun i F f => R i F
        ⟨f.lt,f.lo,f.hi,fun p hp s => f.bad p hp (H.strong _ _ (f.lt p hp).le s),f.apart⟩
      obtain ⟨Z,hZ⟩ := ends_strong A H R' G (2*L)
      obtain ⟨T,hT⟩ := lengths_upto A Z
      refine ⟨T,fun _ p q h l => hZ p q h ?_⟩
      by_contra! w
      have := hT p h.1 w.le q h.2.1 (H.other _ _ h.2.1 h.2.2.1)
      omega
    · exact ⟨0,fun h => (hm h).elim⟩
  choose T hT using ex
  let J := ∑ m ∈ range (K+1), T m
  refine ⟨V+J+4,fun a b l ab bL D => ?_⟩
  by_contra ns
  obtain ⟨x,ax,xb,nx⟩ := hV a b (by omega) ab bL ns
  obtain ⟨R₀,M₀,hR⟩ := finite_full le_rfl nx
  let E := (range (M₀+1)).filter fun c => ceq c x
  have inE {c : ℕ} (h : At R₀ x x c) : c ∈ E := by
    have := hR c h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),full_iff.mp this.2⟩
  have cE {c : ℕ} (h : c ∈ E) : ceq c x := (mem_filter.mp h).2
  have EK : E.card ≤ K := hK x nx E fun c h => cE h
  obtain ⟨c,hc,df⟩ := D R₀
  have eE := inE (hc.sub ax le_rfl xb)
  have xE : x ∈ E := inE ⟨by rw [Nat.sub_self,Nat.add_zero],rfl⟩
  by_cases m2 : 2 ≤ E.card
  · have mx : Multi E.card x x := fun r => ⟨E,le_rfl,fun c h => full_iff.mpr (cE h) r⟩
    obtain ⟨p,q,px,xq,g⟩ := cover A (sup_multi A m2) (by omega) le_rfl mx
    have TJ : T E.card ≤ J := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    obtain ⟨e1,e2⟩ := hT E.card m2 p q g (by omega)
    have lo : p+2*L < x := by
      by_contra! w; exact nx (e1 x px w)
    have hi : x+2*L < q := by
      by_contra! w; exact nx (e2 x w xq)
    obtain ⟨U,cU,hU⟩ := g.2.2.1 R₀
    have im : U.image (fun c => c+(x-p)) = E := by
      apply eq_of_subset_of_card_le
      · intro c h
        obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        exact inE ((hU u hu).sub px le_rfl xq)
      · rw [card_image_of_injective _ (add_left_injective _)]; exact cU
    rw [← im] at eE
    obtain ⟨u,hu,e⟩ := mem_image.mp eE
    have same {y : ℕ} (py : p ≤ y) (yq : y < q) := (hU u hu).letter py yq
    rcases df with ⟨i,i1,iL,ia,ic,ne⟩ | ⟨j,jL,ne⟩
    · have := same (show p ≤ a-i by omega) (by omega)
      rw [show u+(a-i-p) = c-i by omega] at this
      exact ne this.symm
    · have := same (show p ≤ b+j by omega) (by omega)
      rw [show u+(b+j-p) = c+(b-a)+j by omega] at this
      exact ne this.symm
  · have := card_le_one.mp (show E.card ≤ 1 by omega) _ eE _ xE
    have e : c = a := by omega
    subst e
    rcases df with ⟨i,_,_,_,_,ne⟩ | ⟨j,_,ne⟩
    · exact ne rfl
    · exact ne (by rw [show c+(b-c) = b by omega])

#print axioms ends_strong
#print axioms overlap
#print axioms bad_inside
#print axioms local_test
end Kol.Pairs
