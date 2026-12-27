import GapRuns

/-! changed-flanks: the four-bit tests, and decoding of iterated pads. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N M B i j u v a' b' : ℕ} {S : ℕ → ℕ → Prop}

/-- A site without the relation, late enough, lies in a positive gap. -/
lemma in_gap (H : Sup S) (G : Good S M) : ∃ N, ∀ x ≥ N, ¬ S x (x+1) →
    ∃ a b a' b', Nx S a b a' b' ∧ M ≤ a ∧ b ≤ x ∧ x < a' := by
  obtain ⟨N,hN⟩ := G.between
  refine ⟨N,fun x hx no => ?_⟩
  obtain ⟨a,b,a',b',h,l,lo,hi⟩ := hN x hx
  refine ⟨a,b,a',b',h,l,?_,hi⟩
  by_contra! g
  exact no (H.sub a b x (x+1) h.1.2.2.1 lo (Nat.le_succ x) g)

lemma par_two (b : ℕ) : b.bodd = decide (b%2 = 1) := by
  rw [Nat.mod_two_of_bodd]; cases b.bodd <;> rfl

lemma letters_D (h : IsD b) : k b = false ∧ k (b+1) = true ∧ k (b+2) = true ∧ k (b+3) = false :=
  ⟨val_one h.1,two_at (b+2) rfl (by have := h.1; have := h.2.1; omega),
    two_at (b+3) rfl (by have := h.2; omega),one_at (b+4) rfl (by have := h.2; omega)⟩
lemma letters_X (h : IsX b) : k b = true ∧ k (b+1) = true ∧ k (b+2) = false ∧ k (b+3) = false :=
  ⟨val_two h.1,two_at (b+2) rfl (by have := h.1; have := h.2.1; omega),
    one_at (b+3) rfl (by have := h.2; omega),one_at (b+4) rfl (by have := h.2; omega)⟩
lemma letters_Y (h : IsY b) : k b = false ∧ k (b+1) = false ∧ k (b+2) = true ∧ k (b+3) = true :=
  ⟨val_one h.1,one_at (b+2) rfl (by have := h.1; have := h.2.1; omega),
    two_at (b+3) rfl (by have := h.2; omega),two_at (b+4) rfl (by have := h.2; omega)⟩

/-- Three steps from a gap 1221: the tracked cuts and the paired parities. -/
lemma three_steps (G : Good S M) (h : Nx S a b a' b') (l : M ≤ a) (pos : b < a') (d : IsD b) :
    ((b%2 = 0 ∧ IsX (right b)) ∨ (b%2 = 1 ∧ IsY (right b))) ∧ right b%2 = b%2 ∧
    IsD (right^[2] b) ∧ right^[3] b%2 = right^[2] b%2 := by
  have g0 : Shape b a' := (run_on G h l pos 0).2.2
  have g1 : Shape (right b) (left a') := (run_on G h l pos 1).2.2
  have g2 : Shape (right (right b)) (left (left a')) := (run_on G h l pos 2).2.2
  have g3 : Shape (right (right (right b))) (left (left (left a'))) := (run_on G h l pos 3).2.2
  show _ ∧ _ ∧ IsD (right (right b)) ∧ right (right (right b))%2 = right (right b)%2
  have two {b a' : ℕ} (d : IsD b) (g : Shape b a') (g' : Shape (right b) (left a')) :
      ((b%2 = 0 ∧ IsX (right b)) ∨ (b%2 = 1 ∧ IsY (right b))) ∧ right b%2 = b%2 ∧
      IsD (right (right b)) := by
    obtain ⟨-,-,o⟩ := kinds g
    obtain ⟨-,-,o'⟩ := kinds g'
    rcases o with ⟨_,p,X⟩ | ⟨_,p,Y⟩ | ⟨X,_⟩ | ⟨Y,_⟩
    · rcases o' with ⟨D,_⟩ | ⟨D,_⟩ | ⟨_,p',D⟩ | ⟨Y,_⟩
      · exact (not_DX D X).elim
      · exact (not_DX D X).elim
      · exact ⟨Or.inl ⟨p,X⟩,by omega,D⟩
      · exact (not_XY X Y).elim
    · rcases o' with ⟨D,_⟩ | ⟨D,_⟩ | ⟨X,_⟩ | ⟨_,p',D⟩
      · exact (not_DY D Y).elim
      · exact (not_DY D Y).elim
      · exact (not_XY X Y).elim
      · exact ⟨Or.inr ⟨p,Y⟩,by omega,D⟩
    · exact (not_DX d X).elim
    · exact (not_DY d Y).elim
  obtain ⟨p,q,d'⟩ := two d g0 g1
  exact ⟨p,q,d',(two d' g2 g3).2.1⟩

/-- The four-bit test. -/
theorem four_bits (H : Sup S) (G : Good S M) : ∃ N, ∀ x ≥ N, x%2 = 1 → k (x-2) = true →
    k (x-1) = false → k x = true → right^[2] x%2 = right^[3] x%2 → S x (x+1) := by
  obtain ⟨N,hN⟩ := in_gap H G
  refine ⟨N,fun x hx o k2 k1 k0 e => ?_⟩
  by_contra no
  obtain ⟨a,b,a',b',h,l,lo,hi⟩ := hN x hx no
  have pos : b < a' := by omega
  obtain ⟨w,-,g⟩ := kinds (run_on G h l pos 0).2.2
  simp only [iterate_zero_apply] at w g
  have xD : IsD b → b%2 = 0 ∧ x = b+1 := by
    intro d
    have L := letters_D d
    have c : x = b ∨ x = b+1 ∨ x = b+2 ∨ x = b+3 := by omega
    rcases c with rfl | rfl | rfl | rfl
    · rw [L.1] at k0; cases k0
    · exact ⟨by omega,rfl⟩
    · rw [show b+2-1 = b+1 by omega,L.2.1] at k1; cases k1
    · rw [L.2.2.2] at k0; cases k0
  have xX : IsX b → b%2 = 0 → False := by
    intro d p
    have L := letters_X d
    have c : x = b+1 ∨ x = b+3 := by omega
    rcases c with rfl | rfl
    · rw [Nat.add_sub_cancel,L.1] at k1; cases k1
    · rw [L.2.2.2] at k0; cases k0
  have xY : IsY b → b%2 = 1 → False := by
    intro d p
    have L := letters_Y d
    have c : x = b ∨ x = b+2 := by omega
    rcases c with rfl | rfl
    · rw [L.1] at k0; cases k0
    · rw [Nat.add_sub_cancel,L.1] at k2; cases k2
  have main (d : IsD b) : False := by
    obtain ⟨p,rfl⟩ := xD d
    obtain ⟨o,-,d2,e3⟩ := three_steps G h l pos d
    have X : IsX (right b) := by
      rcases o with o | o
      · exact o.2
      · omega
    have c1 : right (b+1) = right b+1 := by have := d.1; unfold right; omega
    have c2 : right (right b+1) = right (right b)+2 := by
      have a : right (right b+1) = P (right b+1)+1 := rfl
      have b : right (right b) = P (right b)+1 := rfl
      have := X.1; omega
    have d2 : IsD (right (right b)) := d2
    have c3 : right (right (right b)+2) = right (right (right b))+3 := by
      have a : right (right (right b)+2) = P (right (right b)+2)+1 := rfl
      have b : right (right (right b)) = P (right (right b))+1 := rfl
      have := d2.2.1; omega
    have e : right (right (b+1))%2 = right (right (right (b+1)))%2 := e
    have e3 : right (right (right b))%2 = right (right b)%2 := e3
    rw [c1,c2,c3] at e
    omega
  rcases g with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,p,_⟩ | ⟨d,p,_⟩
  · exact main d
  · exact main d
  · exact xX d p
  · exact xY d p

/-- The four-bit test read from the right. -/
theorem four_bits' (H : Sup S) (G : Good S M) : ∃ N, ∀ x ≥ N, x%2 = 0 → k (x-1) = true →
    k x = false → k (x+1) = true → left^[2] x%2 = left^[3] x%2 → S (x-1) x := by
  obtain ⟨N,hN⟩ := in_gap H G
  refine ⟨N+1,fun x hx o k2 k1 k0 e => ?_⟩
  by_contra no
  obtain ⟨a,b,a',b',h,l,lo,hi⟩ := hN (x-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  have pos : b < a' := by omega
  obtain ⟨w,-,g⟩ := kinds (run_on G h l pos 0).2.2
  simp only [iterate_zero_apply] at w g
  have xD : IsD b → b%2 = 1 ∧ x = b+3 := by
    intro d
    have L := letters_D d
    have c : x = b+1 ∨ x = b+2 ∨ x = b+3 ∨ x = b+4 := by omega
    rcases c with rfl | rfl | rfl | rfl
    · rw [L.2.1] at k1; cases k1
    · rw [L.2.2.1] at k1; cases k1
    · exact ⟨by omega,rfl⟩
    · rw [show b+4-1 = b+3 by omega,L.2.2.2] at k2; cases k2
  have xX : IsX b → b%2 = 0 → False := by
    intro d p
    have L := letters_X d
    have c : x = b+2 ∨ x = b+4 := by omega
    rcases c with rfl | rfl
    · rw [show b+2+1 = b+3 by omega,L.2.2.2] at k0; cases k0
    · rw [show b+4-1 = b+3 by omega,L.2.2.2] at k2; cases k2
  have xY : IsY b → b%2 = 1 → False := by
    intro d p
    have L := letters_Y d
    have c : x = b+1 ∨ x = b+3 := by omega
    rcases c with rfl | rfl
    · rw [Nat.add_sub_cancel,L.1] at k2; cases k2
    · rw [L.2.2.2] at k1; cases k1
  have main (d : IsD b) : False := by
    obtain ⟨p,rfl⟩ := xD d
    obtain ⟨o,-,d2,e3⟩ := three_steps G h l pos d
    have Y : IsY (right b) := by
      rcases o with o | o
      · omega
      · exact o.2
    have c1 : left (b+3) = right b+3 := by have := d.2.2.1; unfold left right; omega
    have c2 : left (right b+3) = right (right b)+2 := by
      have a : left (right b+3) = P (right b+3)-1 := rfl
      have b : right (right b) = P (right b)+1 := rfl
      have := Y.2.2.1; omega
    have d2 : IsD (right (right b)) := d2
    have c3 : left (right (right b)+2) = right (right (right b))+1 := by
      have a : left (right (right b)+2) = P (right (right b)+2)-1 := rfl
      have b : right (right (right b)) = P (right (right b))+1 := rfl
      have := d2.2.1; omega
    have e : left (left (b+3))%2 = left (left (left (b+3)))%2 := e
    have e3 : right (right (right b))%2 = right (right b)%2 := e3
    rw [c1,c2,c3] at e
    omega
  rcases g with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,p,_⟩ | ⟨d,p,_⟩
  · exact main d
  · exact main d
  · exact xX d p
  · exact xY d p

/-! Decoding an iterated pad. -/

lemma At.valsum (h : At r a b c) (ab : a ≤ b) : P (c+(b-a))+P a = P c+P b := by
  rw [P_eq_add' (Nat.le_add_right c (b-a)),h.word,P_eq_add' ab]
  omega
where
  P_eq_add' {a b : ℕ} (h : a ≤ b) : P b = P a+Kol.valsum (seg a b) := by
    have e := congrArg List.length (E_seg h)
    rw [length_seg,Kol.length_E] at e
    have := P_mono h
    omega

lemma left3' (ha : 3 ≤ a) (j : ℕ) : 3 ≤ left^[j] a := by
  have := left_iter_ge ha j; omega

/-- Carrying a copy through j pads. -/
theorem pads_copy (ha : 3 ≤ a) (ab : a ≤ b) (hc : 3 ≤ c) (j : ℕ) (h : At (r+j) a b c) :
    At r (left^[j] a) (right^[j] b) (left^[j] c) ∧
      right^[j] (c+(b-a)) = left^[j] c+(right^[j] b-left^[j] a) := by
  induction j generalizing r with
  | zero => exact ⟨h,rfl⟩
  | succ j ih =>
    obtain ⟨p,e⟩ := ih (r := r+1) (by rwa [show r+1+j = r+(j+1) by omega])
    simp only [iterate_succ_apply']
    have w := pads_le ab j
    have a3 := left3' ha j
    have c3 := left3' hc j
    refine ⟨pad_at (by omega) w (by omega) p,?_⟩
    have v := p.valsum w
    have m := P_mono w
    have la := le_P (left^[j] a)
    have lc := le_P (left^[j] c)
    rw [e]
    show P _+1 = P _-1+(P _+1-(P _-1))
    omega

/-- Every placement of the word of a j-fold pad comes from a copy of the interval itself. -/
theorem decode_pads (ha : 3 ≤ a) (ab : a ≤ b) (hy : 3 ≤ y) (j : ℕ)
    (h : At r (left^[j] a) (right^[j] b) y) :
    ∃ c, 3 ≤ c ∧ left^[j] c = y ∧ At (r+j) a b c := by
  induction j generalizing r y with
  | zero => exact ⟨y,hy,rfl,h⟩
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply'] at h
    have a3 := left3' ha j
    obtain ⟨c,c1,e,p⟩ := unpad_at (by omega) (pads_le ab j) h
    have c3 : 3 ≤ c := by
      by_contra! g
      have := P_mono (show c ≤ 2 by omega)
      have : P 2 = 3 := by decide
      unfold left at e
      omega
    obtain ⟨d,d3,e',q⟩ := ih c3 p
    exact ⟨d,d3,by rw [iterate_succ_apply',e',e],by rwa [show r+(j+1) = r+1+j by omega]⟩

/-- Bits carried by ρ and by λ. -/
lemma bits_right (hx : 3 ≤ x) (hy : 3 ≤ y) (j : ℕ) (h : phs (r+j) y = phs (r+j) x) :
    phs r (right^[j] y) = phs r (right^[j] x) := by
  have p : At (r+j) x x y := ⟨by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],h⟩
  obtain ⟨q,e⟩ := pads_copy hx le_rfl hy j p
  have w := pads_le (le_refl x) j
  have := (q.sub w le_rfl le_rfl).bits
  rwa [← e,Nat.sub_self,Nat.add_zero] at this
lemma bits_left (hx : 3 ≤ x) (hy : 3 ≤ y) (j : ℕ) (h : phs (r+j) y = phs (r+j) x) :
    phs r (left^[j] y) = phs r (left^[j] x) := by
  have p : At (r+j) x x y := ⟨by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],h⟩
  exact (pads_copy hx le_rfl hy j p).1.bits

lemma mod_of_phs (h : phs (r+1) y = phs (r+1) x) : y%2 = x%2 := by
  rw [phs_succ,phs_succ] at h
  rw [Nat.mod_two_of_bodd,Nat.mod_two_of_bodd,(List.cons.inj h).1]

#print axioms four_bits
#print axioms four_bits'
#print axioms pads_copy
#print axioms decode_pads
#print axioms bits_right
#print axioms bits_left
end Kol.Pairs
