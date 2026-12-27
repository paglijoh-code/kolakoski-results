import GapSwitch
import GapLocal

/-! changed-flanks: a uniform length of flank, and existence of the changed continuation. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N M B i j u v a' b' L T K : ℕ} {S : ℕ → ℕ → Prop}

/-- Every late gap has a j-th parent, itself as late as wanted. -/
lemma back (A : ¬ Supply 3 3) (H : Sup S) (hN : ∀ a, Root S a → a ≤ N) (j : ℕ) :
    ∀ K, ∃ Z, ∀ a b a' b', Nx S a b a' b' → Z ≤ a → ∃ c d c' d', Nx S c d c' d' ∧ K ≤ c ∧
      left^[j] c = a ∧ right^[j] d = b ∧ left^[j] c' = a' ∧ right^[j] d' = b' := by
  induction j with
  | zero => exact fun K => ⟨K,fun a b a' b' h l => ⟨a,b,a',b',h,l,rfl,rfl,rfl,rfl⟩⟩
  | succ j ih =>
    intro K
    obtain ⟨Z,hZ⟩ := ih K
    refine ⟨max (N+1) (right Z),fun a b a' b' h l => ?_⟩
    obtain ⟨c,d,c',d',g,rfl,rfl,rfl,rfl⟩ := Nx.parent A H hN h (by omega)
    have cZ : Z ≤ c := by
      by_contra! g
      have := P_mono g.le
      have : right Z ≤ left c := (le_max_right _ _).trans l
      unfold left right at this; omega
    obtain ⟨e,f,e',f',q,l',h1,h2,h3,h4⟩ := hZ _ _ _ _ g cZ
    exact ⟨e,f,e',f',q,l',by rw [iterate_succ_apply',h1],by rw [iterate_succ_apply',h2],
      by rw [iterate_succ_apply',h3],by rw [iterate_succ_apply',h4]⟩

/-- Late maximal intervals are longer than any prescribed length. -/
lemma long_arms (A : ¬ Supply 3 3) (H : Sup S) (R : Rows S B) (L : ℕ) :
    ∃ Z, ∀ a b a' b', Nx S a b a' b' → Z ≤ a → a+L ≤ b ∧ a'+L ≤ b' := by
  obtain ⟨N,hN⟩ := roots A H R
  obtain ⟨Z,hZ⟩ := back A H hN L 4
  refine ⟨Z,fun a b a' b' h l => ?_⟩
  obtain ⟨c,d,c',d',g,_,rfl,rfl,rfl,rfl⟩ := hZ a b a' b' h l
  have m {c d : ℕ} (g : Mx S c d) : left^[L] c+L ≤ right^[L] d := by
    have := own_margin (show 3 ≤ c by have := g.1; omega) L
    have := right_mono g.2.1 L
    omega
  exact ⟨m g.1,m g.2.1⟩

lemma shape_pos (h : Shape b a') : a' = b+4 := (kinds h).1

/-- A D gap keeps its parity for one more step. -/
lemma paired_step (G : Good S M) (h : Nx S a b a' b') (l : M ≤ a) (pos : b < a') (d : IsD b) :
    right b%2 = b%2 := (three_steps G h l pos d).2.1

lemma d_or_next (G : Good S M) (h : Nx S a b a' b') (l : M ≤ a) (pos : b < a') (d : ¬ IsD b) :
    IsD (right b) := by
  rcases (kinds (run_on G h l pos 0).2.2).2.2 with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,_,e⟩ | ⟨_,_,e⟩
  · exact (d e).elim
  · exact (d e).elim
  · exact e
  · exact e

/-- Each parity change in either direction happens within a bounded number of steps, and lands
on a gap 1221. -/
theorem switches (A : ¬ Supply 3 3) (G : Good S M) : ∃ R, ∀ a b a' b', Nx S a b a' b' → M ≤ a →
    b < a' → ∀ e : Bool, ∃ i < R, (right^[i] b).bodd = e ∧ (right^[i+1] b).bodd = !e ∧
      IsD (right^[i+1] b) := by
  obtain ⟨R,hR⟩ := gap_runs A G
  refine ⟨R+R,fun a b a' b' h l pos e => ?_⟩
  obtain ⟨i0,l0,e0⟩ := hR a b a' b' h l pos e
  obtain ⟨h0,m0,s0⟩ := run_on G h l pos i0
  have ex : ∃ n, (right^[n] (right^[i0] b)).bodd = !e := by
    obtain ⟨n,_,q⟩ := hR _ _ _ _ h0 m0 (by have := shape_pos s0; omega) (!e)
    exact ⟨n,q⟩
  have bound : Nat.find ex < R := by
    obtain ⟨n,ln,q⟩ := hR _ _ _ _ h0 m0 (by have := shape_pos s0; omega) (!e)
    exact (Nat.find_min' ex q).trans_lt ln
  have spec := Nat.find_spec ex
  have least := fun m => Nat.find_min ex (m := m)
  generalize Nat.find ex = n at bound spec least
  cases n with
  | zero => rw [iterate_zero_apply,e0] at spec; cases e <;> cases spec
  | succ n =>
    have q := least n (Nat.lt_succ_self n)
    rw [← iterate_add_apply] at spec q
    rw [show n+1+i0 = n+i0+1 by omega] at spec
    have q' : (right^[n+i0] b).bodd = e := by
      revert q; cases (right^[n+i0] b).bodd <;> cases e <;> simp
    refine ⟨n+i0,by omega,q',spec,?_⟩
    obtain ⟨h1,m1,s1⟩ := run_on G h l pos (n+i0)
    have p1 := shape_pos s1
    rw [iterate_succ_apply'] at spec ⊢
    refine d_or_next G h1 m1 (by omega) fun d => ?_
    have := bodd_mod (paired_step G h1 m1 (by omega) d)
    rw [spec,q'] at this
    cases e <;> cases this

lemma pad_width (xy : x ≤ y) (hx : 3 ≤ x) (j : ℕ) :
    right^[j] y+2 ≤ left^[j] x+2^j*(y-x+2) := by
  induction j with
  | zero => rw [pow_zero,one_mul]; show y+2 ≤ x+_; omega
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ]
    have w := pads_le xy j
    have g : ∀ a n, P (a+n) ≤ P a+2*n := fun a n => by
      induction n with
      | zero => exact le_rfl
      | succ n ih => have := P_next (a+n); rw [← Nat.add_assoc]; omega
    have := g (left^[j] x) (right^[j] y-left^[j] x)
    rw [Nat.add_sub_cancel' w] at this
    have := left3' hx j
    have := le_P (left^[j] x)
    change P (right^[j] y)+1+2 ≤ P (left^[j] x)-1+_
    generalize 2^j = p at *
    have : p*2*(y-x+2) = 2*(p*(y-x+2)) := by ring
    omega

lemma suffix_word (lm : m ≤ L) (Lx : L ≤ x) (Ly : L ≤ y)
    (w : seg (y-L) y = seg (x-L) x) : seg (y-m) y = seg (x-m) x := by
  have e := congrArg (List.drop (L-m)) w
  rw [PL.seg_drop,PL.seg_drop] at e
  rwa [show y-L+(L-m) = y-m by omega,show x-L+(L-m) = x-m by omega] at e

lemma prefix_word (lm : m ≤ L) (w : seg y (y+L) = seg x (x+L)) :
    seg y (y+m) = seg x (x+m) := by
  have e := congrArg (List.take m) w
  rwa [PL.seg_take (by omega),PL.seg_take (by omega)] at e

/-- Precise late copies of the cut before a failing site change its letter. -/
lemma must_change (h : ¬ Strong x (x+1)) :
    ∃ r Y, ∀ y ≥ Y, phs r y = phs r x → k y ≠ k x := by
  by_contra! g
  refine h fun r N => ?_
  obtain ⟨y,ly,e,l⟩ := g r (x+N+1)
  refine ⟨y-x,by omega,by omega,?_,by rw [show x+(y-x) = y by omega]; exact e.symm⟩
  rw [show x+(y-x) = y by omega,show x+1+(y-x) = y+1 by omega,seg_single,seg_single,l]

lemma must_change' (hx : 1 ≤ x) (h : ¬ Strong (x-1) x) :
    ∃ r Y, ∀ y ≥ Y, phs r y = phs r x → k (y-1) ≠ k (x-1) := by
  by_contra! g
  refine h fun r N => ?_
  obtain ⟨y,ly,e,l⟩ := g r (x+N+1)
  have e' : phs r (y-1) = phs r (x-1) := by
    apply (Dek.phs_step_iff l).mp
    rwa [Nat.sub_add_cancel hx,Nat.sub_add_cancel (by omega)]
  refine ⟨y-x,by omega,by omega,?_,by rw [show x-1+(y-x) = y-1 by omega]; exact e'.symm⟩
  have s : ∀ z, 1 ≤ z → seg (z-1) z = [k (z-1)] := fun z hz => by
    have := seg_single (z-1); rwa [Nat.sub_add_cancel hz] at this
  rw [show x-1+(y-x) = y-1 by omega,show x+(y-x) = y by omega,s x hx,s y (by omega),l]

/-- The outcome at the left flank, with one length for all late gaps. -/
theorem changed_right (A : ¬ Supply 3 3) (R : Rows Strong B) (rad : ℕ) : ∃ L Z, ∀ a b a' b',
    Nx Strong a b a' b' → Z ≤ a → b < a' → a+L ≤ b ∧
      (∃ Y, ∀ y ≥ Y, seg (y-L) y = seg (b-L) b → k y ≠ k b →
        rad ≤ y ∧ Strong (y-rad) (y+rad)) ∧
      (∃ r Y, ∀ y ≥ Y, phs r y = phs r b → k y ≠ k b) ∧
      ∀ r N, ∃ y ≥ N, phs r y = phs r b ∧ seg (y-L) y = seg (b-L) b ∧ k y ≠ k b := by
  obtain ⟨M,G⟩ := good A sup_strong R
  obtain ⟨N,hN⟩ := roots A sup_strong R
  obtain ⟨N4,h4⟩ := four_bits sup_strong G
  obtain ⟨R1,hR⟩ := switches A G
  let J := max 4 rad+R1+1
  obtain ⟨Z1,h1⟩ := back A sup_strong hN J (max M 5)
  let L := 2^J*4
  obtain ⟨Z2,h2⟩ := long_arms A sup_strong R L
  refine ⟨L,max Z1 (max Z2 4),fun a b a' b' h l pos => ?_⟩
  have aL := (h2 a b a' b' h (by omega)).1
  have fail : ¬ Strong b (b+1) := h.cut sup_strong A (Nat.le_succ b) (Nat.lt_succ_self b) pos
    (by omega)
  have ch := must_change fail
  refine ⟨aL,?_,ch,?_⟩
  · obtain ⟨c,d,c',d',g,lc,rfl,rfl,rfl,rfl⟩ := h1 a b a' b' h (by omega)
    have cd := g.1.2.1
    have p0 : d < c' := by
      by_contra! q
      have := pads_le q J
      omega
    obtain ⟨i,hi,e0,e1,D⟩ := hR c d c' d' g (by omega) p0 false
    obtain ⟨g1,m1,s1⟩ := run_on G g (by omega) p0 (i+1)
    have T := three_steps G g1 m1 (by have := shape_pos s1; omega) D
    have b5 : 5 ≤ right^[i+1] d := by have := right_far' d (i+1); omega
    obtain ⟨j,hj⟩ : ∃ j, J = j+(i+1) := ⟨J-(i+1),by omega⟩
    have j4 : 4 ≤ j := by omega
    have jr : rad ≤ j := by omega
    have end' : right^[j] (right^[i+1] d) = right^[J] d := by rw [hj,iterate_add_apply _ j (i+1)]
    have ep : right^[i+1] d = P (right^[i] d)+1 := iterate_succ_apply' _ _ _
    have k1 : k (right^[i+1] d-1) = false := by rw [ep,Nat.add_sub_cancel,k_P,e0]
    have k2 : k (right^[i+1] d-2) = true := by
      rw [ep,show P (right^[i] d)+1-2 = P (right^[i] d)-1 by omega,SQ.k_pred_P (by
        by_contra! q
        have : right^[i] d = 0 := by omega
        rw [ep,this] at b5
        have : P 0 = 0 := P_zero
        omega),e0]; rfl
    have o : right^[i+1] d%2 = 1 := by
      rw [Nat.mod_two_of_bodd,e1]; rfl
    have k0 : k (right^[i+1] d) = false := (letters_D D).1
    have p : right^[2] (right^[i+1] d)%2 = right^[3] (right^[i+1] d)%2 := T.2.2.2.symm
    generalize right^[i+1] d = u at *
    have wid := pad_width (show u-2 ≤ u by omega) (show 3 ≤ u-2 by omega) j
    have own := pads_le (show u-2 ≤ u by omega) j
    rw [show u-(u-2)+2 = 4 by omega] at wid
    have pw : 2^j ≤ 2^J := Nat.pow_le_pow_right (by omega) (by omega)
    have Ldef : L = 2^J*4 := rfl
    refine ⟨right^[j] N4+L+3,fun y hy w ne => ?_⟩
    rw [← end'] at w ne aL
    have wj := suffix_word (m := right^[j] u-left^[j] (u-2)) (by omega) (by omega) (by omega) w
    have t := test_right h4 b5 o k2 k1 k0 p j4 (c := y-(right^[j] u-left^[j] (u-2))) (by omega)
      (by rw [Nat.sub_add_cancel (by omega),wj]; congr 1; omega) (Nat.sub_add_cancel (by omega)).symm
      (by omega) ne
    exact ⟨by omega,t.2.sub (by omega) (by omega) (by omega)⟩
  · intro r N
    obtain ⟨r0,Y,hY⟩ := ch
    have s : Strong (b-L) b := h.1.2.2.1.sub (by omega) (by omega) le_rfl
    obtain ⟨t,lt,sh⟩ := s (max r r0) (N+Y+1)
    have at1 := (shift_at (Nat.sub_le b L) t sh.pos).1 sh
    have bits := (at1.sub (Nat.sub_le b L) le_rfl le_rfl).bits
    rw [show b-L+t+(b-(b-L)) = b+t by omega] at bits
    refine ⟨b+t,by omega,truncBits (le_max_left _ _) bits,?_,
      hY _ (by omega) (truncBits (le_max_right _ _) bits)⟩
    rw [show b+t-L = b-L+t by omega]; exact sh.eq.symm

/-- The outcome at the right flank. -/
theorem changed_left (A : ¬ Supply 3 3) (R : Rows Strong B) (rad : ℕ) : ∃ L Z, ∀ a b a' b',
    Nx Strong a b a' b' → Z ≤ a → b < a' → a'+L ≤ b' ∧
      (∃ Y, ∀ y ≥ Y, seg y (y+L) = seg a' (a'+L) → k (y-1) ≠ k (a'-1) →
        rad ≤ y ∧ Strong (y-rad) (y+rad)) ∧
      (∃ r Y, ∀ y ≥ Y, phs r y = phs r a' → k (y-1) ≠ k (a'-1)) ∧
      ∀ r N, ∃ y ≥ N, phs r y = phs r a' ∧ seg y (y+L) = seg a' (a'+L) ∧
        k (y-1) ≠ k (a'-1) := by
  obtain ⟨M,G⟩ := good A sup_strong R
  obtain ⟨N,hN⟩ := roots A sup_strong R
  obtain ⟨N4,h4⟩ := four_bits' sup_strong G
  obtain ⟨R1,hR⟩ := switches A G
  let J := max 4 rad+R1+1
  obtain ⟨Z1,h1⟩ := back A sup_strong hN J (max M 5)
  let L := 2^J*4
  obtain ⟨Z2,h2⟩ := long_arms A sup_strong R L
  refine ⟨L,max Z1 (max Z2 5),fun a b a' b' h l pos => ?_⟩
  have aL := (h2 a b a' b' h (by omega)).2
  have ab := h.1.2.1
  have fail : ¬ Strong (a'-1) a' := h.cut sup_strong A (Nat.sub_le _ _) pos (by omega) (by omega)
  have ch := must_change' (by omega) fail
  refine ⟨aL,?_,ch,?_⟩
  · obtain ⟨c,d,c',d',g,lc,rfl,rfl,rfl,rfl⟩ := h1 a b a' b' h (by omega)
    have cd := g.1.2.1
    have p0 : d < c' := by
      by_contra! q
      have := pads_le q J
      omega
    obtain ⟨i,hi,e0,e1,D⟩ := hR c d c' d' g (by omega) p0 true
    obtain ⟨g0,m0,s0⟩ := run_on G g (by omega) p0 i
    obtain ⟨g1,m1,s1⟩ := run_on G g (by omega) p0 (i+1)
    have q0 := shape_pos s0
    have q1 := shape_pos s1
    have T := three_steps G g1 m1 (by omega) D
    have q3 := shape_pos (run_on G g1 m1 (by omega) 2).2.2
    have q4 := shape_pos (run_on G g1 m1 (by omega) 3).2.2
    have b5 : 5 ≤ right^[i+1] d := by have := right_far' d (i+1); omega
    obtain ⟨j,hj⟩ : ∃ j, J = j+(i+1) := ⟨J-(i+1),by omega⟩
    have j4 : 4 ≤ j := by omega
    have jr : rad ≤ j := by omega
    have end' : left^[j] (left^[i+1] c') = left^[J] c' := by rw [hj,iterate_add_apply _ j (i+1)]
    have ep : left^[i+1] c' = P (left^[i] c')-1 := iterate_succ_apply' _ _ _
    have po : (left^[i] c').bodd = true := by rw [q0]; simpa [Nat.bodd_add] using e0
    have k1 : k (left^[i+1] c') = false := by
      rw [ep,SQ.k_pred_P (by
        by_contra! q
        have : left^[i] c' = 0 := by omega
        rw [this] at po; cases po),po]; rfl
    have k2 : k (left^[i+1] c'+1) = true := by
      rw [ep,Nat.sub_add_cancel (by omega),k_P,po]
    have o : left^[i+1] c'%2 = 0 := by
      have : right^[i+1] d%2 = 0 := by rw [Nat.mod_two_of_bodd,e1]; rfl
      omega
    have k0 : k (left^[i+1] c'-1) = false := by
      rw [q1]; exact (letters_D D).2.2.2
    have p : left^[2] (left^[i+1] c')%2 = left^[3] (left^[i+1] c')%2 := by
      have := T.2.2.2
      rw [q3,q4]; omega
    have u5 : 5 ≤ left^[i+1] c' := by omega
    clear q3 q4 T q0 po ep q1 s1 g1
    generalize left^[i+1] c' = u at *
    have wid := pad_width (show u ≤ u+2 by omega) (show 3 ≤ u by omega) j
    have own := pads_le (show u ≤ u+2 by omega) j
    rw [show u+2-u+2 = 4 by omega] at wid
    have pw : 2^j ≤ 2^J := Nat.pow_le_pow_right (by omega) (by omega)
    have Ldef : L = 2^J*4 := rfl
    refine ⟨right^[j] (max N4 4)+1,fun y hy w ne => ?_⟩
    rw [← end'] at w ne
    have wj := prefix_word (m := right^[j] (u+2)-left^[j] u) (by omega) w
    rw [Nat.add_sub_cancel' own] at wj
    have t := test_left (N := max N4 4) (fun x hx => h4 x (by omega)) (le_max_right _ _) u5 o k2
      k1 k0 p j4 wj (by omega) ne
    exact ⟨by omega,t.2.sub (by omega) (by omega) (by omega)⟩
  · intro r N
    obtain ⟨r0,Y,hY⟩ := ch
    have s : Strong a' (a'+L) := h.2.1.2.2.1.sub le_rfl (by omega) aL
    obtain ⟨t,lt,sh⟩ := s (max r r0) (N+Y+1)
    have bits := sh.bits.symm
    refine ⟨a'+t,by omega,truncBits (le_max_left _ _) bits,?_,
      hY _ (by omega) (truncBits (le_max_right _ _) bits)⟩
    rw [show a'+t+L = a'+L+t by omega]; exact sh.eq.symm

#print axioms switches
#print axioms changed_right
#print axioms changed_left
end Kol.Pairs
