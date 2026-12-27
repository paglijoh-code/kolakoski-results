import FirstStart
import ReturnArms

/-! Finite-precision copies and decoding with both exterior neighbours. -/
namespace Kol.ReturnPads
open Kol.ReturnDirection Kol.FirstStart Kol.ReturnGaps Kol.MR Kol.RO Kol.FC

structure Shift (r a b d : ℕ) : Prop where
  pos : 0 < d
  eq : seg a b = seg (a+d) (b+d)
  bits : phs r a = phs r (a+d)

def Copy (r a b : ℕ) := ∃ d, Shift r a b d
def Supply (a b : ℕ) := ∀ r, Copy r a b

variable {r a b d x z : ℕ}

lemma Shift.inner (h : Shift r a b d) (lo : a ≤ x) (xz : x ≤ z) (hi : z ≤ b) :
    Shift r x z d := by
  have same : seg a (a+(b-a)) = seg (a+d) (a+d+(b-a)) := by
    rw [show a+(b-a) = b by omega,show a+d+(b-a) = b+d by omega,h.eq]
  have e := seg_sub same lo (show x+(z-x) ≤ a+(b-a) by omega)
  rw [show x+(z-x) = z by omega,show x-a+(a+d) = x+d by omega,
      show x+d+(z-x) = z+d by omega] at e
  have t := transport same h.bits (show x-a ≤ b-a by omega)
  rw [show a+(x-a) = x by omega,show a+d+(x-a) = x+d by omega] at t
  exact ⟨h.pos,e,t⟩

lemma Shift.letter (h : Shift r a b d) (lo : a ≤ x) (hi : x < b) :
    k x = k (x+d) := by
  have e := (h.inner lo (Nat.le_succ x) hi).eq
  rw [seg_single,show x+1+d = x+d+1 by omega,seg_single] at e
  exact (List.cons.inj e).1

lemma Shift.change (h : Shift r a b d) (lo : a < x) (hi : x < b) (hx : bd x) :
    bd (x+d) := by
  apply (bd_iff (by omega)).mpr
  have e := (bd_iff (by omega : 1 ≤ x)).mp hx
  rw [show x+d-1 = x-1+d by omega,← h.letter (by omega) (by omega),← h.letter lo.le hi]
  exact e

lemma decode {l u : ℕ} (h : Shift r l u d) (_ha : 1 ≤ a) (ab : a ≤ b)
    (lo : l < P a) (hi : P b < u) :
    ∃ e, Shift (r+1) a b e ∧ P (a+e) = P a+d ∧ P (b+e) = P b+d := by
  have mono := P_mono ab
  obtain ⟨c,hc⟩ := h.change lo (by omega) ⟨a,rfl⟩
  obtain ⟨f,hf⟩ := h.change (by omega : l < P b) hi ⟨b,rfl⟩
  have pos := h.pos
  have ac : a < c := P_lt_iff.mp (by omega)
  have cf : c ≤ f := P_le_iff.mp (by omega)
  have bit : a.bodd = c.bodd := by
    rw [← k_P,← k_P,hc]
    exact h.letter lo.le (by omega)
  have inner := h.inner lo.le mono hi.le
  have eq : seg a b = seg c f := by
    apply E_inj a.bodd
    rw [E_seg ab,bit,E_seg cf,hc,hf,inner.eq]
  have len := congrArg List.length eq
  rw [length_seg,length_seg] at len
  refine ⟨c-a,⟨by omega,?_,?_⟩,?_,?_⟩
  · rw [show a+(c-a) = c by omega,show b+(c-a) = f by omega,eq]
  · rw [show a+(c-a) = c by omega,phs_succ,phs_succ,bit,hc,inner.bits]
  · rwa [show a+(c-a) = c by omega]
  · rwa [show b+(c-a) = f by omega]

theorem decode_pad (ha : 1 ≤ a) (ab : a ≤ b) (h : Copy r (left a) (right b)) :
    Copy (r+1) a b := by
  obtain ⟨d,s⟩ := h
  obtain ⟨e,h',_⟩ := decode s ha ab (by unfold left; have := le_P a; omega) (Nat.lt_succ_self _)
  exact ⟨e,h'⟩

lemma prev_double (x : ℕ) (hx : 2 ≤ x) :
    k (x-1) = true ↔ k (P x-2) = k (P x-1) := by
  have t := same_run (r := true) (v := x) (i := 0)
    (fun _ => by omega) (fun _ => by rw [span_zero]; have := le_P x; omega)
  rw [span_zero] at t
  exact t

lemma Shift.extend_both (h : Shift r a b d) (ha : 1 ≤ a) (ab : a ≤ b)
    (lo : k (a-1) = k (a+d-1)) (hi : k b = k (b+d)) :
    Shift r (a-1) (b+1) d := by
  have e : k (a-1) = k (a-1+d) := by rwa [show a-1+d = a+d-1 by omega]
  refine ⟨h.pos,?_,?_⟩
  · have wrap (i j : ℕ) (hij : i+1 ≤ j) :
        seg i (j+1) = [k i] ++ seg (i+1) j ++ [k j] := by
      rw [← seg_single,← seg_single,seg_append (by omega) hij,seg_append (by omega) (by omega)]
    rw [show b+1+d = b+d+1 by omega,wrap (a-1) b (by omega),wrap (a-1+d) (b+d) (by omega),
      e,hi,show a-1+1 = a by omega,show a-1+d+1 = a+d by omega,h.eq]
  · apply (Dek.phs_step_iff e).mp
    rw [show a-1+1 = a by omega,show a-1+d+1 = a+d by omega,h.bits]

theorem exterior (ha : 2 ≤ a) (ab : a ≤ b)
    (h : Copy r (left a-1) (right b+1)) : Copy (r+1) (a-1) (b+1) := by
  obtain ⟨d,s⟩ := h
  unfold left right at s
  have hpa := le_P a
  have pm := P_mono ab
  obtain ⟨e,p,h₁,h₂⟩ := decode s (by omega : 1 ≤ a) ab (by omega) (by omega)
  refine ⟨e,p.extend_both (by omega) ab ?_ ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [prev_double _ ha,prev_double _ (by omega),h₁,
      show P a+d-2 = P a-2+d by omega, show P a+d-1 = P a-1+d by omega,
      ← s.letter (by omega) (by omega),← s.letter (by omega) (by omega)]
  · apply Bool.eq_iff_iff.mpr
    rw [SQ.run_len,SQ.run_len,h₂,show P b+d+1 = P b+1+d by omega,
      ← s.letter (by omega) (by omega),← s.letter (by omega) (by omega)]


lemma Copy.weaken {s : ℕ} (h : Copy r a b) (le : s ≤ r) : Copy s a b := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,h.pos,h.eq,(col_eq_iff _ _ _).mpr ?_⟩
  exact fun i hi => (col_eq_iff _ _ _).mp h.bits i (hi.trans_le le)

lemma iter_order (ab : a ≤ b) (j : ℕ) : left^[j] a ≤ right^[j] b := by
  induction j with
  | zero => exact ab
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (Nat.sub_le _ _).trans ((P_mono ih).trans (Nat.le_succ _))

theorem exterior_many (ha : 3 ≤ a) (ab : a ≤ b) (j : ℕ)
    (h : Copy r (left^[j] a-1) (right^[j] b+1)) :
    Copy (r+j) (a-1) (b+1) := by
  induction j generalizing r with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
    rw [show r+(j+1) = r+1+j by omega]
    exact ih (exterior (by have := grows ha j; omega) (iter_order ab j) h)

lemma from_repeat {y n j : ℕ} (ha : 3 ≤ a) (ab : a ≤ b) (xy : x < y)
    (same : seg x (x+n) = seg y (y+n)) (lo : x < left^[j] a)
    (hi : right^[j] b < x+n) : Copy j (a-1) (b+1) := by
  have h : Shift 0 x (x+n) (y-x) := by
    refine ⟨by omega,?_,rfl⟩
    rwa [show x+(y-x) = y by omega,show x+n+(y-x) = y+n by omega]
  have s := h.inner (show x ≤ left^[j] a-1 by omega)
    (show left^[j] a-1 ≤ right^[j] b+1 by have := iter_order ab j; omega)
    (by omega)
  simpa using exterior_many (r := 0) ha ab j ⟨_,s⟩

lemma extend22 (h : Copy r 7 9) : Copy r 6 10 := by
  obtain ⟨d,s⟩ := h
  have first : k (7+d) = true := by rw [← s.letter (by decide) (by decide)]; decide
  have last : k (8+d) = true := by rw [← s.letter (by decide) (by decide)]; decide
  have l := no_222 (6+d)
  have u := no_222 (7+d)
  rw [show 6+d+1 = 7+d by omega,show 6+d+2 = 8+d by omega,first,last] at l
  rw [show 7+d+1 = 8+d by omega,show 7+d+2 = 9+d by omega,first,last] at u
  simp only [Bool.true_eq_false, or_false, false_or] at l u
  refine ⟨d,s.extend_both (by decide) (by decide) ?_ ?_⟩
  · rw [show 7+d-1 = 6+d by omega,l]; decide
  · rw [u]; decide

lemma at_five {y n j : ℕ} (ha : a = 7 ∨ a = 8) (xy : x < y)
    (same : seg x (x+n) = seg y (y+n)) (lo : x < left^[j] a)
    (hi : right^[j] a < x+n) : Copy (j+1) 5 5 := by
  have h := from_repeat (by omega : 3 ≤ a) (le_refl a) xy same lo hi
  rcases ha with rfl | rfl
  · exact decode_pad (by decide) le_rfl h
  · have t : Copy (j+1) 5 6 := decode_pad (by decide) (by decide) (extend22 h)
    obtain ⟨d,s⟩ := t
    exact ⟨d,s.inner le_rfl le_rfl (by decide)⟩

theorem no_later (lack : ¬ Supply 5 5) :
    ∃ J, ∀ j ≥ J, ∀ a : ℕ, a = 7 ∨ a = 8 → ∀ x n, x < left^[j] a →
      right^[j] a < x+n → ∀ y, x < y → seg x (x+n) ≠ seg y (y+n) := by
  unfold Supply at lack
  push Not at lack
  obtain ⟨J,missing⟩ := lack
  exact ⟨J,fun j hj _ ha _ _ lo hi _ xy eq =>
    missing ((at_five ha xy eq lo hi).weaken (by omega))⟩

/-- The right endpoint of a copy of [5,9] extends by a forced one. -/
lemma extend_right (h : Copy r 5 9) : Copy r 5 10 := by
  obtain ⟨d,s⟩ := h
  have first : k (7+d) = true := by rw [← s.letter (by decide) (by decide)]; decide
  have last : k (8+d) = true := by rw [← s.letter (by decide) (by decide)]; decide
  have u := no_222 (7+d)
  rw [show 7+d+1 = 8+d by omega,show 7+d+2 = 9+d by omega,first,last] at u
  simp only [Bool.true_eq_false, false_or] at u
  refine ⟨d,s.pos,?_,s.bits⟩
  rw [← seg_append (by decide : 5 ≤ 9) (by decide : 9 ≤ 10),
    ← seg_append (show 5+d ≤ 9+d by omega) (show 9+d ≤ 10+d by omega),
    show 10+d = 9+d+1 by omega,seg_single (9+d),u,s.eq]
  rfl

theorem at_three {y n i : ℕ} (xy : x < y) (same : seg x (x+n) = seg y (y+n))
    (lo : x < left^[i] 6) (hi : right^[i] 8 < x+n) : Copy (i+2) 3 3 := by
  have h := from_repeat (by decide : 3 ≤ 6) (by decide : 6 ≤ 8) xy same lo hi
  have p : Copy (i+1) 4 6 := decode_pad (by decide) (by decide) (extend_right h)
  exact decode_pad (by decide) le_rfl p

def A (i : ℕ) := left^[i] 5
def B (i : ℕ) := right^[i] 8
def sample (i : ℕ) := B i + 1 - A i

lemma stepA (i : ℕ) : A (i+1) = left (A i) := Function.iterate_succ_apply' _ _ _
lemma stepB (i : ℕ) : B (i+1) = right (B i) := Function.iterate_succ_apply' _ _ _

lemma step6 (i : ℕ) : A (i+1) = left^[i] 6 := by
  unfold A
  rw [Function.iterate_succ_apply]
  rfl

lemma lowerA (i : ℕ) : 5+i ≤ A i := grows (by decide : 3 ≤ 5) i

lemma lengths (i : ℕ) : A i + 2*i + 3 ≤ B i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have := SQ.P_add_ge (show A i ≤ B i by omega)
    have := le_P (B i)
    have := P_mono (show A i ≤ B i by omega)
    have := le_P (A i)
    have := lowerA i
    rw [stepA,stepB]
    unfold left right
    omega

lemma sample_mono : Monotone sample := by
  apply monotone_nat_of_le_succ
  intro i
  have h := lengths i
  have := SQ.P_add_ge (show A i ≤ B i by omega)
  have := P_mono (show A i ≤ B i by omega)
  unfold sample
  rw [stepA,stepB]
  unfold left right
  omega

def UniqueAt (x n : ℕ) := ∀ y, seg x (x+n) = seg y (y+n) → y = x

theorem sampled_lower (lack : ¬ Supply 3 3) :
    ∃ I, ∀ i ≥ I, ∀ x < A (i+1), UniqueAt x (sample i) := by
  unfold Supply at lack
  push Not at lack
  obtain ⟨J,miss⟩ := lack
  have no (i : ℕ) (late : J ≤ i) (x y n : ℕ) (ord : x < y)
      (lo : x < A (i+1)) (hi : B i < x+n) : seg x (x+n) ≠ seg y (y+n) := by
    rw [step6] at lo
    exact fun eq => miss ((at_three ord eq lo hi).weaken (by omega))
  have cover (i : ℕ) (late : J ≤ i) (x : ℕ) (lo : x < A (i+1)) :
      x < A J ∨ ∃ j, J ≤ j ∧ j ≤ i ∧ A j ≤ x ∧ x < A (j+1) := by
    induction i,late using Nat.le_induction with
    | base => by_cases h : x < A J; exact Or.inl h; exact Or.inr ⟨J,le_rfl,le_rfl,by omega,lo⟩
    | succ i hi ih =>
      by_cases h : x < A (i+1)
      · rcases ih h with h' | ⟨j,a,b,c,d⟩
        · exact Or.inl h'
        exact Or.inr ⟨j,a,by omega,c,d⟩
      exact Or.inr ⟨i+1,by omega,le_rfl,by omega,lo⟩
  refine ⟨J+B J+1,fun i hi x hx => ?_⟩
  have unique (a b : ℕ) (ord : a < b) (lo : a < A (i+1)) :
      seg a (a+sample i) ≠ seg b (b+sample i) := by
    rcases cover i (by omega) a lo with h | ⟨j,u,v,w,l⟩
    · have ll : A J < A (J+1) := by
        rw [stepA]
        exact left_grows (by have := lowerA J; omega)
      apply no J le_rfl a b _ ord (by omega)
      unfold sample
      have := lengths i
      omega
    · apply no j u a b _ ord l
      have := sample_mono v
      unfold sample at *
      omega
  intro y eq
  rcases lt_trichotomy x y with l | e | g
  · exact (unique x y l hx eq).elim
  · exact e.symm
  exact (unique y x g (by omega) eq.symm).elim

theorem supply_pad (ha : 1 ≤ a) (ab : a ≤ b) (s : Supply a b) :
    Supply (left a) (right b) := by
  intro m
  obtain ⟨d,p⟩ := s (m+1)
  have bit := p.bits
  rw [phs_succ,phs_succ,List.cons.injEq] at bit
  have ord := p.pos
  have inc := P_lt_iff.mpr (show a < a+d by omega)
  have endbit : b.bodd = (b+d).bodd := by
    have q := bit.1
    rw [Nat.bodd_add] at q
    rw [Nat.bodd_add]
    cases h : d.bodd <;> cases haBit : a.bodd <;> simp [h,haBit] at q ⊢
  have inner : seg (P a) (P b) = seg (P (a+d)) (P (b+d)) := by
    rw [← E_seg ab,← E_seg (show a+d ≤ b+d by omega),bit.1,p.eq]
  have len := congrArg List.length inner
  rw [length_seg,length_seg] at len
  have hpa := ha.trans (le_P a)
  have pm := P_mono ab
  have pm' := P_mono (show a+d ≤ b+d by omega)
  let e := P (a+d)-P a
  have h1 : left a+1 = P a := by unfold left; omega
  have h2 : left a+e+1 = P (a+d) := by omega
  have h3 : P b+e = P (b+d) := by omega
  have start : k (left a) = k (left a+e) := by
    rw [show left a = P a-1 from rfl,show P a-1+e = P (a+d)-1 by omega,
      SQ.k_pred_P ha,SQ.k_pred_P (by omega),bit.1]
  refine ⟨e,by omega,?_,?_⟩
  · have wrap (i j : ℕ) (hij : i+1 ≤ j) :
        seg i (j+1) = [k i] ++ seg (i+1) j ++ [k j] := by
      rw [← seg_single,← seg_single,seg_append (by omega) hij,seg_append (by omega) (by omega)]
    unfold right
    rw [show P b+1+e = P (b+d)+1 by omega,
      wrap _ _ (by omega),wrap (left a+e) _ (by omega),start,h1,h2,inner,k_P,k_P,endbit]
  · apply (Dek.phs_step_iff start).mp
    rw [h1,h2,bit.2]

def D (i : ℕ) := right^[i] 10
def gain (i : ℕ) := min (A (i+1)-A i) (D i-B i)

lemma stepD (i : ℕ) : D (i+1) = right (D i) := Function.iterate_succ_apply' _ _ _

lemma supplied_bands (s : Supply 3 3) (i : ℕ) : Supply (A i) (D i) := by
  induction i with
  | zero =>
    have s' : Supply 4 6 := supply_pad (by decide) le_rfl s
    exact supply_pad (by decide : 1 ≤ 4) (by decide : 4 ≤ 6) s'
  | succ i ih =>
    rw [stepA,stepD]
    exact supply_pad (by have := lowerA i; omega) (iter_order (by decide : 5 ≤ 10) i) ih

lemma separation (i : ℕ) : A (i+1) ≤ D i := by
  rw [step6]
  exact iter_order (by decide : 6 ≤ 10) i

lemma room_mono : Monotone (fun j => D j - A (j+1)) := by
  apply monotone_nat_of_le_succ
  intro i
  change D i - A (i+1) ≤ D (i+1) - A (i+1+1)
  rw [stepD,stepA (i+1)]
  have := SQ.P_add_ge (separation i)
  unfold right left
  omega

lemma B_ahead {i : ℕ} (hi : 3 ≤ i) : A (i+3) ≤ B i := by
  induction i,hi using Nat.le_induction with
  | base => decide +kernel
  | succ i _ ih =>
    rw [show i+1+3 = i+3+1 by omega,stepA,stepB]
    exact (Nat.sub_le _ _).trans ((P_mono ih).trans (Nat.le_succ _))

lemma coverage {C i : ℕ} (hp : Tight C) (hi : C+10 ≤ i) :
    B i + A (i+2) ≤ D (i+1) + A i := by
  have b := B_ahead (show 3 ≤ i by omega)
  have h₁ := hp (A i)
  have h₂ := hp (A (i+1))
  have h₃ := hp (A (i+2))
  have h₄ := hp (B i)
  have h₅ := P_mono ((rm.iterate i) (by decide : 8 ≤ 10))
  change P (B i) ≤ P (D i) at h₅
  have lo := lowerA i
  have e₁ : A (i+1) = P (A i)-1 := stepA i
  have e₂ : A (i+2) = P (A (i+1))-1 := stepA (i+1)
  have e₃ : A (i+3) = P (A (i+2))-1 := stepA (i+2)
  rw [stepD]
  unfold right
  omega

lemma strip_exists (j x : ℕ) (h : A j ≤ x) : ∃ i ≥ j, A i ≤ x ∧ x < A (i+1) := by
  have ex : ∃ i, j ≤ i ∧ x < A (i+1) :=
    ⟨x+j,by omega,by have := lowerA (x+j+1); omega⟩
  let i := Nat.find ex
  have hi : j ≤ i ∧ x < A (i+1) := Nat.find_spec ex
  refine ⟨i,hi.1,?_,hi.2⟩
  rcases Nat.eq_or_lt_of_le hi.1 with eq | lt
  · rwa [← eq]
  by_contra! bad
  have prev := Nat.find_min ex (show i-1 < i by omega)
  exact prev ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩

lemma fits_band (s : Supply 3 3) {i x n : ℕ} (lo : A i ≤ x) (hi : x+n ≤ D i) :
    ∃ y > x, seg x (x+n) = seg y (y+n) := by
  obtain ⟨d,h⟩ := supplied_bands s i 0
  have pos := h.pos
  refine ⟨x+d,by omega,?_⟩
  rw [show x+d+n = x+n+d by omega]
  exact (h.inner lo (by omega) hi).eq

theorem sampled_upper {C : ℕ} (hp : Tight C) (s : Supply 3 3)
    {i : ℕ} (hi : C+10 ≤ i) (x : ℕ)
    (region : A (i+1) ≤ x ∨ (A i ≤ x ∧ x < A i + gain i)) :
    ∃ y > x, seg x (x+sample i) = seg y (y+sample i) := by
  have l := lengths i
  rcases region with late | early
  · obtain ⟨j,hj,low,up⟩ := strip_exists _ _ late
    apply fits_band s low
    have room := room_mono hj
    change D (i+1) - A (i+2) ≤ D j - A (j+1) at room
    have := coverage hp hi
    unfold sample
    omega
  · apply fits_band s early.1
    unfold gain at early
    unfold sample
    omega

#print axioms sampled_upper
#print axioms no_later
#print axioms sampled_lower
end Kol.ReturnPads
