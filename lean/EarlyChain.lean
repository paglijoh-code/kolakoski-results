import EarlyReduce

/-! early-atoms: the common canonical reduction of two copies, and why it stops far below the
level of the word. -/
namespace Kol.Early
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Desc Filter
/-- `Red x z y i u v c`: after i steps of the common reduction, the word on (x,z] and its copy
after cut y have become the word on (u,v] and its copy after cut c. A step is made only on a word
of length at least two; it adds the forced letters at the ends and passes to the run lengths. -/
inductive Red (x z y : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | zero : Red x z y 0 x z y
  | succ {i u v c u' v' c' : ℕ} (h : Red x z y i u v c) (long : u+2 ≤ v) (d : Decoded u v u' v')
      (e : P c'+u = c+P u') (s : At (i+1) u' v' c') : Red x z y (i+1) u' v' c'

variable {a b c r t u v w x y z i j k m n s A B D J K M N ℓ u' v' c' H : ℕ}

/-- What is preserved. -/
structure Good (i u v c : ℕ) : Prop where
  pos : 1 ≤ u
  pos' : 1 ≤ c
  le : u ≤ v
  copy : At i u v c

lemma step_ends (d : Decoded x z u v) :
    P u ≤ x+1 ∧ x ≤ P u ∧ P v ≤ z ∧ z ≤ P v+1 := by
  have a := P_next u
  have b := d.first
  have c := d.next
  have e := d.last
  refine ⟨b,by omega,?_,by omega⟩
  rcases Nat.eq_zero_or_pos v with rfl | p
  · rw [show P 0 = 0 by decide]; omega
  · have f := d.prev (v-1) (by omega)
    have g := P_next (v-1)
    rw [Nat.sub_add_cancel p] at g
    omega

/-- The ends of one step, for both copies: at most one pad is trimmed on each side. -/
lemma step_both (g : Good i u v c) (long : u+2 ≤ v) (d : Decoded u v u' v')
    (e : P c'+u = c+P u') (s : At (i+1) u' v' c') :
    Good (i+1) u' v' c' ∧ v'-u' < v-u ∧
    (P u' ≤ u+1 ∧ u ≤ P u' ∧ P v' ≤ v ∧ v ≤ P v'+1) ∧
    (P c' ≤ c+1 ∧ c ≤ P c' ∧ P (c'+(v'-u')) ≤ c+(v-u) ∧ c+(v-u) ≤ P (c'+(v'-u'))+1) := by
  obtain ⟨u1,uv,-⟩ := reduce_at (r := i) g.pos long d
  obtain ⟨a1,a2,a3,a4⟩ := step_ends d
  have m := P_mono uv
  have q := (at_expand s uv).2
  have c1 : 1 ≤ c' := by
    by_contra! l
    obtain rfl : c' = 0 := by omega
    rw [show P 0 = 0 by decide] at e
    have := g.pos'
    omega
  refine ⟨⟨u1,c1,uv,s⟩,?_,⟨a1,a2,a3,a4⟩,by omega,by omega,by omega,by omega⟩
  by_contra! l
  have n := d.next
  have o : u'+(v'-u') = v' := by omega
  have p : 1 ≤ v'-u' := by omega
  have r := P_succ u'
  have t := P_mono (show u'+1 ≤ v' by omega)
  have w := spread (u'+1) (v'-(u'+1))
  rw [show u'+1+(v'-(u'+1)) = v' by omega] at w
  omega

/-- The next step always exists. -/
lemma step_ex (g : Good i u v c) (long : u+2 ≤ v) : ∃ u' v' c', Decoded u v u' v' ∧
    P c'+u = c+P u' ∧ At (i+1) u' v' c' := by
  obtain ⟨u',v',d⟩ := decoded_ex (z := v) g.pos
  obtain ⟨c',s,e⟩ := (reduce_at (r := i) g.pos long d).2.2 c g.pos' g.copy
  exact ⟨u',v',c',d,e,s⟩

/-- Everything known after i steps. -/
structure Facts (x z y i u v c : ℕ) : Prop where
  good : Good i u v c
  order : x < y → u < c
  lo : left^[i] u ≤ x
  hi : z ≤ right^[i] v
  inner : P^[i] v ≤ z
  lo' : left^[i] c ≤ y
  hi' : y+(z-x) ≤ right^[i] (c+(v-u))
  inner' : P^[i] (c+(v-u)) ≤ y+(z-x)

lemma Red.facts (g : Good 0 x z y) (h : Red x z y i u v c) : Facts x z y i u v c := by
  induction h with
  | zero =>
    exact ⟨g,id,le_rfl,le_rfl,le_rfl,le_rfl,by simp,by simp⟩
  | @succ i u v c u' v' c' _ long d e s f =>
    obtain ⟨g',_,⟨a1,a2,a3,a4⟩,b1,b2,b3,b4⟩ := step_both f.good long d e s
    refine ⟨g',fun l => ?_,?_,?_,?_,?_,?_,?_⟩
    · have := f.order l
      by_contra! q
      have := P_mono q
      omega
    · rw [Function.iterate_succ_apply]
      exact ((lm.iterate i) (by show P u'-1 ≤ u; omega)).trans f.lo
    · rw [Function.iterate_succ_apply]
      exact f.hi.trans ((rm.iterate i) (by show v ≤ P v'+1; omega))
    · rw [Function.iterate_succ_apply]
      exact (iter_mono i a3).trans f.inner
    · rw [Function.iterate_succ_apply]
      exact ((lm.iterate i) (by show P c'-1 ≤ c; omega)).trans f.lo'
    · rw [Function.iterate_succ_apply]
      exact f.hi'.trans ((rm.iterate i) (by show c+(v-u) ≤ P (c'+(v'-u'))+1; omega))
    · rw [Function.iterate_succ_apply]
      exact (iter_mono i b3).trans f.inner'

/-- **The reduction ends** at a word of length at most one. -/
theorem Red.ends (g : Good 0 x z y) : ∀ w i u v c, v-u ≤ w → Red x z y i u v c →
    ∃ t p q p', Red x z y t p q p' ∧ q ≤ p+1 := by
  intro w
  induction w with
  | zero => exact fun i u v c l h => ⟨i,u,v,c,h,by omega⟩
  | succ w ih =>
    intro i u v c l h
    by_cases long : u+2 ≤ v
    · obtain ⟨u',v',c',d,e,s⟩ := step_ex (h.facts g).good long
      have := (step_both (h.facts g).good long d e s).2.1
      exact ih _ _ _ _ (by omega) (h.succ long d e s)
    · exact ⟨i,u,v,c,h,by omega⟩

/-- Every earlier stage occurs, with a word of length at least two. -/
lemma Red.prior (h : Red x z y t u v c) : ∀ i < t, ∃ u' v' c', Red x z y i u' v' c' ∧ u'+2 ≤ v' := by
  induction h with
  | zero => exact fun i l => absurd l (by omega)
  | @succ j u v c _ _ _ h long _ _ _ ih =>
    intro i l
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | rfl
    · exact ih i l
    · exact ⟨u,v,c,h,long⟩

/-! ### The seven-site cover -/

lemma cover_left (h : left^[t] x ≤ a) : P^[t] (x-3) ≤ a-1 := by
  rcases Nat.lt_or_ge x 3 with l | l
  · rw [show x-3 = 0 by omega,iter_zero]; exact Nat.zero_le _
  · have := pad_left3 (lo := x-3) (x := x) (by omega) t
    omega

lemma cover_right (h : b ≤ right^[t] z) : b ≤ P^[t] (z+3) := by
  have := pad_right3 (z := z) le_rfl t
  omega

/-! ### The reduction stops far below the level of the word -/

/-- One precision decides later supply for all short intervals. -/
lemma decide_supply (B : ℕ) : ∃ R, ∀ x z, x ≤ z → z ≤ B → Hit R x z → Supply x z := by
  have one (p : ℕ × ℕ) : ∃ R, p.1 ≤ p.2 → Hit R p.1 p.2 → Supply p.1 p.2 := by
    by_cases h : ∃ R, ¬ Hit R p.1 p.2
    · obtain ⟨R,h⟩ := h
      exact ⟨R,fun _ g => absurd g h⟩
    · push Not at h
      exact ⟨0,fun l _ => (hit_supply l).mp h⟩
  choose f hf using one
  refine ⟨((Finset.range (B+1)) ×ˢ (Finset.range (B+1))).sup f,fun x z xz zB h => ?_⟩
  exact hf (x,z) xz (h.weaken (Finset.le_sup (f := f) (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by simp only; omega),Finset.mem_range.mpr (by simp only; omega)⟩)))

/-- Rows far below level J are short. -/
lemma low_row (h : Least n J) (hn : 1 ≤ n) (A E : ℕ) (hC : 6*A+E ≤ J) :
    A*Kol.u (J-(6*A+E)+E) ≤ 2*n := by
  have a := iter_grow (6*A) (Kol.u (J-(6*A+E)+E))
  rw [row_iter,show J-(6*A+E)+E+6*A = J by omega] at a
  have b := h.le hn
  by_cases l : 3 ≤ Kol.u (J-(6*A+E)+E)
  · have : A*Kol.u (J-(6*A+E)+E) ≤ A*(6*(Kol.u (J-(6*A+E)+E)/3)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : 6*A*(Kol.u (J-(6*A+E)+E)/3) = A*(6*(Kol.u (J-(6*A+E)+E)/3)) := by ring
    omega
  · have two := u_ge (J-(6*A+E)+E)
    have z : J-(6*A+E)+E = 0 := by omega
    have c := u_ge J
    rw [z]
    change A*2 ≤ _
    omega

/-- **The number of steps stays far below the level** of the word, uniformly. -/
theorem steps_far (U : Unbounded) (M D K C : ℕ) : ∃ N, ∀ n ≥ N, F (n+1) ≤ F n+D →
    ∀ J, Least n J → ∀ x z y t u v c, Good 0 x z y → x < y → x ≤ M*n → z ≤ x+n → n ≤ K*(z-x) →
    Red x z y t u v c → t+C ≤ J := by
  obtain ⟨R,N,far⟩ := long_hit U M D (2*K)
  let A := 4*K+1
  let G := 6*A+3+C
  let H := 6*(M+1)
  obtain ⟨R',dec⟩ := decide_supply (Kol.u (G+H))
  refine ⟨N+Kol.u (R'+G+1)+3,fun n hn hd J L x z y t u v c g xy xM zn len red => ?_⟩
  by_contra! late
  have n1 : 3 ≤ n := by omega
  have JG : R'+G < J := by
    by_contra! l
    have := row_mono (show J ≤ R'+G+1 by omega)
    have := L.1
    omega
  obtain ⟨u,v,c,red,long⟩ := red.prior (J-G) (by omega)
  have f := red.facts g
  have top : v ≤ Kol.u (G+H) := by
    by_contra! l
    have a := Kol.Weight.iter_lt (J-G) l
    rw [row_iter,show G+H+(J-G) = J+H by omega] at a
    have := f.inner
    have := L.far n1 (M+1)
    have e : (M+1)*n = M*n+n := by ring
    change _ ≤ Kol.u (J+H) at this
    omega
  have small : A*P^[J-G] 7 ≤ 2*n := by
    have a := low_row L (by omega) A (3+C) (by omega)
    have b : P^[J-G] 7 ≤ Kol.u (J-(6*A+(3+C))+(3+C)) := by
      rw [show (7:ℕ) = Kol.u 3 by decide +kernel,row_iter]
      exact row_mono (by omega)
    exact (Nat.mul_le_mul_left _ b).trans a
  have small' : 2*K*P^[J-G] 7 ≤ n := by
    have : A*P^[J-G] 7 = 2*(2*K*P^[J-G] 7)+P^[J-G] 7 := by simp only [A]; ring
    omega
  have K0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | p
    · omega
    · exact p
  have short : 2*P^[J-G] 7 ≤ z-x := by
    have : K*(2*P^[J-G] 7) ≤ K*(z-x) := by
      calc _ = 2*K*P^[J-G] 7 := by ring
        _ ≤ _ := small'.trans len
    exact Nat.le_of_mul_le_mul_left this K0
  have pos7 : 7 ≤ P^[J-G] 7 := iter_large _ _
  have v4 : 4 < v := by
    by_contra! l
    have a := f.hi.trans ((rm.iterate (J-G)) l)
    have b := pad_right3 (z := 4) (hi := 7) le_rfl (J-G)
    omega
  have hit : Hit (J-G) u v := ⟨c,f.order xy,f.good.copy⟩
  have sup : Supply (max 4 u) v := dec _ _ (by omega) top
    ((hit.weaken (by omega)).sub (le_max_right _ _) (by omega) le_rfl)
  have wide := (full_test (a := max 4 u) (b := v) (by omega) (by omega) (J-G) R).mpr
    ((hit_supply (by omega)).mpr sup _)
  have hi := f.hi
  have lo' : left^[J-G] (max 4 u) ≤ max x (P^[J-G] 7) := by
    rcases le_total 4 u with q | q
    · rw [max_eq_right q]; exact f.lo.trans (le_max_left _ _)
    · rw [max_eq_left q]
      exact ((left_le_iter 4 (J-G)).trans (iter_mono (J-G) (by omega))).trans (le_max_right _ _)
  have M1 : n ≤ M*n := by
    rcases Nat.eq_zero_or_pos M with rfl | p
    · have := g.pos; omega
    · exact Nat.le_mul_of_pos_left n p
  have P7 : P^[J-G] 7 ≤ n := by
    have : P^[J-G] 7 ≤ 2*K*P^[J-G] 7 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have a3 := grows (show 3 ≤ max 4 u by omega) (J-G)
  have both : z-x ≤ 2*(right^[J-G] v-left^[J-G] (max 4 u)) := by omega
  refine far n (by omega) hd _ _ (by omega) (by omega) (by omega) ?_ R le_rfl wide
  calc n ≤ K*(z-x) := len
    _ ≤ K*(2*(right^[J-G] v-left^[J-G] (max 4 u))) := Nat.mul_le_mul_left _ both
    _ = _ := by ring

#print axioms Kol.Early.Red.ends
#print axioms Kol.Early.steps_far
end Kol.Early
