import DescShare
import FirstDiff
import HistCount
import MaxList
import WeightTree

/-! early-atoms, finite part: the common reduction of two copies of a word, long copies under
bounded increments, and uniform growth of descendants away from site 1. -/
namespace Kol.Early
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Desc Filter
variable {a b c r t u v w x y z i j k m n s A B D K M N ℓ : ℕ}

/-! ### Expanding marked copies on either side -/

lemma at_expand (h : At (r+1) a b c) (ab : a ≤ b) : At r (P a) (P b) (P c) ∧
    P (c+(b-a)) = P c+(P b-P a) := by
  have bit : c.bodd = a.bodd := by
    have := h.bits
    rw [phs_succ,phs_succ] at this
    exact (List.cons.inj this).1
  have col : phs r (P c) = phs r (P a) := by
    have := h.bits
    rw [phs_succ,phs_succ] at this
    exact (List.cons.inj this).2
  have e : seg (P c) (P (c+(b-a))) = seg (P a) (P b) := by
    rw [← E_seg (Nat.le_add_right _ _),← E_seg ab,h.word,bit]
  have l := congrArg List.length e
  rw [length_seg,length_seg] at l
  have m1 := P_mono (Nat.le_add_right c (b-a))
  have m2 := P_mono ab
  have l' : P (c+(b-a)) = P c+(P b-P a) := by omega
  exact ⟨⟨by rw [← l',e],col⟩,l'⟩

lemma at_iter (ab : a ≤ b) (t : ℕ) : ∀ r, At (r+t) a b c → At r (P^[t] a) (P^[t] b) (P^[t] c) := by
  induction t with
  | zero => exact fun r h => h
  | succ t ih =>
    intro r h
    have g := ih (r+1) (by rwa [show r+1+t = r+(t+1) by omega])
    simp only [Function.iterate_succ_apply']
    exact (at_expand g (iter_mono t ab)).1

lemma iter_inj (t : ℕ) (h : P^[t] x = P^[t] y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · have := Kol.Weight.iter_lt t l; omega
  · exact l
  · have := Kol.Weight.iter_lt t l; omega

lemma left_le_iter (x t : ℕ) : left^[t] x ≤ P^[t] x := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (Nat.sub_le _ _).trans (P_mono ih)

lemma iter_zero (t : ℕ) : P^[t] 0 = 0 := Function.iterate_fixed P_zero t

lemma phs_next (h : phs (m+1) x = phs (m+1) y) :
    x.bodd = y.bodd ∧ phs m (P x) = phs m (P y) := by
  rw [phs_succ,phs_succ] at h
  exact List.cons.inj h

lemma iter_spread (k a w : ℕ) : P^[k] a+(w+k*(w/3)) ≤ P^[k] (a+w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Nat.succ_mul]
    obtain ⟨d,hd⟩ : ∃ d, P^[k] (a+w) = P^[k] a+d ∧ w+k*(w/3) ≤ d :=
      ⟨P^[k] (a+w)-P^[k] a,by omega,by omega⟩
    have := spread (P^[k] a) d
    rw [hd.1]
    omega

lemma iter_wide (hn : 3*K ≤ n) (h : n ≤ K*w) (a : ℕ) : P^[5*K] a+n ≤ P^[5*K] (a+w) := by
  have s := iter_spread (5*K) a w
  rcases Nat.lt_or_ge w 3 with l | l
  · have : K*w ≤ K*2 := Nat.mul_le_mul_left K (by omega)
    have : n = 0 := by omega
    omega
  · have : K*w ≤ K*(5*(w/3)) := Nat.mul_le_mul_left K (by omega)
    have e : 5*K*(w/3) = K*(5*(w/3)) := by ring
    omega

lemma right_ge_iter (b t : ℕ) : P^[t] b ≤ right^[t] b := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (P_mono ih).trans (Nat.le_succ _)

/-! ### Long copies under bounded increments -/

/-- No later copy of a word of length comparable to n, through a fixed number of bits. -/
theorem long_hit (U : Unbounded) (M D K : ℕ) : ∃ R N, ∀ n ≥ N, F (n+1) ≤ F n+D →
    ∀ a b, 3 ≤ a → a ≤ b → a ≤ M*n → n ≤ K*(b-a) → ∀ r ≥ R, ¬ Hit r a b := by
  obtain ⟨N,h⟩ := no_match U (2^(5*K)*M) D
  refine ⟨D+5*K,N+3*K,fun n hn d a b a3 ab am w r hr hit => ?_⟩
  have g := (full_test a3 ab (5*K) D).mpr (hit.weaken hr)
  have wide := iter_wide (by omega) w a
  rw [show a+(b-a) = b by omega] at wide
  refine h n (by omega) D le_rfl d (P^[5*K] a) ?_
    (g.sub (left_le_iter a _) (Nat.le_add_right _ _) (wide.trans (right_ge_iter b _)))
  calc _ ≤ 2^(5*K)*a := iter_double _ _
    _ ≤ 2^(5*K)*(M*n) := Nat.mul_le_mul_left _ am
    _ = _ := by ring

/-- The same for copies at any different cut. -/
theorem long_single (U : Unbounded) (M D K : ℕ) : ∃ R N, ∀ n ≥ N, F (n+1) ≤ F n+D →
    ∀ a b, a ≤ b → a ≤ M*n → n ≤ K*(b-a) → ∀ c, c ≠ a → ¬ At R a b c := by
  let K' := 4*4^D*K
  obtain ⟨N,h⟩ := second_test U (2^(5*K')*M+1) D
  refine ⟨5*K',N+3*K'+1,fun n hn d a b ab am w c ca hit => ?_⟩
  have g := at_iter ab (5*K') 0 (by rwa [Nat.zero_add])
  have wide := iter_wide (K := K) (n := n) (w := b-a) (by
    have : K ≤ K' := Nat.le_mul_of_pos_left K (by positivity)
    omega) w
  have wide := iter_spread (5*K') a (b-a)
  rw [show a+(b-a) = b by omega] at wide
  have big : 4*4^D*n ≤ 5*K'*((b-a)/3) := by
    have K1 : K ≤ K' := Nat.le_mul_of_pos_left K (by positivity)
    have w3 : 3 ≤ b-a := by
      by_contra! l
      have : K*(b-a) ≤ K*2 := Nat.mul_le_mul_left K (by omega)
      omega
    calc 4*4^D*n ≤ 4*4^D*(K*(b-a)) := Nat.mul_le_mul_left _ w
      _ = K'*(b-a) := by simp only [K']; ring
      _ ≤ K'*(5*((b-a)/3)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  refine h n (by omega) d (P^[5*K'] a) ?_ (P^[5*K'] c) (fun e => ca (iter_inj _ e)) ?_
  · calc _ ≤ 2^(5*K')*a := iter_double _ _
      _ ≤ 2^(5*K')*(M*n) := Nat.mul_le_mul_left _ am
      _ = 2^(5*K')*M*n := by ring
      _ < 2^(5*K')*M*n+n := by omega
      _ = _ := by ring
  · have := g.sub le_rfl (Nat.le_add_right _ (4*4^D*n)) (by omega)
    rwa [Nat.sub_self,Nat.add_zero] at this

/-! ### Consequences of unbounded row counts -/

lemma family_card {G : ℕ → ℕ → Prop} {S : Finset (ℕ × ℕ)} (h : Family G a b S) :
    S.card ≤ b-a := by
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq e => ?_)
  · have := h.lo p hp
    have := h.lt p hp
    have := h.hi p hp
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  · by_contra ne
    have := h.lt p hp
    have := h.lt q hq
    have e : p.1 = q.1 := e
    rcases h.apart p hp q hq ne with l | l <;> omega

/-- Cut 3 lacks later supply. -/
theorem three_bad (U : Unbounded) : ¬ Supply 3 3 := by
  intro s
  obtain ⟨i,S,f,c⟩ := U 3
  have card := family_card f
  have i2 : 2 ≤ i := by
    by_contra! l
    have : i = 0 ∨ i = 1 := by omega
    rcases this with e | e <;> subst e
    · rw [show Kol.u (0+1) = 3 by decide,show Kol.u 0 = 2 by decide] at card; omega
    · rw [show Kol.u (1+1) = 5 by decide,show Kol.u 1 = 3 by decide] at card; omega
  have cover : left^[i] 3 ≤ Kol.u i ∧ Kol.u (i+1) ≤ right^[i] 3 := by
    clear f card
    induction i, i2 using Nat.le_induction with
    | base => decide +kernel
    | succ i _ ih =>
      have e1 := row_iter i 1
      have e2 := row_iter (i+1) 1
      rw [Function.iterate_one] at e1 e2
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← e1,← e2]
      exact ⟨(lm ih.1).trans (Nat.sub_le _ _),(P_mono ih.2).trans (Nat.le_succ _)⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have lt := f.lt p hp
  refine f.bad p hp ((hit_supply lt.le).mp fun r => ?_)
  exact ((full_test le_rfl le_rfl i r).mpr ((hit_supply le_rfl).mpr s _)).sub
    (cover.1.trans (f.lo p hp)) lt.le ((f.hi p hp).trans cover.2)

/-- Unbounded row counts exclude a linear bound along a subsequence. -/
theorem not_linear (U : Unbounded) (C : ℝ) : ∃ N, ∀ n ≥ N, C*n < F n := by
  obtain ⟨q,hq⟩ := exists_nat_ge C
  obtain ⟨i,S,f,c⟩ := U (7*(16*q+17)+13)
  have i1 : 1 ≤ i := by
    by_contra! l
    obtain rfl : i = 0 := by omega
    have card := family_card f
    rw [show Kol.u (0+1) = 3 by decide,show Kol.u 0 = 2 by decide] at card
    omega
  obtain ⟨m,hm,g⟩ := later_growth i1 f
  obtain ⟨N,g⟩ := eventually_atTop.mp g
  refine ⟨N+8,fun n hn => ?_⟩
  have a := g n (by omega)
  have b : (16*q+16)*(n/8) ≤ (m-1)*(n/8) := Nat.mul_le_mul_right _ (by omega)
  have d : (q+1)*n ≤ (q+1)*(16*(n/8)) := Nat.mul_le_mul_left _ (by omega)
  have e : (16*q+16)*(n/8) = (q+1)*(16*(n/8)) := by ring
  have k : (q+1)*n ≤ F n := by omega
  have k : ((q:ℝ)+1)*n ≤ F n := by exact_mod_cast k
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  nlinarith

/-! ### Uniform growth away from site 1 -/

lemma false_of (h : phs m x = phs m y) (hj : j < m) : (P^[j] x).bodd = (P^[j] y).bodd :=
  (Hist.phs_iff m).mp h j hj

/-- A site other than site 1 is not a single descendant line for arbitrarily many levels. -/
lemma unary_bound (U : Unbounded) : ∃ g, ∀ y ≥ 1, P^[g] y+2 ≤ P^[g] (y+1) := by
  obtain ⟨R,h⟩ := no_hit le_rfl (three_bad U)
  refine ⟨R+4,fun y hy => ?_⟩
  by_contra! l
  have w (i : ℕ) (hi : i ≤ R+4) : P^[i] (y+1) = P^[i] y+1 := by
    have a := Kol.Weight.iter_lt i (Nat.lt_succ_self y)
    have b := iter_spread (R+4-i) (P^[i] y) (P^[i] (y+1)-P^[i] y)
    rw [show P^[i] y+(P^[i] (y+1)-P^[i] y) = P^[i] (y+1) by
      have : P^[i] y < P^[i] (y+1) := a
      omega,← Function.iterate_add_apply,← Function.iterate_add_apply,
      show R+4-i+i = R+4 by omega] at b
    have : P^[i] y < P^[i] (y+1) := a
    omega
  have one (i : ℕ) (hi : i < R+4) : k (P^[i] y) = false := by
    have e := w (i+1) hi
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',w i hi.le,P_succ] at e
    cases q : k (P^[i] y)
    · rfl
    · rw [q] at e; simp [val] at e
  have zero (i : ℕ) (hi : i < R+3) : (P^[i] y).bodd = false := by
    have := one (i+1) (by omega)
    rwa [Function.iterate_succ_apply',k_P] at this
  have c0 : phs (R+3) y = phs (R+3) 0 := (Hist.phs_iff _).mpr fun i hi => by
    change (P^[i] y).bodd = (P^[i] 0).bodd
    rw [zero i hi,iter_zero]
    rfl
  have c1 : phs (R+3) (y+1) = phs (R+3) (0+1) :=
    (Dek.phs_step_iff ((one 0 (by omega)).trans (by decide))).mpr c0
  obtain ⟨b1,c1⟩ := phs_next (m := R+2) c1
  have c2 : phs (R+2) (P (y+1)+1) = phs (R+2) (P (0+1)+1) :=
    (Dek.phs_step_iff (by rw [k_P,k_P,b1])).mpr c1
  have c2 := (phs_next (m := R+1) c2).2
  have y2 := P_mono (show 2 ≤ y+1 by omega)
  have y3 := P_mono (show 4 ≤ P (y+1)+1 by rw [show P 2 = 3 by decide] at y2; omega)
  refine h (R+1) (by omega) ⟨P (P (y+1)+1),?_,?_,c2⟩
  · rw [show P 4 = 6 by decide] at y3; omega
  · simp [seg_self]

/-- Width two becomes at least three within two generations. -/
lemma two_wide (h : x+2 ≤ y) : P (P x)+3 ≤ P (P y) := by
  have m := P_mono (P_mono h)
  have e1 := P_succ x
  have e2 := P_succ (x+1)
  cases q1 : k x
  · cases q2 : k (x+1)
    · rw [q1] at e1
      rw [q2] at e2
      have e1 : P (x+1) = P x+1 := e1
      have e2 : P (x+2) = P x+1+1 := by
        have : P (x+1+1) = P (x+1)+1 := e2
        rw [e1] at this
        exact this
      have f1 := P_succ (P x)
      have f2 := P_succ (P x+1)
      rw [k_P] at f1
      rw [← e1,k_P,Nat.bodd_succ,e1] at f2
      rw [e2] at m
      cases b : x.bodd <;> rw [b] at f1 f2 <;> simp [val] at f1 f2 <;> omega
    · rw [q2] at e2
      have e2 : P (x+2) = P (x+1)+2 := e2
      have := P_lt_succ x
      have := spread (P x) 3
      have := P_mono (show P x+3 ≤ P (x+2) by omega)
      omega
  · rw [q1] at e1
    have e1 : P (x+1) = P x+2 := e1
    have l : P (x+1) < P (x+2) := P_lt_succ (x+1)
    have := spread (P x) 3
    have := P_mono (show P x+3 ≤ P (x+2) by omega)
    omega

/-- **Uniform growth.** After enough generations every site except site 1 has at least L
descendants. -/
theorem uniform_growth (U : Unbounded) (L : ℕ) : ∃ g, ∀ m ≥ g, ∀ y ≥ 1,
    P^[m] y+L ≤ P^[m] (y+1) := by
  obtain ⟨g,h⟩ := unary_bound U
  have grow (y : ℕ) (hy : 1 ≤ y) (i : ℕ) : P^[i+(g+2)] y+(3+i) ≤ P^[i+(g+2)] (y+1) := by
    induction i with
    | zero =>
      rw [Nat.zero_add,show g+2 = g+1+1 by omega]
      simp only [Function.iterate_succ_apply']
      exact two_wide (h y hy)
    | succ i ih =>
      rw [show i+1+(g+2) = i+(g+2)+1 by omega,Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      have a := P_mono ih
      have b := spread (P^[i+(g+2)] y) (3+i)
      omega
  refine ⟨L+(g+2),fun m hm y hy => ?_⟩
  have := grow y hy (m-(g+2))
  rw [show m-(g+2)+(g+2) = m by omega] at this
  omega

end Kol.Early
#print axioms Kol.Early.long_hit
#print axioms Kol.Early.long_single
#print axioms Kol.Early.three_bad
#print axioms Kol.Early.not_linear
#print axioms Kol.Early.uniform_growth
