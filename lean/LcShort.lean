import LcHang
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# local-comparison, Lemma 8: the diameter is at most B·n·2^√n

A path of cost k with unit costs is a word of length k in g₁, g₂ and their inverses.
-/

namespace Kol.Lc.Schr
open List

lemma Fc_le (k : ℕ) : ∀ L a b, L ≤ 2*k+1 → Fc L a b+2*a+2*b ≤ (4*a+3*b)*2^k := by
  induction k with
  | zero =>
    intro L a b h
    have : L = 0 ∨ L = 1 := by omega
    rcases this with rfl | rfl <;> simp only [Fc] <;> omega
  | succ k ih =>
    intro L a b h
    match L,h with
    | 0,_ =>
      have := Nat.mul_le_mul_left (4*a+3*b) (Nat.one_le_two_pow (n := k+1))
      simp only [Fc]; omega
    | 1,_ =>
      have := Nat.mul_le_mul_left (4*a+3*b) (Nat.one_le_two_pow (n := k+1))
      simp only [Fc]; omega
    | L+2,h =>
      have := ih L (2*a) (2*b) (by omega)
      have e : (4*(2*a)+3*(2*b))*2^k = (4*a+3*b)*2^(k+1) := by rw [pow_succ]; ring
      rw [e] at this
      simp only [Fc]; omega

/-- Unit costs. -/
abbrev Pu := Pa (g false) (g true) 1 1

/-- A word gives a path. -/
lemma pu_ap (w : Wo) (y : Ray) : Pu w.length y (ap w y) := by
  induction w with
  | nil => exact .nil _
  | cons l w ih =>
    obtain ⟨c,i⟩ := l
    change Pu (w.length+1) y (le1 _ (ap w y))
    cases i <;> cases c
    · exact ih.s
    · exact ih.t
    · refine Pa.si ?_
      change Pu _ y (g false (C (g false (C (ap w y))))); rwa [g_inv]
    · refine Pa.ti ?_
      change Pu _ y (g true (C (g true (C (ap w y))))); rwa [g_inv]

lemma pu_word {k : ℕ} {y z : Ray} (h : Pu k y z) : ∃ w : Wo, w.length = k ∧ ap w y = z := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | s _ ih => obtain ⟨w,l,e⟩ := ih; exact ⟨(false,false)::w,by simp [l],by rw [← e]; rfl⟩
  | si _ ih =>
    obtain ⟨w,l,e⟩ := ih
    refine ⟨(false,true)::w,by simp [l],?_⟩
    change C (g false (C (ap w _))) = _
    rw [e,inv_g]
  | t _ ih => obtain ⟨w,l,e⟩ := ih; exact ⟨(true,false)::w,by simp [l],by rw [← e]; rfl⟩
  | ti _ ih =>
    obtain ⟨w,l,e⟩ := ih
    refine ⟨(true,true)::w,by simp [l],?_⟩
    change C (g true (C (ap w _))) = _
    rw [e,inv_g]

lemma ag_ap_iff (w : Wo) {n : ℕ} {x y : Ray} : Ag n (ap w x) (ap w y) ↔ Ag n x y := by
  refine ⟨fun h => ?_,ag_ap w⟩
  have := ag_ap (iv w) h
  rwa [iv_ap,iv_ap] at this

/-- y and z first differ at place i. -/
def Df (i : ℕ) (y z : Ray) : Prop := Ag i y z ∧ ¬ Ag (i+1) y z

lemma Df.ap {i : ℕ} {y z : Ray} (h : Df i y z) (w : Wo) : Df i (ap w y) (ap w z) :=
  ⟨ag_ap w h.1,fun q => h.2 ((ag_ap_iff w).1 q)⟩
lemma Df.ne {i : ℕ} {y z : Ray} (h : Df i y z) : y i ≠ z i := fun e => h.2 (h.1.succ e)

def zr : Ray := fun _ => false

/-- The first change of the ray 111… at place i costs at most K. -/
def Tl (i K : ℕ) : Prop := ∃ w : Wo, w.length ≤ K ∧ Df i zr (ap w zr)

lemma Tl.mono {i K K' : ℕ} (h : Tl i K) (l : K ≤ K') : Tl i K' := by
  obtain ⟨w,h1,h2⟩ := h
  exact ⟨w,h1.trans l,h2⟩

lemma hg_of (l : ℕ) : ∀ z : Ray, (∀ i < l, z i = false) → z l = true →
    ∃ b c u, z = hg l b c u := by
  induction l with
  | zero =>
    intro z _ h
    refine ⟨z 1,z 2,tl (tl (tl z)),?_⟩
    funext i
    match i with
    | 0 => exact h
    | 1 => rfl
    | 2 => rfl
    | i+3 => rfl
  | succ l ih =>
    intro z h h'
    obtain ⟨b,c,u,e⟩ := ih (tl z) (fun i hi => h (i+1) (by omega)) h'
    refine ⟨b,c,u,?_⟩
    rw [hg,← e,← h 0 (Nat.succ_pos _)]; exact (co_tl z).symm

lemma hg_ge (l : ℕ) (b c : Bool) (u : Ray) (i : ℕ) : hg l b c u (l+3+i) = u i := by
  induction l with
  | zero => rw [show 0+3+i = i+1+1+1 by omega]; rfl
  | succ l ih => rw [show l+1+3+i = (l+3+i)+1 by omega]; exact ih
lemma hg_lt (l : ℕ) (b c : Bool) (u v : Ray) : Ag (l+3) (hg l b c u) (hg l b c v) := by
  induction l with
  | zero =>
    intro i hi
    match i,hi with
    | 0,_ => rfl
    | 1,_ => rfl
    | 2,_ => rfl
  | succ l ih => exact ih.co false

lemma de_two (i b c : Bool) : ∃ j, de (s2 (j ^^ i) b c) = true := by
  have := (types i b c).2.2.2.2
  cases h : de (s2 i b c)
  · rw [h] at this; exact ⟨true,by simpa using this⟩
  · exact ⟨false,by simpa using h⟩

/-- **Step 3.** One more change, further down. -/
lemma Tl.next {i K : ℕ} (h : Tl i K) (r L : ℕ) (hL : L ≤ 2*r+1) :
    Tl (i+3+L) (2*K+160*2^r) := by
  obtain ⟨w,h1,h2⟩ := h
  set z := ap w zr with hz
  have h0 (j : ℕ) (hj : j < i) : z j = false := (h2.1 j hj).symm
  have h0' : z i = true := by
    have := h2.ne
    change false ≠ z i at this
    revert this; cases z i <;> simp
  obtain ⟨b,c,u,e⟩ := hg_of i z h0 h0'
  obtain ⟨j,hj⟩ := de_two i.bodd b c
  have ht := types (j ^^ i.bodd) b c
  set s := s2 (j ^^ i.bodd) b c with hs
  set t := s2 (!(j ^^ i.bodd)) b c with ht'
  have e1 : ep s = true := ht.2.2.2.1
  have e2 : ep t = true := (types (!(j ^^ i.bodd)) b c).2.2.2.1
  have e3 : de t = false := by rw [ht.2.2.2.2,hj]; rfl
  obtain ⟨k,hk,u',p,ag,ne⟩ := flip_at L s (s++t) 16 32 u e1 hj
    (by rw [ep_append,e1,e2]; rfl) (by rw [de_append,hj,e3]; rfl)
  have ms (u : Ray) : hg i b c (ap s u) = ap (mm j) (hg i b c u) := (hang b c u i j).symm
  have mt (u : Ray) : hg i b c (ap t u) = ap (mm (!j)) (hg i b c u) := by
    rw [hang b c u i (!j),ht']; congr 3; cases j <;> cases i.bodd <;> rfl
  have lm (j : Bool) : (mm j).length = 16 := by cases j <;> rfl
  have p' : Pu k z (hg i b c u') := by
    rw [e]
    refine p.map (hg i b c) (fun y => ?_) (fun y => ?_)
    · rw [ms]
      have := pu_ap (mm j) (hg i b c y)
      rwa [lm] at this
    · rw [ap_append,ms,mt,← ap_append]
      have := pu_ap (mm j++mm (!j)) (hg i b c y)
      rwa [length_append,lm,lm] at this
  obtain ⟨v,lv,ev⟩ := pu_word p'
  have hF := Fc_le r L 16 32 hL
  have liv (w : Wo) : (iv w).length = w.length := by
    induction w with
    | nil => rfl
    | cons l w ih => rw [iv,length_append,ih]; rfl
  refine ⟨iv w++(v++w),?_,?_⟩
  · rw [length_append,length_append,liv,lv]; omega
  · have d : Df (i+3+L) z (hg i b c u') := by
      rw [e]
      constructor
      · intro q hq
        by_cases c1 : q < i+3
        · exact hg_lt i b c u u' q c1
        · obtain ⟨q',rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c1)
          rw [hg_ge,hg_ge]; exact ag q' (by omega)
      · intro q
        have := q (i+3+L) (Nat.lt_succ_self _)
        rw [hg_ge,hg_ge,ne] at this
        revert this; cases u L <;> simp
    have := d.ap (iv w)
    rw [hz,iv_ap] at this
    rw [ap_append,ap_append,ev]; exact this

lemma Tl.zero : Tl 0 2 := ⟨[wA],by simp,fun i hi => absurd hi (Nat.not_lt_zero _),fun h => by
  have := h 0 (Nat.succ_pos _)
  rw [← co_tl zr,ap_co] at this
  revert this; decide⟩
lemma Tl.one : Tl 1 2 := by
  refine ⟨[wa,wB],by simp,?_⟩
  have e : zr = co false (co false zr) := by
    funext i; match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 => rfl
  have e' : ap [wa,wB] zr = co false (co true (ap (sec (sec [wa,wB] false) false) zr)) := by
    conv_lhs => rw [e]
    rw [ap_co,ap_co]; rfl
  rw [e']
  constructor
  · intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  · intro h; exact absurd (h 1 (by omega)) (by simp [zr,co])
lemma Tl.two : Tl 2 2 := by
  refine ⟨[wA,wA],by simp,?_⟩
  have e : zr = co false (co false (co false zr)) := by
    funext i; match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | i+3 => rfl
  have e' : ap [wA,wA] zr =
      co false (co false (co true (ap (sec (sec (sec [wA,wA] false) false) false) zr))) := by
    conv_lhs => rw [e]
    rw [ap_co,ap_co,ap_co]; rfl
  rw [e']
  constructor
  · intro i hi
    match i,hi with
    | 0,_ => rfl
    | 1,_ => rfl
  · intro h; exact absurd (h 2 (by omega)) (by simp [zr,co])

lemma Tl.all (k : ℕ) : ∀ i ≤ k*k+3*k, Tl i (2^k*(2+160*k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi
    match k,ih,hi with
    | 0,_,hi => obtain rfl : i = 0 := by omega
                exact Tl.zero.mono (by norm_num)
    | k+1,ih,hi =>
      have e1 : (k+1)*(k+1)+3*(k+1) = k*k+3*k+(2*k+4) := by ring
      have e2 : 2^(k+1)*(2+160*(k+1)) = 2*(2^k*(2+160*k))+320*2^k := by ring
      have p := Nat.one_le_two_pow (n := k)
      by_cases c : i ≤ k*k+3*k
      · exact (ih k (Nat.lt_succ_self _) i c).mono (by omega)
      by_cases c' : k*k+3*k+3 ≤ i
      · obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le c'
        exact ((ih k (Nat.lt_succ_self _) _ le_rfl).next k L (by omega)).mono (by omega)
      match k,ih,hi,c,c',e1,e2,p with
      | 0,_,_,c,c',_,_,_ =>
        have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl
        · exact Tl.one.mono (by norm_num)
        · exact Tl.two.mono (by norm_num)
      | k+1,ih,hi,c,c',e1,e2,p =>
        have e3 : (k+1)*(k+1)+3*(k+1) = k*k+3*k+(2*k+4) := by ring
        obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (show k*k+3*k+3 ≤ i by omega)
        have e4 : 2^(k+1)*(2+160*(k+1)) = 2*(2^k*(2+160*k))+320*2^k := by ring
        refine ((ih k (by omega) _ le_rfl).next (k+1) L (by omega)).mono ?_
        omega

/-- The total cost of the first n places. -/
lemma sum_all (k : ℕ) : ∃ f : ℕ → ℕ, (∀ i ≤ k*k+3*k, Tl i (f i)) ∧
    ∑ i ∈ Finset.range (k*k+3*k+1), f i ≤ 640*(k+1)^2*2^k := by
  induction k with
  | zero => exact ⟨fun _ => 2,fun i hi => by
      obtain rfl : i = 0 := by omega
      exact Tl.zero,by simp⟩
  | succ k ih =>
    obtain ⟨f,h1,h2⟩ := ih
    refine ⟨fun i => if i ≤ k*k+3*k then f i else 2^(k+1)*(2+160*(k+1)),fun i hi => ?_,?_⟩
    · change Tl i (if _ then _ else _)
      split
      · exact h1 i ‹_›
      · exact Tl.all (k+1) i hi
    · rw [show (k+1)*(k+1)+3*(k+1)+1 = (k*k+3*k+1)+(2*k+4) by ring,Finset.sum_range_add]
      have a : ∑ i ∈ Finset.range (k*k+3*k+1),
          (if i ≤ k*k+3*k then f i else 2^(k+1)*(2+160*(k+1))) =
          ∑ i ∈ Finset.range (k*k+3*k+1), f i := Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi
        exact ite_eq_left (by omega)
      have b : ∑ i ∈ Finset.range (2*k+4),
          (if k*k+3*k+1+i ≤ k*k+3*k then f (k*k+3*k+1+i) else 2^(k+1)*(2+160*(k+1))) =
          (2*k+4)*(2^(k+1)*(2+160*(k+1))) := by
        rw [Finset.sum_congr rfl fun i _ => ite_eq_right (by omega)]
        simp
      rw [a,b]
      refine (Nat.add_le_add_right h2 _).trans ?_
      have : 640*(k+1)^2*2^k+(2*k+4)*(2^(k+1)*(2+160*(k+1))) =
        (640*(k+1)^2+(2*k+4)*(2*(2+160*(k+1))))*2^k := by rw [pow_succ]; ring
      rw [this,show 640*(k+1+1)^2*2^(k+1) = 640*(k+1+1)^2*2*2^k by rw [pow_succ]; ring]
      refine Nat.mul_le_mul_right _ ?_
      nlinarith

/-- Any string is reached from 11…1, at the total cost. -/
lemma reach {f : ℕ → ℕ} (y : Ray) (n : ℕ) (h : ∀ i < n, Tl i (f i)) :
    ∃ w : Wo, w.length ≤ ∑ i ∈ Finset.range n, f i ∧ Ag n (ap w zr) y := by
  induction n with
  | zero => exact ⟨[],by simp,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨w,l,e⟩ := ih fun i hi => h i (hi.trans (Nat.lt_succ_self _))
    rw [Finset.sum_range_succ]
    by_cases c : ap w zr n = y n
    · exact ⟨w,l.trans (Nat.le_add_right _ _),e.succ c⟩
    · obtain ⟨v,lv,dv⟩ := h n (Nat.lt_succ_self _)
      refine ⟨w++v,by rw [length_append]; omega,?_⟩
      have d := dv.ap w
      rw [ap_append]
      refine (d.1.symm.trans e).succ ?_
      have := d.ne
      revert this c
      cases ap w zr n <;> cases ap w (ap v zr) n <;> cases y n <;> simp

/-- **Lemma 8.** Any two strings of n ≥ 1 letters are joined by a path of at most B·n·2^√n steps
y – g₁y and y – g₂y. (The strings are the first n letters of the rays y and z.) -/
theorem lemma_eight : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ y z : Ray, ∃ k : ℕ,
    (k : ℝ) ≤ B*n*2^(√(n : ℝ)) ∧ ∃ z', Ag n z' z ∧ Pu k y z' := by
  refine ⟨5120,by norm_num,fun n hn y z => ?_⟩
  obtain ⟨k,h1,h2⟩ : ∃ k, n ≤ k*k+3*k+1 ∧ (k*k ≤ n ∧ (k+1)^2 ≤ 4*n) := by
    have ex : ∃ k, n ≤ k*k+3*k+1 := ⟨n,by nlinarith⟩
    classical
    refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with q | q
    · rw [q]; omega
    · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le q
      have := Nat.find_min ex (m := m) (by omega)
      rw [hm]
      constructor <;> nlinarith
  obtain ⟨f,f1,f2⟩ := sum_all k
  obtain ⟨u,lu,eu⟩ := reach (f := f) y n fun i hi => f1 i (by omega)
  obtain ⟨v,lv,ev⟩ := reach (f := f) z n fun i hi => f1 i (by omega)
  have s : ∑ i ∈ Finset.range n, f i ≤ 640*(k+1)^2*2^k :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono h1)).trans f2
  have p := (pu_ap u zr).symm.trans (pu_ap v zr)
  -- move the start of the path from u·111… to y
  obtain ⟨w,lw,ew⟩ := pu_word p
  refine ⟨w.length,?_,ap w y,?_,pu_ap w y⟩
  · have a : w.length ≤ 5120*n*2^k := by
      rw [lw]
      calc _ ≤ 2*(640*(k+1)^2*2^k) := by omega
        _ ≤ 2*(640*(4*n)*2^k) := by gcongr; exact h2.2
        _ = _ := by ring
    have b : (2 : ℝ)^k ≤ 2^(√(n : ℝ)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.le_sqrt_of_sq_le ?_)
      rw [pow_two]; exact_mod_cast h2.1
    calc (w.length : ℝ) ≤ ((5120*n*2^k : ℕ) : ℝ) := by exact_mod_cast a
      _ = 5120*n*2^k := by push_cast; rfl
      _ ≤ _ := by gcongr
  · have := ag_ap w eu
    rw [ew] at this
    exact this.symm.trans ev

end Kol.Lc.Schr
#print axioms Kol.Lc.Schr.lemma_eight
