import MixLimit
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! mixed-alphabets, §4: the space X is closed under shifts, exchange of letters, mirror images
and limits, and Theorem 3. -/
namespace Kol.MA
open Filter
variable {b n m D : ℕ} {p q i j : ℤ} {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} {z y : ℤ → ℕ}

/-- The rows can be numbered so that the place p gets the number 0 and the run around the place 0
of every row gets the number 0. -/
lemma Rows.norm (h : Rows b r c) (b1 : 1 < b) (p : ℤ) : ∃ r' c', Rows b r' c' ∧
    (∀ m, r' 0 m = r 0 (p+m)) ∧ ∀ i, -(b:ℤ) < c' i 0 ∧ c' i 0 ≤ 0 := by
  choose I J hJ e using fun i => (h.der i).cover
  let s : ℕ → ℤ := fun n => Nat.rec p (fun i q => I i q) n
  have sS (i : ℕ) : s (i+1) = I i (s i) := rfl
  refine ⟨fun i m => r i (s i+m),fun i m => c i (s (i+1)+m)-s i,
    ⟨fun i m => h.two _ _,fun i => ?_⟩,fun m => rfl,fun i => ?_⟩
  · have D := h.der i
    refine ⟨fun m => D.pos _,fun m => ?_,fun m j hj => ?_,fun m => ?_⟩
    · have := D.suc (s (i+1)+m)
      rw [add_assoc] at this
      rw [this]; ring
    · have := D.run _ j hj
      rw [show s i+(c i (s (i+1)+m)-s i+j) = c i (s (i+1)+m)+j by ring,this,add_sub_cancel]
    · have := D.ne (s (i+1)+m)
      rw [add_assoc] at this
      rwa [add_sub_cancel,add_sub_cancel]
  · have a := e i (s i)
    have l := hJ i (s i)
    have t : r (i+1) (I i (s i)) ≤ b := by rcases h.two (i+1) (I i (s i)) with w | w <;> omega
    dsimp only
    rw [sS,add_zero]
    omega

lemma Rows.cbound (h : Rows b r c) (b1 : 1 < b) (i : ℕ) (m : ℤ) :
    |c i m-c i 0| ≤ b*|m| := by
  have D := h.der i
  have t (m : ℤ) : (r (i+1) m : ℤ) ≤ b := by rcases h.two (i+1) m with w | w <;> omega
  have up (n : ℕ) : |c i n-c i 0| ≤ b*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := D.suc n
      have := t n
      rw [abs_le] at ih ⊢
      push_cast
      constructor <;> nlinarith
  have dn (n : ℕ) : |c i (-n)-c i 0| ≤ b*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := D.suc (-((n+1 : ℕ):ℤ))
      rw [show -((n+1 : ℕ):ℤ)+1 = -n by push_cast; ring] at this
      have := t (-((n+1 : ℕ):ℤ))
      rw [abs_le] at ih ⊢
      push_cast at *
      constructor <;> nlinarith
  rcases le_total 0 m with w | w
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le w
    rw [abs_of_nonneg w]; exact up n
  · obtain ⟨n,e⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg_of_nonpos w)
    obtain rfl : m = -n := by omega
    rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg n)]; exact dn n

lemma pick {α : Type*} (U : Ultrafilter ℕ) {f : ℕ → α} {s : Set α} (hs : s.Finite)
    (h : ∀ n, f n ∈ s) : ∃ v ∈ s, ∀ᶠ n in (U : Filter ℕ), f n = v :=
  (Ultrafilter.eventually_exists_mem_iff (P := fun v n => f n = v) hs).mp
    (Eventually.of_forall fun n => ⟨f n,h n,rfl⟩)

lemma let_finite (b : ℕ) : {n | Let b n}.Finite := by
  have : {n | Let b n} = {1,b} := rfl
  rw [this]; exact Set.toFinite _

/-- Limits of systems of rows along an ultrafilter. -/
theorem lim_rows (b1 : 1 < b) (U : Ultrafilter ℕ) {R : ℕ → ℕ → ℤ → ℕ} {C : ℕ → ℕ → ℤ → ℤ}
    (h : ∀ n, Rows b (R n) (C n)) (bd : ∀ n i, -(b:ℤ) < C n i 0 ∧ C n i 0 ≤ 0) :
    ∃ r c, Rows b r c ∧ ∀ i m, ∀ᶠ n in (U : Filter ℕ), R n i m = r i m := by
  choose r two hr using fun i m => pick U (let_finite b) fun n => (h n).two i m
  choose c _ hc using fun i m => pick U
    (Set.finite_Icc (-(b:ℤ)-b*|m|) (b*|m|)) (f := fun n => C n i m) fun n => by
      have a := (h n).cbound b1 i m
      have := bd n i
      rw [abs_le] at a
      exact ⟨by linarith,by linarith⟩
  refine ⟨r,c,⟨two,fun i => ⟨fun m => ?_,fun m => ?_,fun m j hj => ?_,fun m => ?_⟩⟩,hr⟩
  · exact (two _ _).pos (by omega)
  · obtain ⟨n,e,f,g⟩ := ((hc i (m+1)).and ((hc i m).and (hr (i+1) m))).exists
    rw [← e,← f,← g]; exact ((h n).der i).suc m
  · obtain ⟨n,e,f,g,a⟩ := ((hc i m).and ((hr (i+1) m).and
      ((hr i (c i m+j)).and (hr i (c i m))))).exists
    rw [← g,← a,← e]
    exact ((h n).der i).run m j (by rw [f]; exact hj)
  · obtain ⟨n,e,f,g,a⟩ := ((hc i m).and ((hc i (m+1)).and
      ((hr i (c i (m+1))).and (hr i (c i m))))).exists
    rw [← g,← a,← e,← f]
    exact ((h n).der i).ne m

/-- A sequence whose windows all stand in elements of X lies in X. -/
theorem X_lim (b1 : 1 < b) (h : ∀ N : ℕ, ∃ y ∈ XX b, ∃ p, ∀ m : ℤ, |m| ≤ N → y (p+m) = z m) :
    z ∈ XX b := by
  choose y hy p hp using h
  choose r c hr e using hy
  choose R C hR e' bd using fun n => (hr n).norm b1 (p n)
  obtain ⟨r',c',H,l⟩ := lim_rows b1 (hyperfilter ℕ) hR bd
  refine ⟨r',c',H,funext fun m => ?_⟩
  have big : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), m.natAbs ≤ n :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  obtain ⟨n,f,g⟩ := ((l 0 m).and big).exists
  rw [← f,e',e]
  exact hp n m (by rw [abs_le]; omega)

/-- The shift by p places. -/
def Sh (p : ℤ) (z : ℤ → ℕ) (m : ℤ) : ℕ := z (p+m)

lemma XX_shift (b1 : 1 < b) (h : z ∈ XX b) (p : ℤ) : Sh p z ∈ XX b := by
  obtain ⟨r,c,h,rfl⟩ := h
  obtain ⟨r',c',h',e,-⟩ := h.norm b1 p
  exact ⟨r',c',h',funext e⟩

lemma ZD.bar {w : ℤ → ℕ} {d : ℤ → ℤ} (h : ZD z w d) (hb : b ≠ 1) (two : ∀ n, Let b (z n)) :
    ZD (fun n => MA.bar b (z n)) w d :=
  ⟨h.pos,h.suc,fun i j hj => congrArg _ (h.run i j hj),fun i e => h.ne i (by
    have := congrArg (MA.bar b) e
    rwa [bar_bar hb (two _),bar_bar hb (two _)] at this)⟩

lemma XX_bar (b1 : 1 < b) (h : z ∈ XX b) : (fun n => bar b (z n)) ∈ XX b := by
  obtain ⟨r,c,h,rfl⟩ := h
  refine ⟨fun i => Nat.casesOn i (fun n => bar b (r 0 n)) fun i => r (i+1),c,⟨fun i => ?_,
    fun i => ?_⟩,rfl⟩
  · cases i with
    | zero => exact fun n => let_bar _
    | succ i => exact h.two _
  · cases i with
    | zero => exact (h.der 0).bar (by omega) (h.two 0)
    | succ i => exact h.der _

lemma XX_rev (h : z ∈ XX b) : (fun n => z (-1-n)) ∈ XX b := by
  obtain ⟨r,c,h,rfl⟩ := h
  refine ⟨fun i n => r i (-1-n),fun i n => -c i (-n),⟨fun i n => h.two _ _,fun i => ?_⟩,rfl⟩
  have D := h.der i
  have s (n : ℤ) : c i (-n) = c i (-1-n)+r (i+1) (-1-n) := by
    rw [← D.suc]; congr 1; ring
  have g (n : ℤ) (j : ℕ) (hj : j < r (i+1) (-1-n)) :
      r i (-1-(-c i (-n)+j)) = r i (c i (-1-n)) := by
    have := D.run (-1-n) (r (i+1) (-1-n)-1-j) (by omega)
    rw [← this,s]; congr 1; omega
  have g0 (n : ℤ) := g n 0 (D.pos _)
  simp only [Nat.cast_zero,add_zero] at g0
  refine ⟨fun n => D.pos _,fun n => ?_,fun n j hj => by rw [g n j hj,g0],fun n => ?_⟩
  · rw [s n,show -(n+1) = -1-n by ring]; ring
  · rw [g0,g0]
    have := D.ne (-1-(n+1))
    rw [show -1-(n+1)+1 = -1-n by ring] at this
    exact this.symm

lemma XX_let (h : z ∈ XX b) (n : ℤ) : Let b (z n) := by
  obtain ⟨r,c,h,rfl⟩ := h; exact h.two _ _

/-! Words of X. -/

/-- The word of length n at the place p of y stands in z too. -/
def Has (z y : ℤ → ℕ) (p : ℤ) (n : ℕ) : Prop := ∃ q, ∀ j < n, z (q+(j:ℕ)) = y (p+(j:ℕ))

/-- Every word of an element of X stands in every element of X. -/
def Min (b : ℕ) : Prop := ∀ y ∈ XX b, ∀ z ∈ XX b, ∀ p n, Has z y p n

lemma Has.part {k : ℕ} (h : Has z y p n) (d : ℕ) (l : d+k ≤ n) : Has z y (p+d) k := by
  obtain ⟨q,h⟩ := h
  refine ⟨q+d,fun j hj => ?_⟩
  have := h (d+j) (by omega)
  push_cast at this
  rwa [← add_assoc,← add_assoc] at this

/-- The letter or the other one. -/
def fl (b : ℕ) (e : Bool) (n : ℕ) : ℕ := if e then bar b n else n

/-- If a word stands in the derivatives of two sequences, then its runs, with one letter more on
each side, stand in both sequences, up to an exchange of the letters. -/
lemma transfer {y1 z1 : ℤ → ℕ} {c d : ℤ → ℤ} (Y : ZD y y1 c) (Z : ZD z z1 d)
    (ty : ∀ n, Let b (y n)) (tz : ∀ n, Let b (z n)) (a q : ℤ) (m : ℕ)
    (ag : ∀ j < m, z1 (q+(j:ℕ)) = y1 (a+(j:ℕ))) :
    ∃ e, ∀ t : ℤ, -1 ≤ t → t ≤ c (a+m)-c a → y (c a+t) = fl b e (z (d q+t)) := by
  obtain ⟨e,he⟩ : ∃ e, y (c a) = fl b e (z (d q)) := by
    by_cases w : y (c a) = z (d q)
    · exact ⟨false,w⟩
    · exact ⟨true,eq_bar (tz _) (ty _) w⟩
  have flb (n : ℕ) (h : Let b n) : fl b e (bar b n) = bar b (fl b e n) := by
    unfold fl; cases e <;> rfl
  have flt (n : ℕ) (h : Let b n) : Let b (fl b e n) := by
    unfold fl; cases e
    · exact h
    · exact let_bar _
  have next {s s' t t' : ℤ} (h : y s = fl b e (z t)) (u : y s' ≠ y s) (v : z t' ≠ z t) :
      y s' = fl b e (z t') := by
    rw [eq_bar (tz _) (tz _) v,flb _ (tz _),← h]
    exact eq_bar (ty _) (ty _) u
  refine ⟨e,?_⟩
  have main (m : ℕ) (ag : ∀ j < m, z1 (q+(j:ℕ)) = y1 (a+(j:ℕ))) :
      c (a+m)-c a = d (q+m)-d q ∧
      ∀ t : ℤ, -1 ≤ t → t ≤ c (a+m)-c a → y (c a+t) = fl b e (z (d q+t)) := by
    induction m with
    | zero =>
      refine ⟨by simp,fun t h1 h2 => ?_⟩
      rw [Nat.cast_zero,add_zero,sub_self] at h2
      obtain rfl | rfl : t = 0 ∨ t = -1 := by omega
      · rw [add_zero,add_zero]; exact he
      · exact next he (Y.jump a) (Z.jump q)
    | succ m ih =>
      obtain ⟨E,H⟩ := ih fun j hj => ag j (by omega)
      have s := Y.suc (a+m)
      have s' := Z.suc (q+m)
      have g := ag m (Nat.lt_succ_self m)
      rw [add_assoc] at s s'
      rw [Nat.cast_succ]
      refine ⟨by omega,fun t h1 h2 => ?_⟩
      rcases le_or_gt t (c (a+m)-c a) with w | w
      · exact H t h1 w
      have top := H _ (by have := Y.mono.monotone (show a ≤ a+m by omega); omega) le_rfl
      rw [show c a+(c (a+m)-c a) = c (a+m) by ring,
        show d q+(c (a+m)-c a) = d (q+m) by rw [E]; ring] at top
      rcases lt_or_eq_of_le h2 with w' | w'
      · have u := Y.run (a+m) (t-(c (a+m)-c a)).toNat (by omega)
        have v := Z.run (q+m) (t-(c (a+m)-c a)).toNat (by omega)
        rw [show c (a+m)+((t-(c (a+m)-c a)).toNat : ℤ) = c a+t by omega] at u
        rw [show d (q+m)+((t-(c (a+m)-c a)).toNat : ℤ) = d q+t by omega] at v
        rw [u,v]; exact top
      · have u := Y.ne (a+m)
        have v := Z.ne (q+m)
        rw [add_assoc] at u v
        rw [show c a+t = c (a+(m+1)) by omega,show d q+t = d (q+(m+1)) by omega]
        exact next top u v
  exact (main m ag).2

/-- A word with at least two letters is covered by the runs of a shorter word of the derivative
and the two letters around them. -/
lemma shorter {y1 : ℤ → ℕ} {c : ℤ → ℤ} (Y : ZD y y1 c) (p : ℤ) (n2 : 2 ≤ n) :
    ∃ a, ∃ m < n, c a-1 ≤ p ∧ p+n ≤ c (a+m)+1 := by
  have far (a : ℤ) (k : ℕ) : c a+k ≤ c (a+k) := by
    induction k with
    | zero => simp
    | succ k ih => have := Y.lt_c (a+k); rw [add_assoc] at this; push_cast; linarith
  obtain ⟨i,j,hj,e⟩ := Y.cover p
  obtain ⟨i',j',hj',e'⟩ := Y.cover (p+n-1)
  have s := Y.suc i
  have s' := Y.suc i'
  have ii : i ≤ i' := by
    by_contra! w
    have := Y.mono.monotone (show i'+1 ≤ i by omega)
    omega
  rcases eq_or_lt_of_le ii with rfl | w
  · exact ⟨i,1,by omega,by omega,by rw [Nat.cast_one]; omega⟩
  · have f := far (i+1) (i'-(i+1)).toNat
    rw [show i+1+((i'-(i+1)).toNat : ℤ) = i' by omega] at f
    by_cases h1 : p+1 = c (i+1)
    · by_cases h2 : j' = 0
      · exact ⟨i+1,(i'-(i+1)).toNat,by omega,by omega,by
          rw [show i+1+((i'-(i+1)).toNat : ℤ) = i' by omega]; omega⟩
      · exact ⟨i+1,(i'-i).toNat,by omega,by omega,by
          rw [show i+1+((i'-i).toNat : ℤ) = i'+1 by omega]; omega⟩
    · by_cases h2 : j' = 0
      · exact ⟨i,(i'-i).toNat,by omega,by omega,by
          rw [show i+((i'-i).toNat : ℤ) = i' by omega]; omega⟩
      · exact ⟨i,(i'+1-i).toNat,by omega,by omega,by
          rw [show i+((i'+1-i).toNat : ℤ) = i'+1 by omega]; omega⟩

lemma long_L (b1 : 1 < b) (D : ℕ) : D ≤ (LL b D).length := by
  unfold LL; rw [← fst_const]; exact Wd_long b1 D fun _ => Or.inl rfl

lemma long_R (b1 : 1 < b) (D : ℕ) : D ≤ (RR b D).length := by
  unfold RR; rw [← fst_const]; exact Wd_long b1 D fun _ => Or.inr rfl

/-- An element with all words B_D has all words of ζ. -/
lemma has_zeta (b1 : 1 < b) (h : ∀ D, ∃ p, Occ (BB b D) z p) (p : ℤ) (n : ℕ) :
    Has z (zeta b) p n := by
  obtain ⟨-,-,B⟩ := zeta_spec b1
  let D := p.natAbs+n
  obtain ⟨q,hq⟩ := h D
  have u := B D
  have l : (BB b D).length = (LL b D).length+(RR b D).length := by
    unfold BB; rw [List.length_append,List.length_reverse]
  have a := long_L b1 D
  have a' := long_R b1 D
  refine ⟨q+(LL b D).length+p,fun j hj => ?_⟩
  have i : (p+j+(LL b D).length).toNat < (BB b D).length := by omega
  have e := hq _ i
  rw [u _ i] at e
  rw [show q+(LL b D).length+p+j = q+((p+j+(LL b D).length).toNat : ℤ) by omega,← e]
  congr 1
  omega

lemma Has.trans {v : ℤ → ℕ} (h : Has v y p n) (g : ∀ q, Has z v q n) : Has z y p n := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨s,hs⟩ := g q
  exact ⟨s,fun j hj => (hs j hj).trans (hq j hj)⟩

/-- Every element of X has both letters. -/
lemma has_letter (b1 : 1 < b) (hz : z ∈ XX b) (hy : y ∈ XX b) (p : ℤ) (n2 : n < 2) :
    Has z y p n := by
  have hb : b ≠ 1 := by omega
  obtain ⟨r,c,R,rfl⟩ := hz
  have t0 := R.two 0 (c 0 0-1)
  have t1 := XX_let hy p
  have ne := (R.der 0).jump 0
  obtain ⟨q,hq⟩ : ∃ q, r 0 q = y p := by
    by_cases w : r 0 (c 0 0) = y p
    · exact ⟨_,w⟩
    · refine ⟨c 0 0-1,?_⟩
      rw [eq_bar (R.two 0 _) t0 ne,eq_bar t1 (R.two 0 _) w,bar_bar hb t1]
  refine ⟨q,fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [Nat.cast_zero,add_zero,add_zero]; exact hq

/-- If the shorter words of y stand in every element, then a word of y stands in z or in the
sequence with the letters exchanged. -/
lemma has_or (hz : z ∈ XX b) (hy : y ∈ XX b) (p : ℤ) (n2 : 2 ≤ n)
    (ih : ∀ m < n, ∀ y ∈ XX b, ∀ z ∈ XX b, ∀ p, Has z y p m) :
    Has z y p n ∨ Has (fun n => bar b (z n)) y p n := by
  obtain ⟨r,c,R,rfl⟩ := hy
  obtain ⟨u,d,Z,rfl⟩ := hz
  obtain ⟨a,m,hm,h1,h2⟩ := shorter (R.der 0) p n2
  obtain ⟨q,hq⟩ := ih m hm _ ⟨_,_,R.tail,rfl⟩ _ ⟨_,_,Z.tail,rfl⟩ a
  obtain ⟨e,he⟩ := transfer (R.der 0) (Z.der 0) (R.two 0) (Z.two 0) a q m hq
  have f (j : ℕ) (hj : j < n) := he (p-c 0 a+j) (by omega) (by omega)
  have g (j : ℕ) : c 0 a+(p-c 0 a+j) = p+j := by ring
  simp only [g] at f
  cases e with
  | false => exact Or.inl ⟨d 0 q+(p-c 0 a),fun j hj => by rw [f j hj,add_assoc]; rfl⟩
  | true => exact Or.inr ⟨d 0 q+(p-c 0 a),fun j hj => by rw [f j hj,add_assoc]; rfl⟩

/-- Theorem 3. -/
theorem theorem_three (b1 : 1 < b) : Min b ↔ ∀ z ∈ XX b, ∀ D, ∃ p, Occ (BB b D) z p := by
  constructor
  · intro h z hz D
    obtain ⟨-,-,B⟩ := zeta_spec b1
    obtain ⟨q,hq⟩ := h _ (zeta_mem b1) z hz (-(LL b D).length) (BB b D).length
    exact ⟨q,fun i hi => (B D i hi).trans (hq i hi).symm⟩
  · intro h y hy z hz p n
    induction n using Nat.strong_induction_on generalizing y z p with
    | _ n ih =>
    rcases Nat.lt_or_ge n 2 with n2 | n2
    · exact has_letter b1 hz hy p n2
    rcases has_or (zeta_mem b1) hy p n2 ih with H | ⟨q,hq⟩
    · exact H.trans fun q => has_zeta b1 (h z hz) q n
    · obtain ⟨s,hs⟩ := has_zeta b1 (h _ (XX_bar b1 hz)) q n
      refine ⟨s,fun j hj => ?_⟩
      exact ((bar_bar (by omega) (XX_let hz _)).symm.trans
        (congrArg (bar b) (hs j hj))).trans (hq j hj)

#print axioms X_lim
#print axioms XX_rev
#print axioms theorem_three
end Kol.MA
