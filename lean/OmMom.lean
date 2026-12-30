import OmList

/-! structure/one-mean, Section 8.1: the exponential moments, by induction on the height.

* `Qq Z L M A E la lb`: L lists the sites of the word A. An entry holds the word and the letter at
  height k (the list M), the sum of the Y_j at the site, and a mark for the sites that lie in a
  waiting child of a light split. -/
namespace Kol.Om
open List Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm
open Kol.FS (Ex)
variable {k n i j a m l : ℕ} {u v w : List Bool} {x y z : Ray} {c : Bool} {ε B δ : ℝ}

local notation "η" => Lc.Cut.eta

/-! ### Two points -/

lemma exp_up {x : ℝ} (h : 0 ≤ x) : Real.exp x ≤ 1+x+1/2*x^2*Real.exp x := by
  have mo : MonotoneOn (fun t : ℝ => Real.exp (-t)*(1+t)+t^2/2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    have t0 : 0 < t := ht
    have d : HasDerivAt (fun t : ℝ => Real.exp (-t)*(1+t)+t^2/2) (t*(1-Real.exp (-t))) t := by
      have a := ((hasDerivAt_neg t).exp.mul ((hasDerivAt_id t).const_add 1)).add ((hasDerivAt_pow 2 t).div_const 2)
      refine HasDerivAt.congr_deriv a ?_
      simp only [id,Nat.cast_ofNat]; ring
    rw [d.deriv]
    exact mul_nonneg t0.le (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 t0.le)])
  have := mo (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
  simp only [neg_zero,Real.exp_zero] at this
  have e : Real.exp x*Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have t := mul_le_mul_of_nonneg_left this (Real.exp_pos x).le
  rw [show Real.exp x*(Real.exp (-x)*(1+x)+x^2/2) = Real.exp x*Real.exp (-x)*(1+x)+1/2*x^2*Real.exp x by ring,e] at t
  linarith

lemma exp_down {x : ℝ} (h : 0 ≤ x) : Real.exp (-x) ≤ 1-x+1/2*x^2 := by
  have mo : MonotoneOn (fun t : ℝ => 1-t+1/2*t^2-Real.exp (-t)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ => ?_
    have d : HasDerivAt (fun t : ℝ => 1-t+1/2*t^2-Real.exp (-t)) (-1+t+Real.exp (-t)) t := by
      have a := (((hasDerivAt_id t).const_sub 1).add ((hasDerivAt_pow 2 t).const_mul (1/2))).sub
        (hasDerivAt_neg t).exp
      refine HasDerivAt.congr_deriv a ?_
      push_cast; ring
    rw [d.deriv]; linarith [Real.add_one_le_exp (-t)]
  have := mo (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
  simp only [neg_zero,Real.exp_zero] at this
  linarith

lemma exp_two (x : ℝ) : Real.exp x ≤ 1+x+1/2*x^2*Real.exp |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact exp_up h
  · rw [abs_of_nonpos h]
    have := exp_down (neg_nonneg.2 h)
    rw [neg_neg,neg_sq] at this
    have e := Real.one_le_exp (neg_nonneg.2 h)
    nlinarith [sq_nonneg x]

/-- (6+ℓ)²e^{−ℓ/2} ≤ 36. -/
lemma six_log {l : ℝ} (h : 0 ≤ l) : (6+l)^2 ≤ 36*Real.exp (l/2) := by
  have a := Real.add_one_le_exp (l/4)
  have b : Real.exp (l/2) = Real.exp (l/4)^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have := pow_le_pow_left₀ (by linarith) (show (6+l) ≤ 6*Real.exp (l/4) by linarith) 2
  rw [b]; linarith

/-- The exponential moment of one split. -/
theorem two_point {p q v : ℝ} (p0 : 0 < p) (p1 : p < 1) (v1 : v ≤ 1/2)
    (h : |q| ≤ v*(6+Real.log (1/p))) :
    p*Real.exp ((1-p)*q)+(1-p)*Real.exp (-p*q) ≤ Real.exp (18*Real.exp 3*v^2) := by
  have l0 : 0 ≤ Real.log (1/p) := Real.log_nonneg (by rw [le_div_iff₀ p0]; linarith)
  have pe : p = Real.exp (-Real.log (1/p)) := by rw [Real.exp_neg,Real.exp_log (by positivity),one_div,inv_inv]
  set l := Real.log (1/p) with hl
  have a := exp_two ((1-p)*q)
  have b := exp_two (-p*q)
  have a1 : |(1-p)*q| ≤ |q| := by
    rw [abs_mul,abs_of_pos (by linarith)]; nlinarith [abs_nonneg q]
  have b1 : |-p*q| ≤ |q| := by
    rw [abs_mul,abs_neg,abs_of_pos p0]; nlinarith [abs_nonneg q]
  have a2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 a1) (show 0 ≤ 1/2*((1-p)*q)^2 by positivity)
  have b2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 b1) (show 0 ≤ 1/2*(-p*q)^2 by positivity)
  have s : p*Real.exp ((1-p)*q)+(1-p)*Real.exp (-p*q) ≤ 1+1/2*p*q^2*Real.exp |q| := by
    have t1 := mul_le_mul_of_nonneg_left (a.trans (add_le_add_right a2 _)) p0.le
    have t2 := mul_le_mul_of_nonneg_left (b.trans (add_le_add_right b2 _)) (show 0 ≤ 1-p by linarith)
    have t3 : 0 ≤ 1/2*p^2*q^2*Real.exp |q| := by positivity
    have : p*(1+(1-p)*q+1/2*((1-p)*q)^2*Real.exp |q|)+(1-p)*(1+-p*q+1/2*(-p*q)^2*Real.exp |q|) =
      1+1/2*p*q^2*Real.exp |q|-1/2*p^2*q^2*Real.exp |q| := by ring
    linarith
  have q2 : q^2 ≤ v^2*(36*Real.exp (l/2)) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (six_log l0) (sq_nonneg _)
  have q3 : Real.exp |q| ≤ Real.exp 3*Real.exp (l/2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 (h.trans ?_); nlinarith
  have q4 : p*(Real.exp (l/2)*Real.exp (l/2)) = 1 := by
    rw [← Real.exp_add]; nth_rw 1 [pe]; rw [← Real.exp_add,show -l+(l/2+l/2) = 0 by ring,Real.exp_zero]
  have q5 : q^2*Real.exp |q| ≤ v^2*(36*Real.exp (l/2))*(Real.exp 3*Real.exp (l/2)) :=
    mul_le_mul q2 q3 (Real.exp_pos _).le (by positivity)
  have q6 := mul_le_mul_of_nonneg_left q5 (show 0 ≤ 1/2*p by linarith)
  have q7 : 1/2*p*(v^2*(36*Real.exp (l/2))*(Real.exp 3*Real.exp (l/2))) =
      18*Real.exp 3*v^2*(p*(Real.exp (l/2)*Real.exp (l/2))) := by ring
  rw [q7,q4] at q6
  have := Real.add_one_le_exp (18*Real.exp 3*v^2)
  linarith

/-! ### The lists -/

abbrev Et := (List Bool × Bool) × (ℝ × Bool)

/-- The statement for one tile, see the header. -/
def Qq (Z : ℝ) (L : List Et) (M : List (List Bool × Bool)) (A : List Bool) (E la lb : ℝ) : Prop :=
  L.map Prod.fst = M ∧ L.length = A.length ∧
  (∀ z, |z| ≤ Z → (L.map fun x => Real.exp (z*x.2.1)).sum ≤ A.length*Real.exp (z^2*E)) ∧
  ((L.countP fun x => x.2.2 : ℕ):ℝ) ≤ A.length*la ∧
  ((L.countP fun x => x.2.2 && x.1.2 : ℕ):ℝ) ≤ A.length*lb ∧
  ∀ x ∈ L, x.2.2 = false → |be x.1.1-be A-x.2.1| ≤ 2*la

variable {Z E E' la la' lb lb' t : ℝ} {L L' : List Et} {M M' : List (List Bool × Bool)} {A A' : List Bool}

lemma Qq.mono (h : Qq Z L M A E la lb) (h1 : E ≤ E') (h2 : la ≤ la') (h3 : lb ≤ lb') :
    Qq Z L M A E' la' lb' := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine ⟨a,b,fun z hz => (c z hz).trans ?_,d.trans ?_,e.trans ?_,fun x hx g => (f x hx g).trans (by linarith)⟩
  · gcongr
  · gcongr
  · gcongr

lemma be_comm (A A' : List Bool) : be (A++A') = be (A'++A) := by
  unfold be; rw [d_append,d_append,length_append,length_append,add_comm,add_comm A.length]

lemma Qq.comm (h : Qq Z L (M'++M) (A'++A) E la lb) : ∃ L', Qq Z L' (M++M') (A++A') E la lb := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨L1,L2,rfl,h1,h2⟩ := map_eq_append_iff.1 a
  have l : ((A'++A).length:ℝ) = (A++A').length := by rw [length_append,length_append,add_comm]
  rw [l] at c d e
  refine ⟨L2++L1,by rw [map_append,h1,h2],?_,fun z hz => ?_,?_,?_,fun x hx g => ?_⟩
  · rw [length_append] at b ⊢; rw [length_append] at b ⊢; omega
  · refine le_trans (le_of_eq ?_) (c z hz)
    rw [map_append,map_append,sum_append,sum_append,add_comm]
  · rwa [countP_append,add_comm,← countP_append]
  · rwa [countP_append,add_comm,← countP_append]
  · rw [be_comm]; exact f x (by rw [mem_append] at hx ⊢; exact hx.symm) g

/-- Add s to the sum of the Y_j. -/
def mv (s : ℝ) (x : Et) : Et := (x.1,(x.2.1+s,x.2.2))
/-- Mark. -/
def mk (x : Et) : Et := (x.1,(x.2.1,true))

lemma mv_sum (z s : ℝ) (L : List Et) : ((L.map (mv s)).map fun x => Real.exp (z*x.2.1)).sum =
    Real.exp (z*s)*(L.map fun x => Real.exp (z*x.2.1)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [map_cons,map_cons,map_cons,sum_cons,sum_cons,ih,mul_add,← Real.exp_add]
    congr 2; unfold mv; ring

/-- A split with a gap as in (8.3). -/
lemma near_one (hA : 0 < A.length) (hA' : 0 < A'.length) (h : Qq Z L M A E la lb) (h' : Qq Z L' M' A' E la lb)
    (hz : ∀ z, |z| ≤ Z → |z| * δ ≤ 1/2) {p : ℝ} (p0 : 0 < p) (p1 : p < 1)
    (hp : p*(A.length+A'.length) = A.length) (hd : |be A-be A'| ≤ δ*(6+Real.log (1/p))) :
    ∃ L'', Qq Z L'' (M++M') (A++A') (E+18*Real.exp 3*δ^2) la lb := by
  obtain ⟨a1,b1,c1,d1,e1,f1⟩ := h
  obtain ⟨a2,b2,c2,d2,e2,f2⟩ := h'
  have x0 : (0:ℝ) < A.length := by exact_mod_cast hA
  have x1 : (0:ℝ) < A'.length := by exact_mod_cast hA'
  have pe : p = (A.length:ℝ)/(A.length+A'.length) := by rw [eq_div_iff (by positivity)]; exact hp
  have qe : 1-p = (A'.length:ℝ)/(A.length+A'.length) := by rw [pe]; field_simp; ring
  have s1 : be A-be (A++A') = (1-p)*(be A-be A') := by
    have := be_first (B := A') (length_pos_iff.1 hA); rw [qe]; linarith
  have s2 : be A'-be (A++A') = -p*(be A-be A') := by
    have := be_second (A := A) (length_pos_iff.1 hA'); rw [pe]; linarith
  refine ⟨L.map (mv (be A-be (A++A')))++L'.map (mv (be A'-be (A++A'))),?_,?_,fun z hz' => ?_,?_,?_,?_⟩
  · rw [map_append,map_map,map_map,← a1,← a2]; rfl
  · rw [length_append,length_append,length_map,length_map,b1,b2]
  · rw [map_append,sum_append,mv_sum,mv_sum,s1,s2,length_append]
    have t1 := mul_le_mul_of_nonneg_left (c1 z hz') (Real.exp_pos (z*((1-p)*(be A-be A')))).le
    have t2 := mul_le_mul_of_nonneg_left (c2 z hz') (Real.exp_pos (z*(-p*(be A-be A')))).le
    have T := two_point (q := z*(be A-be A')) (v := |z| * δ) p0 p1 (hz z hz') (by
      rw [abs_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    have e : Real.exp (z^2*(E+18*Real.exp 3*δ^2)) = Real.exp (18*Real.exp 3*(|z| * δ)^2)*Real.exp (z^2*E) := by
      rw [← Real.exp_add]; congr 1; rw [mul_pow,sq_abs]; ring
    have T' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left T (show 0 ≤ (A.length:ℝ)+A'.length by positivity))
      (Real.exp_pos (z^2*E)).le
    have hq : (1-p)*(A.length+A'.length) = A'.length := by linarith
    rw [e]; push_cast
    refine (add_le_add t1 t2).trans (le_trans (le_of_eq ?_) (T'.trans_eq (by ring)))
    rw [show z*((1-p)*(be A-be A')) = (1-p)*(z*(be A-be A')) by ring,
      show z*(-p*(be A-be A')) = -p*(z*(be A-be A')) by ring]
    linear_combination -(Real.exp ((1-p)*(z*(be A-be A')))*Real.exp (z^2*E))*hp-
      (Real.exp (-p*(z*(be A-be A')))*Real.exp (z^2*E))*hq
  · rw [countP_append,countP_map,countP_map,length_append]; push_cast
    refine (add_le_add d1 d2).trans_eq (by ring)
  · rw [countP_append,countP_map,countP_map,length_append]; push_cast
    refine (add_le_add e1 e2).trans_eq (by ring)
  · intro x hx g
    rcases mem_append.1 hx with hx | hx
    · obtain ⟨x,hx',rfl⟩ := mem_map.1 hx
      have := f1 x hx' g
      rwa [show be (mv (be A-be (A++A')) x).1.1-be (A++A')-(mv (be A-be (A++A')) x).2.1 = be x.1.1-be A-x.2.1 by
        unfold mv; ring]
    · obtain ⟨x,hx',rfl⟩ := mem_map.1 hx
      have := f2 x hx' g
      rwa [show be (mv (be A'-be (A++A')) x).1.1-be (A++A')-(mv (be A'-be (A++A')) x).2.1 = be x.1.1-be A'-x.2.1 by
        unfold mv; ring]

lemma near (hA : 0 < A.length) (hA' : 0 < A'.length) (h : Qq Z L M A E la lb) (h' : Qq Z L' M' A' E la lb)
    (hz : ∀ z, |z| ≤ Z → |z| * δ ≤ 1/2) (H : Nr δ A A') :
    ∃ L'', Qq Z L'' (M++M') (A++A') (E+18*Real.exp 3*δ^2) la lb := by
  obtain ⟨p,p0,p1,e | e,hd⟩ := H
  · exact near_one hA hA' h h' hz p0 p1 e hd
  · obtain ⟨_,g⟩ := near_one hA' hA h' h hz p0 p1 (by rw [add_comm]; exact e) (by rwa [abs_sub_comm])
    exact g.comm

/-- A split with a light first child. -/
lemma light (hA : 0 < A.length) (hA' : 0 < A'.length) (h : Qq Z L M A E la lb) (h' : Qq Z L' M' A' E la lb)
    (la0 : 0 ≤ la) (lb0 : 0 ≤ lb) (hl : (A.length:ℝ) ≤ t*(A.length+A'.length)) (g : Prop) [Decidable g]
    (hg : g → ∀ q ∈ M, q.2 = false) :
    ∃ L'', Qq Z L'' (M++M') (A++A') E (la+t) (lb+if g then 0 else t) := by
  obtain ⟨a1,b1,c1,d1,e1,f1⟩ := h
  obtain ⟨a2,b2,c2,d2,e2,f2⟩ := h'
  have x0 : (0:ℝ) < A.length := by exact_mod_cast hA
  have x1 : (0:ℝ) < A'.length := by exact_mod_cast hA'
  have t0 : 0 ≤ t := by
    by_contra h; rw [not_le] at h
    have := mul_neg_of_neg_of_pos h (show (0:ℝ) < A.length+A'.length by positivity)
    linarith
  refine ⟨L.map mk++L',?_,?_,fun z hz' => ?_,?_,?_,?_⟩
  · rw [map_append,map_map,← a1,← a2]; rfl
  · rw [length_append,length_append,length_map,b1,b2]
  · rw [map_append,sum_append,map_map,length_append]; push_cast
    exact (add_le_add (c1 z hz') (c2 z hz')).trans_eq (by ring)
  · have : (L.map mk).countP (fun x => x.2.2) = A.length := by
      rw [countP_map,← b1]; exact countP_eq_length.2 fun _ _ => rfl
    rw [countP_append,this,length_append]; push_cast
    have := mul_nonneg x0.le la0
    linarith
  · rw [countP_append,length_append]; push_cast
    have := mul_nonneg x0.le lb0
    split_ifs with hh
    · have : (L.map mk).countP (fun x => x.2.2 && x.1.2) = 0 := by
        rw [countP_map]
        refine countP_eq_zero.2 fun x hx => ?_
        have := hg hh x.1 (by rw [← a1]; exact mem_map_of_mem hx)
        simp [mk,this]
      rw [this]; push_cast; linarith
    · have : (((L.map mk).countP (fun x => x.2.2 && x.1.2) : ℕ):ℝ) ≤ A.length := by
        have := countP_le_length (p := fun x : Et => x.2.2 && x.1.2) (l := L.map mk)
        rw [length_map,b1] at this; exact_mod_cast this
      linarith
  · intro x hx g
    rcases mem_append.1 hx with hx | hx
    · obtain ⟨x,hx,rfl⟩ := mem_map.1 hx
      exact absurd g (by simp [mk])
    · have := f2 x hx g
      have s := be_second (A := A) (length_pos_iff.1 hA')
      have q : (A.length:ℝ)/(A.length+A'.length) ≤ t := by rw [div_le_iff₀ (by positivity)]; exact hl
      have r : |be (A++A')-be A'| ≤ 2*t := by
        rw [s,abs_mul,abs_of_nonneg (by positivity)]
        have := abs_sub (be A) (be A')
        have : |be A-be A'| ≤ 2 := by linarith [be_abs A,be_abs A']
        exact (mul_le_mul q this (abs_nonneg _) t0).trans_eq (by ring)
      have := abs_sub (be x.1.1-be A'-x.2.1) (be (A++A')-be A')
      rw [show be x.1.1-be A'-x.2.1-(be (A++A')-be A') = be x.1.1-be (A++A')-x.2.1 by ring] at this
      linarith

/-! ### The induction -/

/-- Σ 1/j² with its constant. -/
noncomputable def Eb (B : ℝ) (k n : ℕ) : ℝ := ∑ j ∈ Finset.Ico k n, 18*Real.exp 3*(B/j)^2
noncomputable def La (ε : ℝ) (k n : ℕ) : ℝ := ∑ j ∈ Finset.Ico k n, lam ε j
noncomputable def Lb (ε : ℝ) (k n : ℕ) : ℝ := ∑ j ∈ Finset.Ico k n, if ε*j ≤ k then 0 else lam ε j

lemma La_nonneg (ε : ℝ) (k n : ℕ) : 0 ≤ La ε k n := Finset.sum_nonneg fun _ _ => lam_nonneg _ _
lemma Lb_term (ε : ℝ) (k j : ℕ) : 0 ≤ if ε*j ≤ (k:ℝ) then 0 else lam ε j := by
  split_ifs
  · exact le_rfl
  · exact lam_nonneg _ _
lemma Lb_nonneg (ε : ℝ) (k n : ℕ) : 0 ≤ Lb ε k n := Finset.sum_nonneg fun _ _ => Lb_term _ _ _

theorem moments (e0 : 0 < ε) (e1 : ε ≤ 1) (B0 : 0 < B) (hk : 2 ≤ k) (hB : ∀ h : ℕ, ε*k ≤ h → h*η h ≤ ε*B)
    (h : k ≤ n) : ∀ (c : Bool) (y : Ray), ∃ L,
      Qq (k/(2*B)) L (mt k (n-k) [c] y) (Ex n [c] y) (Eb B k n) (La ε k n) (Lb ε k n) := by
  induction n, h using Nat.le_induction with
  | base =>
    intro c y
    refine ⟨(mt k 0 [c] y).map fun p => (p,((0:ℝ),false)),?_⟩
    rw [Nat.sub_self]
    have z1 : Eb B k k = 0 := by simp [Eb]
    have z2 : La ε k k = 0 := by simp [La]
    have z3 : Lb ε k k = 0 := by simp [Lb]
    rw [z1,z2,z3]
    have l : (mt k 0 [c] y).length = (Ex k [c] y).length := mt_length k 0 [c] y
    refine ⟨?_,by rw [length_map,l],fun z _ => ?_,?_,?_,?_⟩
    · rw [map_map]; exact map_id _
    · rw [map_map,mt_zero,map_replicate,sum_replicate,nsmul_eq_mul]
      simp
    · rw [countP_map,mul_zero]; exact_mod_cast (countP_eq_zero.2 fun _ _ => by simp).le
    · rw [countP_map,mul_zero]; exact_mod_cast (countP_eq_zero.2 fun _ _ => by simp).le
    · intro x hx _
      obtain ⟨p,hp,rfl⟩ := mem_map.1 hx
      rw [mt_zero] at hp
      rw [eq_of_mem_replicate hp]; simp
  | succ n hn ih =>
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hn
    have q1 : Eb B k (n+1) = Eb B k n+18*Real.exp 3*(B/n)^2 := Finset.sum_Ico_succ_top hn _
    have q2 : La ε k (n+1) = La ε k n+lam ε n := Finset.sum_Ico_succ_top hn _
    have q3 : Lb ε k (n+1) = Lb ε k n+if ε*n ≤ (k:ℝ) then 0 else lam ε n := Finset.sum_Ico_succ_top hn _
    have g1 : Eb B k n ≤ Eb B k (n+1) := by rw [q1]; exact le_add_of_nonneg_right (by positivity)
    have g2 : La ε k n ≤ La ε k (n+1) := by rw [q2]; exact le_add_of_nonneg_right (lam_nonneg _ _)
    have g3 : Lb ε k n ≤ Lb ε k (n+1) := by rw [q3]; exact le_add_of_nonneg_right (Lb_term _ _ _)
    have e : n+1-k = n-k+1 := by omega
    intro c y
    obtain ⟨b,z,rfl⟩ : ∃ b z, y = co b z := ⟨y 0,tl y,(co_tl y).symm⟩
    rw [e,mt_co]
    cases c with
    | false =>
      obtain ⟨L,h⟩ := ih b z
      exact ⟨L,h.mono g1 g2 g3⟩
    | true =>
      have spl : E b [true] = [b]++[b] := by cases b <;> rfl
      have w : Ex (n+1) [true] (co b z) = Ex n [b] z++Ex n [b] (Lc.g b z) := by
        rw [Ex_co,spl,Ex_append]; rfl
      rw [spl,mt_append,w]
      obtain ⟨L1,h1⟩ := ih b z
      obtain ⟨L2,h2⟩ := ih b (Lc.g b z)
      have p1 := Ex_pos n b z
      have p2 := Ex_pos n b (Lc.g b z)
      have hz : ∀ s : ℝ, |s| ≤ k/(2*B) → |s| * (B/n) ≤ 1/2 := by
        intro s hs
        have := mul_le_mul_of_nonneg_right hs (show 0 ≤ B/n by positivity)
        refine this.trans ?_
        rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      have cases : Nr (B/n) (Ex n [b] z) (Ex n [b] (Lc.g b z)) ∨
          Li ε k n (Ex n [b] z) ((Ex n [b] z).length+(Ex n [b] (Lc.g b z)).length) (mt k (n-k) [b] z) ∨
          Li ε k n (Ex n [b] (Lc.g b z)) ((Ex n [b] z).length+(Ex n [b] (Lc.g b z)).length)
            (mt k (n-k) [b] (Lc.g b z)) := by
        cases b with
        | false => exact two_cases e0 hk hB hn z
        | true =>
          left
          refine Nr_of p1 p2 ?_
          have a : |be (Ex n [true] z)-be (Ex n [true] (Lc.g true z))| ≤ η n := by
            rw [abs_sub_comm]; exact psi_g2 n z
          have b := eta_del e0 (by omega) hB hn (h := n) (by nlinarith)
          have l : 0 ≤ Real.log ((((Ex n [true] z).length:ℝ)+(Ex n [true] (Lc.g true z)).length)/(Ex n [true] z).length) :=
            Real.log_nonneg (by rw [le_div_iff₀ (by exact_mod_cast p1)]; linarith [show (0:ℝ) ≤ (Ex n [true] (Lc.g true z)).length from Nat.cast_nonneg _])
          have d0 : 0 ≤ B/n := by positivity
          have := mul_nonneg d0 l
          linarith
      rcases cases with h | h | h
      · obtain ⟨L,h⟩ := near p1 p2 h1 h2 hz h
        exact ⟨L,h.mono q1.ge g2 g3⟩
      · obtain ⟨L,h⟩ := light p1 p2 h1 h2 (La_nonneg _ _ _) (Lb_nonneg _ _ _) h.1 (ε*n ≤ (k:ℝ)) h.2
        exact ⟨L,h.mono g1 q2.ge q3.ge⟩
      · obtain ⟨L,h⟩ := light p2 p1 h2 h1 (La_nonneg _ _ _) (Lb_nonneg _ _ _) (by rw [add_comm (List.length _ : ℝ)]; exact h.1)
          (ε*n ≤ (k:ℝ)) h.2
        obtain ⟨L,h⟩ := h.comm
        exact ⟨L,h.mono g1 q2.ge q3.ge⟩

end Kol.Om
