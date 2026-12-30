import FxDense

/-!
# structure/fixed-columns, §5: the transfer lemma and Theorem C

* `lemma_eight`: if (E) fails, words biased to 1 and words biased to 2 are close to the identity.
* `lemma_nine`: the transfer lemma.
* `theorem_C`, `deficit`, `finite_form`: zero or one half.
-/

namespace Kol.Fx
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl cp Agr Cy fm cons)
open scoped Kol.Ca
open Kol.Ca (eg cy)

/-! ### Words that fix every column of a set -/

/-- V fixes every column in F. -/
def Fs (F : Set R) (V : List Bool) : Prop := ∀ u ∈ F, gw V u = u

lemma Fs_nil (F : Set R) : Fs F [] := fun _ _ => rfl
lemma Fs_app {F : Set R} {U V : List Bool} (h : Fs F U) (k : Fs F V) : Fs F (U++V) := fun u hu => by
  rw [gw_app]; show gw V (gw U u) = u; rw [h u hu,k u hu]
/-- V written n times. -/
def rp (n : ℕ) (V : List Bool) : List Bool := (replicate n V).flatten
lemma rp_succ (n : ℕ) (V : List Bool) : rp (n+1) V = V++rp n V := rfl
lemma Fs_rp {F : Set R} {V : List Bool} (h : Fs F V) (n : ℕ) : Fs F (rp n V) := by
  induction n with
  | zero => exact Fs_nil F
  | succ n ih => exact Fs_app h ih
lemma count_rp (n : ℕ) (V : List Bool) (c : Bool) : (rp n V).count c = n*V.count c := by
  induction n with
  | zero => simp [rp]
  | succ n ih => rw [rp_succ,count_append,ih]; ring
lemma length_rp (n : ℕ) (V : List Bool) : (rp n V).length = n*V.length := by
  induction n with
  | zero => simp [rp]
  | succ n ih => rw [rp_succ,length_append,ih]; ring
lemma len_count (V : List Bool) : V.length = V.count false+V.count true := by
  induction V with
  | nil => rfl
  | cons c V ih => rw [length_cons,ih,count_cons,count_cons]; cases c <;> simp only [beq_self_eq_true] <;> simp <;> omega

/-- If PQ = QP, the counts of P and Q are proportional. -/
lemma comm_counts {P Q : List Bool} (h : P++Q = Q++P) (c : Bool) :
    Q.length*P.count c = P.length*Q.count c := by
  have a : ∀ n, rp n P++Q = Q++rp n P := fun n => by
    induction n with
    | zero => simp [rp]
    | succ n ih => rw [rp_succ,append_assoc,ih,← append_assoc,h,append_assoc]
  have b : ∀ m n, rp n P++rp m Q = rp m Q++rp n P := fun m n => by
    induction m with
    | zero => simp [rp]
    | succ m ih => rw [rp_succ,← append_assoc,a,append_assoc,ih,append_assoc]
  have k := (append_inj (b P.length Q.length) (by rw [length_rp,length_rp,mul_comm])).1
  have := congrArg (count c) k
  rwa [count_rp,count_rp] at this

/-! ### Lemma 8 -/

lemma count_not (a c : Bool) (V : List Bool) : (E (!a) V).count c = (E a V).count (!c) := by
  rw [Kol.E_not]
  unfold comp
  induction E a V with
  | nil => rfl
  | cons x l ih => rw [map_cons,count_cons,count_cons,ih]; cases x <;> cases c <;> rfl

/-- W_m cannot have equally many letters 1 and 2 for all large m. -/
lemma unbalanced {V : List Bool} (hV : V ≠ []) (s : R) (m : ℕ) :
    ∃ n, m ≤ n ∧ (Wr V s n).count false ≠ (Wr V s n).count true := by
  by_contra q
  push Not at q
  have a : ∀ k, 2^k*Le V s (m+k) = 3^k*Le V s m := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := q (m+k) (by omega)
      have l := len_count (Wr V s (m+k))
      have e : 2*Le V s (m+k+1) = 3*Le V s (m+k) := by
        rw [Le_succ,valsum_eq,Le]; omega
      rw [← add_assoc,pow_succ,mul_assoc,e,pow_succ]
      linarith
  have p : 0 < Le V s m := length_pos_iff.2 (Wr_ne hV s m)
  have b : 2^(Le V s m) ∣ Le V s m :=
    (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right (Le V s m)
      (show Nat.Coprime 2 3 by decide))).dvd_of_dvd_mul_left ⟨_,(a _).symm⟩
  have := Nat.le_of_dvd p b
  exact absurd this (by have := Nat.lt_two_pow_self (n := Le V s m); omega)

/-- **Lemma 8**: if (E) fails, there are words close to the identity with more letters 1 than 2, and
words with more letters 2 than 1. -/
theorem lemma_eight (h : ¬ EE) {ε : ℝ} (e : 0 < ε) :
    (∃ U : List Bool, U.count true < U.count false ∧ dd (gw U) 1 < ε) ∧
    ∃ T : List Bool, T.count false < T.count true ∧ dd (gw T) 1 < ε := by
  obtain ⟨V,hV,s,hs,t⟩ := column h
  obtain ⟨m,hm⟩ := eventually_atTop.1 (t.eventually (lt_mem_nhds (show 1-ε/2 < 1 by linarith)))
  obtain ⟨n,hn,q⟩ := unbalanced hV s (m+1)
  obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  have f := hm n (by omega)
  have ev : Even (Wr V s n).length := (fixes_iff V s).1 hs n
  rw [Wr_succ] at q
  have c1 := child ev (s n)
  have c2 := child ev (!s n)
  rw [← dd_word] at c1 c2
  have n1 := count_not (s n) false (Wr V s n)
  have n2 := count_not (s n) true (Wr V s n)
  rw [Bool.not_false] at n1
  rw [Bool.not_true] at n2
  rcases lt_or_gt_of_ne q with q | q
  · exact ⟨⟨_,by rw [n1,n2]; exact q,by linarith⟩,⟨_,q,by linarith⟩⟩
  · exact ⟨⟨_,q,by linarith⟩,⟨_,by rw [n1,n2]; exact q,by linarith⟩⟩

/-! ### Lemma 9 -/

/-- A signed word S is close to a word W, and the counts of S are those of W minus those of a word Z
that is close to the identity. -/
lemma split_word (h : ¬ EE) (S : List (Bool×Bool)) : ∀ {ε : ℝ}, 0 < ε → ∃ W Z : List Bool,
    dd (gw W) (sw S) < ε ∧ dd (gw Z) 1 < ε ∧ ∀ c, (W.count c:ℤ) = cn S c+Z.count c := by
  induction S with
  | nil => exact fun {ε} e => ⟨[],[],(dd_self _).trans_lt e,(dd_self _).trans_lt e,fun c => rfl⟩
  | cons p S ih =>
    intro ε e
    obtain ⟨W,Z,a,b,k⟩ := ih (half_pos e)
    obtain ⟨c,s⟩ := p
    cases s
    · obtain ⟨T,-,t⟩ := lemma_six_letter h c (half_pos e)
      refine ⟨T++W,(T++[c])++Z,?_,?_,fun x => ?_⟩
      · rw [gw_app]
        refine (dd_mul (gw_Au T) (gw_Au W) (sw_Au S)).trans_lt ?_
        have : dd (gw T) (lt (c,false)) < ε/2 := t
        linarith
      · rw [gw_app,gw_app,gw_one,← mul_one (1 : Equiv.Perm R)]
        refine (dd_mul (mul_mem (eg_Au c) (gw_Au T)) (gw_Au Z) (one_mem _)).trans_lt ?_
        have : dd (eg c*gw T) 1 = dd (gw T) (eg c)⁻¹ := by
          rw [← dd_left (eg c) (gw T),mul_inv_cancel]
        linarith
      · rw [cn_cons,count_append,count_append,count_append,count_singleton]
        push_cast
        rw [k x]
        by_cases q : c = x <;> simp [q] <;> ring
    · refine ⟨c::W,Z,?_,b.trans (by linarith),fun x => ?_⟩
      · rw [gw_cons']
        exact (dd_right (eg_Au c) (gw_Au W) (sw_Au S)).trans_lt (a.trans (by linarith))
      · rw [cn_cons,count_cons]
        push_cast
        rw [k x]
        by_cases q : c = x <;> simp [q]; ring

/-- The balanced block PQ, and what completes the counts of Z to a multiple of its counts. -/
lemma cancel {F : Set R} {U T : List Bool} (hU : Fs F U) (hT : Fs F T)
    (bU : U.count true < U.count false) (bT : T.count false < T.count true) :
    ∃ (D : ℕ) (P Q : List Bool), 0 < D ∧ Fs F P ∧ Fs F Q ∧ P++Q ≠ Q++P ∧
      (∀ c, (P++Q).count c = D) ∧
      ∀ Z, Fs F Z → ∃ (X : List Bool) (K : ℕ), Fs F X ∧ ∀ c, X.count c+Z.count c = K*D := by
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_lt bT
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_lt bU
  set u2 := U.count true with e2
  set t1 := T.count false with f1
  have cD : ∀ c, (rp (p+1) U++rp (q+1) T).count c = (u2+q+1)*(t1+p+1)-u2*t1 := fun c => by
    rw [count_append,count_rp,count_rp]
    refine Nat.eq_sub_of_add_eq ?_
    cases c
    · rw [hq,← f1]; ring
    · rw [hp,← e2]; ring
  have D1 : (u2+q+1)*(t1+p+1)-u2*t1+u2*t1 = (u2+q+1)*(t1+p+1) :=
    Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))
  set D := (u2+q+1)*(t1+p+1)-u2*t1 with hD
  have D0 : 0 < D := by
    by_contra z
    have : D = 0 := by omega
    rw [this] at D1; nlinarith
  refine ⟨D,rp (p+1) U,rp (q+1) T,D0,Fs_rp hU _,Fs_rp hT _,fun w => ?_,cD,fun Z hZ => ?_⟩
  · have a := comm_counts w false
    have b := comm_counts w true
    rw [length_rp,length_rp,count_rp,count_rp,len_count U,len_count T] at a b
    rw [← f1,hq] at a
    rw [hp,← e2] at b
    have x : 0 < (p+1)*(q+1) := by positivity
    have a' : (t1+T.count true)*(u2+q+1) = (u2+q+1+u2)*t1 := by
      refine Nat.eq_of_mul_eq_mul_left x ?_
      rw [← e2] at a; linarith
    have b' : (t1+(t1+p+1))*u2 = (u2+q+1+u2)*T.count true := by
      refine Nat.eq_of_mul_eq_mul_left x ?_
      rw [hq,← f1] at b; rw [hp]; linarith
    rw [hp] at a'
    nlinarith
  · set a := Z.count false with ha
    set b := Z.count true with hb
    -- D·(a,b) = α·(counts of U) + β·(counts of T)
    have iα : ∃ i : ℕ, i+a*(t1+p+1) = (a*(t1+p+1)+b*(u2+q+1))*(p+1)+b*t1 :=
      ⟨(a*(t1+p+1)+b*(u2+q+1))*(p+1)+b*t1-a*(t1+p+1),Nat.sub_add_cancel
        ((Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans
          (Nat.le_add_right _ _)))⟩
    have iβ : ∃ j : ℕ, j+b*(u2+q+1) = (a*(t1+p+1)+b*(u2+q+1))*(q+1)+a*u2 :=
      ⟨(a*(t1+p+1)+b*(u2+q+1))*(q+1)+a*u2-b*(u2+q+1),Nat.sub_add_cancel
        ((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos q)).trans
          (Nat.le_add_right _ _)))⟩
    obtain ⟨i,hi⟩ := iα
    obtain ⟨j,hj⟩ := iβ
    obtain ⟨d,hd⟩ : ∃ d, D = d+1 := ⟨D-1,by omega⟩
    refine ⟨rp d Z++(rp i U++rp j T),a*(t1+p+1)+b*(u2+q+1),
      Fs_app (Fs_rp hZ _) (Fs_app (Fs_rp hU _) (Fs_rp hT _)),fun c => ?_⟩
    rw [count_append,count_append,count_rp,count_rp,count_rp]
    have hd' : (d:ℤ)+1 = (u2+q+1)*(t1+p+1)-u2*t1 := by
      rw [hd] at D1; push_cast [← @Nat.cast_inj ℤ] at D1; linarith
    have hi' : (i:ℤ) = (a*(t1+p+1)+b*(u2+q+1))*(p+1)+b*t1-a*(t1+p+1) := by
      push_cast [← @Nat.cast_inj ℤ] at hi; linarith
    have hj' : (j:ℤ) = (a*(t1+p+1)+b*(u2+q+1))*(q+1)+a*u2-b*(u2+q+1) := by
      push_cast [← @Nat.cast_inj ℤ] at hj; linarith
    have hd2 : (d:ℤ) = (u2+q+1)*(t1+p+1)-u2*t1-1 := by linarith
    rw [hd]
    zify
    cases c
    · rw [hq,← f1,← ha]; push_cast; rw [hi',hj',hd2]; ring
    · rw [hp,← e2,← hb]; push_cast; rw [hi',hj',hd2]; ring

/-- One of the two blocks. -/
def bk (P Q : List Bool) (b : Bool) : List Bool := if b then P++Q else Q++P

lemma bk_inj {P Q : List Bool} (h : P++Q ≠ Q++P) : ∀ l l' : List Bool, l.length = l'.length →
    l.flatMap (bk P Q) = l'.flatMap (bk P Q) → l = l' := by
  intro l
  induction l with
  | nil => exact fun l' k _ => (length_eq_zero_iff.1 k.symm).symm
  | cons b l ih =>
    intro l' k e
    cases l' with
    | nil => simp at k
    | cons b' l' =>
      rw [flatMap_cons,flatMap_cons] at e
      obtain ⟨e1,e2⟩ := append_inj e (by cases b <;> cases b' <;> simp [bk,add_comm])
      rw [ih l' (by simpa using k) e2]
      congr 1
      cases b <;> cases b'
      · rfl
      · exact absurd e1.symm h
      · exact absurd e1 h
      · rfl

/-- **Lemma 9 (transfer)**: suppose (E) fails, and let S be a signed word with counts (c,c), c ≥ 1.
Up to ε, the columns fixed by S are fixed by e^{ξn} common words with exactly nc letters 1 and nc
letters 2, for every large n. -/
theorem lemma_nine (h : ¬ EE) (S : List (Bool×Bool)) {c : ℕ} (hc : 0 < c) (hS : ∀ b, cn S b = c)
    {ε : ℝ} (e : 0 < ε) : ∃ F : Set R, MeasurableSet F ∧ F ⊆ Fz (sw S) ∧
      fm.real (Fz (sw S))-ε ≤ fm.real F ∧ ∃ ξ : ℝ, 0 < ξ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        Real.exp (ξ*n) ≤ ({V : List Bool | (∀ b, V.count b = n*c) ∧ Fs F V}.ncard:ℝ) := by
  have e4 : 0 < ε/4 := by linarith
  obtain ⟨W,Z,hW,hZ,k⟩ := split_word h S e4
  obtain ⟨⟨U,bU,hU⟩,T,bT,hT⟩ := lemma_eight h e4
  let bad : Set R := {u | gw W u ≠ sw S u} ∪ {u | gw Z u ≠ (1 : Equiv.Perm R) u} ∪
    {u | gw U u ≠ (1 : Equiv.Perm R) u} ∪ {u | gw T u ≠ (1 : Equiv.Perm R) u}
  have mb : MeasurableSet bad := (((meas_ne (gw_Au W) (sw_Au S)).union
    (meas_ne (gw_Au Z) (one_mem _))).union (meas_ne (gw_Au U) (one_mem _))).union
      (meas_ne (gw_Au T) (one_mem _))
  have lb : fm.real bad ≤ ε := by
    have a1 := measureReal_union_le (μ := fm) ({u | gw W u ≠ sw S u} ∪
      {u | gw Z u ≠ (1 : Equiv.Perm R) u} ∪ {u | gw U u ≠ (1 : Equiv.Perm R) u})
      {u | gw T u ≠ (1 : Equiv.Perm R) u}
    have a2 := measureReal_union_le (μ := fm) ({u | gw W u ≠ sw S u} ∪
      {u | gw Z u ≠ (1 : Equiv.Perm R) u}) {u | gw U u ≠ (1 : Equiv.Perm R) u}
    have a3 := measureReal_union_le (μ := fm) {u | gw W u ≠ sw S u}
      {u | gw Z u ≠ (1 : Equiv.Perm R) u}
    rw [dd] at hW hZ hU hT
    change fm.real (_ ∪ _) ≤ ε
    linarith
  have mF := (Fz_meas (sw_Au S)).diff mb
  set F := Fz (sw S) \ bad
  have good : ∀ u ∈ F, gw W u = u ∧ gw Z u = u ∧ gw U u = u ∧ gw T u = u := fun u hu => by
    have n : u ∉ bad := hu.2
    have f : sw S u = u := hu.1
    refine ⟨?_,?_,?_,?_⟩ <;> by_contra q <;> refine n ?_
    · exact Or.inl (Or.inl (Or.inl fun z => q (z.trans f)))
    · exact Or.inl (Or.inl (Or.inr q))
    · exact Or.inl (Or.inr q)
    · exact Or.inr q
  refine ⟨F,mF,fun u hu => hu.1,?_,?_⟩
  · have := le_measureReal_sdiff (μ := fm) (s₁ := Fz (sw S)) (s₂ := bad)
    linarith
  obtain ⟨D,P,Q,hD,fP,fQ,ne,cPQ,comp⟩ := cancel (F := F) (fun u hu => (good u hu).2.2.1)
    (fun u hu => (good u hu).2.2.2) bU bT
  obtain ⟨X,K,fX,cX⟩ := comp Z fun u hu => (good u hu).2.1
  have fW : Fs F W := fun u hu => (good u hu).1
  -- the counts of WX are (c + KD, c + KD)
  have cW : ∀ b, (W++X).count b = c+K*D := fun b => by
    have a := k b
    have d := cX b
    rw [hS] at a
    rw [count_append]
    zify at d ⊢
    linarith
  have dp : (0:ℝ) < D := by exact_mod_cast hD
  refine ⟨Real.log 2/(2*D),by have := Real.log_pos (one_lt_two); positivity,2*D*(1+D*K),
    fun n hn => ?_⟩
  -- n = r + D·m, r < D: the word (WX)^r, then i = mc − rK blocks
  set r := n%D with hr
  set m := n/D with hm
  have nd : r+D*m = n := Nat.mod_add_div n D
  have rl : r < D := Nat.mod_lt n hD
  have hmK : 2*(1+D*K) ≤ m := by
    rw [hm,Nat.le_div_iff_mul_le hD]; linarith
  have rK : r*K ≤ D*K := Nat.mul_le_mul_right K rl.le
  have mc : m ≤ m*c := Nat.le_mul_of_pos_right m hc
  obtain ⟨i,hi⟩ : ∃ i, i+r*K = m*c := ⟨m*c-r*K,Nat.sub_add_cancel (by omega)⟩
  have big : (n:ℝ)/(2*D) ≤ i := by
    rw [div_le_iff₀ (by positivity)]
    have : n ≤ i*(2*D) := by
      have a : m+2 ≤ 2*i := by omega
      have b : D*(m+2) ≤ D*(2*i) := Nat.mul_le_mul_left D a
      nlinarith
    exact_mod_cast this
  let φ : (Fin i → Bool) → List Bool := fun g => rp r (W++X)++(ofFn g).flatMap (bk P Q)
  have inj : Function.Injective φ := fun g g' w =>
    ofFn_injective (bk_inj ne _ _ (by simp) (append_cancel_left w))
  have cb : ∀ (l : List Bool) (b : Bool), (l.flatMap (bk P Q)).count b = l.length*D := fun l b => by
    induction l with
    | nil => simp
    | cons x l ih =>
      have : (bk P Q x).count b = D := by
        cases x
        · rw [← cPQ b]; simp only [bk]; simp [add_comm]
        · exact cPQ b
      rw [flatMap_cons,count_append,ih,this,length_cons]; ring
  have fb : ∀ l : List Bool, Fs F (l.flatMap (bk P Q)) := fun l => by
    induction l with
    | nil => exact Fs_nil F
    | cons x l ih =>
      rw [flatMap_cons]
      refine Fs_app ?_ ih
      cases x
      · exact Fs_app fQ fP
      · exact Fs_app fP fQ
  have sub : φ '' univ ⊆ {V : List Bool | (∀ b, V.count b = n*c) ∧ Fs F V} := by
    rintro _ ⟨g,-,rfl⟩
    refine ⟨fun b => ?_,Fs_app (Fs_rp (Fs_app fW fX) r) (fb _)⟩
    show (rp r (W++X)++(ofFn g).flatMap (bk P Q)).count b = n*c
    rw [count_append,count_rp,cW,cb,length_ofFn,← nd]
    calc r*(c+K*D)+i*D = r*c+(i+r*K)*D := by ring
      _ = _ := by rw [hi]; ring
  have fin : {V : List Bool | (∀ b, V.count b = n*c) ∧ Fs F V}.Finite :=
    (List.finite_length_eq Bool (n*c+n*c)).subset fun V hV => by
      show V.length = _
      rw [len_count,hV.1,hV.1]
  have card := ncard_le_ncard sub fin
  rw [ncard_image_of_injective _ inj,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] at card
  calc Real.exp (Real.log 2/(2*D)*n) = Real.exp (Real.log 2*((n:ℝ)/(2*D))) := by congr 1; ring
    _ ≤ Real.exp (Real.log 2*i) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left big (Real.log_nonneg one_le_two))
    _ = 2^i := by rw [mul_comm,Real.exp_nat_mul,Real.exp_log two_pos]
    _ ≤ _ := by exact_mod_cast card

/-! ### Theorem C -/

/-- The words with exactly 4j + 2 letters 1 and 4j + 2 letters 2. -/
def Cl (j : ℕ) : Set (List Bool) := {V | ∀ b, V.count b = 4*j+2}

lemma Cl_finite (j : ℕ) : (Cl j).Finite :=
  (List.finite_length_eq Bool ((4*j+2)+(4*j+2))).subset fun V hV => by
    show V.length = _
    rw [len_count,hV,hV]

lemma Cl_nonempty (j : ℕ) : (Cl j).Nonempty :=
  ⟨replicate (4*j+2) false++replicate (4*j+2) true,fun b => by
    rw [count_append,count_replicate,count_replicate]; cases b <;> simp⟩

lemma Cl_ne {j : ℕ} {V : List Bool} (h : V ∈ Cl j) : V ≠ [] := by
  rintro rfl
  have := h true
  simp at this

/-- **a_j**: the largest f(V) among these words. -/
noncomputable def aj (j : ℕ) : ℝ := sSup (ff '' Cl j)

/-- a_j is attained, and it is an upper bound. -/
lemma aj_max (j : ℕ) : (∃ V ∈ Cl j, ff V = aj j) ∧ ∀ V ∈ Cl j, ff V ≤ aj j := by
  have f := (Cl_finite j).image ff
  refine ⟨?_,fun V hV => le_csSup f.bddAbove (mem_image_of_mem _ hV)⟩
  obtain ⟨V,hV,e⟩ := ((Cl_nonempty j).image ff).csSup_mem f
  exact ⟨V,hV,e⟩

/-- **a_j < 1/2** for every j, whether (E) holds or not. -/
theorem aj_lt (j : ℕ) : aj j < 1/2 := by
  obtain ⟨⟨V,hV,e⟩,-⟩ := aj_max j
  have := half_strict 0 V (by
    rw [valsum_eq,len_count,hV,hV]; norm_num; omega)
  rw [← e]; norm_num at this ⊢; exact this

/-- The signed word r³(s²)². -/
def S9 : List (Bool×Bool) :=
  (Sr++(Sr++Sr))++([(false,true),(true,false),(false,true),(false,true),(true,false),(false,true)]++
    [(false,true),(true,false),(false,true),(false,true),(true,false),(false,true)])

lemma S9_counts : ∀ b, cn S9 b = (2:ℕ) := by decide

lemma sw_S9 : sw S9 = rK^3 := by
  have a : sw [(false,true),(true,false),(false,true),(false,true),(true,false),(false,true)] =
      1 := by
    have : sw ([(false,true),(true,false),(false,true)]++[(false,true),(true,false),(false,true)]) =
        sK*sK := by
      rw [sw_app]
      have : sw [(false,true),(true,false),(false,true)] = sK := by
        show ((1*lt _)*lt _)*lt _ = _; rw [one_mul]; rfl
      rw [this]
    exact this.trans s_sq
  rw [S9,sw_app,sw_app,sw_app,sw_app,a,sw_Sr,one_mul,one_mul,pow_succ,sq]

lemma half_S9 : fm.real (Fz (sw S9)) = 1/2 := by
  have : Fz (sw S9) = {u : R | u 0 = false} := by
    ext u; rw [mem_Fz,sw_S9]; exact r_cube u
  have m0 : MeasurableSet {u : R | u 0 = false} := measurable_pi_apply 0 (measurableSet_singleton _)
  rw [this,fm_real_half m0]
  have a : cons false ⁻¹' {u : R | u 0 = false} = univ := eq_univ_of_forall fun _ => rfl
  have b : cons true ⁻¹' {u : R | u 0 = false} = ∅ :=
    eq_empty_of_forall_notMem fun u h => Bool.noConfusion (show true = false from h)
  rw [a,b,probReal_univ,measureReal_empty]; norm_num

/-- If (E) fails, a_j → 1/2. -/
theorem aj_tendsto (h : ¬ EE) : Tendsto aj atTop (𝓝 (1/2)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => Eventually.of_forall fun j => (aj_lt j).trans ha⟩
  obtain ⟨F,mF,-,lF,ξ,-,n₀,k⟩ := lemma_nine h S9 two_pos S9_counts
    (show 0 < (1/2-a)/2 by linarith)
  rw [half_S9] at lF
  filter_upwards [eventually_ge_atTop n₀] with j hj
  have := (Real.exp_pos _).trans_le (k (2*j+1) (by omega))
  obtain ⟨V,hV,fV⟩ := nonempty_of_ncard_ne_zero (Nat.cast_pos.1 this).ne'
  have v : V ∈ Cl j := fun b => by rw [hV b]; ring
  have : fm.real F ≤ ff V := measureReal_mono (h := fun u hu => fV u hu) (measure_ne_top _ _)
  have := (aj_max j).2 V v
  linarith

lemma aj_zero (h : EE) (j : ℕ) : aj j = 0 := by
  obtain ⟨⟨V,hV,e⟩,-⟩ := aj_max j
  rw [← e]; exact h V (Cl_ne hV)

/-- **Theorem C (zero or one half)**: exactly one of the two cases holds. -/
theorem theorem_C : ((EE ∧ ∀ j, aj j = 0) ∨ (¬ EE ∧ (∀ j, aj j < 1/2) ∧ Tendsto aj atTop (𝓝 (1/2)))) ∧
    ¬ ((EE ∧ ∀ j, aj j = 0) ∧ (¬ EE ∧ (∀ j, aj j < 1/2) ∧ Tendsto aj atTop (𝓝 (1/2)))) := by
  refine ⟨?_,fun q => q.2.1 q.1.1⟩
  by_cases h : EE
  · exact Or.inl ⟨h,aj_zero h⟩
  · exact Or.inr ⟨h,aj_lt,aj_tendsto h⟩

/-- (E) holds if and only if a_j ≤ 1/2 − η for some η > 0 and infinitely many j. -/
theorem deficit : EE ↔ ∃ η : ℝ, 0 < η ∧ ∃ᶠ j in atTop, aj j ≤ 1/2-η := by
  constructor
  · exact fun h => ⟨1/4,by norm_num,Frequently.of_forall fun j => by rw [aj_zero h]; norm_num⟩
  · rintro ⟨η,p,q⟩
    by_contra h
    refine q (((aj_tendsto h).eventually (lt_mem_nhds (show 1/2-η < 1/2 by linarith))).mono ?_)
    exact fun j => not_le.2

/-- **The finite form of (E).** -/
theorem finite_form : EE ↔ ∃ η : ℝ, 0 < η ∧ ∃ᶠ j in atTop, ∃ n, ∀ V ∈ Cl j, fixn n V ≤ 1/2-η := by
  constructor
  · refine fun h => ⟨1/4,by norm_num,Frequently.of_forall fun j => ?_⟩
    have : ∀ V ∈ Cl j, ∀ᶠ n in atTop, fixn n V ≤ 1/2-1/4 := fun V hV => by
      have t := fixn_tendsto V
      rw [h V (Cl_ne hV)] at t
      exact (t.eventually (gt_mem_nhds (show (0:ℝ) < 1/2-1/4 by norm_num))).mono fun _ => le_of_lt
    exact ((Cl_finite j).eventually_all.2 this).exists
  · rintro ⟨η,p,q⟩
    refine deficit.2 ⟨η,p,q.mono ?_⟩
    rintro j ⟨n,hn⟩
    obtain ⟨⟨V,hV,e⟩,-⟩ := aj_max j
    rw [← e]; exact (ff_le_fixn n V).trans (hn V hV)
end Kol.Fx
#print axioms Kol.Fx.lemma_nine
#print axioms Kol.Fx.theorem_C
#print axioms Kol.Fx.finite_form
