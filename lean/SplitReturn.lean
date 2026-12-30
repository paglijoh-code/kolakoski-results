import SplitJump
import SeedDecode
import AgeGap

/-! results/returns/split-return-jumps, "The first ordinary band return". W_q = K(A q, B q]. -/
namespace Kol.Jump
open Kol.Breaks Kol.Near Kol.Seeds Kol.ReturnGaps Filter Topology
variable {h i j n q u x y z : ℕ}

def len (q : ℕ) := Breaks.B q-A q
/-- W_q occurs again at distance D from its designated start. -/
def Ret (q D : ℕ) := 0 < D ∧ seg (A q+D) (A q+D+len q) = seg (A q) (Breaks.B q)
/-- The first positive distance. -/
noncomputable def T (q : ℕ) := sInf {D | Ret q D}
def Returns := ∀ q, ∃ D, Ret q D

lemma A_le_B (q : ℕ) : A q ≤ Breaks.B q := (middle_bounds 3 q).1.trans (middle_bounds 3 q).2

/-! ### Exact decoding -/

lemma left_one_iter (q : ℕ) : left^[q+1] 1 = 0 := by
  induction q with
  | zero => decide
  | succ q ih => rw [Function.iterate_succ_apply',ih]; decide

lemma left_two_iter (q : ℕ) : left^[q] 2 = 2 :=
  Function.iterate_fixed (by decide) q

lemma left_le_iter (h : y ≤ z) (q : ℕ) : left^[q] y ≤ left^[q] z := by
  induction q with
  | zero => exact h
  | succ q ih =>
    rw [Function.iterate_succ_apply' left q y,Function.iterate_succ_apply' left q z]
    exact Nat.sub_le_sub_right (P_mono ih) 1

lemma pos_start (hx : 1 ≤ x)
    (w : seg x (x+len (q+1)) = seg (A (q+1)) (Breaks.B (q+1))) :
    ∃ y ≥ 3, Hit false (q+1) y ∧ left^[q+1] y = x := by
  obtain ⟨y,hy,e,_,m⟩ := word_converse (s := false) (a := 3) (b := 3) (m := q)
    (u := x) (v := x+len (q+1)) w le_rfl le_rfl (Nat.le_add_right _ _)
  refine ⟨y,?_,m.hist,e⟩
  have o : y.bodd = true := first (Ages.truncBits (show 1 ≤ q+1 by omega) m.hist)
  by_contra! l
  rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl
  · rw [left_one_iter] at e; omega
  · simp at o

/-- For q ≥ 2 the designated start is the first start in K, and the starts are exactly the cuts λ^q(y)
with y ≥ 3 a match through q bits. -/
theorem starts (hq : 2 ≤ q) :
    seg x (x+len q) = seg (A q) (Breaks.B q) ↔ ∃ y ≥ 3, Hit false q y ∧ left^[q] y = x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  constructor
  · intro w
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exfalso
      have m0 : Match false 0 (left (left^[r+1] 3)) (right (right^[r+1] 3)) 0 (0+len (2+r)) := by
        refine ⟨?_,by simp [phs]⟩
        rw [← Function.iterate_succ_apply' left (r+1) 3,← Function.iterate_succ_apply' right (r+1) 3,
          show (r+1).succ = 2+r by omega]
        exact w
      have big := (both_diverge le_rfl (r+1)).1
      have ab := (middle_bounds 3 (r+1)).1.trans (middle_bounds 3 (r+1)).2
      obtain ⟨u,v,hu,uv,e1,_,m1⟩ := descend_one m0 (by omega) ab (Nat.zero_le _)
      have u1 : u = 1 := by
        by_contra g
        have := P_mono (show 2 ≤ u by omega)
        rw [show P 2 = 3 by decide] at this
        unfold left at e1; omega
      subst u1
      obtain ⟨y,hy,e,_⟩ := decode_many (m := r+1) m1 le_rfl le_rfl le_rfl uv
      rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | l
      · rw [left_one_iter] at e; omega
      · have := left_le_iter l (r+1)
        rw [left_two_iter] at this; omega
    · rw [show 2+r = r+1+1 by omega] at w ⊢
      exact pos_start hx w
  · rintro ⟨y,hy,g,rfl⟩
    rcases (show y = 3 ∨ 3 < y by omega) with rfl | l
    · have := A_le_B (2+r)
      change seg (A (2+r)) (A (2+r)+(Breaks.B (2+r)-A (2+r))) = _
      rw [Nat.add_sub_of_le this]
    · have p := (lift_iff (s := false) (n := 0) l).mp (by rwa [Nat.zero_add])
      have e := p.word
      have o := (middle_bounds y (2+r)).1.trans (middle_bounds y (2+r)).2
      have : seg (left^[2+r] y) (right^[2+r] y) = seg (A (2+r)) (Breaks.B (2+r)) := e
      have ll := congrArg List.length this
      rw [length_seg,length_seg] at ll
      rw [show left^[2+r] y+len (2+r) = right^[2+r] y by unfold len; omega]
      exact this

theorem first_start (hq : 2 ≤ q) (w : seg x (x+len q) = seg (A q) (Breaks.B q)) : A q ≤ x := by
  obtain ⟨y,hy,_,rfl⟩ := (starts hq).mp w
  exact left_le_iter hy q

lemma left_lt (hz : 3 ≤ y) (h : y < z) (q : ℕ) : left^[q] y < left^[q] z := by
  induction q with
  | zero => exact h
  | succ q ih =>
    have := (both_diverge hz q).1
    have p := P_lt_succ (left^[q] y)
    have := P_mono (show left^[q] y+1 ≤ left^[q] z from ih)
    have p1 := P_mono (show 1 ≤ left^[q] y by omega)
    rw [show P 1 = 1 by decide] at p1
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change P (left^[q] y)-1 < P (left^[q] z)-1
    omega

lemma ret_iff (hq : 2 ≤ q) {D : ℕ} :
    Ret q D ↔ ∃ y, 3 < y ∧ Hit false q y ∧ left^[q] y = A q+D := by
  constructor
  · rintro ⟨p,w⟩
    obtain ⟨y,hy,g,e⟩ := (starts hq).mp w
    refine ⟨y,?_,g,e⟩
    by_contra! l
    obtain rfl : y = 3 := by omega
    have : A q = A q+D := e
    omega
  · rintro ⟨y,hy,g,e⟩
    have : A q < left^[q] y := left_lt le_rfl hy q
    exact ⟨by omega,(starts hq).mpr ⟨y,hy.le,g,e⟩⟩

/-- A later start sits at distance P^q(y) - P^q(3). -/
theorem displacement (hy : 3 < y) (g : Hit false q y) :
    left^[q] y+P^[q] 3 = P^[q] y+A q := by
  have := centre hy g
  change left^[q] y+P^[q] 3 = P^[q] y+left^[q] 3
  simpa only [Bool.false_eq_true,ite_false] using this

lemma ok_iff : Ok false q y ↔ 3 < y ∧ Hit false q y := by
  constructor
  · rintro ⟨a,t,b,c⟩
    cases t
    · exact ⟨a,c⟩
    · exact absurd (b rfl) (by decide)
  · exact fun g => ⟨g.1,false,by simp,g.2⟩

lemma exists_iff : Returns ↔ Exists' false := by
  constructor
  · intro r q
    obtain ⟨D,g⟩ := r (q+2)
    obtain ⟨y,a,b,_⟩ := (ret_iff (by omega)).mp g
    exact ⟨y,ok_iff.mpr ⟨a,smaller b (by omega)⟩⟩
  · intro e q
    obtain ⟨y,g⟩ := e (q+2)
    obtain ⟨a,b⟩ := ok_iff.mp g
    have b := smaller b (show q ≤ q+2 by omega)
    have lt : A q < left^[q] y := left_lt le_rfl a q
    refine ⟨left^[q] y-A q,by omega,?_⟩
    have p := (lift_iff (s := false) (n := 0) a).mp (by rwa [Nat.zero_add])
    have e : seg (left^[q] y) (right^[q] y) = seg (A q) (Breaks.B q) := p.word
    have ll := congrArg List.length e
    have o := (middle_bounds y q).1.trans (middle_bounds y q).2
    have := A_le_B q
    rw [length_seg,length_seg] at ll
    rw [show A q+(left^[q] y-A q)+len q = right^[q] y by unfold len; omega,
      Nat.add_sub_of_le lt.le]
    exact e

/-- The first distance comes from the first match. -/
theorem T_eq (r : Returns) (hq : 2 ≤ q) : T q+A q = left^[q] (d false q) := by
  have e := exists_iff.mp r
  obtain ⟨a,b⟩ := ok_iff.mp (d_ok e q)
  have lt : A q < left^[q] (d false q) := left_lt le_rfl a q
  have m : Ret q (T q) := Nat.sInf_mem (s := {D | Ret q D}) (r q)
  obtain ⟨y,hy,g,ey⟩ := (ret_iff hq).mp m
  have l1 := left_le_iter (d_le (ok_iff.mpr ⟨hy,g⟩)) q
  have l2 : T q ≤ left^[q] (d false q)-A q :=
    Nat.sInf_le ((ret_iff hq).mpr ⟨_,a,b,by omega⟩)
  omega

/-! ### Positions and lengths -/

lemma P_upper (n : ℕ) : 3*P n ≤ 5*n+3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n < 3 ∨ 3 ≤ n by omega) with l | l
    · interval_cases n <;> decide
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' l
      have := ih m (by omega)
      have a := P_succ m
      have b := P_succ (m+1)
      have c := P_succ (m+2)
      have g := no_222 m
      have : P (m+3) ≤ P m+5 := by
        rw [show m+3 = m+2+1 by omega,c,b,a]
        revert g
        cases k m <;> cases k (m+1) <;> cases k (m+2) <;> simp [val]
      omega

lemma B_upper (i : ℕ) : 3*Breaks.B (i+1) ≤ 5*Breaks.B i+6 := by
  change 3*right^[i+1] 3 ≤ _
  rw [Function.iterate_succ_apply']
  change 3*(P (Breaks.B i)+1) ≤ _
  have := P_upper (Breaks.B i)
  omega

lemma len_bounds (hq : 3 ≤ q) : 7*Breaks.B q ≤ 16*len q ∧ len q ≤ Breaks.B q := by
  have o := overlap (q-2) (by omega)
  have a := B_step (q-2)
  have b := B_step (q-1)
  rw [show q-2+2 = q by omega] at o
  rw [show q-2+1 = q-1 by omega] at a
  rw [show q-1+1 = q by omega] at b
  unfold len; omega

lemma len_succ (q : ℕ) : len (q+1) ≤ 2*len q+2 := by
  unfold len
  change right^[q+1] 3-left^[q+1] 3 ≤ 2*(right^[q] 3-left^[q] 3)+2
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  have := P_sub_le (A_le_B q)
  change P (right^[q] 3)-P (left^[q] 3) ≤ 2*(right^[q] 3-left^[q] 3) at this
  change P (right^[q] 3)+1-(P (left^[q] 3)-1) ≤ _
  omega

lemma apart (h : x+6 ≤ y) (q : ℕ) : right^[q] x+6 ≤ left^[q] y := by
  induction q with
  | zero => exact h
  | succ q ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := P_growth (show right^[q] x ≤ left^[q] y by omega)
    change P (right^[q] x)+1+6 ≤ P (left^[q] y)-1
    omega

lemma right_B (i q : ℕ) : right^[q] (Breaks.B i) = Breaks.B (i+q) := by
  change right^[q] (right^[i] 3) = right^[i+q] 3
  rw [← Function.iterate_add_apply,Nat.add_comm]

lemma start_low (h : 21 ≤ band false q) :
    Breaks.B (band false q+q-3) ≤ left^[q] (d false q) := by
  have lo := (band_spec false q).2.2 (band false q-2) (by omega) (by omega)
  have g := B_step (band false q-3)
  have b := B_ge (band false q-3)
  rw [show band false q-3+1 = band false q-2 by omega] at g
  have := apart (show Breaks.B (band false q-3)+6 ≤ d false q by omega) q
  rw [right_B,show band false q-3+q = band false q+q-3 by omega] at this
  omega

lemma start_high (q : ℕ) : left^[q] (d false q) ≤ Breaks.B (band false q-1+q) := by
  have m := middle_bounds (Breaks.B (band false q-1)) q
  have := left_le_iter (band_spec false q).2.1 q
  rw [right_B] at m
  omega

lemma band_diverges {m : Bool} (dv : Diverges m) (M : ℕ) : ∃ Q, ∀ q ≥ Q, M < band m q := by
  obtain ⟨Q,hQ⟩ := dv (Breaks.B M)
  refine ⟨Q,fun q hq => ?_⟩
  by_contra! l
  have s := (band_spec m q).2.1
  have := B_mono.monotone (show band m q-1 ≤ M by omega)
  have := hQ q hq
  omega

/-- T_q/n_q tends to infinity once all returns exist and the first positions diverge. -/
theorem ratio_infinite (r : Returns) (dv : Diverges false) :
    Tendsto (fun q => (T q:ℝ)/len q) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (C+1) (show (1:ℝ) < 4/3 by norm_num)
  obtain ⟨Q,hQ⟩ := band_diverges dv (M+21)
  filter_upwards [eventually_ge_atTop (max Q 3)] with q hq
  have b := hQ q (by omega)
  have e := T_eq r (show 2 ≤ q by omega)
  have lo := start_low (show 21 ≤ band false q by omega)
  have l := len_bounds (show 3 ≤ q by omega)
  have ab := A_le_B q
  have bp := B_ge q
  have far := B_far q (band false q-3)
  rw [show q+(band false q-3) = band false q+q-3 by omega] at far
  have pw : (4/3:ℝ)^M ≤ (4/3:ℝ)^(band false q-3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have lp : (0:ℝ) < len q := by exact_mod_cast (show 0 < len q by omega)
  rw [le_div_iff₀ lp]
  have h1 : (Breaks.B (band false q+q-3):ℝ) ≤ T q+A q := by exact_mod_cast (e ▸ lo)
  have h2 : (A q:ℝ) ≤ Breaks.B q := by exact_mod_cast ab
  have h3 : (len q:ℝ) ≤ Breaks.B q := by exact_mod_cast l.2
  have h4 : (0:ℝ) < Breaks.B q := lp.trans_le h3
  have h5 : (C+1)*Breaks.B q ≤ T q+A q :=
    (mul_le_mul_of_nonneg_right (hM.le.trans pw) h4.le).trans (far.trans h1)
  rcases le_or_gt C 0 with c | c
  · exact (mul_nonpos_of_nonpos_of_nonneg c lp.le).trans (Nat.cast_nonneg _)
  · nlinarith

lemma B_triple (i j : ℕ) : Breaks.B (i+j) ≤ 3^j*Breaks.B i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := B_upper (i+j)
    have b := B_ge (i+j)
    rw [← Nat.add_assoc,pow_succ]
    nlinarith

/-- A fixed exact match makes T_q = O(n_q). -/
theorem tie_bound (r : Returns) (hy : 3 < y) (tie : ∀ n, Hit false n y) (hq : 3 ≤ q) :
    7*T q ≤ 16*3^y*len q := by
  have e := T_eq r (show 2 ≤ q by omega)
  have a := left_le_iter ((d_le (ok_iff.mpr ⟨hy,tie q⟩)).trans
    ((Nat.le_add_left y 3).trans (B_ge y))) q
  have m := middle_bounds (Breaks.B y) q
  rw [right_B,Nat.add_comm] at m
  have b := B_triple q y
  have l := (len_bounds hq).1
  have : 7*(3^y*Breaks.B q) ≤ 3^y*(16*len q) := by nlinarith [Nat.zero_le (3^y)]
  nlinarith

def Unbounded := ¬BddAbove (Set.range fun q => (T q:ℝ)/len q)

theorem diverges_of_ratio (r : Returns) (ub : Unbounded) : Diverges false := by
  refine diverges_of (exists_iff.mp r) fun y hy t ht tie => ub ?_
  cases t
  · apply IsBoundedUnder.bddAbove_range
    refine ⟨16*3^y/7,?_⟩
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop 3] with q hq
    have b := tie_bound r hy tie hq
    have l := len_bounds hq
    have bp := B_ge q
    have lp : (0:ℝ) < len q := by exact_mod_cast (show 0 < len q by omega)
    have : (7*T q:ℝ) ≤ 16*3^y*len q := by exact_mod_cast b
    rw [div_le_iff₀ lp]; linarith
  · exact absurd (ht rfl) (by decide)

/-! ### The distance jump, for general growth bases -/

/-- Eventual lower and upper growth factors of the right endpoints. -/
def Base (α β : ℝ) := ∃ I, ∀ i ≥ I, α*Breaks.B i ≤ Breaks.B (i+1) ∧ (Breaks.B (i+1):ℝ) ≤ β*Breaks.B i

lemma base_low {α β : ℝ} {I : ℕ} (a0 : 0 ≤ α)
    (b : ∀ i ≥ I, α*Breaks.B i ≤ Breaks.B (i+1) ∧ (Breaks.B (i+1):ℝ) ≤ β*Breaks.B i)
    (hi : I ≤ i) (j : ℕ) : α^j*Breaks.B i ≤ Breaks.B (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (b (i+j) (by omega)).1
    rw [pow_succ,← Nat.add_assoc]
    nlinarith

lemma base_high {α β : ℝ} {I : ℕ} (b0 : 0 ≤ β)
    (b : ∀ i ≥ I, α*Breaks.B i ≤ Breaks.B (i+1) ∧ (Breaks.B (i+1):ℝ) ≤ β*Breaks.B i)
    (hi : I ≤ i) (j : ℕ) : (Breaks.B (i+j):ℝ) ≤ β^j*Breaks.B i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (b (i+j) (by omega)).2
    rw [pow_succ,← Nat.add_assoc]
    nlinarith

lemma missing (o : ¬Universal) : ∃ h, ¬Heights false h := by
  by_contra! g
  exact o (ordinary_full.mpr ⟨0,0,fun a _ => ⟨a,le_rfl,le_rfl,g a⟩⟩)

theorem distance_general {α β : ℝ} (a1 : 1 < α) (bs : Base α β) (r : Returns)
    (dv : Diverges false) (o : ¬Universal) :
    ∃ a : ℕ, ∀ N, ∃ q > N, α^(q-a)*T (q-1) ≤ T q := by
  obtain ⟨h,miss⟩ := missing o
  obtain ⟨I,hI⟩ := bs
  obtain ⟨a,_,jp⟩ := jump (large_of (exists_iff.mp r) dv) miss false
  obtain ⟨Q,hQ⟩ := band_diverges dv 21
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt 2 a1
  refine ⟨a+1,fun N => ?_⟩
  obtain ⟨q,hq,_,c,_,_⟩ := jp (N+I+Q+M+a+5)
  refine ⟨q,by omega,?_⟩
  set b := band false (q-1) with hb
  have b2 := (band_spec false (q-1)).1
  have lo := start_low (hQ q (by omega)).le
  have hi := start_high (q-1)
  have e1 := T_eq r (show 2 ≤ q by omega)
  have e0 := T_eq r (show 2 ≤ q-1 by omega)
  have far := base_low (by linarith) hI (show I ≤ b-1+(q-1) by omega) (q-(a+1))
  have mono := B_mono.monotone (show b-1+(q-1)+(q-(a+1)) ≤ band false q+q-3 by omega)
  have two : (2:ℝ) ≤ α^(q-(a+1)) := hM.le.trans (pow_le_pow_right₀ a1.le (by omega))
  have aa : A q ≤ 2*A (q-1) := by
    have := P_sub_le (Nat.zero_le (A (q-1)))
    rw [P_zero] at this
    have e : A q = left (A (q-1)) := by
      change left^[q] 3 = _
      rw [show q = q-1+1 by omega,Function.iterate_succ_apply']; rfl
    rw [e]; unfold left; omega
  have h1 : (Breaks.B (b-1+(q-1)+(q-(a+1))):ℝ) ≤ T q+A q := by
    exact_mod_cast mono.trans (e1 ▸ lo)
  have h2 : (T (q-1)+A (q-1):ℝ) ≤ Breaks.B (b-1+(q-1)) := by exact_mod_cast e0 ▸ hi
  have h3 : (A q:ℝ) ≤ 2*A (q-1) := by exact_mod_cast aa
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ α^(q-(a+1)) by linarith)
  have h5 := mul_le_mul_of_nonneg_right two (show (0:ℝ) ≤ A (q-1) by positivity)
  linarith

/-! ### Exponents -/
noncomputable def ex (q : ℕ) : ℝ := Real.log (T q)/Real.log (len q)

lemma T_pos (r : Returns) (q : ℕ) : 1 ≤ T q := (Nat.sInf_mem (s := {D | Ret q D}) (r q)).1

lemma len_pos (hq : 3 ≤ q) : 2 ≤ len q := by
  have := len_bounds hq
  have := B_ge q
  omega

lemma ex_nonneg (r : Returns) (q : ℕ) : 0 ≤ ex q := by
  apply div_nonneg
  · exact Real.log_nonneg (by exact_mod_cast T_pos r q)
  · exact Real.log_natCast_nonneg _

theorem gap_base {α β : ℝ} (a1 : 1 < α) (b1 : 1 < β) (bs : Base α β) (r : Returns)
    (dv : Diverges false) (o : ¬Universal) (bd : BddAbove (Set.range ex)) :
    Real.log α/Real.log β ≤ limsup ex atTop-liminf ex atTop := by
  obtain ⟨a,jp⟩ := distance_general a1 bs r dv o
  obtain ⟨I,hI⟩ := bs
  have up : IsBoundedUnder (· ≤ ·) atTop ex := bd.isBoundedUnder_of_range
  have dn : IsBoundedUnder (· ≥ ·) atTop ex := ⟨0,by simpa using ⟨0,fun q _ => ex_nonneg r q⟩⟩
  set u := limsup ex atTop
  set l := liminf ex atTop
  have lb := Real.log_pos b1
  have la := Real.log_pos a1
  rw [div_le_iff₀ lb]
  by_contra! bad
  set ε := (Real.log α-(u-l)*Real.log β)/(4*Real.log β) with he
  have e0 : 0 < ε := div_pos (by linarith) (by linarith)
  have eb : 4*ε*Real.log β = Real.log α-(u-l)*Real.log β := by
    rw [he]; field_simp
  have E1 := eventually_lt_of_limsup_lt (show limsup ex atTop < u+ε by change u < _; linarith) up
  have E2 := eventually_lt_of_lt_liminf (show l-ε < liminf ex atTop by change _ < l; linarith) dn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (E1.and E2)
  set D := u-l+2*ε
  have ul : l ≤ u := liminf_le_limsup up dn
  have D0 : 0 ≤ D := by change 0 ≤ u-l+2*ε; linarith
  let C := D*Real.log (Breaks.B I)+a*Real.log α+|l-ε| * Real.log 3
  obtain ⟨M,hM⟩ := exists_nat_gt (C/(2*ε*Real.log β))
  obtain ⟨q,hq,g⟩ := jp (N+M+I+a+5)
  have x1 := (hN q (by omega)).1
  have x0 := (hN (q-1) (by omega)).2
  have n1 : (1:ℝ) < len q := by exact_mod_cast len_pos (show 3 ≤ q by omega)
  have n0 : (1:ℝ) < len (q-1) := by exact_mod_cast len_pos (show 3 ≤ q-1 by omega)
  have t0 : (0:ℝ) < T (q-1) := by exact_mod_cast T_pos r (q-1)
  unfold ex at x1 x0
  rw [div_lt_iff₀ (Real.log_pos n1)] at x1
  rw [lt_div_iff₀ (Real.log_pos n0)] at x0
  have lg := Real.log_le_log (by positivity) g
  rw [Real.log_mul (by positivity) t0.ne',Real.log_pow,Nat.cast_sub (by omega)] at lg
  have n3 : Real.log (len q) ≤ Real.log 3+Real.log (len (q-1)) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log (by linarith)
    have := len_succ (q-1)
    have := len_pos (show 3 ≤ q-1 by omega)
    rw [show q-1+1 = q by omega] at *
    exact_mod_cast (show len q ≤ 3*len (q-1) by omega)
  have n4 : Real.log (len (q-1)) ≤ Real.log (len q) := by
    apply Real.log_le_log (by linarith)
    have s := P_growth (A_le_B (q-1))
    have : len q = P (Breaks.B (q-1))+1-(P (A (q-1))-1) := by
      unfold len
      change right^[q] 3-left^[q] 3 = _
      rw [show q = q-1+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply']; rfl
    have : len (q-1) = Breaks.B (q-1)-A (q-1) := rfl
    exact_mod_cast (show len (q-1) ≤ len q by omega)
  have n5 : Real.log (len q) ≤ q*Real.log β+Real.log (Breaks.B I) := by
    have bI : (0:ℝ) < Breaks.B I := by exact_mod_cast (show 0 < Breaks.B I by have := B_ge I; omega)
    have hh := base_high (by linarith) hI le_rfl (q-I)
    rw [show I+(q-I) = q by omega] at hh
    have h2 : (len q:ℝ) ≤ Breaks.B q := by exact_mod_cast (len_bounds (show 3 ≤ q by omega)).2
    have h3 : β^(q-I) ≤ β^q := pow_le_pow_right₀ b1.le (by omega)
    rw [← Real.log_pow,← Real.log_mul (by positivity) bI.ne']
    exact Real.log_le_log (by linarith) (h2.trans (hh.trans (mul_le_mul_of_nonneg_right h3 bI.le)))
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have n6 : (l-ε)*Real.log (len q)-|l-ε| * Real.log 3 ≤ (l-ε)*Real.log (len (q-1)) := by
    have a1 := le_abs_self (l-ε)
    have a2 := neg_abs_le (l-ε)
    have := abs_nonneg (l-ε)
    rcases le_total 0 (l-ε) with s | s
    · rw [abs_of_nonneg s]; nlinarith
    · nlinarith
  have m1 := mul_le_mul_of_nonneg_left n5 D0
  have key : (q:ℝ)*(2*ε*Real.log β) ≤ C := by
    have : D*Real.log β = Real.log α-2*ε*Real.log β := by
      change (u-l+2*ε)*Real.log β = _; linarith
    have : D*(q*Real.log β+Real.log (Breaks.B I)) =
        q*(Real.log α-2*ε*Real.log β)+D*Real.log (Breaks.B I) := by rw [← this]; ring
    have : D*Real.log (len q) = (u+ε)*Real.log (len q)-(l-ε)*Real.log (len q) := by
      change (u-l+2*ε)*_ = _; ring
    change _ ≤ D*Real.log (Breaks.B I)+a*Real.log α+|l-ε| * Real.log 3
    linarith
  rw [div_lt_iff₀ (by positivity)] at hM
  have : (M:ℝ)*(2*ε*Real.log β) ≤ q*(2*ε*Real.log β) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show M ≤ q by omega)) (by positivity)
  linarith

/-- Asymptotic growth bases. -/
def Growth (α β : ℝ) := ∀ α' β', α' < α → β < β' → Base α' β'

theorem gap_growth {α β : ℝ} (a1 : 1 < α) (b1 : 1 < β) (gr : Growth α β) (r : Returns)
    (dv : Diverges false) (o : ¬Universal) (bd : BddAbove (Set.range ex)) :
    Real.log α/Real.log β ≤ limsup ex atTop-liminf ex atTop := by
  have c : Tendsto (fun t : ℝ => Real.log (α-t)/Real.log (β+t)) (𝓝[>] 0)
      (𝓝 (Real.log α/Real.log β)) := by
    have : ContinuousAt (fun t : ℝ => Real.log (α-t)/Real.log (β+t)) 0 := by
      apply ContinuousAt.div
      · exact ContinuousAt.log (by fun_prop) (by linarith)
      · exact ContinuousAt.log (by fun_prop) (by linarith)
      · rw [add_zero]; exact (Real.log_pos b1).ne'
    simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < α-1 by linarith)] with t ht
  exact gap_base (by linarith [ht.2]) (by linarith [ht.1]) (gr _ _ (by linarith [ht.1])
    (by linarith [ht.1])) r dv o bd

theorem growth_basic : Growth (4/3) (5/3) := by
  intro α β ha hb
  obtain ⟨I,hI⟩ := exists_nat_gt (2/(β-5/3))
  refine ⟨I,fun i hi => ?_⟩
  have b : (0:ℝ) < Breaks.B i := by exact_mod_cast (show 0 < Breaks.B i by have := B_ge i; omega)
  have h1 : (4*Breaks.B i:ℝ) ≤ 3*Breaks.B (i+1) := by exact_mod_cast (B_step i).le
  have h2 : (3*Breaks.B (i+1):ℝ) ≤ 5*Breaks.B i+6 := by exact_mod_cast B_upper i
  have h3 : (I:ℝ) ≤ Breaks.B i := by exact_mod_cast (show I ≤ Breaks.B i by have := B_ge i; omega)
  rw [div_lt_iff₀ (by linarith)] at hI
  constructor <;> nlinarith

/-! ### The statements of the note -/

/-- At arbitrarily large q the first distance jumps by (4/3)^(q-O(1)). -/
theorem distance_jump (r : Returns) (ub : Unbounded) (o : ¬Universal) :
    ∃ a : ℕ, ∀ N, ∃ q > N, (4/3:ℝ)^(q-a) ≤ (T q:ℝ)/T (q-1) := by
  have b : Base (4/3) 3 := ⟨0,fun i _ => ⟨by simpa using B_far i 1,by
    simpa using (show (Breaks.B (i+1):ℝ) ≤ (3^1*Breaks.B i:ℕ) by exact_mod_cast B_triple i 1)⟩⟩
  obtain ⟨a,g⟩ := distance_general (by norm_num) b r (diverges_of_ratio r ub) o
  refine ⟨a,fun N => ?_⟩
  obtain ⟨q,hq,g⟩ := g N
  exact ⟨q,hq,(le_div_iff₀ (by exact_mod_cast T_pos r (q-1))).mpr g⟩

/-- Either the exponents are unbounded or their oscillation is at least log(4/3)/log(5/3). -/
theorem exponent_gap (r : Returns) (ub : Unbounded) (o : ¬Universal) :
    ¬BddAbove (Set.range ex) ∨
      Real.log (4/3)/Real.log (5/3) ≤ limsup ex atTop-liminf ex atTop := by
  by_cases bd : BddAbove (Set.range ex)
  · exact .inr (gap_growth (by norm_num) (by norm_num) growth_basic r (diverges_of_ratio r ub) o bd)
  · exact .inl bd

theorem limit_full (r : Returns) (ub : Unbounded) {c : ℝ} (lim : Tendsto ex atTop (𝓝 c)) :
    Universal := by
  by_contra o
  rcases exponent_gap r ub o with g | g
  · exact g lim.bddAbove_range
  · rw [lim.limsup_eq,lim.liminf_eq,sub_self] at g
    have := div_pos (Real.log_pos (show (1:ℝ) < 4/3 by norm_num))
      (Real.log_pos (show (1:ℝ) < 5/3 by norm_num))
    linarith

lemma liminf_one (r : Returns) (dv : Diverges false) (bd : BddAbove (Set.range ex)) :
    1 ≤ liminf ex atTop := by
  apply le_liminf_of_le (bd.isBoundedUnder_of_range.isCoboundedUnder_ge)
  filter_upwards [(ratio_infinite r dv).eventually_ge_atTop 1,eventually_ge_atTop 3] with q h hq
  have n1 : (1:ℝ) < len q := by exact_mod_cast len_pos hq
  rw [le_div_iff₀ (by linarith),one_mul] at h
  exact (one_le_div (Real.log_pos n1)).mpr (Real.log_le_log (by linarith) h)

theorem threshold_growth {α β : ℝ} (a1 : 1 < α) (b1 : 1 < β) (gr : Growth α β) (r : Returns)
    (ub : Unbounded) (bd : BddAbove (Set.range ex))
    (h : limsup ex atTop < 1+Real.log α/Real.log β) : Universal := by
  by_contra o
  have dv := diverges_of_ratio r ub
  have := gap_growth a1 b1 gr r dv o bd
  have := liminf_one r dv bd
  linarith

/-- limsup e_q < 1+log(4/3)/log(5/3) forces every smooth word to occur. -/
theorem threshold_full (r : Returns) (ub : Unbounded) (bd : BddAbove (Set.range ex))
    (h : limsup ex atTop < 1+Real.log (4/3)/Real.log (5/3)) : Universal :=
  threshold_growth (by norm_num) (by norm_num) growth_basic r ub bd h

#print axioms distance_jump
#print axioms exponent_gap
#print axioms limit_full
#print axioms threshold_full
#print axioms ratio_infinite
#print axioms starts
#print axioms T_eq
#print axioms len_bounds
end Kol.Jump
