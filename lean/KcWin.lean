import KcTile
import KcSum

/-! `results/measures/keane-criteria`, Appendix A.2, Steps 1–3: window sums of cylinder functions,
the operator `ℛ`, and the sums of `M_n`. -/
namespace Kol.Kc
open Finset Kol.FG
open Kol.Es (LS mem_LS LS_succ)
open Kol.DB (length_Bf)
open Kol.DZ.Ray (W_snoc E_not')
variable {a h m n p j k : ℕ} {u v w x y z r s t : List Bool} {f g : List Bool → ℝ} {c e α : ℝ}

lemma le_length_E (c : Bool) (v : List Bool) : v.length ≤ (E c v).length := by
  induction v generalizing c with
  | nil => exact Nat.zero_le _
  | cons b v ih =>
    rw [show b :: v = [b] ++ v from rfl, E_append, List.length_append, List.length_append]
    exact Nat.add_le_add (by cases b <;> decide +revert) (by exact ih _)

/-- `S_f(w)`: the sum of `f` over the windows of length `a` which lie inside `w`. -/
def win (a : ℕ) (f : List Bool → ℝ) (w : List Bool) : ℝ :=
  ∑ i ∈ range w.length, if i+a ≤ w.length then f ((w.drop i).take a) else 0

/-- The sum of `f` over the windows of `t ++ r` which start in `t`. -/
def st (a : ℕ) (f : List Bool → ℝ) (t r : List Bool) : ℝ :=
  ∑ i ∈ range t.length, f (((t++r).drop i).take a)

/-- `f` is bounded by `c` on the words of length `a`. -/
def Bd (a : ℕ) (c : ℝ) (f : List Bool → ℝ) : Prop := ∀ u, u.length = a → |f u| ≤ c

lemma Bd.nonneg (b : Bd a c f) : 0 ≤ c := (abs_nonneg _).trans (b (List.replicate a false) (by simp))

lemma win_split (a : ℕ) (f : List Bool → ℝ) (u v : List Bool) : win a f (u++v) =
    ∑ i ∈ range u.length, (if i+a ≤ (u++v).length then f (((u++v).drop i).take a) else 0)
      +win a f v := by
  unfold win
  rw [List.length_append,sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [List.drop_append,List.drop_eq_nil_of_le (by omega),Nat.add_sub_cancel_left,List.nil_append]
  exact if_congr (by omega) rfl rfl

lemma late_card (a n : ℕ) : ((range n).filter fun i => ¬ i+a ≤ n).card ≤ a := by
  have : (range n).filter (fun i => ¬ i+a ≤ n) ⊆ Ico (n-a) n := fun i hi => by
    rw [mem_filter,mem_range] at hi; rw [mem_Ico]; omega
  refine (card_le_card this).trans ?_
  rw [Nat.card_Ico]; omega

lemma late_sum (a n : ℕ) {g : ℕ → ℝ} (c0 : 0 ≤ c) (hg : ∀ i < n, |g i| ≤ c) (h0 : ∀ i < n, i+a ≤ n → g i = 0) :
    |∑ i ∈ range n, g i| ≤ a*c := by
  have : ∑ i ∈ range n, g i = ∑ i ∈ (range n).filter (fun i => ¬ i+a ≤ n), g i := by
    rw [sum_filter]; refine sum_congr rfl fun i hi => ?_
    split_ifs with q
    · exact h0 i (mem_range.1 hi) q
    · rfl
  rw [this]
  calc _ ≤ ∑ i ∈ (range n).filter (fun i => ¬ i+a ≤ n), |g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ (range n).filter (fun i => ¬ i+a ≤ n), c :=
      sum_le_sum fun i hi => hg i (mem_range.1 (mem_filter.1 hi).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast late_card a n) c0

lemma win_append (b : Bd a c f) (u v : List Bool) : |win a f (u++v)-win a f u-win a f v| ≤ a*c := by
  rw [win_split]
  have : ∀ X Y Z : ℝ, X+Y-Z-Y = X-Z := fun _ _ _ => by ring
  rw [this,win,← sum_sub_distrib]
  refine late_sum a u.length b.nonneg (fun i hi => ?_) fun i _ hi => ?_
  · by_cases q : i+a ≤ u.length
    · rw [ite_eq_left (by rw [List.length_append]; omega),ite_eq_left q,
        List.drop_append_of_le_length (by omega),List.take_append_of_le_length
          (by rw [List.length_drop]; omega),sub_self,abs_zero]
      exact b.nonneg
    · rw [ite_eq_right q,sub_zero]
      split_ifs with z
      · exact b _ (by rw [List.length_take,List.length_drop]; omega)
      · rw [abs_zero]; exact b.nonneg
  · rw [ite_eq_left (by rw [List.length_append]; omega),ite_eq_left hi,
      List.drop_append_of_le_length (by omega),List.take_append_of_le_length
        (by rw [List.length_drop]; omega),sub_self]

lemma win_abs (b : Bd a c f) (w : List Bool) : |win a f w| ≤ c*w.length := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i ∈ range w.length, c := sum_le_sum fun i _ => by
        split_ifs with q
        · exact b _ (by rw [List.length_take,List.length_drop]; omega)
        · rw [abs_zero]; exact b.nonneg
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

lemma win_comp (a : ℕ) (f : List Bool → ℝ) (w : List Bool) :
    win a f (w.map (!·)) = win a (fun u => f (u.map (!·))) w := by
  unfold win
  rw [List.length_map]
  exact sum_congr rfl fun i _ => by rw [← List.map_drop,← List.map_take]

lemma win_congr (h : ∀ u, u.length = a → f u = g u) (w : List Bool) : win a f w = win a g w :=
  sum_congr rfl fun i _ => by
    split_ifs with q
    · exact h _ (by rw [List.length_take,List.length_drop]; omega)
    · rfl

lemma win_lin (a : ℕ) (f g : List Bool → ℝ) (c e : ℝ) (w : List Bool) :
    win a (fun u => c*f u+e*g u) w = c*win a f w+e*win a g w := by
  unfold win
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> ring

/-- An odd function of windows. -/
def Od (a : ℕ) (f : List Bool → ℝ) : Prop := ∀ u, u.length = a → f (u.map (!·)) = -f u

lemma ad_win (b : Bd a c f) (o : Od a f) : Ad (win a f) (a*c) where
  nil := by simp [win]
  add := win_append b
  odd w := by
    rw [win_comp,win_congr o]
    have := win_lin a f (fun _ => 0) (-1) 0 w
    simpa using this

/-! ### Step 2 -/

/-- `M_n` almost does not increase. -/
lemma Mn_succ (a : Ad S e) (n : ℕ) : Mn (n+1) S+e*(2/3)^(n+1) ≤ Mn n S+e*(2/3)^n := by
  have k : ∑ y ∈ KS (n+1), |S (Wty y)| ≤ 3*∑ y ∈ KS n, |S (Wty y)|+e*2^(n+1) := by
    rw [Es.sum_KS_cons]
    calc _ ≤ ∑ y ∈ KS n, (|S (Wty y)|+(|S (Wty y)|+|S (Wty (nx y))|+e)) := by
          refine sum_le_sum fun y hy => ?_
          rw [split_false (ne_KS hy),split_true (ne_KS hy)]
          refine add_le_add le_rfl ?_
          have q := a.add (Wty y) (Wty (nx y))
          have : S (Wty y++Wty (nx y)) =
              (S (Wty y++Wty (nx y))-S (Wty y)-S (Wty (nx y)))+(S (Wty y)+S (Wty (nx y))) := by ring
          rw [this]
          refine (abs_add_le _ _).trans ?_
          linarith [abs_add_le (S (Wty y)) (S (Wty (nx y)))]
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_nx _ fun y => |S (Wty y)|,
          sum_const,Es.card_KS',nsmul_eq_mul]
        push_cast; ring
  have p : (0:ℝ) < 3^n := by positivity
  have : Mn (n+1) S ≤ Mn n S+e*(2/3)^n/3 := by
    unfold Mn
    rw [div_le_iff₀ (by positivity)]
    refine k.trans (le_of_eq ?_)
    rw [div_pow,pow_succ,pow_succ]; field_simp
  rw [pow_succ]; linarith

/-- The hypothesis (2.2). -/
def Crit (k : ℕ) (α : ℝ) : Prop :=
  Filter.limsup (fun m : ℕ => T ⌈α*m⌉₊ m (k*m)) Filter.atTop < α/k

lemma crit_le (a1 : α ≤ 1) (m : ℕ) : ⌈α*m⌉₊ ≤ m :=
  Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) a1)

lemma crit_ex (hk : 2 ≤ k) (a1 : α ≤ 1) (H : Crit k α) :
    ∃ q : ℝ, 0 ≤ q ∧ q < α/k ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, T ⌈α*m⌉₊ m (k*m) ≤ q := by
  obtain ⟨q,q1,q2⟩ := exists_between H
  have bd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop fun m : ℕ => T ⌈α*m⌉₊ m (k*m) :=
    Filter.isBoundedUnder_of ⟨1,fun m => T_le_one (crit_le a1 m) (Nat.le_mul_of_pos_left _ (by omega))⟩
  obtain ⟨m₀,hm⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt q1 bd)
  exact ⟨q,(T_nonneg _ _ _).trans (hm m₀ le_rfl).le,q2,m₀,fun m h => (hm m h).le⟩

lemma win_zero (b : Bd a c f) : Mn 0 (win a f) ≤ c := by
  unfold Mn
  rw [pow_zero,mul_one,div_le_iff₀ (by norm_num)]
  calc _ ≤ ∑ _y ∈ KS 0, c := by
        refine sum_le_sum fun y hy => (win_abs b _).trans (le_of_eq ?_)
        obtain ⟨b,rfl⟩ := List.length_eq_one_iff.1 (mem_KS.1 hy)
        simp [Wty,W,Wf]
    _ = _ := by rw [sum_const,Es.card_KS',nsmul_eq_mul]; push_cast; ring

/-- **Step 2.** The sums of `M_n(f)` for odd `f` of `a` letters are bounded, uniformly. -/
theorem odd_sum (hk : 2 ≤ k) (a0 : 0 < α) (a1 : α ≤ 1) (H : Crit k α) (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ) (f : List Bool → ℝ), 0 < c → Bd a c f → Od a f →
      ∀ N, ∑ n ∈ range N, Mn n (win a f) ≤ C*c := by
  obtain ⟨q,q0,q1,m₀,hm⟩ := crit_ex hk a1 H
  obtain ⟨C,hC⟩ := sum_bound (m₀ := m₀) (A := 1+a) (B := 2*a) (ρ := 2/3) hk a0 a1 q0 q1 (by positivity)
    (by positivity) (by norm_num) (by norm_num)
  refine ⟨|C|,abs_nonneg _,fun c f c0 b o N => ?_⟩
  let f' : List Bool → ℝ := fun u => c⁻¹*f u+0*f u
  have b' : Bd a 1 f' := fun u hu => by
    simp only [f',zero_mul,add_zero,abs_mul,abs_inv,abs_of_pos c0]
    rw [inv_mul_le_iff₀ c0,mul_one]; exact b u hu
  have o' : Od a f' := fun u hu => by simp only [f',o u hu]; ring
  have A := ad_win b' o'
  rw [mul_one] at A
  have s : ∀ n, Mn n (win a f) = c*Mn n (win a f') := fun n => by
    unfold Mn
    rw [← mul_div_assoc,mul_sum]; congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [win_lin,zero_mul,add_zero,abs_mul,abs_inv,abs_of_pos c0]; field_simp
  have := hC (fun n => Mn n (win a f')+a*(2/3)^n) (antitone_nat_of_succ_le fun n => Mn_succ A n)
    (fun n => add_nonneg (Mn_nonneg _ _) (by positivity))
    (by rw [pow_zero,mul_one]; exact add_le_add (win_zero b') le_rfl) (fun m h => by
      have r := prefix_estimate A (crit_le a1 m) (Nat.le_mul_of_pos_left m (by omega : 0 < k))
      have t : (0:ℝ) ≤ Mn ⌈α*m⌉₊ (win a f')+a*(2/3)^⌈α*m⌉₊ :=
        add_nonneg (Mn_nonneg _ _) (by positivity)
      have r1 := mul_le_mul_of_nonneg_right (hm m h) t
      have r2 : (a:ℝ)*(2/3)^(k*m) ≤ a*(2/3)^m := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left m (by omega)))
        (by positivity)
      linarith) N
  rw [sum_congr rfl fun n _ => s n,← mul_sum,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ c0.le
  refine (sum_le_sum fun n _ => ?_).trans (this.trans (le_abs_self C))
  exact le_add_of_nonneg_right (by positivity)

/-- **Step 1.** `Σ F_n < ∞`. -/
theorem summable_F (hk : 2 ≤ k) (a0 : 0 < α) (a1 : α ≤ 1) (H : Crit k α) : Summable F := by
  obtain ⟨q,q0,q1,m₀,hm⟩ := crit_ex hk a1 H
  have p n : 0 ≤ F n := by unfold F; positivity
  obtain ⟨C,hC⟩ := sum_bound (m₀ := m₀) (A := F 0) (B := 0) (ρ := 0) hk a0 a1 q0 q1 (p 0)
    le_rfl le_rfl one_pos
  refine summable_of_sum_range_le p (hC F (antitone_nat_of_succ_le F_succ) p le_rfl fun m h => ?_)
  rw [zero_mul,add_zero]
  exact (lemma1 (crit_le a1 m) (Nat.le_mul_of_pos_left m (by omega))).trans
    (mul_le_mul_of_nonneg_right (hm m h) (p _))

/-! ### Step 3: the operator `ℛ` -/

/-- `ℛ f`: the fair average over the two expansions of the windows which start in the first run. -/
noncomputable def rl (a : ℕ) (f : List Bool → ℝ) (u : List Bool) : ℝ :=
  1/3*∑ s ∈ range (val (u.headD false)),
    (f (((E false u).drop s).take a)+f (((E true u).drop s).take a))

lemma st_append (u t r : List Bool) : st a f (u++t) r = st a f u (t++r)+st a f t r := by
  unfold st
  rw [List.length_append,sum_range_add]
  congr 1
  · simp only [List.append_assoc]
  · refine sum_congr rfl fun i _ => ?_
    rw [List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by omega),
      Nat.add_sub_cancel_left,List.nil_append]

lemma pre_win {p q : List Bool} (h : p <+: q) (l : j+a ≤ p.length) :
    (p.drop j).take a = (q.drop j).take a := by
  obtain ⟨r,rfl⟩ := h
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length
    (by rw [List.length_drop]; omega)]

lemma first_run (ha : 1 ≤ a) (x : Bool) (hw : a ≤ w.length+1) :
    st a f (List.replicate (val x) false) (E true w)+st a f (List.replicate (val x) true) (E false w) =
      3*rl a f ((x::w).take a) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [List.take_succ_cons,rl]
  unfold st
  rw [List.length_replicate,List.length_replicate,← sum_add_distrib,← mul_assoc]
  norm_num
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  have q (c : Bool) : (((E c (x::w.take b)).drop s).take (b+1)) =
      ((List.replicate (val x) c++E (!c) w).drop s).take (b+1) := by
    have p : E c (x::w.take b) <+: E c (x::w) := E_prefix (by
      rw [← List.take_succ_cons]; exact List.take_prefix _ _) c
    refine pre_win p ?_
    have := le_length_E (!c) (w.take b)
    rw [List.length_take] at this
    rw [E,List.length_append,List.length_replicate]; omega
  have q1 := q false
  have q2 := q true
  simp only [E,Bool.not_false,Bool.not_true] at q1 q2
  rw [q1,q2]

/-- The windows which start in an expanded word, over both expansions. -/
lemma two_exp (ha : 1 ≤ a) (hr : a ≤ r.length+1) (t : List Bool) :
    st a f (E false t) (E t.length.bodd r)+st a f (E true t) (E (!t.length.bodd) r) =
      3*st a (rl a f) t r := by
  induction t with
  | nil => simp [st,E]
  | cons x t ih =>
    have e1 : st a (rl a f) (x::t) r = rl a f ((x::(t++r)).take a)+st a (rl a f) t r := by
      have := st_append (a := a) (f := rl a f) [x] t r
      rw [List.singleton_append] at this
      rw [this]; simp [st]
    have hb : (x::t).length.bodd = !t.length.bodd := by rw [List.length_cons,Nat.bodd_succ]
    have g1 : E true t++E (!t.length.bodd) r = E true (t++r) := by rw [E_append,Bool.true_xor]
    have g2 : E false t++E t.length.bodd r = E false (t++r) := by rw [E_append,Bool.false_xor]
    rw [e1,mul_add,← ih,← first_run ha x (by rw [List.length_append]; omega),hb,Bool.not_not,E,E,
      st_append,st_append,Bool.not_false,Bool.not_true,g1,g2]
    ring

lemma win_st (ha : r.length+1 = a) (t : List Bool) : win a f (t++r) = st a f t r := by
  have z : win a f r = 0 := sum_eq_zero fun i _ => ite_eq_right (by omega)
  rw [win_split,z,add_zero,st]
  exact sum_congr rfl fun i hi => ite_eq_left (by
    have := mem_range.1 hi; rw [List.length_append]; omega)

lemma len_E (b : Bool) (w : List Bool) : (E b w).length ≤ 2*w.length := by
  induction w generalizing b with
  | nil => simp [E]
  | cons x w ih =>
    have := ih (!b)
    rw [E,List.length_append,List.length_replicate,List.length_cons]
    have : val x ≤ 2 := by cases x <;> decide
    omega

/-- The window sums of the two expansions of `w` are three times the window sum of `ℛ f`. -/
lemma win_two (ha : 1 ≤ a) (b : Bd a c f) (w : List Bool) :
    |win a f (E false w)+win a f (E true w)-3*win a (rl a f) w| ≤ 6*a*c := by
  have c0 := b.nonneg
  have sm (b' : Bool) (v : List Bool) (hv : v.length ≤ a) : |win a f (E b' v)| ≤ 2*a*c := by
    refine (win_abs b _).trans ?_
    have : ((E b' v).length:ℝ) ≤ 2*a := by exact_mod_cast (len_E b' v).trans (by omega)
    nlinarith
  by_cases q : w.length < a
  · have z : win a (rl a f) w = 0 := sum_eq_zero fun i _ => ite_eq_right (by omega)
    rw [z,mul_zero,sub_zero]
    have : 0 ≤ a*c := by positivity
    linarith [abs_add_le (win a f (E false w)) (win a f (E true w)),sm false w q.le,sm true w q.le]
  · obtain ⟨t,r,rfl,hr⟩ : ∃ t r, w = t++r ∧ r.length+1 = a :=
      ⟨w.take (w.length+1-a),w.drop (w.length+1-a),(List.take_append_drop _ _).symm,by
        rw [List.length_drop]; omega⟩
    have k (b' p : Bool) : |win a f (E b' t++E p r)-st a f (E b' t) (E p r)| ≤ 3*a*c := by
      rw [win_split]
      have h1 : |∑ i ∈ range (E b' t).length, (if i+a ≤ (E b' t++E p r).length then
          f (((E b' t++E p r).drop i).take a) else 0)-st a f (E b' t) (E p r)| ≤ a*c := by
        rw [st,← sum_sub_distrib]
        have l := le_length_E p r
        refine late_sum a _ c0 (fun i hi => ?_) fun i _ hi => ?_
        all_goals rw [ite_eq_left (by rw [List.length_append]; omega),sub_self]
        rw [abs_zero]; exact c0
      have h2 := sm p r (by omega)
      have : ∀ X Y Z : ℝ, X+Y-Z = (X-Z)+Y := fun _ _ _ => by ring
      rw [this]; linarith [abs_add_le (∑ i ∈ range (E b' t).length, (if i+a ≤ (E b' t++E p r).length
        then f (((E b' t++E p r).drop i).take a) else 0)-st a f (E b' t) (E p r)) (win a f (E p r))]
    rw [E_append,E_append,win_st hr,← two_exp ha hr.ge,Bool.false_xor,Bool.true_xor]
    have k1 := abs_le.1 (k false t.length.bodd)
    have k2 := abs_le.1 (k true (!t.length.bodd))
    rw [abs_le]; constructor <;> linarith

/-- The odd part. -/
noncomputable def od (f : List Bool → ℝ) (u : List Bool) : ℝ := 1/2*f u+(-1/2)*f (u.map (!·))

lemma od_Od (a : ℕ) (f : List Bool → ℝ) : Od a (od f) := fun u _ => by
  unfold od
  have : (u.map (!·)).map (!·) = u := by simp [Function.comp_def]
  rw [this]; ring

lemma od_Bd (b : Bd a c f) : Bd a c (od f) := fun u hu => by
  have h1 := abs_le.1 (b u hu)
  have h2 := abs_le.1 (b (u.map (!·)) (by simp [hu]))
  unfold od; rw [abs_le]; constructor <;> linarith

/-- **(A.1).** -/
theorem A_one (ha : 1 ≤ a) (b : Bd a c f) (n : ℕ) :
    Mn (n+1) (win a f) ≤ Mn (n+1) (win a (od f))+Mn n (win a (rl a f))+3*a*c*(2/3)^(n+1) := by
  have w1 (w : List Bool) (hw : w ∈ KS n) (b' : Bool) : Wty (w++[b']) = E b' (Wty w) := by
    cases w with
    | nil => exact absurd rfl (ne_KS hw)
    | cons c t => simp only [List.cons_append,Wty,W_snoc]
  have k : ∑ y ∈ KS (n+1), |win a f (Wty y)| ≤ ∑ y ∈ KS (n+1), |win a (od f) (Wty y)|
      +3*∑ y ∈ KS n, |win a (rl a f) (Wty y)|+6*a*c*2^(n+1) := by
    have cd : 6*a*c*2^(n+1) = ∑ _y ∈ KS n, 6*a*c := by
      rw [sum_const,Es.card_KS',nsmul_eq_mul]; push_cast; ring
    rw [sum_KS_succ,sum_KS_succ,cd,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun w hw => ?_
    rw [w1 w hw,w1 w hw]
    set v := Wty w
    have o1 : win a (od f) (E false v) = 1/2*win a f (E false v)+(-1/2)*win a f (E true v) := by
      have : E true v = (E false v).map (!·) := E_not' false v
      rw [this,win_comp]; exact win_lin _ _ _ _ _ _
    have o2 : win a (od f) (E true v) = 1/2*win a f (E true v)+(-1/2)*win a f (E false v) := by
      have : E false v = (E true v).map (!·) := E_not' true v
      rw [this,win_comp]; exact win_lin _ _ _ _ _ _
    have q := win_two ha b v
    rw [o1,o2]
    set X := win a f (E false v)
    set Y := win a f (E true v)
    set Z := win a (rl a f) v
    have e1 : |X+Y| ≤ 3*|Z|+6*a*c := by
      have : X+Y = (X+Y-3*Z)+3*Z := by ring
      rw [this]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
    have e2 : |X| ≤ |1/2*X+(-1/2)*Y|+1/2*|X+Y| := by
      have : X = (1/2*X+(-1/2)*Y)+1/2*(X+Y) := by ring
      conv_lhs => rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (1/2) (X+Y),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have e3 : |Y| ≤ |1/2*Y+(-1/2)*X|+1/2*|X+Y| := by
      have : Y = (1/2*Y+(-1/2)*X)+1/2*(X+Y) := by ring
      conv_lhs => rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (1/2) (X+Y),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  unfold Mn
  rw [div_le_iff₀ (by positivity)]
  refine k.trans (le_of_eq ?_)
  rw [div_pow]; simp only [pow_succ]; field_simp; ring

/-- **Step 3, the iteration.** -/
theorem iter_sum {C K : ℝ} (ha : 1 ≤ a) (K0 : 0 < K)
    (H : ∀ (c : ℝ) (f : List Bool → ℝ), 0 < c → Bd a c f → Od a f →
      ∀ N, ∑ n ∈ range N, Mn n (win a f) ≤ C*c) (N : ℕ) : ∀ (i : ℕ) (f : List Bool → ℝ),
    (∀ j, Bd a (K*(2/3)^(i+j)) ((rl a)^[j] f)) →
      ∑ n ∈ range N, Mn n (win a f) ≤ (1+C+9*a)*K*∑ j ∈ range N, (2/3)^(i+j) := by
  induction N with
  | zero => intro i f _; simp
  | succ N ih =>
    intro i f b
    have b0 : Bd a (K*(2/3)^i) f := b 0
    set c := K*(2/3)^i
    have c0 : 0 < c := by positivity
    have s1 : ∑ n ∈ range N, Mn (n+1) (win a (od f)) ≤ C*c := by
      have := H c _ c0 (od_Bd b0) (od_Od a f) (N+1)
      rw [sum_range_succ'] at this
      linarith [Mn_nonneg 0 (win a (od f))]
    have s2 := ih (i+1) (rl a f) fun j => by
      have := b (j+1)
      rw [Function.iterate_succ_apply] at this
      rwa [show i+1+j = i+(j+1) by ring]
    have s3 : ∑ n ∈ range N, 3*a*c*(2/3:ℝ)^(n+1) ≤ 9*a*c := by
      rw [← mul_sum]
      have : ∑ n ∈ range N, (2/3:ℝ)^(n+1) ≤ 3 := by
        have g : ∑ n ∈ range (N+1), (2/3:ℝ)^n ≤ 3 := by
          have := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).sum_le_tsum
            (range (N+1)) fun _ _ => by positivity
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
          linarith
        rw [sum_range_succ'] at g; linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3*a*c)
      linarith
    rw [sum_range_succ']
    have s4 := sum_le_sum fun n (_ : n ∈ range N) => A_one ha b0 n
    rw [sum_add_distrib,sum_add_distrib] at s4
    have s5 := win_zero b0
    rw [sum_range_succ',add_zero,mul_add]
    have e : ∑ j ∈ range N, (2/3:ℝ)^(i+(j+1)) = ∑ j ∈ range N, (2/3:ℝ)^(i+1+j) :=
      sum_congr rfl fun j _ => by congr 1; ring
    have e2 : (1+C+9*a)*K*(2/3)^i = c+C*c+9*a*c := by simp only [c]; ring
    rw [e,e2]; linarith

/-! ### The iterates of `ℛ` -/

lemma Wf_snoc' (w s : List Bool) (b : Bool) : Wf w (s++[b]) = E b (Wf w s) := by rw [Wf_app]; rfl

lemma le_len_Wf (w s : List Bool) : w.length ≤ (Wf w s).length := by
  induction s generalizing w with
  | nil => exact le_rfl
  | cons b s ih => exact (le_length_E b w).trans (ih _)

/-- The iterates average `f` over the sites descended from the first letter. -/
theorem rl_iter (ha : 1 ≤ a) (x : Bool) (hr : a ≤ r.length+1) (j : ℕ) : ∀ f : List Bool → ℝ,
    3^j*(rl a)^[j] f ((x::r).take a) = ∑ b ∈ LS j, st a f (Wf [x] b) (Wf r (Bf [x] b)) := by
  induction j with
  | zero =>
    intro f
    have : LS 0 = {[]} := by ext x; rw [mem_LS,mem_singleton,List.length_eq_zero_iff]
    rw [this,sum_singleton]; simp [st,Wf,Bf]
  | succ j ih =>
    intro f
    rw [Function.iterate_succ_apply,pow_succ,mul_comm _ (3:ℝ),mul_assoc,ih (rl a f),LS_succ,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have q (c : Bool) : Wf r (Bf [x] (b++[c])) = E (c ^^ (Wf [x] b).length.bodd) (Wf r (Bf [x] b)) := by
      rw [Bf_app',← Wf_snoc']; rfl
    rw [← two_exp ha (hr.trans (Nat.succ_le_succ (le_len_Wf r _))),Wf_snoc',Wf_snoc',q,q,
      Bool.false_xor,Bool.true_xor]

/-- The sum of `S_f` over all types of depth `n`. -/
def Yf (a : ℕ) (f : List Bool → ℝ) (n : ℕ) : ℝ := ∑ y ∈ KS n, win a f (Wty y)

lemma rl_bound {Q : ℝ} (ha : 1 ≤ a) (b : Bd a c f) (hY : ∀ n, |Yf a f n| ≤ Q*2^n) (j : ℕ) :
    Bd a ((c+Q+2*a*c)*(2/3)^j) ((rl a)^[j] f) := by
  have c0 := b.nonneg
  have Q0 : 0 ≤ Q := by have := (abs_nonneg _).trans (hY 0); simpa using this
  have ac0 : 0 ≤ a*c := by positivity
  intro u hu
  obtain ⟨x,r,rfl⟩ : ∃ x r, u = x::r := by
    cases u with
    | nil => simp at hu; omega
    | cons x r => exact ⟨x,r,rfl⟩
  have hr : a ≤ r.length+1 := by simpa using hu.ge
  have e := rl_iter (f := f) ha x hr j
  rw [List.take_of_length_le hu.le] at e
  have near : |∑ b ∈ LS j, st a f (Wf [x] b) (Wf r (Bf [x] b))-∑ b ∈ LS j, win a f (Wf [x] b)| ≤
      a*c*2^j := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _b ∈ LS j, a*c := by
          refine sum_le_sum fun s _ => ?_
          rw [st,win,← sum_sub_distrib]
          refine late_sum a _ c0 (fun i hi => ?_) fun i _ hi => ?_
          · split_ifs with q
            · rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length
                (by rw [List.length_drop]; omega),sub_self,abs_zero]; exact c0
            · rw [sub_zero]
              refine b _ ?_
              have := le_len_Wf r (Bf [x] s)
              rw [List.length_take,List.length_drop,List.length_append]; omega
          · rw [ite_eq_left hi,List.drop_append_of_le_length (by omega),List.take_append_of_le_length
                (by rw [List.length_drop]; omega),sub_self]
      _ = _ := by rw [sum_const,Es.card_LS,nsmul_eq_mul]; push_cast; ring
  have far : |∑ b ∈ LS j, win a f (Wf [x] b)| ≤ (c+Q+a*c)*2^j := by
    cases j with
    | zero =>
      have : LS 0 = {[]} := by ext x; rw [mem_LS,mem_singleton,List.length_eq_zero_iff]
      rw [this,sum_singleton]
      have := win_abs b (Wf [x] [])
      simp only [Wf,List.length_singleton,Nat.cast_one,mul_one] at this
      simp only [Wf,pow_zero,mul_one]; linarith
    | succ i =>
      rw [← KS_eq]
      have p2 : (0:ℝ) < 2^i := by positivity
      cases x with
      | false =>
        have : ∑ b ∈ KS i, win a f (Wf [false] b) = Yf a f i := sum_congr rfl fun y hy => by
          rw [← split_false (ne_KS hy)]; rfl
        rw [this,pow_succ]; have := hY i; nlinarith [mul_nonneg c0 p2.le,mul_nonneg ac0 p2.le,mul_nonneg Q0 p2.le]
      | true =>
        have : |∑ b ∈ KS i, win a f (Wf [true] b)-2*Yf a f i| ≤ a*c*2^(i+1) := by
          have : 2*Yf a f i = ∑ y ∈ KS i, (win a f (Wty y)+win a f (Wty (nx y))) := by
            rw [sum_add_distrib,sum_nx _ fun y => win a f (Wty y)]; unfold Yf; ring
          rw [this,← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ _y ∈ KS i, a*c := by
                refine sum_le_sum fun y hy => ?_
                have := win_append b (Wty y) (Wty (nx y))
                rw [← split_true (ne_KS hy)] at this
                rwa [← sub_sub]
            _ = _ := by rw [sum_const,Es.card_KS',nsmul_eq_mul]; push_cast; ring
        have h1 := abs_le.1 this
        have h2 := abs_le.1 (hY i)
        rw [pow_succ] at h1 ⊢
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg c0 p2.le,mul_nonneg ac0 p2.le,mul_nonneg Q0 p2.le]
  have tot : |3^j*(rl a)^[j] f (x::r)| ≤ (c+Q+2*a*c)*2^j := by
    rw [e]
    have h1 := abs_le.1 near
    have h2 := abs_le.1 far
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^j)] at tot
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

end Kol.Kc
