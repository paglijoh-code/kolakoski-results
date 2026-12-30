import TrBase

/-! mean-square-gaps, Theorem 6: if Σ Δ_h < ∞, the biases of the rows converge, 2 has a density, and a
random vertex follows the root. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr
variable {a b c h i j n s x y : ℕ} {u v w : ℕ × ℕ}

/-- E_{Q_{j+h}} |F_h(V_j) - M_{j+h}|. -/
noncomputable def ev (h j : ℕ) : ℝ := (∑ v ∈ row j, L h v*|F h v-M (j+h)|)/A (j+h)
/-- Δ_h, the supremum over the depths j. -/
noncomputable def Dl (h : ℕ) : ℝ := ⨆ j, ev h j

lemma ev_nonneg (h j : ℕ) : 0 ≤ ev h j :=
  div_nonneg (Finset.sum_nonneg fun v hv => mul_nonneg (by linarith [L_pos (row_pc hv) h])
    (abs_nonneg _)) (by linarith [A_pos (j+h)])

lemma ev_le (h j : ℕ) : ev h j ≤ 2 := by
  rw [ev,div_le_iff₀ (by linarith [A_pos (j+h)]),← L_row,Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  have a := F_abs (row_pc hv) h
  have b := M_abs (j+h)
  have c := abs_sub (F h v) (M (j+h))
  have := L_pos (row_pc hv) h
  nlinarith

lemma Dl_bdd (h : ℕ) : BddAbove (Set.range (ev h)) := ⟨2,by rintro _ ⟨j,rfl⟩; exact ev_le h j⟩
lemma Dl_nonneg (h : ℕ) : 0 ≤ Dl h := (ev_nonneg h 0).trans (le_ciSup (Dl_bdd h) 0)
lemma Dl_le (h : ℕ) : Dl h ≤ 2 := ciSup_le fun j => ev_le h j

/-- The total deviation of the h-th images from the bias of their row. -/
lemma dev (h j : ℕ) : ∑ v ∈ row j, L h v*|F h v-M (j+h)| ≤ Dl h*A (j+h) := by
  have := le_ciSup (Dl_bdd h) j
  rwa [ev,div_le_iff₀ (by linarith [A_pos (j+h)])] at this

/-- The root is its own left child, so consecutive rows have close biases. -/
theorem root_step (h : ℕ) : |M (h+1)-M h| ≤ 2*Dl h := by
  have a := dev h 1
  have b := Finset.single_le_sum (f := fun v => L h v*|F h v-M (1+h)|)
    (fun v hv => mul_nonneg (by linarith [L_pos (row_pc hv) h]) (abs_nonneg _)) (root_row 1)
  have c := A_double h
  have p := A_pos h
  have q := Dl_nonneg h
  rw [Nat.add_comm 1 h] at a b
  change A h*|M h-M (h+1)| ≤ _ at b
  rw [abs_sub_comm]
  have : A h*|M h-M (h+1)| ≤ A h*(2*Dl h) := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- The mean letter tends to that of density (1+m)/2. -/
def Mean (m : ℝ) : Prop := Tendsto (fun x : ℕ => dd x/x) atTop (𝓝 m)

lemma mean_iff (m : ℝ) : Mean m ↔
    Tendsto (fun x : ℕ => ((seg 0 x).count true:ℝ)/x) atTop (𝓝 ((1+m)/2)) := by
  have e : ∀ᶠ x : ℕ in atTop, ((seg 0 x).count true:ℝ)/x = (1+dd x/x)/2 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have t := DZ.count_add (seg 0 x)
    have t' : ((seg 0 x).count true:ℝ)+(seg 0 x).count false = x := by
      have : ((seg 0 x).count true:ℝ)+(seg 0 x).count false = (seg 0 x).length := by exact_mod_cast t
      rw [this,length_seg,Nat.sub_zero]
    have : (0:ℝ) < x := by exact_mod_cast hx
    rw [dd,d]; push_cast; field_simp; linarith
  rw [tendsto_congr' e]
  constructor
  · intro h; exact (h.const_add 1).div_const 2
  · intro h
    have := (h.mul_const 2).sub_const 1
    refine (this.congr fun x => ?_).trans (le_of_eq (by ring_nf))
    ring

lemma dd_abs (x : ℕ) : |dd x| ≤ x := by
  have := DZ.Ray.abs_dR (seg 0 x)
  rwa [length_seg,Nat.sub_zero] at this

/-- A prefix of row R against the bias of the row. -/
lemma prefix_dev (h j : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ N (j+h)) :
    |dd x-dd 1-M (j+h)*(x-1)| ≤ Dl h*A (j+h)+2^(h+2) := by
  classical
  let g : ℕ → ℝ := fun t => dd (min t x)-M (j+h)*(min t x : ℕ)
  have T := desc_sum root_pc j (g ∘ P^[h])
  have e : (g ∘ P^[h]) (P^[j] root.2)-(g ∘ P^[h]) (P^[j] root.1) =
      dd x-dd 1-M (j+h)*(x-1) := by
    have a : P^[h] (P^[j] root.2) = N (j+h) := it_add h j 2
    have b : P^[h] (P^[j] root.1) = 1 := by rw [it_add]; exact it_one _
    simp only [comp_apply,g,a,b,min_eq_right h2,min_eq_left h1]; push_cast; ring
  rw [e] at T
  rw [← T]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ v ∈ row j, |(g ∘ P^[h]) v.2-(g ∘ P^[h]) v.1| ≤ L h v*|F h v-M (j+h)|+
      if P^[h] v.1 ≤ x ∧ x < P^[h] v.2 then 2^(h+2) else 0 := by
    intro v hv
    have p := row_pc hv
    have l := (it_lt h).2 p.lt
    have q := L_pos p h
    have nn : 0 ≤ L h v*|F h v-M (j+h)| := mul_nonneg (by linarith) (abs_nonneg _)
    simp only [comp_apply,g]
    rcases le_or_gt (P^[h] v.2) x with c | c
    · rw [min_eq_left c,min_eq_left (l.le.trans c),ite_eq_right (by omega),add_zero]
      rw [← abs_of_nonneg (show 0 ≤ L h v by linarith),← abs_mul,
        mul_sub,mul_comm _ (F h v),FL p]
      refine le_of_eq (congrArg _ ?_)
      unfold D L; ring
    rcases le_or_gt (P^[h] v.1) x with c' | c'
    · rw [min_eq_right c.le,min_eq_left c',ite_eq_left ⟨c',c⟩]
      have s1 := dd_seg c'
      have s2 := DZ.Ray.abs_dR (seg (P^[h] v.1) x)
      rw [← s1,length_seg,Nat.cast_sub c'] at s2
      have s3 := M_abs (j+h)
      have s4 : (x:ℝ)-P^[h] v.1 ≤ 2^(h+1) := by
        have : (x:ℝ) ≤ P^[h] v.2 := by exact_mod_cast c.le
        have := L_le p h
        unfold L at this; linarith
      have s5 : (0:ℝ) ≤ x-P^[h] v.1 := by
        have : (P^[h] v.1:ℝ) ≤ x := by exact_mod_cast c'
        linarith
      have s6 : |M (j+h)*((x:ℝ)-P^[h] v.1)| ≤ x-P^[h] v.1 := by
        rw [abs_mul,abs_of_nonneg s5]; nlinarith
      have s7 := abs_sub (dd x-dd (P^[h] v.1)) (M (j+h)*((x:ℝ)-P^[h] v.1))
      have : (2:ℝ)^(h+2) = 2*2^(h+1) := by ring
      rw [show dd x-M (j+h)*x-(dd (P^[h] v.1)-M (j+h)*(P^[h] v.1:ℕ)) =
        dd x-dd (P^[h] v.1)-M (j+h)*((x:ℝ)-P^[h] v.1) by ring]
      linarith
    · rw [min_eq_right c.le,min_eq_right c'.le,sub_self,abs_zero,ite_eq_right (by omega),add_zero]
      exact nn
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (dev h j) ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have : ((row j).filter fun v => P^[h] v.1 ≤ x ∧ x < P^[h] v.2).card ≤ 1 := by
    refine Finset.card_le_one.2 fun u hu w hw => ?_
    obtain ⟨hu,u1,u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨hw,w1,w2⟩ := Finset.mem_filter.1 hw
    exact img_one root_pc hu hw u1 u2 w1 w2
  have : (((row j).filter fun v => P^[h] v.1 ≤ x ∧ x < P^[h] v.2).card:ℝ) ≤ 1 := by exact_mod_cast this
  have q : (0:ℝ) < 2^(h+2) := by positivity
  nlinarith

lemma N_big (j : ℕ) : j+2 ≤ N j := by have := iter_big (le_refl 2) j; unfold N; omega

/-- The row that contains x near its end. -/
lemma row_of (hx : 3 ≤ x) : ∃ r, x ≤ N (r+1) ∧ N r < x := by
  classical
  have ex : ∃ r, x ≤ N r := ⟨x,by have := N_big x; omega⟩
  have g := Nat.find_spec ex
  have l := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
  generalize Nat.find ex = r at g l
  rcases r with _ | r
  · have : N 0 = 2 := rfl
    omega
  · exact ⟨r,g,not_le.1 (l r (Nat.lt_succ_self r))⟩

theorem mean_of (h0 : Tendsto Dl atTop (𝓝 0)) {m : ℝ} (hm : Tendsto M atTop (𝓝 m)) : Mean m := by
  rw [Mean,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H,hH⟩ := Metric.tendsto_atTop.1 h0 (ε/8) (by linarith)
  obtain ⟨H',hH'⟩ := Metric.tendsto_atTop.1 hm (ε/4) (by linarith)
  set h := max H H' with hh
  have q1 := hH h (le_max_left _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Dl_nonneg h)] at q1
  obtain ⟨X,hX⟩ := exists_nat_gt ((2+2^(h+2))/(ε/4))
  refine ⟨max (max 3 (N h)) X,fun x hx => ?_⟩
  have x3 : 3 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have xh : N h ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have xX : (X:ℝ) ≤ x := by exact_mod_cast (le_max_right _ _).trans hx
  obtain ⟨r,r1,r2⟩ := row_of x3
  have hr : h ≤ r+1 := by
    by_contra c
    have : N (r+1) < N h := by
      have := A_pow (h-(r+1)) (r+1)
      rw [Nat.add_sub_cancel' (by omega)] at this
      have g : (1:ℝ) < (4/3)^(h-(r+1)) := one_lt_pow₀ (by norm_num) (by omega)
      have := A_pos (r+1)
      have k : A (r+1) < A h := by nlinarith
      rw [A_eq,A_eq] at k
      exact_mod_cast (by linarith : (N (r+1):ℝ) < N h)
    omega
  obtain ⟨j,hj⟩ : ∃ j, r+1 = j+h := ⟨r+1-h,by omega⟩
  have D1 := prefix_dev h j (by omega : 1 ≤ x) (hj ▸ r1)
  have q2 := hH' (j+h) (by omega)
  rw [Real.dist_eq] at q2
  have A2 : A (j+h) ≤ 2*x := by
    have := A_double r
    have e := A_eq r
    have : (N r:ℝ) < x := by exact_mod_cast r2
    rw [← hj]; linarith
  have x0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  rw [div_lt_iff₀ (by linarith)] at hX
  rw [Real.dist_eq,show dd x/x-m = (dd x-m*x)/x by field_simp,abs_div,abs_of_pos x0,
    div_lt_iff₀ x0]
  have b1 := dd_abs 1
  have b2 := M_abs (j+h)
  have b3 : |(M (j+h)-m)*x| ≤ ε/4*x := by
    rw [abs_mul,abs_of_pos x0]; exact mul_le_mul_of_nonneg_right q2.le x0.le
  have b4 : Dl h*A (j+h) ≤ ε/8*(2*x) :=
    mul_le_mul q1.le A2 (by linarith [A_pos (j+h)]) (by linarith)
  have b5 : (X:ℝ)*(ε/4) ≤ x*(ε/4) := mul_le_mul_of_nonneg_right xX (by linarith)
  push_cast at b1
  rw [show dd x-m*x = (dd x-dd 1-M (j+h)*(x-1))+dd 1-M (j+h)+(M (j+h)-m)*x by ring]
  rw [abs_le] at D1 b1 b2 b3
  have : 0 < ε*x := by positivity
  rw [abs_lt]; constructor <;> linarith [D1.1,D1.2,b1.1,b1.2,b2.1,b2.2,b3.1,b3.2]

/-- The limit of the biases of the rows. -/
theorem M_lim (hs : Summable Dl) : ∃ m, Tendsto M atTop (𝓝 m) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable (fun h => 2*Dl h)
    (fun h => by rw [dist_comm,Real.dist_eq]; exact root_step h) (hs.mul_left 2))

/-- Theorem 6, the density. -/
theorem six_density (hs : Summable Dl) : ∃ m, |m| ≤ 1 ∧ Tendsto M atTop (𝓝 m) ∧ Mean m := by
  obtain ⟨m,hm⟩ := M_lim hs
  exact ⟨m,le_of_tendsto' hm.abs M_abs,hm,mean_of hs.tendsto_atTop_zero hm⟩

/-! ### The random vertex -/

/-- q_h(v): the share of the h-th image of a vertex of depth j in its row; the law of V_j under Q_{j+h}. -/
noncomputable def q (j h : ℕ) (v : ℕ × ℕ) : ℝ := L h v/A (j+h)
open Classical in
/-- The probability of X for V_j under Q_{j+h}. -/
noncomputable def Pr (j h : ℕ) (X : Set (ℕ × ℕ)) : ℝ := ∑ v ∈ row j with v ∈ X, q j h v

lemma q_nonneg (h : ℕ) (hv : v ∈ row j) : 0 ≤ q j h v :=
  div_nonneg (by linarith [L_pos (row_pc hv) h]) (by linarith [A_pos (j+h)])
lemma q_sum (j h : ℕ) : ∑ v ∈ row j, q j h v = 1 := by
  unfold q; rw [← Finset.sum_div,L_row,div_self (by linarith [A_pos (j+h)])]
lemma Pr_univ (j h : ℕ) : Pr j h Set.univ = 1 := by simp [Pr,q_sum]
lemma Pr_nonneg (j h : ℕ) (X : Set (ℕ × ℕ)) : 0 ≤ Pr j h X := by
  classical
  exact Finset.sum_nonneg fun _ hv => q_nonneg h (Finset.mem_filter.1 hv).1
lemma Pr_mono {X Y : Set (ℕ × ℕ)} (l : ∀ v ∈ row j, v ∈ X → v ∈ Y) (h : ℕ) : Pr j h X ≤ Pr j h Y := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v hv _ =>
    q_nonneg h (Finset.mem_filter.1 hv).1
  obtain ⟨a,b⟩ := Finset.mem_filter.1 hv
  exact Finset.mem_filter.2 ⟨a,l v a b⟩
lemma Pr_union (j h : ℕ) (X Y : Set (ℕ × ℕ)) : Pr j h (X ∪ Y) ≤ Pr j h X+Pr j h Y := by
  classical
  unfold Pr
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  have := q_nonneg h hv
  by_cases a : v ∈ X <;> by_cases b : v ∈ Y <;> simp [a,b,this]
lemma Pr_compl (j h : ℕ) (X : Set (ℕ × ℕ)) : Pr j h X+Pr j h Xᶜ = 1 := by
  classical
  rw [← q_sum j h]
  unfold Pr
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases a : v ∈ X <;> simp [a]

lemma q_step (h : ℕ) (hv : v ∈ row j) :
    q j (h+1) v-q j h v = q j h v*(F h v-M (j+h))/(3+M (j+h)) := by
  have a := L_growth (row_pc hv) h
  have b : A (j+h+1) = A (j+h)*(3+M (j+h))/2 := L_growth root_pc (j+h)
  have p := A_pos (j+h)
  have m := (abs_le.1 (M_abs (j+h))).1
  have m' : 3+M (j+h) ≠ 0 := by linarith
  have p' : A (j+h) ≠ 0 := by linarith
  unfold q
  rw [← Nat.add_assoc,a,b]
  field_simp
  ring

lemma half_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ι → Prop) [DecidablePred p]
    (z : ∑ i ∈ s, f i = 0) : |∑ i ∈ s with p i, f i| ≤ (∑ i ∈ s, |f i|)/2 := by
  have a := Finset.sum_filter_add_sum_filter_not s p f
  have b := Finset.sum_filter_add_sum_filter_not s p fun i => |f i|
  have c := Finset.abs_sum_le_sum_abs f (s.filter p)
  have d := Finset.abs_sum_le_sum_abs f (s.filter fun i => ¬ p i)
  rw [z] at a
  rw [show ∑ i ∈ s with ¬ p i, f i = -∑ i ∈ s with p i, f i by linarith,abs_neg] at d
  linarith

lemma q_abs (j h : ℕ) : ∑ v ∈ row j, |q j (h+1) v-q j h v| ≤ Dl h/2 := by
  have p := A_pos (j+h)
  have m := (abs_le.1 (M_abs (j+h))).1
  have e := dev h j
  calc _ ≤ ∑ v ∈ row j, L h v*|F h v-M (j+h)|/A (j+h)/2 := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [q_step h hv,abs_div,abs_mul,abs_of_nonneg (q_nonneg h hv),
          abs_of_pos (show 0 < 3+M (j+h) by linarith)]
        have : q j h v*|F h v-M (j+h)| = L h v*|F h v-M (j+h)|/A (j+h) := by unfold q; ring
        rw [this]
        have nn : 0 ≤ L h v*|F h v-M (j+h)|/A (j+h) :=
          div_nonneg (mul_nonneg (by linarith [L_pos (row_pc hv) h]) (abs_nonneg _)) (by linarith)
        exact div_le_div_of_nonneg_left nn (by norm_num) (by linarith)
    _ ≤ _ := by
        rw [← Finset.sum_div,← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        rwa [div_le_iff₀ (by linarith)]

/-- The total variation distance of consecutive laws is at most Δ_h/4. -/
theorem tv (j h : ℕ) (X : Set (ℕ × ℕ)) : |Pr j (h+1) X-Pr j h X| ≤ Dl h/4 := by
  classical
  have z : ∑ v ∈ row j, (q j (h+1) v-q j h v) = 0 := by
    rw [Finset.sum_sub_distrib,q_sum,q_sum,sub_self]
  have := half_sum (row j) _ (fun v => v ∈ X) z
  rw [Finset.sum_sub_distrib] at this
  unfold Pr
  linarith [q_abs j h]

/-- Deviations larger than κ. -/
def Bad (j : ℕ) (κ : ℝ) (h : ℕ) : Set (ℕ × ℕ) := {v | κ < |F h v-M (j+h)|}

lemma markov (j h : ℕ) {κ : ℝ} (hκ : 0 < κ) : Pr j h (Bad j κ h) ≤ Dl h/κ := by
  classical
  have p := A_pos (j+h)
  rw [le_div_iff₀ hκ,Pr,Finset.sum_mul]
  have := (div_le_iff₀ (show 0 < A (j+h) by linarith)).2 (dev h j)
  rw [Finset.sum_div] at this
  refine le_trans ?_ this
  refine (Finset.sum_le_sum fun v hv => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun v => v ∈ Bad j κ h) _) fun v hv _ => div_nonneg
      (mul_nonneg (by linarith [L_pos (row_pc hv) h]) (abs_nonneg _)) (by linarith))
  obtain ⟨a,b⟩ := Finset.mem_filter.1 hv
  rw [q,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt b) ?_) (by linarith)
  linarith [L_pos (row_pc a) h]

lemma forward (j H t : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Pr j (H+t) {v | ∃ i ≤ t, v ∈ Bad j κ (H+i)} ≤
      (∑ i ∈ Finset.range t, Dl (H+i))/4+(∑ i ∈ Finset.range (t+1), Dl (H+i))/κ := by
  induction t with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_div,zero_add,Finset.sum_range_one,Nat.add_zero]
    refine le_trans (Pr_mono (fun v _ hv => ?_) H) (markov j H hκ)
    obtain ⟨i,hi,hv⟩ := hv
    obtain rfl : i = 0 := by omega
    exact hv
  | succ t ih =>
    have a := Pr_mono (j := j) (X := {v | ∃ i ≤ t+1, v ∈ Bad j κ (H+i)})
      (Y := {v | ∃ i ≤ t, v ∈ Bad j κ (H+i)} ∪ Bad j κ (H+(t+1))) (fun v _ hv => by
        obtain ⟨i,hi,hv⟩ := hv
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with l | rfl
        · exact Or.inl ⟨i,by omega,hv⟩
        · exact Or.inr hv) (H+(t+1))
    have b := Pr_union j (H+(t+1)) {v | ∃ i ≤ t, v ∈ Bad j κ (H+i)} (Bad j κ (H+(t+1)))
    have c := (abs_le.1 (tv j (H+t) {v | ∃ i ≤ t, v ∈ Bad j κ (H+i)})).2
    have e := markov j (H+(t+1)) hκ
    rw [Finset.sum_range_succ,Finset.sum_range_succ _ (t+1),add_div,add_div]
    rw [← Nat.add_assoc] at *
    linarith

lemma backward (j t : ℕ) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Pr j n {v | ∃ i < t, v ∈ Bad j κ (n+1+i)} ≤
      (∑ i ∈ Finset.range t, Dl (n+i))/4+(∑ i ∈ Finset.range t, Dl (n+1+i))/κ := by
  induction t generalizing n with
  | zero => simp [Pr]
  | succ t ih =>
    have a := Pr_mono (j := j) (X := {v | ∃ i < t+1, v ∈ Bad j κ (n+1+i)})
      (Y := Bad j κ (n+1) ∪ {v | ∃ i < t, v ∈ Bad j κ (n+1+1+i)}) (fun v _ hv => by
        obtain ⟨i,hi,hv⟩ := hv
        rcases i with _ | i
        · exact Or.inl hv
        · exact Or.inr ⟨i,by omega,by rwa [show n+1+1+i = n+1+(i+1) by omega]⟩) (n+1)
    have b := Pr_union j (n+1) (Bad j κ (n+1)) {v | ∃ i < t, v ∈ Bad j κ (n+1+1+i)}
    have c := (abs_le.1 (tv j n {v | ∃ i < t+1, v ∈ Bad j κ (n+1+i)})).1
    have e := markov j (n+1) hκ
    have f := ih (n+1)
    rw [Finset.sum_range_succ',Finset.sum_range_succ',add_div,add_div]
    simp only [Nat.add_zero]
    have s1 : ∑ i ∈ Finset.range t, Dl (n+(i+1)) = ∑ i ∈ Finset.range t, Dl (n+1+i) :=
      Finset.sum_congr rfl fun i _ => by rw [show n+(i+1) = n+1+i by omega]
    have s2 : ∑ i ∈ Finset.range t, Dl (n+1+(i+1)) = ∑ i ∈ Finset.range t, Dl (n+1+1+i) :=
      Finset.sum_congr rfl fun i _ => by rw [show n+1+(i+1) = n+1+1+i by omega]
    rw [s1,s2]
    linarith

/-- mean-square-gaps, Theorem 6, the last claim: a random vertex follows the root, at all later ages. -/
theorem follow (hs : Summable Dl) (w H n : ℕ) {κ : ℝ} (hκ : 0 < κ) (hn : w+H ≤ n) :
    Pr w (n-w) {v | ∃ h ≥ H, κ < |F h v-M (w+h)|} ≤ (1/4+1/κ)*∑' i, Dl (H+i) := by
  classical
  obtain ⟨t,rfl⟩ : ∃ t, n = w+H+t := ⟨n-(w+H),by omega⟩
  rw [show w+H+t-w = H+t by omega]
  have hs' : Summable fun i => Dl (H+i) := by simpa only [Nat.add_comm H] using (summable_nat_add_iff H).2 hs
  have part (T : ℕ) : ∑ i ∈ Finset.range T, Dl (H+i) ≤ ∑' i, Dl (H+i) :=
    hs'.sum_le_tsum _ fun i _ => Dl_nonneg _
  obtain ⟨T,hT⟩ : ∃ T, ∀ v ∈ row w, (∃ h ≥ H, v ∈ Bad w κ h) → ∃ h ≥ H, h < H+t+1+T ∧ v ∈ Bad w κ h := by
    have : ∀ v, ∃ T, (∃ h ≥ H, v ∈ Bad w κ h) → ∃ h ≥ H, h < H+t+1+T ∧ v ∈ Bad w κ h := fun v => by
      by_cases c : ∃ h ≥ H, v ∈ Bad w κ h
      · obtain ⟨h,h1,h2⟩ := c
        exact ⟨h,fun _ => ⟨h,h1,by omega,h2⟩⟩
      · exact ⟨0,fun c' => (c c').elim⟩
    choose f hf using this
    refine ⟨(row w).sup f,fun v hv c => ?_⟩
    obtain ⟨h,h1,h2,h3⟩ := hf v c
    have : f v ≤ (row w).sup f := Finset.le_sup hv
    exact ⟨h,h1,by omega,h3⟩
  have a := Pr_mono (j := w) (X := {v | ∃ h ≥ H, κ < |F h v-M (w+h)|})
    (Y := {v | ∃ i ≤ t, v ∈ Bad w κ (H+i)} ∪ {v | ∃ i < T, v ∈ Bad w κ (H+t+1+i)}) (fun v hv c => by
      obtain ⟨h,h1,h2,h3⟩ := hT v hv c
      by_cases l : h ≤ H+t
      · exact Or.inl ⟨h-H,by omega,by rwa [Nat.add_sub_cancel' h1]⟩
      · exact Or.inr ⟨h-(H+t+1),by omega,by rwa [Nat.add_sub_cancel' (by omega)]⟩) (H+t)
  have b := Pr_union w (H+t) {v | ∃ i ≤ t, v ∈ Bad w κ (H+i)} {v | ∃ i < T, v ∈ Bad w κ (H+t+1+i)}
  have c := forward w H t hκ
  have e := backward w T hκ (H+t)
  have g1 := part (t+T)
  have g2 := part (t+1+T)
  rw [Finset.sum_range_add] at g1 g2
  simp only [← Nat.add_assoc] at g1 g2
  have h1 := div_le_div_of_nonneg_right g1 (show (0:ℝ) ≤ 4 by norm_num)
  have h2 := div_le_div_of_nonneg_right g2 hκ.le
  rw [add_div] at h1 h2
  have : (1/4+1/κ)*∑' i, Dl (H+i) = (∑' i, Dl (H+i))/4+(∑' i, Dl (H+i))/κ := by ring
  rw [this]
  linarith

end Kol.Tr
