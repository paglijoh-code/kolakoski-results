import RgTv
import RgConv

/-!
# structure/decoding-group-random-elements, §9.4: consequences of Theorem M

Every event of the split depths has its uniform probability up to O_k(1/n); the depths are distinct, all
orders are equally likely, and D/n converges in law to independent uniform variables.
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open MeasureTheory

/-! ### Events -/

/-- Theorem M for events: the probability of D ∈ A is #A/n^{k−1} up to K/n. -/
theorem theorem_M_event (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (Fin m → Fin n),
    |∑ e ∈ A, tl n m e-#A/n^m| ≤ K/n := by
  obtain ⟨K,K0,h⟩ := theorem_M m
  refine ⟨K,K0,fun n hn A => ?_⟩
  have : ∑ e ∈ A, tl n m e-(#A:ℝ)/n^m = ∑ e ∈ A, (tl n m e-1/n^m) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]; ring
  rw [this]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => abs_nonneg _).trans (h n hn))

lemma desc_bound (m : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1-(m:ℝ)^2/n ≤ (n.descFactorial m:ℝ)/n^m ∧
    (n.descFactorial m:ℝ)/n^m ≤ 1 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rcases le_or_gt m n with h | h
    · have a : (((n-m:ℕ):ℝ))^m ≤ n.descFactorial m := by
        have := (Nat.pow_le_pow_left (show n-m ≤ n+1-m by omega) m).trans
          (Nat.pow_sub_le_descFactorial n m)
        exact_mod_cast this
      rw [Nat.cast_sub h] at a
      have hm : (m:ℝ) ≤ n := by exact_mod_cast h
      have b := one_add_mul_le_pow (show (-2:ℝ) ≤ -(m/n) by
        have : (m:ℝ)/n ≤ 1 := (div_le_one n0).2 hm
        linarith) m
      have c : (1+-((m:ℝ)/n))^m = ((n:ℝ)-m)^m/n^m := by
        rw [← div_pow]; congr 1; field_simp; ring
      rw [c] at b
      have d := div_le_div_of_nonneg_right a (by positivity : (0:ℝ) ≤ n^m)
      have e : 1+(m:ℝ)*-(m/n) = 1-(m:ℝ)^2/n := by ring
      linarith
    · have : (1:ℝ) ≤ (m:ℝ)^2/n := by
        rw [le_div_iff₀ n0,one_mul]
        exact_mod_cast (show n ≤ m^2 by nlinarith)
      have : (0:ℝ) ≤ (n.descFactorial m:ℝ)/n^m := by positivity
      linarith
  · rw [div_le_one (by positivity)]
    exact_mod_cast Nat.descFactorial_le_pow n m

open Classical in
lemma card_inj (n m : ℕ) : #{e : Fin m → Fin n | Function.Injective e} = n.descFactorial m := by
  have := Fintype.card_embedding_eq (α := Fin m) (β := Fin n)
  rw [Fintype.card_fin,Fintype.card_fin] at this
  rw [← this,← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)

open Classical in
/-- **Theorem M, ties**: the depths are distinct with probability 1 − O_k(1/n). -/
theorem theorem_M_distinct (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    |∑ e : Fin m → Fin n with Function.Injective e, tl n m e-1| ≤ K/n := by
  obtain ⟨K,K0,h⟩ := theorem_M_event m
  refine ⟨K+m^2,by positivity,fun n hn => ?_⟩
  have a := abs_le.1 (h n hn {e | Function.Injective e})
  rw [card_inj] at a
  have b := desc_bound m hn
  have c : (K+(m:ℝ)^2)/n = K/n+(m:ℝ)^2/n := add_div _ _ _
  have : (0:ℝ) ≤ (m:ℝ)^2/n := by positivity
  rw [c,abs_le]; constructor <;> linarith

open Classical in
lemma card_order (n m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (#{e : Fin m → Fin n | StrictMono (e ∘ σ)}:ℝ)*(m.factorial:ℝ) = n.descFactorial m := by
  have eq : ∀ τ : Equiv.Perm (Fin m), #{e : Fin m → Fin n | StrictMono (e ∘ τ)} =
      #{e : Fin m → Fin n | StrictMono e} := fun τ =>
    card_bij (fun e _ => e ∘ τ) (fun e h => by simpa using h)
      (fun e _ e' _ h => τ.surjective.injective_comp_right h)
      fun e h => ⟨e ∘ τ.symm,by simpa [Function.comp_assoc] using h,by simp [Function.comp_assoc]⟩
  have s : ∑ τ : Equiv.Perm (Fin m), #{e : Fin m → Fin n | StrictMono (e ∘ τ)} =
      n.descFactorial m := by
    rw [← card_inj,← card_biUnion]
    · congr 1
      ext e
      simp only [mem_biUnion,mem_univ,true_and,mem_filter]
      constructor
      · rintro ⟨τ,h⟩
        have := h.injective
        exact (Function.Injective.of_comp_iff' e τ.bijective).1 this
      · exact fun h => ⟨Tuple.sort e,(Tuple.monotone_sort e).strictMono_of_injective
          (h.comp (Tuple.sort e).injective)⟩
    · intro τ _ τ' _ ne
      rw [Function.onFun,disjoint_left]
      intro e h h'
      rw [mem_filter] at h h'
      refine ne ?_
      have q := Tuple.unique_monotone h.2.monotone h'.2.monotone
      have i : Function.Injective e := (Function.Injective.of_comp_iff' e τ.bijective).1 h.2.injective
      exact Equiv.ext fun x => i (congrFun q x)
  rw [sum_congr rfl fun τ _ => eq τ,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    smul_eq_mul] at s
  rw [eq σ,← s]; push_cast; ring

open Classical in
/-- **Theorem M, orders**: each of the (k−1)! orders has probability 1/(k−1)! + O_k(1/n). -/
theorem theorem_M_order (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ σ : Equiv.Perm (Fin m),
    |∑ e : Fin m → Fin n with StrictMono (e ∘ σ), tl n m e-1/m.factorial| ≤ K/n := by
  obtain ⟨K,K0,h⟩ := theorem_M_event m
  refine ⟨K+m^2,by positivity,fun n hn σ => ?_⟩
  have a := abs_le.1 (h n hn {e | StrictMono (e ∘ σ)})
  have f1 : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 m.factorial_ne_zero
  have f0 : (0:ℝ) < m.factorial := by linarith
  have b := desc_bound m hn
  have c : (#{e : Fin m → Fin n | StrictMono (e ∘ σ)}:ℝ)/n^m =
      (n.descFactorial m:ℝ)/n^m*(1/m.factorial) := by
    rw [← card_order n m σ]; field_simp
  rw [c] at a
  have u0 : (0:ℝ) < 1/m.factorial := by positivity
  have u1 : (1:ℝ)/m.factorial ≤ 1 := (div_le_one f0).2 f1
  have q : (0:ℝ) ≤ (m:ℝ)^2/n := by positivity
  have r1 := mul_le_mul_of_nonneg_right b.1 u0.le
  have r2 := mul_le_mul_of_nonneg_right b.2 u0.le
  have r3 := mul_le_mul_of_nonneg_left u1 q
  have c : (K+(m:ℝ)^2)/n = K/n+(m:ℝ)^2/n := add_div _ _ _
  rw [c,abs_le]; constructor <;> linarith

/-! ### Four leaves -/

lemma card_mid (n : ℕ) : (#{e : Fin 3 → Fin n | e 1 < e 0 ∧ e 1 < e 2}:ℝ) =
    ((n:ℝ)-1)*n*(2*n-1)/6 := by
  have a : (#{e : Fin 3 → Fin n | e 1 < e 0 ∧ e 1 < e 2}:ℝ) =
      ∑ b ∈ range n, ((n:ℝ)-1-b)^2 := by
    rw [← sum_boole]
    have h := Sv_fin n 3 fun s => if s.getD 1 0 < s.getD 0 0 ∧ s.getD 1 0 < s.getD 2 0
      then (1:ℝ) else 0
    have h' : ∑ e : Fin 3 → Fin n, (if e 1 < e 0 ∧ e 1 < e 2 then (1:ℝ) else 0) =
        ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, if b < a ∧ b < c then (1:ℝ) else 0 := by
      refine Eq.trans (sum_congr rfl fun e _ => ?_) h.symm
      simp [List.ofFn_succ]
    rw [h',sum_comm]
    refine sum_congr rfl fun b hb => ?_
    have e : ∀ a c : ℕ, (if b < a ∧ b < c then (1:ℝ) else 0) =
        (if b < a then 1 else 0)*(if b < c then 1 else 0) := fun a c => by
      by_cases h : b < a <;> by_cases h' : b < c <;> simp [h,h']
    simp only [e]
    rw [← sum_mul_sum,cnt_lt b n (mem_range.1 hb)]; ring
  rw [a]
  have : ∀ n : ℕ, ∀ x : ℝ, ∑ b ∈ range n, (x-1-b)^2 =
      n*(x-1)^2-(x-1)*(n*(n-1))+(n-1)*n*(2*n-1)/6 := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [this]; ring

/-- **Theorem M for four leaves**: the first split is two against two (D₂ smallest) with probability
1/3 + O(1/n), and one against three with probability 2/3 + O(1/n). -/
theorem theorem_M_four : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    |∑ e : Fin 3 → Fin n with e 1 < e 0 ∧ e 1 < e 2, tl n 3 e-1/3| ≤ K/n ∧
    |∑ e : Fin 3 → Fin n with ¬(e 1 < e 0 ∧ e 1 < e 2), tl n 3 e-2/3| ≤ K/n := by
  obtain ⟨K,K0,h⟩ := theorem_M_event 3
  refine ⟨K+1,by positivity,fun n hn => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have c : (K+1)/n = K/n+1/n := add_div _ _ _
  have d : ((n:ℝ)-1)*n*(2*n-1)/6/n^3 = 1/3-1/n*(1/2-1/6*(1/n)) := by field_simp; ring
  have i0 : 0 < 1/(n:ℝ) := by positivity
  have i1 : 1/(n:ℝ) ≤ 1 := (div_le_one n0).2 n1
  have e1 : 0 ≤ 1/(n:ℝ)*(1/2-1/6*(1/n)) := mul_nonneg i0.le (by linarith)
  have e2 : 1/(n:ℝ)*(1/2-1/6*(1/n)) ≤ 1/n := mul_le_of_le_one_right i0.le (by linarith)
  constructor
  · have a := abs_le.1 (h n hn {e | e 1 < e 0 ∧ e 1 < e 2})
    rw [card_mid,d] at a
    rw [c,abs_le]; constructor <;> linarith
  · have a := abs_le.1 (h n hn {e | ¬(e 1 < e 0 ∧ e 1 < e 2)})
    have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3 → Fin n)))
      (fun e => e 1 < e 0 ∧ e 1 < e 2)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at s
    have s' := congrArg (Nat.cast (R := ℝ)) s
    push_cast at s'
    rw [card_mid] at s'
    have t : (#{e : Fin 3 → Fin n | ¬(e 1 < e 0 ∧ e 1 < e 2)}:ℝ)/n^3 = 1-(1/3-1/n*(1/2-1/6*(1/n))) := by
      rw [← d,eq_sub_iff_add_eq,← add_div,add_comm,s',div_self (by positivity)]
    rw [t] at a
    rw [c,abs_le]; constructor <;> linarith

/-! ### The limit in law -/

/-- k − 1 independent uniform variables on [0, 1]. -/
noncomputable def Um (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0:ℝ) 1)
instance (m : ℕ) : IsProbabilityMeasure (Um m) := by unfold Um; infer_instance

/-- The box of a vector. -/
noncomputable def Bx {m n : ℕ} (e : Fin m → Fin n) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i => Set.Ico ((e i:ℕ)/(n:ℝ)) (((e i:ℕ)+1)/(n:ℝ))
lemma Bx_meas {m n : ℕ} (e : Fin m → Fin n) : MeasurableSet (Bx e) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico
lemma Bx_vol {m n : ℕ} (hn : 1 ≤ n) (e : Fin m → Fin n) : (Um m).real (Bx e) = 1/n^m := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold Um Bx
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  have : ∀ i : Fin m, ((volume.restrict (Set.Icc (0:ℝ) 1))
      (Set.Ico ((e i:ℕ)/(n:ℝ)) (((e i:ℕ)+1)/(n:ℝ)))).toReal = 1/n := fun i => by
    have h1 : ((e i:ℕ):ℝ)+1 ≤ n := by exact_mod_cast (e i).2
    have sub : Set.Ico ((e i:ℕ)/(n:ℝ)) (((e i:ℕ)+1)/(n:ℝ)) ⊆ Set.Icc (0:ℝ) 1 := fun x hx =>
      ⟨le_trans (by positivity) hx.1,hx.2.le.trans ((div_le_one n0).2 h1)⟩
    rw [Measure.restrict_apply measurableSet_Ico,Set.inter_eq_left.2 sub,Real.volume_Ico,
      ENNReal.toReal_ofReal (by rw [← sub_div]; ring_nf; positivity)]
    ring
  rw [prod_congr rfl fun i _ => this i]; simp
lemma Bx_mem {m n : ℕ} (hn : 1 ≤ n) (e : Fin m → Fin n) {u : Fin m → ℝ} (h0 : ∀ i, 0 ≤ u i) :
    u ∈ Bx e ↔ ∀ i, ⌊u i*n⌋₊ = e i := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold Bx
  rw [Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [Set.mem_Ico,div_le_iff₀ n0,lt_div_iff₀ n0,Nat.floor_eq_iff (mul_nonneg (h0 i) n0.le)]
lemma Um_ae (m : ℕ) : ∀ᵐ u ∂Um m, ∀ i, u i ∈ Set.Ico (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂(volume.restrict (Set.Icc (0:ℝ) 1)), x ∈ Set.Ico (0:ℝ) 1 := by
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => volume.restrict (Set.Icc (0:ℝ) 1))
    (i := i)).eventually h
/-- The mean over the grid is the integral of the function read at the grid point below. -/
lemma grid {m n : ℕ} (hn : 1 ≤ n) (f : (Fin m → ℝ) → ℝ) :
    ∑ e : Fin m → Fin n, f (fun i => (e i:ℕ)/(n:ℝ))*(1/n^m) =
      ∫ u, f (fun i => (⌊u i*n⌋₊:ℝ)/n) ∂Um m := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have a : ∀ᵐ u ∂Um m, f (fun i => ((⌊u i*(n:ℝ)⌋₊:ℕ):ℝ)/n) =
      ∑ e : Fin m → Fin n, (Bx e).indicator (fun _ => f fun i => (e i:ℕ)/(n:ℝ)) u := by
    filter_upwards [Um_ae m] with u hu
    have lt : ∀ i, ⌊u i*n⌋₊ < n := fun i => by
      rw [Nat.floor_lt (mul_nonneg (hu i).1 n0.le)]
      exact mul_lt_of_lt_one_left n0 (hu i).2
    rw [sum_eq_single (fun i => (⟨⌊u i*n⌋₊,lt i⟩ : Fin n))]
    · rw [Set.indicator_of_mem ((Bx_mem hn _ fun i => (hu i).1).2 fun _ => rfl)]
    · intro e _ ne
      refine Set.indicator_of_notMem (fun h => ne (funext fun i => Fin.ext ?_)) _
      exact ((Bx_mem hn e fun i => (hu i).1).1 h i).symm
    · exact fun h => absurd (mem_univ _) h
  rw [integral_congr_ae a,integral_finsetSum _ fun e _ =>
    (integrable_const _).indicator (Bx_meas e)]
  refine sum_congr rfl fun e _ => ?_
  rw [integral_indicator_const _ (Bx_meas e),Bx_vol hn,smul_eq_mul,mul_comm]

/-- **Theorem M, limit in law**: D/n converges in law to k − 1 independent uniform variables. -/
theorem theorem_M_law (m : ℕ) {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ u, |f u| ≤ B) :
    Filter.Tendsto (fun n : ℕ => ∑ e : Fin m → Fin n, tl n m e*f fun i => (e i:ℕ)/(n:ℝ)) Filter.atTop
      (nhds (∫ u, f u ∂Um m)) := by
  obtain ⟨K,K0,h⟩ := theorem_M m
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have g : Filter.Tendsto (fun n : ℕ => ∫ u, f (fun i => (⌊u i*n⌋₊:ℝ)/n) ∂Um m) Filter.atTop
      (nhds (∫ u, f u ∂Um m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => ?_) (integrable_const B)
      (fun n => .of_forall fun u => hB _) ?_
    · refine (hf.measurable.comp (measurable_pi_iff.2 fun i => ?_)).aestronglyMeasurable
      exact (measurable_from_top.comp (Nat.measurable_floor.comp
        ((measurable_pi_apply i).mul_const _))).div_const _
    · filter_upwards [Um_ae m] with u hu
      refine (hf.tendsto u).comp (tendsto_pi_nhds.2 fun i => ?_)
      exact (tendsto_nat_floor_mul_div_atTop (hu i).1).comp tendsto_natCast_atTop_atTop
  have z : Filter.Tendsto (fun n : ℕ => B*K/n) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have d : Filter.Tendsto (fun n : ℕ => (∑ e : Fin m → Fin n, tl n m e*f fun i => (e i:ℕ)/(n:ℝ))-
      ∫ u, f (fun i => (⌊u i*n⌋₊:ℝ)/n) ∂Um m) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [← grid hn,← sum_sub_distrib,Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ e : Fin m → Fin n, B*|tl n m e-1/n^m| := sum_le_sum fun e _ => by
          rw [mul_comm (tl n m e),← mul_sub,abs_mul]
          exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)
      _ ≤ _ := by
          rw [← mul_sum,mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (h n hn) B0
  simpa using d.add g

#print axioms theorem_M_distinct
#print axioms theorem_M_order
#print axioms theorem_M_four
#print axioms theorem_M_law
end Kol.Rg
