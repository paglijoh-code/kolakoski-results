import SecondStartCheck

/-! Containment, finite seed lists and the endpoint comparison for repeated factors. -/
namespace Kol.ReturnGaps
open Kol.SecondStart Kol.PR

def left (a : ℕ) := P a - 1
def right (b : ℕ) := P b + 1

lemma lm : Monotone left := fun _ _ h => Nat.sub_le_sub_right (P_mono h) 1
lemma rm : Monotone right := fun _ _ h => Nat.add_le_add_right (P_mono h) 1

lemma padded {x z : ℕ → ℕ} {t : ℕ} (h : Pads x z t) :
    left^[t] (x 0) ≤ x t ∧ z t ≤ right^[t] (z 0) := by
  induction t with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    obtain ⟨l,r⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨hl,_,_,hr⟩ := h t (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(lm l).trans (by unfold left; omega), hr.trans (rm r)⟩

/-- Enlarge only for containment. No parity or occurrence claim is made
for any of the added levels. Applies both at threshold 41 and at 60. -/
theorem enlarge {A a : ℕ} (base : 41 ≤ A) (ha : A ≤ a) :
    ∃ c k : ℕ, A ≤ c ∧ c < left A ∧ left^[k] c ≤ a ∧ a+1 ≤ right^[k] (c+1) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases stop : a < left A
    · exact ⟨a,0,ha,stop,le_rfl,le_rfl⟩
    let b := BDK.J (a+1)
    have hb : A ≤ b := BDK.le_J (by unfold left at stop; omega)
    have h := BDK.J_spec (a+1)
    change P b ≤ a+1 ∧ a+1 < P (b+1) at h
    have grow := P_four b
    obtain ⟨c,k,hc,lt,l,r⟩ := ih b (by omega) hb
    refine ⟨c,k+1,hc,lt,?_,?_⟩
    · rw [Function.iterate_succ_apply']
      exact (lm l).trans (by unfold left; omega)
    · rw [Function.iterate_succ_apply']
      exact le_trans (by unfold right; omega : a+1 ≤ right (b+1)) (rm r)

theorem finite_seed {x z : ℕ → ℕ} {t A : ℕ} (h : Pads x z t)
    (base : 41 ≤ A) (start : A ≤ x 0) (width : z 0 ≤ x 0 + 1) :
    ∃ c k : ℕ, A ≤ c ∧ c < left A ∧ t ≤ k ∧
      left^[k] c ≤ x t ∧ z t ≤ right^[k] (c+1) := by
  obtain ⟨c,j,hc,lt,l,r⟩ := enlarge base start
  obtain ⟨lo,hi⟩ := padded h
  refine ⟨c,t+j,hc,lt,by omega,?_,?_⟩
  · rw [Function.iterate_add_apply]
    exact ((lm.iterate t) l).trans lo
  · rw [Function.iterate_add_apply]
    exact hi.trans ((rm.iterate t) (width.trans r))

lemma guards {b u v : ℕ} (lo : b+3 ≤ u) (hi : u+6 ≤ v) (k : ℕ) :
    right^[k] b + 3 ≤ P^[k] u ∧ P^[k] (u+3) + 3 ≤ left^[k] v := by
  induction k with
  | zero => exact ⟨lo,hi⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have h₁ := P_mono ih.1
    have h₂ := P_mono ih.2
    have h₃ := P_add3 (right^[k] b)
    have h₄ := P_add3 (P^[k] (u+3))
    unfold right at *
    unfold left at *
    omega

/-- A triple protected by three sites on both sides fits inside the deficit. -/
lemma triple {b u v k x z : ℕ} (lo : b+3 ≤ u) (hi : u+6 ≤ left v)
    (l : left^[k] v ≤ x) (r : z ≤ right^[k] b) :
    z ≤ P^[k] u ∧ z + 1 + (P^[k] (u+3) - P^[k] u) ≤ P x := by
  obtain ⟨hl,hr⟩ := guards lo hi k
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at hr
  have inc := iter_mono k (show u ≤ u+3 by omega)
  have := lm l
  unfold left at *
  omega

/-- The explicit list in the second-start corollary. -/
theorem later_list {x y n : ℕ} (order : x < y) (large : 690 < y)
    (same : seg x (x+n) = seg y (y+n)) :
    ∃ u k : ℕ, 45 ≤ u ∧ u ≤ left 41 + 3 ∧ y ≤ P^[k] u ∧
      y + n + 1 + (P^[k] (u+3) - P^[k] u) ≤ P y := by
  obtain ⟨t,_,_,a,b,_,h,_,start,_,width,_,_,_,ey,ew⟩ := descent41 order large same
  obtain ⟨c,k,hc,lt,_,l,r⟩ := finite_seed h le_rfl start width
  rw [ey] at l
  rw [ew] at r
  have bound : c+4+6 ≤ left c := by unfold left; have := P_four c; omega
  obtain ⟨hu,hg⟩ := triple (by omega : c+1+3 ≤ c+4) bound l r
  exact ⟨c+4,k,by omega,by omega,by omega,hg⟩

/-- Thresholds in endpoint-profiles. -/
theorem endpoint_table :
    [5,6,7].map (fun a : ℕ => (List.range 4).map (fun i => left^[i] a)) =
      [[5,6,8,11],[6,8,11,16],[7,9,13,19]] ∧
    [5,7,8,10,11].map (fun a : ℕ => (List.range 4).map (fun i => right^[i] a)) =
      [[5,8,13,21],[7,11,18,28],[8,13,21,33],[10,16,25,38],[11,18,28,43]] ∧
    left^[4] 7 = 28 ∧ left^[4] 8 = 33 ∧ P 41 = 61 := by decide +kernel

theorem threshold {a j x : ℕ} (ha : a = 7 ∨ a = 8) (hj : 3 ≤ j)
    (hx : x < left^[j] a) : P x ≤ right^[j] a := by
  have bound : left^[j+1] a ≤ right^[j] a := by
    clear hx
    induction j, hj using Nat.le_induction with
    | base => rcases ha with rfl | rfl <;> decide +kernel
    | succ j _ ih =>
      rw [Function.iterate_succ_apply' left, Function.iterate_succ_apply' right]
      have := P_mono ih
      unfold left right at *
      omega
  rw [Function.iterate_succ_apply'] at bound
  have := RO.P_lt_iff.mpr hx
  unfold left at *
  omega


def gap (u k : ℕ) : ℕ := P^[k] (u+3) - P^[k] u

/-- Positive lower normalized length, written without division. -/
def thick (u : ℕ) : Prop :=
  ∃ C K : ℕ, ∀ k ≥ K, P^[k] 2 ≤ C * gap u k

/-- Uniform linear deficit for all sufficiently late second cuts. -/
def linear : Prop :=
  ∃ C Y : ℕ, ∀ x y n : ℕ, Y ≤ y → x < y → seg x (x+n) = seg y (y+n) →
    y ≤ C * (P y - (y+n))

lemma uniform (m : ℕ) (all : ∀ u, 45 ≤ u → u ≤ m → thick u) :
    ∃ C K : ℕ, ∀ u, 45 ≤ u → u ≤ m → ∀ k ≥ K, P^[k] 2 ≤ C * gap u k := by
  induction m with
  | zero => exact ⟨0,0,fun u hu hm => by omega⟩
  | succ m ih =>
    obtain ⟨C,K,h⟩ := ih (fun u l r => all u l (by omega))
    by_cases big : 45 ≤ m+1
    · obtain ⟨D,L,g⟩ := all _ big le_rfl
      refine ⟨max C D,max K L,fun u l r k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le r with rfl | lt
      · exact (g k (by omega)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
      · exact (h u l (by omega) k (by omega)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact ⟨0,0,fun u l r => by omega⟩

lemma scale63 {u : ℕ} (hu : u ≤ 63) (k : ℕ) :
    P^[k] u ≤ 2^10 * P^[k] 2 := by
  have grow (a j : ℕ) : P^[j] a ≤ 2^j * a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iter_succ, pow_succ, mul_comm (2^j), mul_assoc]
      exact (P_le_two _).trans (Nat.mul_le_mul_left 2 ih)
  have h := iter_mono k (hu.trans (show 63 ≤ P^[10] 2 by decide +kernel))
  rw [← Function.iterate_add_apply, Nat.add_comm k, Function.iterate_add_apply] at h
  exact h.trans (grow _ _)

theorem linear_of_thick (all : ∀ u, 45 ≤ u → u ≤ 63 → thick u) : linear := by
  obtain ⟨C,K,h⟩ := uniform 63 all
  refine ⟨2^10*C,691 + P^[K] 63,fun x y n big order same => ?_⟩
  obtain ⟨u,k,lo,hi,hy,hgap⟩ := later_list order (by omega) same
  have hu : u ≤ 63 := by
    have : left 41 = 60 := by decide +kernel
    omega
  have hk : K ≤ k := by
    by_contra! bad
    have mono : Monotone (fun j => P^[j] 63) := by
      apply monotone_nat_of_le_succ
      intro j
      rw [iter_succ]
      exact le_P _
    have : y ≤ P^[K] 63 := hy.trans ((iter_mono k hu).trans (mono bad.le))
    omega
  rw [mul_assoc]
  exact (hy.trans (scale63 hu k)).trans (Nat.mul_le_mul_left _
    ((h u lo hu k hk).trans (Nat.mul_le_mul_left C (by unfold gap; omega))))

/-- Failure of a uniform margin forces arbitrarily late, arbitrarily small
normalized lengths for one and the same triple on the finite list. -/
theorem small_fixed (fail : ¬ linear) :
    ∃ u : ℕ, 45 ≤ u ∧ u ≤ 63 ∧ ∀ C K : ℕ, ∃ k ≥ K, C * gap u k < P^[k] 2 := by
  have h := mt linear_of_thick fail
  unfold thick at h
  push Not at h
  exact h


open Filter Topology

theorem vanishing (fail : ¬ linear) :
    ∃ (u : ℕ) (f : ℕ → ℕ), 45 ≤ u ∧ u ≤ 63 ∧ Tendsto f atTop atTop ∧
      Tendsto (fun i => (gap u (f i) : ℝ) / P^[f i] 2) atTop (𝓝 0) := by
  obtain ⟨u,lo,hi,H⟩ := small_fixed fail
  choose f hf using fun i => H (i+1) i
  refine ⟨u,f,lo,hi,tendsto_atTop_mono (fun i => (hf i).1) tendsto_id,?_⟩
  refine squeeze_zero (fun i => by positivity) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro i
  have hp : 0 < (P^[f i] 2 : ℝ) := by
    exact_mod_cast (show 0 < P^[f i] 2 by have := (hf i).2; omega)
  rw [div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
  exact_mod_cast (hf i).2.le

#print axioms vanishing
#print axioms linear_of_thick
#print axioms small_fixed
#print axioms endpoint_table
#print axioms threshold
#print axioms enlarge
#print axioms later_list
end Kol.ReturnGaps
