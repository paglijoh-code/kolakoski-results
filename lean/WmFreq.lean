import WmTile
import WmDek

/-!
# structure/self-reading-model, Theorem 2 (iii): each finite word has a frequency, its mass under Dekking's law
-/

namespace Kol.Wm
open Finset Filter Topology Kol.FG

variable {D j1 : ℕ} {X : St} {W : ℕ → Bool}

/-- Letter and first h digits of the cut p. -/
def ky (W : ℕ → Bool) (h p : ℕ) : List Bool := W p::digs W h p

lemma ky_mem (h p : ℕ) : ky W h p ∈ KS h := mem_KS.2 (by simp [ky,digs])

/-- The number of places of w among the cuts below N. -/
def occ (W : ℕ → Bool) (w : List Bool) (N : ℕ) : ℕ := #{p ∈ range N | ws W p w.length = w}

lemma occ_mono (w : List Bool) {M N : ℕ} (h : M ≤ N) : occ W w M ≤ occ W w N :=
  card_le_card (filter_subset_filter _ (range_mono h))

lemma occ_add_le (w : List Bool) (M n : ℕ) : occ W w (M+n) ≤ occ W w M+n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have : occ W w (M+n+1) ≤ occ W w (M+n)+1 := by
      unfold occ
      rw [range_add_one,filter_insert]
      split
      · exact card_insert_le _ _
      · omega
    rw [← add_assoc]; omega

lemma occ_split (w : List Bool) (a n : ℕ) : occ W w (a+n) = occ W w a+#{j ∈ range n | ws W (a+j) w.length = w} := by
  unfold occ
  rw [card_filter,card_filter,card_filter,sum_range_add]

/-- One image: exact up to the last places. -/
lemma tile_occ {h p : ℕ} (g : GoodTo W h p) (w : List Bool) :
    it W h (p+1) = it W h p+Lty (ky W h p) ∧
    Fk w.length w (ky W h p) ≤ #{j ∈ range (Lty (ky W h p)) | ws W (it W h p+j) w.length = w} ∧
    #{j ∈ range (Lty (ky W h p)) | ws W (it W h p+j) w.length = w} ≤ Fk w.length w (ky W h p)+w.length := by
  have t := good_tile g
  have t : ws W (it W h p) (it W h (p+1)-it W h p) = Wty (ky W h p) := t
  have l := congrArg List.length t
  rw [ws_length] at l
  change _ = Lty (ky W h p) at l
  have s := it_strict (W := W) h (show p < p+1 by omega)
  rw [l] at t
  have e : ∀ j, j+w.length ≤ Lty (ky W h p) → ((Wty (ky W h p)).drop j).take w.length = ws W (it W h p+j) w.length :=
    fun j hj => by rw [← t]; exact ws_take_drop hj
  refine ⟨by omega,card_le_card fun j hj => ?_,?_⟩
  · obtain ⟨a,b,c⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨a,by rw [← e j b]; exact c⟩
  · have : {j ∈ range (Lty (ky W h p)) | ws W (it W h p+j) w.length = w} ⊆
        {j ∈ range (Lty (ky W h p)) | j+w.length ≤ Lty (ky W h p) ∧ ((Wty (ky W h p)).drop j).take w.length = w} ∪
        Ico (Lty (ky W h p)-w.length) (Lty (ky W h p)) := by
      intro j hj
      obtain ⟨a,c⟩ := mem_filter.1 hj
      by_cases b : j+w.length ≤ Lty (ky W h p)
      · exact mem_union_left _ (mem_filter.2 ⟨a,b,by rw [e j b]; exact c⟩)
      · refine mem_union_right _ (mem_Ico.2 ?_)
        have := mem_range.1 a; omega
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    rw [Nat.card_Ico]
    exact Nat.add_le_add_left (by omega) _

lemma Wf_len (ts u : List Bool) : (Wf u ts).length ≤ 2^ts.length*u.length := by
  induction ts generalizing u with
  | nil => simp [Wf]
  | cons t ts ih =>
    have a := ih (E t u)
    rw [length_E,valsum_eq] at a
    have b : u.count true ≤ u.length := List.count_le_length
    change (Wf (E t u) ts).length ≤ _
    refine a.trans ?_
    rw [List.length_cons,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

lemma Lty_ky (h p : ℕ) : Lty (ky W h p) ≤ 2^h := by
  have := Wf_len (digs W h p) [W p]
  have e : (digs W h p).length = h := by simp [digs]
  rw [e] at this
  rw [List.length_singleton,mul_one] at this
  exact this

/-- The images of the first M letters. -/
lemma sum_images (w : List Bool) (h M : ℕ) :
    (∑ p ∈ range M, Fk w.length w (ky W h p) ≤ occ W w (it W h M)+2^h*cBadTo W h M ∧
      occ W w (it W h M) ≤ ∑ p ∈ range M, Fk w.length w (ky W h p)+w.length*M+2^h*cBadTo W h M) ∧
    (∑ p ∈ range M, Lty (ky W h p) ≤ it W h M+2^h*cBadTo W h M ∧
      it W h M ≤ ∑ p ∈ range M, Lty (ky W h p)+2^h*cBadTo W h M) := by
  classical
  induction M with
  | zero =>
    have : it W h 0 = 0 := by have := it_le (W := W) h 0; omega
    simp [this,occ]
  | succ M ih =>
    obtain ⟨⟨a,b⟩,c,d⟩ := ih
    have B : cBadTo W h (M+1) = cBadTo W h M+if GoodTo W h M then 0 else 1 := by
      unfold cBadTo
      rw [card_filter,card_filter,sum_range_succ]
      congr 1
      by_cases g : GoodTo W h M <;> simp [g]
    rw [sum_range_succ,sum_range_succ,B]
    have L := Lty_ky (W := W) h M
    have F : Fk w.length w (ky W h M) ≤ Lty (ky W h M) := (card_filter_le _ _).trans (by rw [card_range])
    have D := it_dist (W := W) (show M ≤ M+1 by omega) h
    have m := it_strict (W := W) h (show M < M+1 by omega)
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le m.le
    have O := occ_split (W := W) w (it W h M) r
    rw [← hr] at O
    by_cases g : GoodTo W h M
    · obtain ⟨g1,g2,g3⟩ := tile_occ g w
      have : r = Lty (ky W h M) := by omega
      subst this
      rw [ite_eq_left g,add_zero]
      refine ⟨⟨by omega,?_⟩,by omega,by omega⟩
      rw [Nat.mul_succ]; omega
    · rw [ite_eq_right g,Nat.mul_succ,Nat.mul_succ]
      have u : #{j ∈ range r | ws W (it W h M+j) w.length = w} ≤ r := (card_filter_le _ _).trans (by rw [card_range])
      have D2 := D.2
      rw [show M+1-M = 1 by omega,mul_one] at D2
      refine ⟨⟨by omega,by omega⟩,by omega,by omega⟩

section
variable (h : Full (par D j1) X)
include h

lemma Full.bad_small (hD : 1 ≤ D) (k : ℕ) : Tendsto (fun M : ℕ => (cBadTo X.W k M : ℝ)/M) atTop (𝓝 0) := by
  obtain ⟨C,C0,hC⟩ := h.badTo
  have l1 : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have l2 : Tendsto (fun N : ℕ => C*2^k/Real.log N) atTop (𝓝 0) := l1.const_div_atTop _
  refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_ l2
  filter_upwards [eventually_ge_atTop 3] with M hM
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have L : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le M0]
    have : (3:ℝ) ≤ M := by exact_mod_cast hM
    linarith [Real.exp_one_lt_d9]
  rw [div_le_div_iff₀ M0 (by linarith)]
  refine le_trans ?_ (hC k M (by omega))
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ L (by omega)) (by positivity)

/-- Means over the first M letters of a function of the letter and the first h digits. -/
lemma Full.mean_key (hD : 1 ≤ D) (k : ℕ) (φ : List Bool → ℕ) :
    Tendsto (fun M : ℕ => ((∑ p ∈ range M, φ (ky X.W k p) : ℕ) : ℝ)/M) atTop (𝓝 ((∑ y ∈ KS k, (φ y:ℝ))/2^(k+1))) := by
  classical
  have e : ∀ M : ℕ, ((∑ p ∈ range M, φ (ky X.W k p) : ℕ) : ℝ)/M =
      ∑ y ∈ KS k, (φ y:ℝ)*((cnt X.W k (y.headD false) (fun m => y.tail.getD m false) M : ℝ)/M) := by
    intro M
    rw [← sum_fiberwise_of_maps_to (s := range M) (t := KS k) (g := ky X.W k) (fun p _ => ky_mem k p),Nat.cast_sum,sum_div]
    refine sum_congr rfl fun y hy => ?_
    have c : #{p ∈ range M | ky X.W k p = y} = cnt X.W k (y.headD false) (fun m => y.tail.getD m false) M := by
      unfold cnt
      congr 1
      refine filter_congr fun p _ => ?_
      have ly := mem_KS.1 hy
      obtain ⟨a,us,rfl⟩ := List.exists_cons_of_length_eq_add_one ly
      have lu : us.length = k := by simpa using ly
      simp only [ky,List.headD_cons,List.tail_cons,List.cons.injEq]
      refine and_congr_right fun _ => ⟨fun q m hm => ?_,fun q => ?_⟩
      · rw [← q]; simp [digs,hm]
      · subst lu; exact digs_eq q
    rw [← c,sum_congr rfl (g := fun _ => φ y) (fun p hp => by rw [(mem_filter.1 hp).2]),sum_const,smul_eq_mul]
    push_cast; ring
  simp only [e,sum_div]
  refine tendsto_finsetSum _ fun y _ => ?_
  have := (h.strings hD k (y.headD false) (fun m => y.tail.getD m false)).const_mul (φ y:ℝ)
  rwa [mul_one_div] at this

/-- Theorem 2 (iii): the frequency of w along the prefixes of W is its mass under Dekking's law. -/
theorem Full.frequency (hD : 1 ≤ D) (w : List Bool) :
    Tendsto (fun N : ℕ => (occ X.W w N : ℝ)/N) atTop (𝓝 (Dk.m w)) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨n,hn⟩ : ∃ n, n = w.length := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (((n:ℝ)+1)/ε+1) (by norm_num : (1:ℝ) < 3/2)
  set L : ℝ := (3/2)^k with hL
  set S : ℝ := ∑ y ∈ KS k, (Fk w.length w y : ℝ) with hS
  set f : ℝ := S/2^(k+1) with hf
  have p2 : (0:ℝ) < 2^k := by positivity
  have p3 : (0:ℝ) < 3^k := by positivity
  have L0 : 0 < L := by positivity
  have fL : S/(2*3^k)*L = f := by rw [hL,hf,div_pow,pow_succ]; field_simp
  have nL : (n:ℝ)*(2/3)^k*L = n := by rw [hL,mul_assoc,← mul_pow]; norm_num
  obtain ⟨m1,m2⟩ := mass_tiles k w
  rw [← hS] at m1 m2
  rw [← hn] at m2
  set μ := Dk.m w
  have m0 : 0 ≤ μ := MeasureTheory.measureReal_nonneg
  have mle : μ ≤ 1 := MeasureTheory.measureReal_le_one
  have m1 : f ≤ μ*L := by rw [← fL]; gcongr
  have m2 : μ*L ≤ f+n := by
    calc μ*L ≤ (S/(2*3^k)+n*(2/3)^k)*L := by gcongr
      _ = f+n := by rw [add_mul,fL,nL]
  have T1 := h.mean_key hD k (Fk w.length w)
  have T2 := h.mean_key hD k Lty
  rw [sum_len,show (2*3^k:ℝ)/2^(k+1) = L by rw [hL,div_pow,pow_succ]; field_simp] at T2
  have T3 := h.bad_small hD k
  have p8 : (0:ℝ) < 1/8/2^k := by positivity
  obtain ⟨M1,h1⟩ := Metric.tendsto_atTop.1 T1 (1/8) (by norm_num)
  obtain ⟨M2,h2⟩ := Metric.tendsto_atTop.1 T2 (1/8) (by norm_num)
  obtain ⟨M3,h3⟩ := Metric.tendsto_atTop.1 T3 _ p8
  refine ⟨2^k*(M1+M2+M3+8*2^k+1),fun N hN => ?_⟩
  -- the greatest M with P^k(M) ≤ N
  have ex : ∃ M, it X.W k M ≤ N ∧ N < it X.W k (M+1) := by
    have z : it X.W k 0 ≤ N := by have := it_le (W := X.W) k 0; omega
    have u : N < it X.W k (N+1) := le_it (W := X.W) k (N+1)
    refine ⟨Nat.findGreatest (fun M => it X.W k M ≤ N) N,Nat.findGreatest_spec (P := fun M => it X.W k M ≤ N) (Nat.zero_le _) z,?_⟩
    by_contra f
    set G := Nat.findGreatest (fun M => it X.W k M ≤ N) N with hG
    have gN : G ≤ N := Nat.findGreatest_le N
    rcases gN.lt_or_eq with q | q
    · have := Nat.le_findGreatest (P := fun M => it X.W k M ≤ N) q (not_lt.1 f)
      omega
    · rw [q] at f; exact f u
  obtain ⟨M,a,b⟩ := ex
  have Mb : M1+M2+M3+8*2^k+1 ≤ M := by
    have := b.trans_le (it_le (W := X.W) k (M+1))
    have := Nat.lt_of_mul_lt_mul_left (hN.trans_lt this)
    omega
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h1 := h1 M (by omega)
  have h2 := h2 M (by omega)
  have h3 := h3 M (by omega)
  rw [Real.dist_eq,abs_lt] at h1 h2 h3
  obtain ⟨⟨s1,s2⟩,s3,s4⟩ := sum_images (W := X.W) w k M
  have d := (it_dist (W := X.W) (show M ≤ M+1 by omega) k).2
  rw [show M+1-M = 1 by omega,mul_one] at d
  have o1 := occ_mono (W := X.W) w a
  have o2 : occ X.W w N ≤ occ X.W w (it X.W k M)+2^k := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le a
    have := occ_add_le (W := X.W) w (it X.W k M) r
    rw [← hr] at this; omega
  have N2 : N ≤ it X.W k M+2^k := by omega
  have K8 : (8:ℝ)*2^k ≤ M := by exact_mod_cast (by omega : 8*2^k ≤ M)
  obtain ⟨F,hF⟩ : ∃ F : ℝ, F = ((∑ p ∈ range M, Fk w.length w (ky X.W k p) : ℕ) : ℝ) := ⟨_,rfl⟩
  obtain ⟨Y,hY⟩ : ∃ Y : ℝ, Y = ((∑ p ∈ range M, Lty (ky X.W k p) : ℕ) : ℝ) := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B : ℝ, B = (cBadTo X.W k M : ℝ) := ⟨_,rfl⟩
  rw [← hF] at h1; rw [← hY] at h2; rw [← hB] at h3
  have s1 : F ≤ occ X.W w (it X.W k M)+2^k*B := by rw [hF,hB]; exact_mod_cast s1
  have s2 : (occ X.W w (it X.W k M) : ℝ) ≤ F+n*M+2^k*B := by rw [hF,hB,hn]; exact_mod_cast s2
  have s3 : Y ≤ it X.W k M+2^k*B := by rw [hY,hB]; exact_mod_cast s3
  have s4 : (it X.W k M : ℝ) ≤ Y+2^k*B := by rw [hY,hB]; exact_mod_cast s4
  have o1 : (occ X.W w (it X.W k M) : ℝ) ≤ occ X.W w N := by exact_mod_cast o1
  have o2 : (occ X.W w N : ℝ) ≤ occ X.W w (it X.W k M)+2^k := by exact_mod_cast o2
  have a : (it X.W k M : ℝ) ≤ N := by exact_mod_cast a
  have N2 : (N:ℝ) ≤ it X.W k M+2^k := by exact_mod_cast N2
  have b1 : 2^k*B ≤ M/8 := by
    have := h3.2
    rw [sub_zero,div_lt_iff₀ M0] at this
    calc 2^k*B ≤ 2^k*(1/8/2^k*M) := by gcongr
      _ = _ := by field_simp
  have e1 : F < (f+1/8)*M := by rw [← div_lt_iff₀ M0]; linarith [h1.2]
  have e2 : (f-1/8)*M < F := by rw [← lt_div_iff₀ M0]; linarith [h1.1]
  have e3 : Y < (L+1/8)*M := by rw [← div_lt_iff₀ M0]; linarith [h2.2]
  have e4 : (L-1/8)*M < Y := by rw [← lt_div_iff₀ M0]; linarith [h2.1]
  have N3 : (L-1)*M ≤ N := by linarith
  have L1 : ((n:ℝ)+1)/ε < L-1 := by linarith
  have L2 : (n:ℝ)+1 < ε*(L-1) := by rwa [div_lt_iff₀' ε0] at L1
  have L3 : 0 < L-1 := lt_of_le_of_lt (by positivity) L1
  have N0 : (0:ℝ) < N := lt_of_lt_of_le (mul_pos L3 M0) N3
  have U : (occ X.W w N : ℝ)-μ*N ≤ (n+1)*M := by
    have q1 : (L-1/4)*M ≤ N := by linarith
    have q2 := mul_le_mul_of_nonneg_left q1 m0
    have q3 := mul_le_mul_of_nonneg_right m1 M0.le
    have q4 := mul_le_mul_of_nonneg_right mle M0.le
    linarith
  have V : μ*N-(occ X.W w N : ℝ) ≤ (n+1)*M := by
    have q1 : (N:ℝ) ≤ (L+3/8)*M := by linarith
    have q2 := mul_le_mul_of_nonneg_left q1 m0
    have q3 := mul_le_mul_of_nonneg_right m2 M0.le
    have q4 := mul_le_mul_of_nonneg_right mle M0.le
    linarith
  have Z : ((n:ℝ)+1)*M < ε*N := by
    calc ((n:ℝ)+1)*M < ε*(L-1)*M := mul_lt_mul_of_pos_right L2 M0
      _ = ε*((L-1)*M) := by ring
      _ ≤ _ := by gcongr
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [← sub_pos]
    have : (occ X.W w N : ℝ)/N-μ-(-ε) = ((occ X.W w N : ℝ)-μ*N+ε*N)/N := by field_simp; ring
    rw [this]; exact div_pos (by linarith) N0
  · rw [← sub_pos]
    have : ε-((occ X.W w N : ℝ)/N-μ) = (ε*N-((occ X.W w N : ℝ)-μ*N))/N := by field_simp
    rw [this]; exact div_pos (by linarith) N0

end

end Kol.Wm
