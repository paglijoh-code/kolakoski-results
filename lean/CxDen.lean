import CxBan
import CxCount

/-! complexity-exponent, Proposition 3.1(b), the number d_K, and the comparison of the
dictionaries. -/
namespace Kol.CX
open List Filter Topology Kol.ReturnGaps
variable {a b c g i j m n h L : ℕ} {e : Bool} {p q u v w x y : List Bool} {s : ℝ}

open Classical in
/-- At most half of the marks are bad. -/
lemma few_bad (hh : h ≠ 0) : ∃ j0 : ℕ, ∀ v : List Bool, j0 ≤ v.length → ∀ p ∈ below RK v h,
    ((Mk v).length/6+1 : ℕ) ≤ 2*(((Finset.range ((Mk v).length/6+1)).filter fun i =>
      (img v (6*i) (p.take h)).2 ∈ RP).card : ℝ) := by
  classical
  set Q := (layer RK h).filter fun p => p ∉ RP
  have hQ : ∀ p ∈ Q, BD (Mk p) = 0 := fun p hp => by
    by_contra q
    exact (Finset.mem_filter.1 hp).2 ((BD_nonneg _).lt_of_ne' q)
  obtain ⟨L0,hL⟩ := rare Q hQ (r := (3/5)^h/48) (by positivity)
  obtain ⟨j0,hj⟩ := pow_unbounded_of_one_lt ((L0 : ℝ)+4) (show (1 : ℝ) < 4/3 by norm_num)
  refine ⟨j0,fun v hv p hp => ?_⟩
  obtain ⟨⟨c,oc⟩,b,lb,rfl⟩ := mem_below.1 hp
  rw [take_left' lb]
  set I := Finset.range ((Mk v).length/6+1)
  set L := (Mk (b ++ v)).length with eL
  have big : L0 ≤ L := by
    have h1 := (Y_pow v).1
    have h2 : (4/3 : ℝ)^j0 ≤ (4/3)^v.length := pow_le_pow_right₀ (by norm_num) hv
    have h3 : (Y v : ℝ) ≤ Y (b ++ v) := by exact_mod_cast Y_mono b v
    have h4 : (Y (b ++ v) : ℝ) = L+4 := by rw [Y]; push_cast; rfl
    have h5 : (0 : ℝ) < (4/3)^v.length := by positivity
    have : (L0 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have r1 := hL L big
  have mem : ∀ i ∈ I, (img v (6*i) b).2 ∈ RK := fun i hi => by
    have := Finset.mem_range.1 hi
    exact dict_RK.fac _ _ ⟨c,oc⟩ (img_at (show 6*i ≤ _ by omega) b).infix
  have ne (i : ℕ) : 1 ≤ (Mk (img v (6*i) b).2).length := by
    have := img_length (v := v) (i := 6*i) b
    cases hq : (img v (6*i) b).2 with
    | nil => rw [hq,length_nil] at this; omega
    | cons e q => rw [Mk,length_Pd]; omega
  have bad : (I.filter fun i => ¬ (img v (6*i) b).2 ∈ RP).card ≤ ∑ q ∈ Q, nu (Mk q) L := by
    calc _ = ((I.filter fun i => ¬ (img v (6*i) b).2 ∈ RP).image fun i => (img v (6*i) b).1).card := by
          refine (Finset.card_image_of_injOn fun i hi i' hi' e => ?_).symm
          have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
          have h2 := Finset.mem_range.1 (Finset.mem_filter.1 hi').1
          have e : (img v (6*i) b).1 = (img v (6*i') b).1 := e
          rcases lt_trichotomy i i' with l | l | l
          · have := img_apart (v := v) (show 6*i+6 ≤ 6*i' by omega) (by omega) b; omega
          · exact l
          · have := img_apart (v := v) (show 6*i'+6 ≤ 6*i by omega) (by omega) b; omega
      _ ≤ (Q.biUnion fun q => (Finset.range L).filter fun i => Occ (Mk q) (c+i)).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hi
          have h3 := Finset.mem_range.1 h1
          have at' := img_at (v := v) (show 6*i ≤ (Mk v).length by omega) b
          refine Finset.mem_biUnion.2 ⟨(img v (6*i) b).2,Finset.mem_filter.2
            ⟨mem_layer.2 ⟨by rw [img_length,lb],mem i h1⟩,h2⟩,Finset.mem_filter.2
            ⟨Finset.mem_range.2 ?_,oc.at at'⟩⟩
          have := at'.le
          have := ne i
          omega
      _ ≤ ∑ q ∈ Q, ((Finset.range L).filter fun i => Occ (Mk q) (c+i)).card :=
          Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun q _ => by
          have := ct_le_nu (Mk q) c L
          unfold ct at this; convert this
  have bad : ((I.filter fun i => ¬ (img v (6*i) b).2 ∈ RP).card : ℝ) ≤ (3/5)^h/48*L :=
    le_trans (by exact_mod_cast bad) r1
  have sz : (3/5 : ℝ)^h/48*L ≤ Y v/48 := by
    have h1 := (Y_append b v).2
    rw [lb] at h1
    have h2 : (L : ℝ) ≤ Y (b ++ v) := by exact_mod_cast Nat.le_add_right _ _
    have h3 : (3/5 : ℝ)^h*(5/3)^h = 1 := by rw [← mul_pow]; norm_num
    have h4 : (0 : ℝ) < (3/5)^h := by positivity
    have : (3/5 : ℝ)^h*L ≤ Y v := by
      calc _ ≤ (3/5 : ℝ)^h*((5/3)^h*Y v) := mul_le_mul_of_nonneg_left (h2.trans h1) h4.le
        _ = _ := by rw [← mul_assoc,h3,one_mul]
    linarith
  have size : (Y v : ℝ) ≤ 24*((Mk v).length/6+1 : ℕ) := by
    exact_mod_cast (by unfold Y; omega : Y v ≤ 24*((Mk v).length/6+1))
  have tot := Finset.card_filter_add_card_filter_not (s := I) fun i => (img v (6*i) b).2 ∈ RP
  rw [show I.card = (Mk v).length/6+1 from Finset.card_range _] at tot
  have tot : ((I.filter fun i => (img v (6*i) b).2 ∈ RP).card : ℝ)+
      (I.filter fun i => ¬ (img v (6*i) b).2 ∈ RP).card = ((Mk v).length/6+1 : ℕ) := by
    exact_mod_cast tot
  linarith

/-- Proposition 3.1(b), for the descendants of one record. The number j₀ depends only on h. -/
theorem descend_plus (h : ℕ) : ∃ j0 : ℕ, ∀ v : List Bool, j0 ≤ v.length → ∀ s : ℝ, 0 ≤ s →
    ∑ p ∈ below RK v h, (Y p : ℝ)^(-s) ≤ 2*144^s*(Y v : ℝ)^(-s)*Wt RP h s := by
  classical
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · refine ⟨0,fun v _ s s0 => (descend dict_RK v 0 s0).trans ?_⟩
    rw [Wt_zero dict_RK,Wt_zero dict_RP]
    have a : (72 : ℝ)^s ≤ 144^s := Real.rpow_le_rpow (by norm_num) (by norm_num) s0
    have b := term_pos v s
    have c : (0 : ℝ) < 4^(-s) := by positivity
    have d : (0 : ℝ) < 72^s := by positivity
    gcongr; linarith
  obtain ⟨j0,few⟩ := few_bad (show h ≠ 0 by omega)
  refine ⟨j0,fun v hv s s0 => ?_⟩
  set M := (Mk v).length/6+1
  set I := Finset.range M
  have m0 : (0 : ℝ) < (M : ℝ) := by simp only [M]; positivity
  let G (p : List Bool) := I.filter fun i => (img v (6*i) (p.take h)).2 ∈ RP
  have W0 := Wt_pos dict_RP h s
  have one : ∀ p ∈ below RK v h, (Y p : ℝ)^(-s) ≤
      3^s*(((M : ℝ)/2)^(-s-1)*∑ i ∈ G p, (Y (img v (6*i) (p.take h)).2 : ℝ)^(-s)) := by
    intro p hp
    have f : (M : ℝ) ≤ 2*(G p).card := few v hv p hp
    have g0 : (0 : ℝ) < (G p).card := by linarith
    have gn : (G p).Nonempty := Finset.card_pos.1 (by exact_mod_cast g0)
    obtain ⟨-,b,lb,rfl⟩ := mem_below.1 hp
    have := block (b := b) v (by rintro rfl; simp at lb; omega) (G (b ++ v)) gn
      (Finset.filter_subset _ _) s0
    rw [take_left' lb]
    refine this.trans ?_
    have r := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < M/2 by positivity)
      (show (M : ℝ)/2 ≤ (G (b ++ v)).card by linarith) (show -s-1 ≤ 0 by linarith)
    have S0 : 0 ≤ ∑ i ∈ G (b ++ v), (Y (img v (6*i) b).2 : ℝ)^(-s) :=
      Finset.sum_nonneg fun i _ => (term_pos _ s).le
    gcongr
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have inner : ∑ p ∈ below RK v h, ∑ i ∈ G p, (Y (img v (6*i) (p.take h)).2 : ℝ)^(-s) ≤
      M*Wt RP h s := by
    rw [show ∑ p ∈ below RK v h, ∑ i ∈ G p, (Y (img v (6*i) (p.take h)).2 : ℝ)^(-s) =
      ∑ i ∈ I, ∑ p ∈ (below RK v h).filter fun p => (img v (6*i) (p.take h)).2 ∈ RP,
        (Y (img v (6*i) (p.take h)).2 : ℝ)^(-s) from
      Finset.sum_comm' fun p i => by simp only [G,Finset.mem_filter]; tauto]
    have c : (M : ℝ) = I.card := by rw [Finset.card_range]
    rw [c,← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    exact mark_sum _ (Finset.filter_subset _ _) _ (fun p hp => (Finset.mem_filter.1 hp).2) s
  have size : (Y v : ℝ) ≤ 24*M := by
    exact_mod_cast (by unfold Y; simp only [M]; omega : Y v ≤ 24*M)
  have e : ((M : ℝ)/2)^(-s-1)*M = 2*(2^s*(M : ℝ)^(-s)) := by
    rw [Real.rpow_sub_one (by positivity),Real.div_rpow m0.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have f : (M : ℝ)^(-s) ≤ 24^s*(Y v : ℝ)^(-s) := by
    have := Real.rpow_le_rpow_of_nonpos (Y_pos v) size (neg_nonpos.2 s0)
    rw [Real.mul_rpow (by norm_num) m0.le,Real.rpow_neg (by norm_num)] at this
    have t0 : (0 : ℝ) < 24^s := by positivity
    calc _ = 24^s*((24^s)⁻¹*(M : ℝ)^(-s)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this t0.le
  calc _ ≤ 3^s*(((M : ℝ)/2)^(-s-1)*(M*Wt RP h s)) := by gcongr
    _ = 3^s*(((M : ℝ)/2)^(-s-1)*M)*Wt RP h s := by ring
    _ ≤ 3^s*(2*(2^s*(24^s*(Y v : ℝ)^(-s))))*Wt RP h s := by rw [e]; gcongr
    _ = _ := by
      rw [show (144 : ℝ) = 3*(2*24) by norm_num,Real.mul_rpow (by norm_num) (by norm_num),
        Real.mul_rpow (by norm_num) (by norm_num)]; ring

/-- (3.2). -/
theorem submult_plus (h : ℕ) : ∃ j0 : ℕ, ∀ j ≥ j0, ∀ s : ℝ, 0 ≤ s →
    Wt RK (h+j) s ≤ 2*144^s*Wt RK j s*Wt RP h s := by
  obtain ⟨j0,H⟩ := descend_plus h
  refine ⟨j0,fun j hj s s0 => ?_⟩
  rw [Wt,sort dict_RK,Wt,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun v hv => H v ((mem_layer.1 hv).1 ▸ hj) s s0

lemma lm_mono {D D' : Set (List Bool)} (d : Dict D) (d' : Dict D') (sub : D ⊆ D') (s0 : 0 ≤ s) :
    lm D s ≤ lm D' s := by
  refine le_of_tendsto_of_tendsto (lm_limit d s0) (lm_limit d' s0) (Eventually.of_forall fun k => ?_)
  exact div_le_div_of_nonneg_right (Real.log_le_log (Wt_pos d k s) (Wt_mono sub k s))
    (Nat.cast_nonneg k)

/-- The two limits agree: f_Z = f_{Z⁺}. -/
theorem lm_eq (s0 : 0 ≤ s) : lm RK s = lm RP s := by
  refine le_antisymm ?_ (lm_mono dict_RP dict_RK RP_sub s0)
  have key : ∀ h : ℕ, h ≠ 0 → lm RK s ≤ Real.log (2*144^s)/h+Real.log (Wt RP h s)/h := by
    intro h h0
    obtain ⟨j0,H⟩ := submult_plus h
    have hp : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero h0
    have W0 := Wt_pos dict_RP h s
    have Z0 := Wt_pos dict_RK j0 s
    set A := 2*144^s*Wt RP h s
    have A0 : 0 < A := by positivity
    have it : ∀ r : ℕ, Wt RK (r*h+j0) s ≤ A^r*Wt RK j0 s := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show (r+1)*h+j0 = h+(r*h+j0) by ring]
        refine (H _ (Nat.le_add_left _ _) s s0).trans ?_
        calc _ = A*Wt RK (r*h+j0) s := by simp only [A]; ring
          _ ≤ A*(A^r*Wt RK j0 s) := mul_le_mul_of_nonneg_left ih A0.le
          _ = _ := by rw [pow_succ]; ring
    have idx : Tendsto (fun r : ℕ => r*h+j0) atTop atTop :=
      tendsto_atTop_mono (fun r => (Nat.le_mul_of_pos_right r (Nat.pos_of_ne_zero h0)).trans
        (Nat.le_add_right _ _)) tendsto_id
    have l1 := (lm_limit dict_RK s0).comp idx
    have l2 : Tendsto (fun r : ℕ => Real.log A/h+(Real.log (Wt RK j0 s)-j0*(Real.log A/h))/
        ((r*h+j0 : ℕ) : ℝ)) atTop (𝓝 (Real.log A/h)) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat
        (Real.log (Wt RK j0 s)-j0*(Real.log A/h))).comp idx).const_add (Real.log A/h)
    have : Real.log (2*144^s)/h+Real.log (Wt RP h s)/h = Real.log A/h := by
      rw [← add_div,← Real.log_mul (by positivity) W0.ne']
    rw [this]
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have n0 : (0 : ℝ) < ((r*h+j0 : ℕ) : ℝ) := by
      have := Nat.mul_pos hr (Nat.pos_of_ne_zero h0)
      exact_mod_cast (by omega : 0 < r*h+j0)
    have b := Real.log_le_log (Wt_pos dict_RK _ s) (it r)
    rw [Real.log_mul (by positivity) Z0.ne',Real.log_pow] at b
    change Real.log (Wt RK (r*h+j0) s)/((r*h+j0 : ℕ) : ℝ) ≤ _
    rw [div_le_iff₀ n0,add_mul,div_mul_cancel₀ _ n0.ne']
    refine b.trans (le_of_eq ?_)
    push_cast; field_simp; ring
  have l := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (2*144^s))).add (lm_limit dict_RP s0)
  rw [zero_add] at l
  exact ge_of_tendsto l ((eventually_ne_atTop 0).mono key)

/-- d_K, the unique zero of f. -/
noncomputable def dK : ℝ := ex dict_RK

/-- d, the zero for all records. -/
noncomputable def dA : ℝ := ex dict_all

lemma ex_mono {D D' : Set (List Bool)} (d : Dict D) (d' : Dict D') (sub : D ⊆ D') :
    ex d ≤ ex d' := by
  by_contra l
  have h := ex_neg d' (not_le.1 l)
  have := lm_mono d d' sub (ex_spec d).1
  rw [(ex_spec d).2] at this; linarith

lemma dK_plus : ex dict_RP = dK :=
  ((unique_zero dict_RK).unique (ex_spec dict_RK)
    ⟨(ex_spec dict_RP).1,(lm_eq (ex_spec dict_RP).1).trans (ex_spec dict_RP).2⟩).symm

/-- 0 ≤ d_K ≤ d. -/
theorem dK_bounds : 0 ≤ dK ∧ dK ≤ dA := ⟨(ex_spec _).1,ex_mono _ _ (Set.subset_univ _)⟩

end Kol.CX
#print axioms Kol.CX.submult_plus
#print axioms Kol.CX.lm_eq
#print axioms Kol.CX.dK_bounds
