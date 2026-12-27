import CxRec
import KolakoskiCore.BarrierTheorem

/-! complexity-exponent, section 3 and 4.1, for a general dictionary of records: the block
inequality and the limits. -/
namespace Kol.CX
open List Filter Topology
variable {D : Set (List Bool)} {i j k m n h : ℕ} {p q u v w b : List Bool} {s t : ℝ}

/-- A set of records of all depths that contains with a record its ancestors and all records whose
word is a factor of its word. -/
structure Dict (D : Set (List Bool)) : Prop where
  anc : ∀ e p, e :: p ∈ D → p ∈ D
  fac : ∀ p q, p ∈ D → Mk q <:+: Mk p → q ∈ D
  all : ∀ k, ∃ p ∈ D, p.length = k

lemma Dict.tail (d : Dict D) : ∀ b v, b ++ v ∈ D → v ∈ D
  | [], _, h => h
  | e :: b, v, h => d.tail b v (d.anc e _ h)

open Classical in
/-- The records of depth k in D. -/
noncomputable def layer (D : Set (List Bool)) (k : ℕ) : Finset (List Bool) :=
  (finite_length_eq Bool k).toFinset.filter (· ∈ D)

lemma mem_layer : p ∈ layer D k ↔ p.length = k ∧ p ∈ D := by simp [layer]

/-- W_k(s) = Σ Y(p)^{-s} over the records of depth k in D. -/
noncomputable def Wt (D : Set (List Bool)) (k : ℕ) (s : ℝ) : ℝ := ∑ p ∈ layer D k, (Y p : ℝ)^(-s)

lemma Y_pos (p : List Bool) : (0 : ℝ) < Y p := by
  have := Y_ge p; exact_mod_cast (by omega : 0 < Y p)

lemma term_pos (p : List Bool) (s : ℝ) : 0 < (Y p : ℝ)^(-s) := Real.rpow_pos_of_pos (Y_pos p) _

lemma Wt_pos (d : Dict D) (k : ℕ) (s : ℝ) : 0 < Wt D k s := by
  obtain ⟨p,hp,l⟩ := d.all k
  exact Finset.sum_pos (fun p _ => term_pos p s) ⟨p,mem_layer.2 ⟨l,hp⟩⟩

lemma Wt_mono {D' : Set (List Bool)} (h : D ⊆ D') (k : ℕ) (s : ℝ) : Wt D k s ≤ Wt D' k s :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_layer.2 ⟨(mem_layer.1 hp).1,h (mem_layer.1 hp).2⟩)
    fun p _ _ => (term_pos p s).le

/-- Convexity of x^{-s}. -/
lemma convex_sum {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (y : ι → ℝ) (y0 : ∀ i ∈ I, 0 < y i)
    (s0 : 0 ≤ s) : (∑ i ∈ I, y i)^(-s) ≤ (I.card : ℝ)^(-s-1)*∑ i ∈ I, (y i)^(-s) := by
  have c0 : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have one : ∑ _i ∈ I, (1/I.card : ℝ) = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]; field_simp
  have w0 : ∀ i ∈ I, (0 : ℝ) ≤ 1/I.card := fun _ _ => by positivity
  have g := Real.geom_mean_le_arith_mean_weighted I (fun _ => 1/(I.card : ℝ)) y w0 one
    fun i hi => (y0 i hi).le
  have g' := Real.geom_mean_le_arith_mean_weighted I (fun _ => 1/(I.card : ℝ)) (fun i => (y i)^(-s))
    w0 one fun i hi => (Real.rpow_pos_of_pos (y0 i hi) _).le
  have pr : ∏ i ∈ I, ((y i)^(-s))^(1/(I.card : ℝ)) = (∏ i ∈ I, (y i)^(1/(I.card : ℝ)))^(-s) := by
    rw [← Real.finsetProd_rpow _ _ fun i hi => (Real.rpow_pos_of_pos (y0 i hi) _).le]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (y0 i hi).le,← Real.rpow_mul (y0 i hi).le,mul_comm]
  have pos : 0 < ∏ i ∈ I, (y i)^(1/(I.card : ℝ)) :=
    Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (y0 i hi) _
  rw [← Finset.mul_sum] at g g'
  have a := Real.rpow_le_rpow_of_nonpos pos g (neg_nonpos.2 s0)
  rw [← pr] at a
  have b := a.trans g'
  have S0 : 0 < ∑ i ∈ I, y i := Finset.sum_pos y0 hI
  rw [Real.mul_rpow (by positivity) S0.le,one_div,Real.inv_rpow c0.le,← Real.rpow_neg c0.le,neg_neg]
    at b
  have e : (I.card : ℝ)^(-s-1) = ((I.card : ℝ)^s)⁻¹*(I.card : ℝ)⁻¹ := by
    rw [Real.rpow_sub_one c0.ne',Real.rpow_neg c0.le,div_eq_mul_inv]
  have cs : 0 < (I.card : ℝ)^s := Real.rpow_pos_of_pos c0 _
  rw [e,mul_assoc]
  calc _ = ((I.card : ℝ)^s)⁻¹*((I.card : ℝ)^s*(∑ i ∈ I, y i)^(-s)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

/-- (3.3), for any nonempty set I of marks. -/
lemma block (v : List Bool) (hb : b ≠ []) (I : Finset ℕ) (hI : I.Nonempty)
    (sub : I ⊆ Finset.range ((Mk v).length/6+1)) (s0 : 0 ≤ s) :
    (Y (b ++ v) : ℝ)^(-s) ≤
      3^s*((I.card : ℝ)^(-s-1)*∑ i ∈ I, (Y (img v (6*i) b).2 : ℝ)^(-s)) := by
  have ne (i : ℕ) : (img v i b).2 ≠ [] := by
    intro h; have := img_length (v := v) (i := i) b
    rw [h] at this; exact hb (length_eq_zero_iff.1 this.symm)
  have nat : ∑ i ∈ I, Y (img v (6*i) b).2 ≤ 3*Y (b ++ v) := by
    calc _ ≤ ∑ i ∈ I, 3*(Mk (img v (6*i) b).2).length := Finset.sum_le_sum fun i _ => Y_le (ne _)
      _ ≤ ∑ i ∈ Finset.range ((Mk v).length/6+1), 3*(Mk (img v (6*i) b).2).length :=
        Finset.sum_le_sum_of_subset sub
      _ ≤ _ := by rw [← Finset.mul_sum]; have := sum_images v b; unfold Y; omega
  have re : ∑ i ∈ I, (Y (img v (6*i) b).2 : ℝ) ≤ 3*Y (b ++ v) := by exact_mod_cast nat
  have S0 : 0 < ∑ i ∈ I, (Y (img v (6*i) b).2 : ℝ) := Finset.sum_pos (fun i _ => Y_pos _) hI
  have c := convex_sum I hI (fun i => (Y (img v (6*i) b).2 : ℝ)) (fun i _ => Y_pos _) s0
  have d := Real.rpow_le_rpow_of_nonpos S0 re (neg_nonpos.2 s0)
  rw [Real.mul_rpow (by norm_num) (Y_pos _).le,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)] at d
  have t0 : (0 : ℝ) < 3^s := by positivity
  calc _ = 3^s*((3^s)⁻¹*(Y (b ++ v) : ℝ)^(-s)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (d.trans c) t0.le

open Classical in
/-- The descendants of v in D, h generations later. -/
noncomputable def below (D : Set (List Bool)) (v : List Bool) (h : ℕ) : Finset (List Bool) :=
  (layer D (h+v.length)).filter fun p => p.drop h = v

lemma mem_below : p ∈ below D v h ↔ p ∈ D ∧ ∃ b, b.length = h ∧ p = b ++ v := by
  rw [below,Finset.mem_filter,mem_layer]
  constructor
  · rintro ⟨⟨l,hp⟩,e⟩
    exact ⟨hp,p.take h,by rw [length_take]; omega,by rw [← e,take_append_drop]⟩
  · rintro ⟨hp,b,rfl,rfl⟩
    exact ⟨⟨by simp,hp⟩,drop_left⟩

/-- For a fixed mark, distinct descendants give distinct records of depth h, all in D'. -/
lemma mark_sum {D' : Set (List Bool)} (B : Finset (List Bool)) (hB : B ⊆ below D v h) (i : ℕ)
    (st : ∀ p ∈ B, (img v i (p.take h)).2 ∈ D') (s : ℝ) :
    ∑ p ∈ B, (Y (img v i (p.take h)).2 : ℝ)^(-s) ≤ Wt D' h s := by
  classical
  have inj : Set.InjOn (fun p : List Bool => (img v i (p.take h)).2) B := by
    intro p hp q hq e
    obtain ⟨-,b,lb,rfl⟩ := mem_below.1 (hB hp)
    obtain ⟨-,c,lc,rfl⟩ := mem_below.1 (hB hq)
    have := img_inj _ _ e
    rw [take_left' lb,take_left' lc] at this
    rw [this]
  rw [← Finset.sum_image (f := fun q => (Y q : ℝ)^(-s)) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun p _ _ => (term_pos p s).le
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨-,b,lb,rfl⟩ := mem_below.1 (hB hp)
  exact mem_layer.2 ⟨by rw [img_length,take_left' lb,lb],st _ hp⟩

lemma mark_mem (d : Dict D) (hi : i ≤ (Mk v).length) (hp : p ∈ below D v h) :
    (img v i (p.take h)).2 ∈ D := by
  obtain ⟨h1,b,lb,rfl⟩ := mem_below.1 hp
  rw [take_left' lb]
  exact d.fac _ _ h1 (img_at hi b).infix

lemma Wt_zero (d : Dict D) (s : ℝ) : Wt D 0 s = 4^(-s) := by
  have : layer D 0 = {[]} := by
    ext p; rw [mem_layer,Finset.mem_singleton,length_eq_zero_iff]
    obtain ⟨q,hq,l⟩ := d.all 0
    rw [length_eq_zero_iff] at l
    exact ⟨fun h => h.1,fun h => ⟨h,h ▸ l ▸ hq⟩⟩
  rw [Wt,this]; simp [Y,Mk]

/-- Proposition 3.1(a). -/
theorem descend (d : Dict D) (v : List Bool) (h : ℕ) (s0 : 0 ≤ s) :
    ∑ p ∈ below D v h, (Y p : ℝ)^(-s) ≤ 72^s*(Y v : ℝ)^(-s)*Wt D h s := by
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · have sub : below D v 0 ⊆ {v} := fun p hp => by
      obtain ⟨-,b,l,rfl⟩ := mem_below.1 hp
      rw [length_eq_zero_iff] at l; rw [l]; exact Finset.mem_singleton_self _
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => (term_pos p s).le).trans ?_
    rw [Finset.sum_singleton,Wt_zero d]
    have : (1 : ℝ) ≤ 72^s*4^(-s) := by
      rw [Real.rpow_neg (by norm_num),← div_eq_mul_inv,← Real.div_rpow (by norm_num) (by norm_num)]
      exact Real.one_le_rpow (by norm_num) s0
    nlinarith [term_pos v s]
  set I := Finset.range ((Mk v).length/6+1)
  have cI : I.card = (Mk v).length/6+1 := Finset.card_range _
  have one : ∀ p ∈ below D v h, (Y p : ℝ)^(-s) ≤
      3^s*((I.card : ℝ)^(-s-1)*∑ i ∈ I, (Y (img v (6*i) (p.take h)).2 : ℝ)^(-s)) := by
    intro p hp
    obtain ⟨-,b,lb,rfl⟩ := mem_below.1 hp
    rw [take_left' lb]
    exact block v (by rintro rfl; simp at lb; omega) I ⟨0,by simp [I]⟩ Finset.Subset.rfl s0
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  have c0 : (0 : ℝ) < I.card := by rw [cI]; positivity
  have W0 := Wt_pos d h s
  have inner : ∑ i ∈ I, ∑ p ∈ below D v h, (Y (img v (6*i) (p.take h)).2 : ℝ)^(-s) ≤
      I.card*Wt D h s := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    have := Finset.mem_range.1 hi
    exact mark_sum _ Finset.Subset.rfl _ (fun p hp => mark_mem d (by omega) hp) s
  have size : (Y v : ℝ) ≤ 24*I.card := by
    rw [cI]; exact_mod_cast (by unfold Y; omega : Y v ≤ 24*((Mk v).length/6+1))
  have e : (I.card : ℝ)^(-s-1)*I.card = (I.card : ℝ)^(-s) := by
    rw [Real.rpow_sub_one c0.ne']; field_simp
  have f : (I.card : ℝ)^(-s) ≤ 24^s*(Y v : ℝ)^(-s) := by
    have := Real.rpow_le_rpow_of_nonpos (Y_pos v) size (neg_nonpos.2 s0)
    rw [Real.mul_rpow (by norm_num) c0.le,Real.rpow_neg (by norm_num)] at this
    have t0 : (0 : ℝ) < 24^s := by positivity
    calc _ = 24^s*((24^s)⁻¹*(I.card : ℝ)^(-s)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this t0.le
  calc _ ≤ 3^s*((I.card : ℝ)^(-s-1)*(I.card*Wt D h s)) := by gcongr
    _ = 3^s*((I.card : ℝ)^(-s-1)*I.card)*Wt D h s := by ring
    _ ≤ 3^s*(24^s*(Y v : ℝ)^(-s))*Wt D h s := by rw [e]; gcongr
    _ = _ := by
      rw [show (72 : ℝ) = 3*24 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]; ring

/-- The records of depth h+j, sorted by their ancestor of depth j. -/
lemma sort (d : Dict D) (f : List Bool → ℝ) (j h : ℕ) :
    ∑ p ∈ layer D (h+j), f p = ∑ v ∈ layer D j, ∑ p ∈ below D v h, f p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := layer D j) (g := fun p => p.drop h)]
  · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr ?_ fun _ _ => rfl
    rw [below,(mem_layer.1 hv).1]
  · intro p hp
    obtain ⟨l,hp⟩ := mem_layer.1 hp
    refine mem_layer.2 ⟨by rw [length_drop,l]; omega,d.tail (p.take h) _ ?_⟩
    rwa [take_append_drop]

/-- (3.1). -/
theorem submult (d : Dict D) (j h : ℕ) (s0 : 0 ≤ s) :
    Wt D (h+j) s ≤ 72^s*Wt D j s*Wt D h s := by
  rw [Wt,sort d,Wt,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => descend d v h s0

/-! ### The limits -/

/-- log(72^s W_k(s)), a subadditive sequence. -/
noncomputable def lw (D : Set (List Bool)) (s : ℝ) (k : ℕ) : ℝ := Real.log (72^s*Wt D k s)

lemma lw_sub (d : Dict D) (s0 : 0 ≤ s) : Subadditive (lw D s) := by
  intro h j
  have a := Wt_pos d h s
  have b := Wt_pos d j s
  have t0 : (0 : ℝ) < 72^s := by positivity
  rw [lw,lw,lw,← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (mul_pos t0 (Wt_pos d _ s)) ?_
  calc _ ≤ 72^s*(72^s*Wt D j s*Wt D h s) := mul_le_mul_of_nonneg_left (submult d j h s0) t0.le
    _ = _ := by ring

lemma Wt_low (d : Dict D) (k : ℕ) (s0 : 0 ≤ s) : (4*(5/3 : ℝ)^k)^(-s) ≤ Wt D k s := by
  obtain ⟨p,hp,l⟩ := d.all k
  refine le_trans ?_ (Finset.single_le_sum (f := fun p => (Y p : ℝ)^(-s))
    (fun p _ => (term_pos p s).le) (mem_layer.2 ⟨l,hp⟩))
  exact Real.rpow_le_rpow_of_nonpos (Y_pos p) (l ▸ (Y_pow p).2) (neg_nonpos.2 s0)

lemma lw_low (d : Dict D) (k : ℕ) (s0 : 0 ≤ s) : -(s*(k*Real.log (5/3))) ≤ lw D s k := by
  have t0 : (0 : ℝ) < 72^s := by positivity
  have a : (4*(5/3 : ℝ)^k)^(-s) = 4^(-s)*Real.exp (-(s*(k*Real.log (5/3)))) := by
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.rpow_def_of_pos (show (0 : ℝ) < (5/3)^k by positivity),Real.log_pow]
    congr 2; ring
  have b : (1 : ℝ) ≤ 72^s*4^(-s) := by
    rw [Real.rpow_neg (by norm_num),← div_eq_mul_inv,← Real.div_rpow (by norm_num) (by norm_num)]
    exact Real.one_le_rpow (by norm_num) s0
  rw [lw,Real.le_log_iff_exp_le (mul_pos t0 (Wt_pos d k s))]
  have c := mul_le_mul_of_nonneg_left (Wt_low d k s0) t0.le
  rw [a] at c
  refine le_trans ?_ c
  have := le_mul_of_one_le_left (Real.exp_pos (-(s*(k*Real.log (5/3))))).le b
  rwa [mul_assoc] at this

lemma lw_bdd (d : Dict D) (s0 : 0 ≤ s) : BddBelow (Set.range fun k : ℕ => lw D s k/k) := by
  refine ⟨-(s*Real.log (5/3)),?_⟩
  rintro _ ⟨k,rfl⟩
  have l0 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp only [CharP.cast_eq_zero,div_zero]; nlinarith
  · have k0 : (0 : ℝ) < k := by exact_mod_cast h
    change _ ≤ lw D s k/k
    rw [le_div_iff₀ k0]; linarith [lw_low d k s0]

/-- The limit f_D(s) = lim (1/k) log W_k(s). -/
noncomputable def lm (D : Set (List Bool)) (s : ℝ) : ℝ := limUnder atTop fun k : ℕ => lw D s k/k

lemma lm_tendsto (d : Dict D) (s0 : 0 ≤ s) :
    Tendsto (fun k : ℕ => lw D s k/k) atTop (𝓝 (lm D s)) :=
  tendsto_nhds_limUnder ⟨_,(lw_sub d s0).tendsto_lim (lw_bdd d s0)⟩

/-- The same limit without the constant 72^s. -/
theorem lm_limit (d : Dict D) (s0 : 0 ≤ s) :
    Tendsto (fun k : ℕ => Real.log (Wt D k s)/k) atTop (𝓝 (lm D s)) := by
  have a := (lm_tendsto d s0).sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log (72^s)))
  rw [sub_zero] at a
  refine a.congr fun k => ?_
  rw [lw,Real.log_mul (by positivity) (Wt_pos d k s).ne']; ring

lemma lm_le (d : Dict D) (s0 : 0 ≤ s) (hk : k ≠ 0) : lm D s ≤ lw D s k/k := by
  rw [tendsto_nhds_unique (lm_tendsto d s0) ((lw_sub d s0).tendsto_lim (lw_bdd d s0))]
  exact (lw_sub d s0).lim_le_div (lw_bdd d s0) hk

/-- (4.1). -/
theorem Wt_exp (d : Dict D) (s0 : 0 ≤ s) (hk : k ≠ 0) :
    Real.exp (k*lm D s) ≤ 72^s*Wt D k s := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have := lm_le d s0 hk
  rw [le_div_iff₀ k0,lw] at this
  rw [← Real.le_log_iff_exp_le (mul_pos (by positivity) (Wt_pos d k s))]
  linarith

/-- (5.2) of finitely-many-subsystems: the slopes of f_D. -/
theorem lm_slope (d : Dict D) (s0 : 0 ≤ s) (st : s ≤ t) :
    (t-s)*Real.log (4/3) ≤ lm D s-lm D t ∧ lm D s-lm D t ≤ (t-s)*Real.log (5/3) := by
  have t0 : 0 ≤ t := s0.trans st
  have L := (lm_limit d s0).sub (lm_limit d t0)
  have split (p : List Bool) : (Y p : ℝ)^(-s) = (Y p : ℝ)^(t-s)*(Y p : ℝ)^(-t) := by
    rw [← Real.rpow_add (Y_pos p)]; congr 1; ring
  have ts : 0 ≤ t-s := sub_nonneg.2 st
  have lg (r : ℝ) (r0 : 0 < r) (k : ℕ) (k0 : k ≠ 0) :
      Real.log ((4*r^k)^(t-s))/k = (t-s)*Real.log 4/k+(t-s)*Real.log r := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast k0
    rw [Real.log_rpow (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    field_simp
  have lim (r : ℝ) : Tendsto (fun k : ℕ => (t-s)*Real.log 4/k+(t-s)*Real.log r) atTop
      (𝓝 ((t-s)*Real.log r)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat ((t-s)*Real.log 4)).add_const
      ((t-s)*Real.log r)
  constructor
  · refine le_of_tendsto_of_tendsto (lim (4/3)) L ?_
    filter_upwards [eventually_ne_atTop 0] with k k0
    have kp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero k0
    rw [← lg _ (by norm_num) k k0,← sub_div]
    refine div_le_div_of_nonneg_right ?_ kp.le
    rw [le_sub_iff_add_le,← Real.log_mul (by positivity) (Wt_pos d k t).ne']
    refine Real.log_le_log (mul_pos (by positivity) (Wt_pos d k t)) ?_
    rw [Wt,Wt,Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [split p]
    refine mul_le_mul_of_nonneg_right ?_ (term_pos p t).le
    exact Real.rpow_le_rpow (by positivity) ((mem_layer.1 hp).1 ▸ (Y_pow p).1) ts
  · refine le_of_tendsto_of_tendsto L (lim (5/3)) ?_
    filter_upwards [eventually_ne_atTop 0] with k k0
    have kp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero k0
    rw [← lg _ (by norm_num) k k0,← sub_div]
    refine div_le_div_of_nonneg_right ?_ kp.le
    rw [sub_le_iff_le_add,← Real.log_mul (by positivity) (Wt_pos d k t).ne']
    refine Real.log_le_log (Wt_pos d k s) ?_
    rw [Wt,Wt,Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [split p]
    refine mul_le_mul_of_nonneg_right ?_ (term_pos p t).le
    exact Real.rpow_le_rpow (Y_pos p).le ((mem_layer.1 hp).1 ▸ (Y_pow p).2) ts

lemma lm_zero (d : Dict D) : 0 ≤ lm D 0 := by
  refine ge_of_tendsto (lm_limit d le_rfl) (Eventually.of_forall fun k => ?_)
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg k)
  have := Wt_low d k (le_refl (0 : ℝ))
  simpa using this

/-- f_D has exactly one zero in [0,∞). -/
theorem unique_zero (d : Dict D) : ∃! a : ℝ, 0 ≤ a ∧ lm D a = 0 := by
  have l0 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have uniq : ∀ a b : ℝ, 0 ≤ a → a < b → lm D b < lm D a := fun a b h l => by
    have := (lm_slope d h l.le).1
    have := mul_pos (sub_pos.2 l) l0
    linarith
  set T := lm D 0/Real.log (4/3)
  have T0 : 0 ≤ T := div_nonneg (lm_zero d) l0.le
  have hT : lm D T ≤ 0 := by
    have := (lm_slope d le_rfl T0).1
    rw [sub_zero,div_mul_cancel₀ _ l0.ne'] at this
    linarith
  have cont : ContinuousOn (lm D) (Set.Icc 0 T) := by
    have l5 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Real.log (5/3),l5.le⟩) ?_).continuousOn
    have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → dist (lm D x) (lm D y) ≤ Real.log (5/3)*dist x y := by
      intro x y hx l
      have := lm_slope d hx l
      have := mul_nonneg (sub_nonneg.2 l) l0.le
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (by linarith),abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 l)]
      linarith
    intro x hx y hy
    change _ ≤ Real.log (5/3)*dist x y
    rcases le_total x y with l | l
    · exact key x y hx.1 l
    · rw [dist_comm,dist_comm x]; exact key y x hy.1 l
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' T0 cont ⟨hT,lm_zero d⟩
  refine ⟨a,⟨ha.1,e⟩,?_⟩
  rintro b ⟨b0,hb⟩
  rcases lt_trichotomy a b with l | l | l
  · have := uniq a b ha.1 l; linarith
  · exact l.symm
  · have := uniq b a b0 l; linarith

/-- The exponent of a dictionary. -/
noncomputable def ex (d : Dict D) : ℝ := (unique_zero d).choose

lemma ex_spec (d : Dict D) : 0 ≤ ex d ∧ lm D (ex d) = 0 := (unique_zero d).choose_spec.1

lemma ex_neg (d : Dict D) (h : ex d < s) : lm D s < 0 := by
  have l0 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have := (lm_slope d (ex_spec d).1 h.le).1
  have := mul_pos (sub_pos.2 h) l0
  linarith [(ex_spec d).2]

/-- For s > a the sum Σ W_k(s) is finite. -/
theorem summable (d : Dict D) (h : ex d < s) : Summable fun k => Wt D k s := by
  have s0 := (ex_spec d).1.trans h.le
  have neg := ex_neg d h
  have ev := (lm_limit d s0).eventually_lt_const (show lm D s < lm D s/2 by linarith)
  refine Summable.of_norm_bounded_eventually_nat (g := fun k => (Real.exp (lm D s/2))^k)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))) ?_
  filter_upwards [ev,eventually_ne_atTop 0] with k hk k0
  have kp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero k0
  rw [Real.norm_of_nonneg (Wt_pos d k s).le,← Real.exp_nat_mul]
  rw [div_lt_iff₀ kp] at hk
  rw [← Real.log_le_iff_le_exp (Wt_pos d k s)]
  linarith

end Kol.CX
#print axioms Kol.CX.submult
#print axioms Kol.CX.lm_limit
#print axioms Kol.CX.unique_zero
#print axioms Kol.CX.summable
