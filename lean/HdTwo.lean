import HdLimit
import HdCop
import EsBridge

/-!
# measures/history-density, Theorem 2: the averages over the tiles

`SN K N h` is the number S_h(N) of the note for the column laws K: the sum over the tile types T of height h and the
pairs of places i < j with equal letters, i in the first half and j in the second half of T, of f_N(V_ij)/|V_ij|, divided
by 2·3^h. V_ij is the word from i to the letter before j, and f_N(V) the K-share of the columns that V fixes to the
depth N ≤ ∞.

* `sum_eq`: formula (4), S_h(N) = E[Σ_j 1/j].
* `theorem_two`: S_h(n_h) → γ·E[d] for all depths n_h → ∞; `theorem_two_fixed` for a fixed depth n ≤ ∞.
* `theorem_two_iff`: d = 0 almost surely iff S_{h_i}(n_i) → 0 for some h_i → ∞ and some n_i.
* `theorem_two_length`, `theorem_two_fair` with their `_iff`: the two column laws of the note.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (gw)
open scoped ENNReal

variable {x y : ℤ → Bool}

/-- f_N(V): the share of the columns that V fixes to the depth N ≤ ∞, under the law for the first letter of V. -/
noncomputable def fk (K : Bool → Measure R) (N : ℕ∞) (V : List Bool) : ℝ :=
  (K (V.headD false)).real {s | ∀ m : ℕ, (m:ℕ∞) < N → gw V s m = s m}

/-- The term of the pair of places i < j of the tile T: f_N(V_ij)/|V_ij| if the letters are equal. -/
noncomputable def pr2 (K : Bool → Measure R) (N : ℕ∞) (T : List Bool) (i j : ℕ) : ℝ :=
  if (Wty T).getD i false = (Wty T).getD j false then fk K N (((Wty T).drop i).take (j-i))/((j-i:ℕ):ℝ) else 0

/-- **S_h(N).** The types T are the words of length h + 1. The first letter of T is the root, and the rest of T is the
type of the first half; so the first half has the length `Lty T.tail`. For the root 1 (`false`) the second range is empty
(`no_pairs`). -/
noncomputable def SN (K : Bool → Measure R) (N : ℕ∞) (h : ℕ) : ℝ :=
  (∑ T ∈ KS h, ∑ i ∈ Finset.range (Lty T.tail), ∑ j ∈ Finset.Ico (Lty T.tail) (Lty T), pr2 K N T i j)/(2*3^h)

/-- For the root 1 the tile is the expansion of one letter, and there are no pairs. -/
lemma no_pairs {w : List Bool} (h : w ≠ []) : Finset.Ico (Lty (false::w).tail) (Lty (false::w)) = ∅ := by
  obtain ⟨c,ts,rfl⟩ := List.exists_cons_of_ne_nil h
  have : Lty (false::c::ts) = Lty (c::ts) := rfl
  rw [this]; exact Finset.Ico_self _

/-- The type of the first half. -/
lemma tail_kz (h : ℕ) (hx : x ∈ Xs) : (kz (h+1) x).tail = kz h (zsh (tl (h+1) x) x) := by
  have b := tl_nonpos_th_pos (h+1) hx
  have q : tl (h+1) x ≤ tl (h+1) x ∧ tl (h+1) x < th (h+1) x := ⟨le_rfl,by omega⟩
  obtain ⟨-,-,-,-,t0,-⟩ := halves h hx
  rw [← kz_zsh (h+1) hx q]
  have hy := zsh_mem_Xs hx (tl (h+1) x)
  have t1 : tl (h+1) (zsh (tl (h+1) x) x) = 0 := by rw [(tile_zsh (h+1) hx q).1,sub_self]
  set y := zsh (tl (h+1) x) x
  rw [Es.kz_split h 1 hy t1]
  have u : tl 1 (DD^[h] y) = 0 := by
    have m := Dk.En_mono h hy
    apply m.injective
    rw [Dk.En_zero,t0,← Dk.En_zero 1,← Sr.En_comp,Dk.En_zero,t1]
  show (kz 0 (DD (DD^[h] y))++[FG.ph 1 (DD^[h] y)]++FG.ps h y).tail = DD^[h] y 0::FG.ps h y
  unfold FG.ph
  rw [u]; rfl

variable {K : Bool → Measure R} [hK : ∀ a, IsProbabilityMeasure (K a)]

lemma meas_Swx (N : ℕ∞) (x : ℤ → Bool) (j : ℕ) : MeasurableSet {s : R | (j:ℤ) ∈ Sw N (x,s)} :=
  measurable_prodMk_left (meas_Sw N j)

/-- The mean over the column, for one row. -/
lemma col_sum (N : ℕ∞) (h : ℕ) (x : ℤ → Bool) : ∫ s, Xt (Sw N (x,s)) h x ∂(K (x 0)) =
    ∑ j ∈ Finset.Ico (tn h x) (tn (h+1) x), (K (x 0)).real {s | (j:ℤ) ∈ Sw N (x,s)}/j := by
  classical
  unfold Xt
  have e (j : ℕ) : (fun s => (Sw N (x,s)).indicator (fun _ => (1:ℝ)) (j:ℤ)) =
      {s | (j:ℤ) ∈ Sw N (x,s)}.indicator (fun _ => (1:ℝ)) := by
    funext s; simp only [indicator_apply,Set.mem_ofPred_eq]
  rw [integral_finsetSum _ fun j _ => by
    have i : Integrable (fun s => (Sw N (x,s)).indicator (fun _ => (1:ℝ)) (j:ℤ)) (K (x 0)) := by
      rw [e]; exact (integrable_const _).indicator (meas_Swx N x j)
    exact i.div_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_div,e,integral_indicator_const _ (meas_Swx N x j),smul_eq_mul,mul_one]

/-- The sum over the places j of the second half for the place i of the first half. -/
noncomputable def pl (K : Bool → Measure R) (N : ℕ∞) (T : List Bool) (i : ℕ) : ℝ :=
  if i < Lty T.tail then ∑ j ∈ Finset.Ico (Lty T.tail) (Lty T), pr2 K N T i j else 0

lemma len_T (h : ℕ) (hx : x ∈ Xs) : (Lty (kz h x):ℤ) = th h x-tl h x := by
  have := congrArg List.length (wd_tile h hx)
  rw [length_wd] at this
  have b := tl_nonpos_th_pos h hx
  have : (th h x-tl h x).toNat = Lty (kz h x) := this
  omega

omit hK in
lemma col_pl (N : ℕ∞) (h : ℕ) (hx : x ∈ Xs) :
    ∑ j ∈ Finset.Ico (tn h x) (tn (h+1) x), (K (x 0)).real {s | (j:ℤ) ∈ Sw N (x,s)}/j =
      pl K N (kz (h+1) x) (-tl (h+1) x).toNat := by
  obtain ⟨c,c0,c1,c2,t0,H⟩ := halves h hx
  have b := tl_nonpos_th_pos (h+1) hx
  have H0 := H 0 b.1 b.2
  clear H
  have z0 : zsh 0 x = x := by funext i; show x (i+0) = x i; rw [add_zero]
  rw [z0] at H0
  have hy := zsh_mem_Xs hx (tl (h+1) x)
  have l1 := len_T h hy
  have l2 := len_T (h+1) hx
  rw [← tail_kz h hx] at l1
  have W := wd_tile (h+1) hx
  have bn := tn_cast (h+1) hx
  unfold pl
  set T := kz (h+1) x
  set t := tl (h+1) x
  set i := (-t).toNat with hi
  by_cases p : 0 < c
  · have a := H0.1 p
    rw [ite_eq_left (by omega)]
    have e1 : Lty T.tail = tn h x+i := by omega
    have e2 : Lty T = tn (h+1) x+i := by omega
    have eL : (th (h+1) x-t).toNat = i+tn (h+1) x := by omega
    rw [eL,wd_add] at W
    have ti : t+(i:ℤ) = 0 := by omega
    rw [ti] at W
    have li : (wd x t i).length = i := length_wd _ _ _
    rw [e1,e2,← Finset.sum_Ico_add']
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_Ico.1 hj
    have g (k : ℕ) (hk : k < tn (h+1) x) : (Wty T).getD (k+i) false = x k := by
      rw [← W,List.getD_append_right _ _ _ _ (by omega),li,Nat.add_sub_cancel]
      exact Es.wd_get x hk
    have g0 := g 0 (by omega)
    rw [zero_add] at g0
    have V : ((Wty T).drop i).take j = wd x 0 j := by
      rw [← W,List.drop_left' li]; exact Es.wd_take x hj.2.le
    unfold pr2
    rw [Nat.add_sub_cancel,g0,g j hj.2,V]
    have hd : (wd x 0 j).headD false = x 0 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      unfold wd
      rw [List.ofFn_succ]; simp
    unfold fk
    rw [hd]
    split_ifs with q
    · congr 2
      ext s
      exact and_iff_right (show x j = x 0 from q.symm)
    · have : {s : R | (j:ℤ) ∈ Sw N (x,s)} = ∅ := by
        ext s
        exact ⟨fun w => (q (show x j = x 0 from w.1).symm).elim,fun w => w.elim⟩
      rw [this]; simp
  · rw [ite_eq_right (by omega),H0.2 (by omega),Finset.Ico_self,Finset.sum_empty]

/-- **Formula (4)**: S_{h+1}(N) is the mean of Σ_j 1/j, over the sites j of the second half that have the N-type of
site 0, if site 0 lies in the first half of its (h+1)-cell. -/
theorem sum_eq (N : ℕ∞) (h : ℕ) : SN K N (h+1) = ∫ z, Xt (Sw N z) h z.1 ∂(MK K) := by
  have mX := meas_Xt (fun j => meas_Sw N j) h
  have i : Integrable (fun z : Z => Xt (Sw N z) h z.1) (MK K) :=
    .of_bound mX.aestronglyMeasurable (2^(h+1):ℕ) ((mk_row (ae_Xs nu_mem)).mono fun z hz => by
      rw [Real.norm_of_nonneg (Xt_nonneg _ _ _)]; exact Xt_le _ h hz)
  have e1 : ∫ z, Xt (Sw N z) h z.1 ∂(MK K) = ∫ x, pl K N (kz (h+1) x) (-tl (h+1) x).toNat ∂nu := by
    unfold MK at i ⊢
    rw [Measure.integral_compProd i]
    exact integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => (col_sum N h x).trans (col_pl N h hx))
  have mφ : Measurable fun x => pl K N (kz (h+1) x) (-tl (h+1) x).toNat :=
    Sr.meas_key (h+1) fun T => (measurable_from_top (f := fun t : ℤ => pl K N T (-t).toNat)).comp (measurable_tl (h+1))
  have bd : ∀ x ∈ Xs, |pl K N (kz (h+1) x) (-tl (h+1) x).toNat| ≤ (2^(h+1):ℕ) := fun x hx => by
    rw [← col_pl N h hx,← col_sum N h x]
    have := norm_integral_le_of_norm_le_const (μ := K (x 0)) (f := fun s => Xt (Sw N (x,s)) h x) (C := (2^(h+1):ℕ))
      (.of_forall fun s => by rw [Real.norm_of_nonneg (Xt_nonneg _ _ _)]; exact Xt_le _ h hx)
    rwa [probReal_univ,mul_one] at this
  let F : List Bool → ℝ := fun T =>
    (∑ i ∈ Finset.range (Lty T.tail), ∑ j ∈ Finset.Ico (Lty T.tail) (Lty T), pr2 K N T i j)/Lty T
  have e2 : ∀ᵐ x ∂nu, tileAvg (h+1) (fun x => pl K N (kz (h+1) x) (-tl (h+1) x).toNat) x = F (kz (h+1) x) := by
    filter_upwards [ae_Xs nu_mem] with x hx
    have p := tl_nonpos_th_pos (h+1) hx
    have L := len_T (h+1) hx
    obtain ⟨c,c0,c1,c2,t0,-⟩ := halves h hx
    have l1 := len_T h (zsh_mem_Xs hx (tl (h+1) x))
    rw [← tail_kz h hx] at l1
    unfold tileAvg
    rw [ln_eq (h+1) hx]
    show _ = (∑ i ∈ Finset.range (Lty (kz (h+1) x).tail), _)/_
    congr 1
    have s : Finset.range (Lty (kz (h+1) x).tail) =
        (Finset.range (Lty (kz (h+1) x))).filter fun i => i < Lty (kz (h+1) x).tail := by
      ext i; simp only [Finset.mem_range,Finset.mem_filter]; omega
    rw [s,Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => tl (h+1) x+(j:ℤ)) (fun j hj => ?_) (fun a _ b _ q => by simpa using q)
      (fun j hj => ?_) fun j hj => ?_
    · have := Finset.mem_range.1 hj
      exact Finset.mem_Ico.2 ⟨by omega,by omega⟩
    · have := Finset.mem_Ico.1 hj
      exact ⟨(j-tl (h+1) x).toNat,Finset.mem_range.2 (by omega),by omega⟩
    · have := Finset.mem_range.1 hj
      have q : tl (h+1) x ≤ tl (h+1) x+(j:ℤ) ∧ tl (h+1) x+(j:ℤ) < th (h+1) x := ⟨by omega,by omega⟩
      show _ = pl K N (kz (h+1) (zsh (tl (h+1) x+(j:ℤ)) x)) (-tl (h+1) (zsh (tl (h+1) x+(j:ℤ)) x)).toNat
      rw [kz_zsh (h+1) hx q,(tile_zsh (h+1) hx q).1]
      have : (-(tl (h+1) x-(tl (h+1) x+(j:ℤ)))).toNat = j := by omega
      rw [this]; rfl
  rw [e1,← tile_mean (h+1) mφ bd,integral_congr_ae e2,integral_kz (h+1) F,SN,Finset.sum_div]
  refine Finset.sum_congr rfl fun T hT => ?_
  have T0 : T ≠ [] := by
    rintro rfl
    have := mem_KS.1 hT
    simp at this
  have L0 : (Lty T:ℝ) ≠ 0 := by exact_mod_cast (Lty_pos T T0).ne'
  rw [nu_kz hT,HH]
  show _ = _*(_/_)
  field_simp

/-- S_h(N) does not increase in the depth N. -/
lemma SN_anti {N M : ℕ∞} (l : N ≤ M) (h : ℕ) : SN K M h ≤ SN K N h := by
  unfold SN
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  unfold pr2
  split_ifs
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    unfold fk
    exact measureReal_mono (fun s q m hm => q m (hm.trans_le l)) (measure_ne_top _ _)
  · exact le_rfl
omit hK in
lemma SN_nonneg (N : ℕ∞) (h : ℕ) : 0 ≤ SN K N h := by
  unfold SN pr2 fk
  refine div_nonneg (Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    (by positivity)
  split_ifs
  · positivity
  · exact le_rfl

/-- **Theorem 2 at a fixed depth** n < ∞: S_h(n) → γ·E[d_n]. -/
theorem theorem_two_fixed (H : ∀ᵐ z ∂(MK K), Dns z) (n : ℕ) :
    Tendsto (fun h => SN K n h) atTop (𝓝 (gam*∫ z, (D 1 n z).toReal ∂(MK K))) :=
  (tendsto_add_atTop_iff_nat 1).1 ((sum_lim (K := K) n (H.mono fun _ q => q.tright n)).congr fun h => (sum_eq _ h).symm)

/-- **Theorem 2 at the depth ∞**: S_h(∞) → γ·E[d]. -/
theorem theorem_two_top (H : ∀ᵐ z ∂(MK K), Dns z) :
    Tendsto (fun h => SN K ⊤ h) atTop (𝓝 (gam*∫ z, (d 1 z).toReal ∂(MK K))) := by
  have e : ∀ᵐ z ∂(MK K), D 1 ⊤ z = d 1 z := H.mono fun z q => q.right.limsup_eq
  have t := sum_lim (K := K) ⊤ (by filter_upwards [H,e] with z q w; rw [w]; exact q.right)
  rw [integral_congr_ae (e.mono fun z q => congrArg ENNReal.toReal q)] at t
  exact (tendsto_add_atTop_iff_nat 1).1 (t.congr fun h => (sum_eq _ h).symm)

lemma mean_D (H : ∀ᵐ z ∂(MK K), Dns z) :
    Tendsto (fun n : ℕ => ∫ z, (D 1 n z).toReal ∂(MK K)) atTop (𝓝 (∫ z, (d 1 z).toReal ∂(MK K))) :=
  tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (measurable_D 1 n).ennreal_toReal.aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun z => D_real_le n z)
    (H.mono fun z q => (ENNReal.tendsto_toReal ((d_one 1 z).trans_lt ENNReal.one_lt_top).ne).comp q.lim)

/-- **Theorem 2.** For all depths n_h → ∞ (n_h = ∞ is allowed): S_h(n_h) → γ·E[d]. -/
theorem theorem_two (H : ∀ᵐ z ∂(MK K), Dns z) {n : ℕ → ℕ∞} (hn : ∀ m : ℕ, ∀ᶠ h in atTop, (m:ℕ∞) ≤ n h) :
    Tendsto (fun h => SN K (n h) h) atTop (𝓝 (gam*∫ z, (d 1 z).toReal ∂(MK K))) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [(tendsto_order.1 (theorem_two_top H)).1 a ha] with h q using q.trans_le (SN_anti le_top h)
  · obtain ⟨m,hm⟩ := ((tendsto_order.1 ((mean_D H).const_mul gam)).2 a ha).exists
    filter_upwards [(tendsto_order.1 (theorem_two_fixed H m)).2 a hm,hn m] with h q w using (SN_anti w h).trans_lt q

/-- **Theorem 2, the criterion**: d = 0 almost surely if and only if S_{h_i}(n_i) → 0 for some heights h_i → ∞ and
some depths n_i. -/
theorem theorem_two_iff (H : ∀ᵐ z ∂(MK K), Dns z) : (∀ᵐ z ∂(MK K), d 1 z = 0) ↔
    ∃ h : ℕ → ℕ, Tendsto h atTop atTop ∧ ∃ n : ℕ → ℕ, Tendsto (fun i => SN K (n i) (h i)) atTop (𝓝 0) := by
  constructor
  · intro z0
    refine ⟨id,tendsto_id,id,?_⟩
    have t := theorem_two H (n := fun h => (h:ℕ∞)) fun m => (eventually_ge_atTop m).mono fun h q => by exact_mod_cast q
    rwa [integral_congr_ae (g := fun _ => (0:ℝ)) (z0.mono fun z q => by
      show (d 1 z).toReal = 0; rw [q]; rfl),integral_zero,mul_zero] at t
  · rintro ⟨h,hh,n,t⟩
    have u := (theorem_two_top H).comp hh
    have v := squeeze_zero (fun i => SN_nonneg ⊤ (h i)) (fun i => SN_anti le_top (h i)) t
    have e := (mul_eq_zero.1 (tendsto_nhds_unique u v)).resolve_left gam_pos.ne'
    have i : Integrable (fun z => (d 1 z).toReal) (MK K) :=
      .of_bound (measurable_d 1).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun z => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (d_one 1 z))
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => ENNReal.toReal_nonneg) i).1 e] with z q
    exact ((ENNReal.toReal_eq_zero_iff _).1 q).resolve_right ((d_one 1 z).trans_lt ENNReal.one_lt_top).ne

/-! ### The two column laws -/

/-- Row ν with the length law on the columns has the null sets of Q, so the densities exist. -/
lemma dns_length : ∀ᵐ z ∂(MK ua), Dns z := by
  have a : nu ≪ np := Measure.AbsolutelyContinuous.mk fun E hE h => (np_null hE).1 h
  have b : MK ua ≪ Q.map pt := by
    rw [Q_col]; exact a.compProd_left kc
  exact b.ae_le lw_Q.dns

/-- Row ν with the fair law on the columns. -/
lemma mk_fair : MK (fun _ => fm) = nu.prod fm := by
  have : kn (fun _ => fm) = Kernel.const _ fm := by ext x : 1; rfl
  rw [MK,this,Measure.compProd_const]
lemma dns_fair' : ∀ᵐ z ∂(MK fun _ => fm), Dns z := by rw [mk_fair]; exact dns_fair

/-- **Theorem 2 for the length law.** -/
theorem theorem_two_length {n : ℕ → ℕ∞} (hn : ∀ m : ℕ, ∀ᶠ h in atTop, (m:ℕ∞) ≤ n h) :
    Tendsto (fun h => SN ua (n h) h) atTop (𝓝 (gam*∫ z, (d 1 z).toReal ∂(nu ⊗ₘ kc))) := theorem_two dns_length hn
theorem theorem_two_length_iff : (∀ᵐ z ∂(nu ⊗ₘ kc), d 1 z = 0) ↔
    ∃ h : ℕ → ℕ, Tendsto h atTop atTop ∧ ∃ n : ℕ → ℕ, Tendsto (fun i => SN ua (n i) (h i)) atTop (𝓝 0) :=
  theorem_two_iff dns_length

/-- **Theorem 2 for the fair law.** -/
theorem theorem_two_fair {n : ℕ → ℕ∞} (hn : ∀ m : ℕ, ∀ᶠ h in atTop, (m:ℕ∞) ≤ n h) :
    Tendsto (fun h => SN (fun _ => fm) (n h) h) atTop (𝓝 (gam*∫ z, (d 1 z).toReal ∂(nu.prod fm))) := by
  rw [← mk_fair]; exact theorem_two dns_fair' hn
theorem theorem_two_fair_iff : (∀ᵐ z ∂(nu.prod fm), d 1 z = 0) ↔
    ∃ h : ℕ → ℕ, Tendsto h atTop atTop ∧ ∃ n : ℕ → ℕ, Tendsto (fun i => SN (fun _ => fm) (n i) (h i)) atTop (𝓝 0) := by
  rw [← mk_fair]; exact theorem_two_iff dns_fair'
end Kol.Hd
