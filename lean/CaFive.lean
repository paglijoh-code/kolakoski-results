import CaThree
import CaFour

/-! structure/cut-averages, Proposition 5: what the depth m alone can give. -/
namespace Kol.Ca
open List hiding cons
open Set MeasureTheory Filter Topology
open Real (log)
open DZ.Ray (R tl gi cp Agr nm LL SS Sg Sg_congr Sg_mono Sg_add Sg_mul Sg_const Sg_snoc)

/-- The functions s that are allowed in Proposition 5. -/
def Feas (m : ℕ) : Set (List Bool → ℝ) :=
  {s | (∀ w, 0 ≤ s w ∧ s w ≤ nu w) ∧ Sg m (fun w => s w*cm w) ≤ Bm m}
/-- K_m, the supremum of Σ s(w) over the allowed s (`Km_max`: it is attained). -/
noncomputable def Km (m : ℕ) : ℝ := sSup ((fun s => Sg m s) '' Feas m)

lemma Sg_cont (n : ℕ) : Continuous fun s : List Bool → ℝ => Sg n s := by
  induction n with
  | zero => exact continuous_apply _
  | succ n ih =>
    exact (ih.comp (by fun_prop : Continuous fun (s : List Bool → ℝ) (w : List Bool) =>
      s (true::w))).add (ih.comp (by fun_prop :
        Continuous fun (s : List Bool → ℝ) (w : List Bool) => s (false::w)))
lemma Sg_zero (n : ℕ) : Sg n (fun _ => 0) = 0 := by rw [Sg_const,mul_zero]
lemma Feas_zero (m : ℕ) : (fun _ => 0) ∈ Feas m :=
  ⟨fun w => ⟨le_rfl,(nu_pos w).le⟩,by simp only [zero_mul]; rw [Sg_zero]; exact (Bm_pos m).le⟩
/-- K_m is a maximum. -/
theorem Km_max (m : ℕ) : IsGreatest ((fun s => Sg m s) '' Feas m) (Km m) := by
  have cp : IsCompact (Feas m) := by
    have a : IsCompact (Set.pi univ fun w : List Bool => Icc (0:ℝ) (nu w)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have b : IsClosed {s : List Bool → ℝ | Sg m (fun w => s w*cm w) ≤ Bm m} :=
      isClosed_le ((Sg_cont m).comp (by fun_prop)) continuous_const
    refine (a.inter_right b).of_isClosed_subset ?_ ?_
    · have : Feas m = (Set.pi univ fun w : List Bool => Icc (0:ℝ) (nu w)) ∩
          {s : List Bool → ℝ | Sg m (fun w => s w*cm w) ≤ Bm m} := by
        ext s; simp only [Feas,mem_ofPred_eq,mem_inter_iff,Set.mem_pi,mem_univ,forall_const,mem_Icc]
      rw [this]; exact a.isClosed.inter b
    · rintro s ⟨h1,h2⟩; exact ⟨fun w _ => h1 w,h2⟩
  exact (cp.image (Sg_cont m)).isGreatest_sSup ⟨_,_,Feas_zero m,rfl⟩
lemma le_Km {m : ℕ} {s : List Bool → ℝ} (h : s ∈ Feas m) : Sg m s ≤ Km m := (Km_max m).2 ⟨s,h,rfl⟩

/-- **Proposition 5**: ν_s ≤ K_m for m ≥ 1. -/
theorem nus_Km (m : ℕ) : nus ≤ Km (m+1) := by
  rw [← sn_sum (m+1)]
  exact le_Km ⟨fun w => ⟨sn_nonneg w,sn_le w⟩,sn_cm m⟩
/-- **Proposition 5**: K_m is at most the bound of Theorem 2. -/
theorem Km_two (m : ℕ) {u a : ℝ} (hu : u < 1) (ha : a ≤ 1)
    (h1 : ∀ w : List Bool, w.length = m+1 → nu w/(nu w+nu (J w)) ≤ u)
    (h2 : ∀ w : List Bool, w.length = m+1 → sg w/(sg w+sg (J w)) ≤ a) :
    Km (m+1) ≤ Bm (m+1)/(2*log (1/u)+2/3*log (1/a)) := by
  have pos {p : List Bool → ℝ} (h : ∀ w, 0 < p w) (w) : 0 < p w/(p w+p (J w)) :=
    div_pos (h w) (add_pos (h w) (h _))
  have u0 : 0 < u := (pos nu_pos _).trans_le (h1 (replicate (m+1) true) (by simp))
  have a0 : 0 < a := (pos sg_pos _).trans_le (h2 (replicate (m+1) true) (by simp))
  have l1 : 0 < log (1/u) := Real.log_pos (by rwa [lt_div_iff₀ u0,one_mul])
  have l2 : 0 ≤ log (1/a) := Real.log_nonneg (by rwa [le_div_iff₀ a0,one_mul])
  obtain ⟨s,⟨hs,hb⟩,e⟩ := (Km_max (m+1)).1
  rw [le_div_iff₀ (by positivity),← e]
  refine le_trans ?_ hb
  rw [mul_comm,← Sg_mul]
  refine Sg_mono fun w hw => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hs w).1
  have k1 := Real.log_le_log (by positivity) (one_div_le_one_div_of_le (pos nu_pos w) (h1 w hw))
  have k2 := Real.log_le_log (by positivity) (one_div_le_one_div_of_le
    (pos sg_pos (true::w.dropLast)) (h2 (true::w.dropLast) (by simp [hw])))
  rw [cm]; linarith

lemma cost_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : p*log (1/(p/(p+q))) ≤ q := by
  rw [one_div_div]
  have := Real.log_le_sub_one_of_pos (div_pos (add_pos hp hq) hp)
  have e : p*((p+q)/p-1) = q := by field_simp; ring
  exact (mul_le_mul_of_nonneg_left this hp.le).trans_eq e
/-- Σ ν[w]c_m(w) ≤ 7/3. -/
lemma nu_cm (m : ℕ) : Sg (m+1) (fun w => nu w*cm w) ≤ 7/3 := by
  have e : (fun w => nu w*cm w) = fun w => 2*(nu w*log (1/(nu w/(nu w+nu (J w)))))+
      2/3*(nu w*log (1/(sg (true::w.dropLast)/(sg (true::w.dropLast)+
        sg (J (true::w.dropLast)))))) := by funext w; rw [cm]; ring
  have a : Sg (m+1) (fun w => nu w*log (1/(nu w/(nu w+nu (J w))))) ≤ 1 := by
    refine (Sg_mono (G := fun w => nu (J w)) fun w _ => cost_le (nu_pos _) (nu_pos _)).trans_eq ?_
    rw [Sg_J,nu_sum]
  have b : Sg (m+1) (fun w => nu w*log (1/(sg (true::w.dropLast)/(sg (true::w.dropLast)+
        sg (J (true::w.dropLast)))))) ≤ 1/2 := by
    rw [Sg_snoc]
    have : (1:ℝ)/2 = Sg m fun v => 1/2*sg (J v) := by rw [Sg_mul,Sg_J,sg_sum,mul_one]
    rw [this]
    refine Sg_mono fun v _ => ?_
    simp only [dropLast_concat]
    rw [← add_mul,nu_snoc]
    have k := cost_le (sg_pos (true::v)) (sg_pos (J (true::v)))
    have e1 : sg (J (true::v)) = sg (J v)/3 := by rw [J_cons]; exact sg_false _
    have e2 : nu v = 3/2*sg (true::v) := by rw [sg_true]; ring
    rw [e2,mul_assoc]; linarith
  rw [e,Sg_add,Sg_mul,Sg_mul]; linarith
/-- **Proposition 5**: K_m > 0; in detail K_m ≥ min(1, 3B_m/7). -/
theorem Km_ge (m : ℕ) : min 1 (3*Bm (m+1)/7) ≤ Km (m+1) := by
  set t := min 1 (3*Bm (m+1)/7) with ht
  have b := Bm_pos (m+1)
  have t0 : 0 ≤ t := le_min zero_le_one (by positivity)
  have t1 : t ≤ 1 := min_le_left _ _
  have t2 : t ≤ 3*Bm (m+1)/7 := min_le_right _ _
  have := le_Km (m := m+1) (s := fun w => t*nu w) ⟨fun w => ⟨mul_nonneg t0 (nu_pos w).le,
    mul_le_of_le_one_left (nu_pos w).le t1⟩,by
      simp only [mul_assoc]
      rw [Sg_mul]
      have := mul_le_mul_of_nonneg_left (nu_cm m) t0
      linarith⟩
  rwa [Sg_mul,nu_sum,mul_one] at this
theorem Km_pos (m : ℕ) : 0 < Km (m+1) :=
  (lt_min one_pos (by have := Bm_pos (m+1); positivity)).trans_le (Km_ge m)

/-- The strings on which ν exceeds T·(ν∘C). -/
def Bd (T : ℕ) (w : List Bool) : Prop := T*(nm.map cp).real (cy w) < nm.real (cy w)
lemma cm_big {T : ℕ} {w : List Bool} (h : ¬Bd T w) : 2*log (1+1/(T+1)) ≤ cm w := by
  rw [Bd,cpm_cy,nm_cy,nm_cy,not_lt] at h
  have p := nu_pos w
  have q := nu_pos (J w)
  have a : log (1+1/(T+1)) ≤ log (1/(nu w/(nu w+nu (J w)))) := by
    refine Real.log_le_log (by positivity) ?_
    rw [one_div_div,add_div,div_self p.ne']
    refine add_le_add_right ?_ 1
    rw [div_le_div_iff₀ (by positivity) p]; linarith
  have b := log_share sg_pos (true::w.dropLast)
  rw [cm,one_div_div (sg _)]; linarith
open Classical in
lemma Km_le (m T : ℕ) : Km m ≤ nm.real (Hit (Bd T) [])+Bm m/(2*log (1+1/(T+1))) := by
  have l : 0 < log (1+1/((T:ℝ)+1)) := Real.log_pos (by
    have : (0:ℝ) < 1/((T:ℝ)+1) := by positivity
    linarith)
  obtain ⟨s,⟨hs,hb⟩,e⟩ := (Km_max m).1
  have e : Sg m s = Km m := e
  have c0 (w) : 0 ≤ cm w := by
    have a := log_share nu_pos w
    have b := log_share sg_pos (true::w.dropLast)
    rw [cm,one_div_div,one_div_div]; linarith
  have k : Sg m s ≤ Sg m fun w => (if Bd T w then nu w else 0)+
      1/(2*log (1+1/(T+1)))*(s w*cm w) := by
    refine Sg_mono fun w _ => ?_
    have z := mul_nonneg (hs w).1 (c0 w)
    split_ifs with h
    · have : 0 ≤ 1/(2*log (1+1/((T:ℝ)+1)))*(s w*cm w) := by positivity
      linarith [(hs w).2]
    · rw [zero_add,one_div_mul_eq_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (cm_big h) (hs w).1
  rw [Sg_add,Sg_mul] at k
  have a : Sg m (fun w => if Bd T w then nu w else 0) ≤ nm.real (Hit (Bd T) []) := by
    refine le_trans ?_ (part_sum nm (Hit_meas (bad := Bd T) []) m).le
    refine Sg_mono fun w hw => ?_
    split_ifs with h
    · rw [← nm_cy]
      refine measureReal_mono fun x hx => ⟨hx,?_⟩
      refine ⟨by rw [cy_nil]; exact mem_univ _,w.length,Nat.zero_le _,?_⟩
      rwa [show ρ w.length x = w from hx]
    · exact measureReal_nonneg
  have b := div_le_div_of_nonneg_right hb (by positivity : 0 ≤ 2*log (1+1/((T:ℝ)+1)))
  rw [one_div_mul_eq_div] at k
  rw [← e]; linarith
lemma Hit_nus : Tendsto (fun T => nm.real (Hit (Bd T) [])) atTop (𝓝 nus) := by
  rw [nus_eq,Big_eq]
  have an : Antitone fun T => Hit (Bd T) [] := by
    rintro T U h x ⟨h0,n,h1,h2⟩
    refine ⟨h0,n,h1,lt_of_le_of_lt ?_ h2⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) measureReal_nonneg
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun T => (Hit_meas _).nullMeasurableSet) an
      ⟨0,measure_ne_top _ _⟩)
/-- **Proposition 5**: K_m → 0 if and only if d = log 2 and ν_s = 0. -/
theorem Km_lim : Tendsto Km atTop (𝓝 0) ↔ de = log 2 ∧ nus = 0 := by
  constructor
  · intro h
    have h1 := (tendsto_add_atTop_iff_nat 1).2 h
    refine ⟨proposition_one_b.2.2.2.1 ?_,le_antisymm (ge_of_tendsto' h1 nus_Km) ?_⟩
    · have mn : Tendsto (fun m => min 1 (3*Bm (m+1)/7)) atTop (𝓝 0) :=
        squeeze_zero (fun m => le_min zero_le_one (by have := Bm_pos (m+1); positivity)) Km_ge h1
      have : Tendsto (fun m => min 1 (3*Bm (m+1)/7)) atTop (𝓝 (min 1 (3*Bi/7))) :=
        tendsto_const_nhds.min (((((tendsto_add_atTop_iff_nat 1).2 Bm_lim).const_mul 3)).div_const 7)
      have z := tendsto_nhds_unique this mn
      have b := Bi_nonneg
      have : Bi = 0 := by
        rcases min_choice 1 (3*Bi/7) with k | k <;> rw [k] at z <;> linarith
      exact this ▸ Bm_lim
    · rw [nus_eq]; exact measureReal_nonneg
  · rintro ⟨h1,h2⟩
    have B := proposition_one_b.2.2.2.2 h1
    have H := Hit_nus
    rw [h2] at H
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun m =>
      ha.trans_le (by have := le_Km (Feas_zero m); rwa [Sg_zero] at this),fun ε hε => ?_⟩
    obtain ⟨T,hT⟩ := (H.eventually_lt_const (half_pos hε)).exists
    have l : 0 < log (1+1/((T:ℝ)+1)) := Real.log_pos (by
      have : (0:ℝ) < 1/((T:ℝ)+1) := by positivity
      linarith)
    have := B.div_const (2*log (1+1/((T:ℝ)+1)))
    rw [zero_div] at this
    filter_upwards [this.eventually_lt_const (half_pos hε)] with m hm
    have := Km_le m T
    linarith
end Kol.Ca
