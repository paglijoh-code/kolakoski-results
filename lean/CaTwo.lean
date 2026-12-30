import CaLik

/-! structure/cut-averages, Theorem 2: the part of ν that is singular to ν∘C. -/
namespace Kol.Ca
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl gi cp nm LL Sg Sg_congr Sg_mono Sg_add Sg_mul Sg_const Sg_snoc)
open Real (log)

/-- The cost of the string with masses p, q against the shares P : Q. -/
noncomputable def ct (P Q p q : ℝ) : ℝ := ll p ((p+q)*(P/(P+Q)))+ll q ((p+q)*(Q/(P+Q)))
section
variable {P Q p q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hp : 0 < p) (hq : 0 < q)
include hP hQ hp hq
lemma ct_nonneg : 0 ≤ ct P Q p q := by
  have h1 := ll_ge hp (b := (p+q)*(P/(P+Q))) (by positivity)
  have h2 := ll_ge hq (b := (p+q)*(Q/(P+Q))) (by positivity)
  have e : (p+q)*(P/(P+Q))+(p+q)*(Q/(P+Q)) = p+q := by field_simp
  rw [ct]; linarith
lemma ct_add {p' q' : ℝ} (hp' : 0 < p') (hq' : 0 < q') :
    ct P Q (p+p') (q+q') ≤ ct P Q p q+ct P Q p' q' := by
  have h1 := log_sum hp hp' (x := (p+q)*(P/(P+Q))) (y := (p'+q')*(P/(P+Q))) (by positivity)
    (by positivity)
  have h2 := log_sum hq hq' (x := (p+q)*(Q/(P+Q))) (y := (p'+q')*(Q/(P+Q))) (by positivity)
    (by positivity)
  have e1 : (p+q)*(P/(P+Q))+(p'+q')*(P/(P+Q)) = (p+p'+(q+q'))*(P/(P+Q)) := by ring
  have e2 : (p+q)*(Q/(P+Q))+(p'+q')*(Q/(P+Q)) = (p+p'+(q+q'))*(Q/(P+Q)) := by ring
  rw [e1] at h1; rw [e2] at h2
  simp only [ct]; linarith
lemma ct_split : ct P Q p q = ll p (p+q)+ll q (p+q)+(log ((P+Q)/P)*p+log ((P+Q)/Q)*q) := by
  have k {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
      ll a ((p+q)*(A/(P+Q))) = ll a (p+q)+log ((P+Q)/A)*a := by
    rw [ll_scale ha (b := p+q) (c := A/(P+Q)) (by positivity) (by positivity),
      Real.log_div hA.ne' (by positivity),Real.log_div (by positivity) hA.ne']; ring
  rw [ct,k hp hP,k hq hQ]; ring
lemma ct_jt : ct P Q p q =
    2*jt p q+((log ((P+Q)/P)-log 2)*p+(log ((P+Q)/Q)-log 2)*q) := by
  have k {a : ℝ} (ha : 0 < a) : ll a ((p+q)/2) = ll a (p+q)+log 2*a := by
    have := ll_scale ha (b := (p+q)/2) (c := 2) (by positivity) two_pos
    rw [this,div_mul_cancel₀ _ two_ne_zero]; ring
  rw [ct_split hP hQ hp hq,jt,k hp,k hq]; ring
end
lemma ct_self {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) : ct P Q P Q = 0 := by
  have e1 : (P+Q)*(P/(P+Q)) = P := by field_simp
  have e2 : (P+Q)*(Q/(P+Q)) = Q := by field_simp
  rw [ct,e1,e2,ll,ll,div_self hP.ne',div_self hQ.ne']; simp

/-- A mass function that is additive over children adds up over N letters. -/
lemma Sg_below {p : List Bool → ℝ} (h : ∀ w, p (w++[true])+p (w++[false]) = p w) (N : ℕ)
    (w : List Bool) : Sg N (fun v => p (w++v)) = p w := by
  have := Sg_mass (p := fun v => p (w++v)) (fun v => by
    rw [← append_assoc,← append_assoc]; exact h _) N
  rwa [append_nil] at this
lemma Sg_split (m N : ℕ) (F : List Bool → ℝ) :
    Sg (m+N) F = Sg m fun w => Sg N fun v => F (w++v) := by
  induction m generalizing F with
  | zero => simp [Sg]
  | succ m ih => rw [show m+1+N = m+N+1 by omega,Sg,ih,ih]; rfl

section
variable (μ : Measure R) [IsProbabilityMeasure μ] (hμ : ∀ w, 0 < μ.real (cy w))
include hμ
omit [IsProbabilityMeasure μ] in
lemma Big_sub {w : List Bool} {T : ℕ} : cy w ∩ Big μ (μ.map cp) ⊆
    Hit (fun u => T*μ.real (cy (J u)) < μ.real (cy u) ∨ T*μ.real (cy u) < μ.real (cy (J u))) w := by
  rintro x ⟨h1,h2⟩
  obtain ⟨n,hn,k⟩ := Big_late μ (μ.map cp) (fun w => by rw [cpm_cy]; exact hμ _) h2 T w.length
  rw [cpm_cy] at k
  exact ⟨h1,n,hn,Or.inl k⟩
omit hμ [IsProbabilityMeasure μ] in
lemma Big_cp : Big (μ.map cp) μ = cp ⁻¹' Big μ (μ.map cp) := by
  ext x
  simp only [Big,mem_ofPred_eq,mem_preimage,cpm_cy,DZ.Ray.pre_cp,J_J]
omit [IsProbabilityMeasure μ] hμ in
/-- The mass of the singular part in [Cw]. -/
lemma Big_J (w : List Bool) : (μ.map cp).real (cy w ∩ Big (μ.map cp) μ) =
    μ.real (cy (J w) ∩ Big μ (μ.map cp)) := by
  rw [real_map meas_cp ((cy_meas w).inter (Big_meas _ _)),Big_cp,preimage_inter,cp_cy,
    ← preimage_comp,show cp ∘ cp = id from funext DZ.Ray.cp_cp,preimage_id]
omit [IsProbabilityMeasure μ] in
lemma Big_sub' {w : List Bool} {T : ℕ} : cy w ∩ Big (μ.map cp) μ ⊆
    Hit (fun u => T*μ.real (cy (J u)) < μ.real (cy u) ∨ T*μ.real (cy u) < μ.real (cy (J u))) w := by
  rintro x ⟨h1,h2⟩
  obtain ⟨n,hn,k⟩ := Big_late (μ.map cp) μ hμ h2 T w.length
  rw [cpm_cy] at k
  exact ⟨h1,n,hn,Or.inr k⟩

/-- **(3.2)**: with K a bound of J_{m+N}-J_m for all N,
Σ_{|w|=m} s(w) log(1/p_m(w)) ≤ K, where s(w) is the mass of the singular part in [w]. -/
theorem sing_cost (m : ℕ) {K : ℝ}
    (hK : ∀ N, js (m+N) (fun w => μ.real (cy w)) (fun w => μ.real (cy (J w)))-
      js m (fun w => μ.real (cy w)) (fun w => μ.real (cy (J w))) ≤ K) :
    Sg m (fun w => μ.real (cy w ∩ Big μ (μ.map cp))*
      log ((μ.real (cy w)+μ.real (cy (J w)))/μ.real (cy w))) ≤ K := by
  set p : List Bool → ℝ := fun w => μ.real (cy w) with hp
  set q : List Bool → ℝ := fun w => μ.real (cy (J w)) with hq
  have pp (w) : 0 < p w := hμ w
  have pq (w) : 0 < q w := hμ _
  have ap (w) : p (w++[true])+p (w++[false]) = p w := cy_add μ w
  have aq (w) : q (w++[true])+q (w++[false]) = q w := by
    simp only [hq,J_app]; rw [add_comm]; exact cy_add μ (J w)
  set s : List Bool → ℝ := fun w => μ.real (cy w ∩ Big μ (μ.map cp)) with hs
  set κ₁ : List Bool → ℝ := fun w => log ((p w+q w)/p w) with hκ
  have hκ0 (w) : 0 ≤ κ₁ w := Real.log_nonneg (by
    rw [le_div_iff₀ (pp w)]; have := pq w; linarith)
  have hκJ (w) : κ₁ (J w) = log ((p w+q w)/q w) := by
    simp only [hκ,hp,hq,J_J]; rw [add_comm]
  have sp : Sg m p = 1 := by
    rw [Sg_mass ap]; simp [hp]
  have sq : Sg m q = 1 := by
    rw [Sg_mass aq]; simp [hq,J]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T,hT⟩ := lop hε
  set bad : List Bool → Prop := fun u => T*q u < p u ∨ T*p u < q u with hbad
  have one (w : List Bool) (N : ℕ) : (κ₁ w-ε)*μ.real (hit bad w N)+
      (κ₁ (J w)-ε)*(μ.map cp).real (hit bad w N) ≤
      2*(Sg N fun v => jt (p (w++v)) (q (w++v)))-2*jt (p w) (q w) := by
    have a := stop (bad := bad) μ (μ.map cp) (c := fun u => ct (p w) (q w) (p u) (q u))
      (a := κ₁ w-ε) (b := κ₁ (J w)-ε) (fun u => by
        rw [← ap u,← aq u]
        exact ct_add (pp w) (pq w) (pp _) (pq _) (pp _) (pq _)) (fun u hu => by
        have := hT (p u) (q u) (pp u) (pq u) hu
        rw [cpm_cy,ct_split (pp w) (pq w) (pp u) (pq u),hκJ]
        change (κ₁ w-ε)*p u+(log ((p w+q w)/q w)-ε)*q u ≤ _
        simp only [hκ]; linarith)
      (fun u _ => ct_nonneg (pp w) (pq w) (pp u) (pq u)) N w
    refine a.trans (le_of_eq ?_)
    have e : (fun v => ct (p w) (q w) (p (w++v)) (q (w++v))) = fun v =>
        2*jt (p (w++v)) (q (w++v))+((log ((p w+q w)/p w)-log 2)*p (w++v)+
          (log ((p w+q w)/q w)-log 2)*q (w++v)) := by
      funext v; exact ct_jt (pp w) (pq w) (pp _) (pq _)
    have z := ct_self (pp w) (pq w)
    rw [ct_jt (pp w) (pq w) (pp w) (pq w)] at z
    rw [e,Sg_add,Sg_add,Sg_mul,Sg_mul,Sg_mul,Sg_below ap,Sg_below aq]; linarith
  have two (N : ℕ) : Sg m (fun w => (κ₁ w-ε)*μ.real (hit bad w N)+
      (κ₁ (J w)-ε)*(μ.map cp).real (hit bad w N)) ≤ 2*K := by
    refine (Sg_mono fun w _ => one w N).trans ?_
    have e : (fun w => 2*(Sg N fun v => jt (p (w++v)) (q (w++v)))-2*jt (p w) (q w)) = fun w =>
        2*(Sg N fun v => jt (p (w++v)) (q (w++v)))+(-2)*jt (p w) (q w) := by funext w; ring
    have h := hK N
    rw [js_eq pp pq,js_eq pp pq,Sg_split] at h
    rw [e,Sg_add,Sg_mul,Sg_mul]; linarith
  have three : Sg m (fun w => (κ₁ w-ε)*μ.real (Hit bad w)+
      (κ₁ (J w)-ε)*(μ.map cp).real (Hit bad w)) ≤ 2*K :=
    le_of_tendsto' (Sg_tendsto fun w => ((hit_lim μ w).const_mul _).add
      ((hit_lim (μ.map cp) w).const_mul _)) two
  have four : Sg m (fun w => (κ₁ w*s w+κ₁ (J w)*s (J w))+((-ε)*p w+(-ε)*q w)) ≤ 2*K := by
    refine (Sg_mono fun w _ => ?_).trans three
    have a1 : s w ≤ μ.real (Hit bad w) := measureReal_mono (Big_sub μ hμ)
    have a2 : s (J w) ≤ (μ.map cp).real (Hit bad w) := by
      rw [show s (J w) = _ from (Big_J μ w).symm]
      exact measureReal_mono (Big_sub' μ hμ)
    have b1 : μ.real (Hit bad w) ≤ p w := measureReal_mono fun _ h => h.1
    have b2 : (μ.map cp).real (Hit bad w) ≤ q w := by
      rw [show q w = _ from (cpm_cy μ w).symm]; exact measureReal_mono fun _ h => h.1
    have c1 := mul_le_mul_of_nonneg_left a1 (hκ0 w)
    have c2 := mul_le_mul_of_nonneg_left a2 (hκ0 (J w))
    have d1 := mul_le_mul_of_nonneg_left b1 hε.le
    have d2 := mul_le_mul_of_nonneg_left b2 hε.le
    linarith
  rw [Sg_add,Sg_add,Sg_add,Sg_mul,Sg_mul,sp,sq,Sg_J m fun w => κ₁ w*s w] at four
  have : Sg m (fun w => s w*κ₁ w) = Sg m fun w => κ₁ w*s w := Sg_congr fun w _ => mul_comm _ _
  rw [this]; linarith
end

/-! ### The laws σ and ν -/

/-- The singular part of ν with respect to ν∘C in [w]. -/
noncomputable def sn (w : List Bool) : ℝ := nm.real (cy w ∩ Big nm (nm.map cp))
/-- The same for σ. -/
noncomputable def ss (w : List Bool) : ℝ := sm.real (cy w ∩ Big sm (sm.map cp))
/-- ν_s, the mass of the part of ν that is singular to ν∘C. -/
noncomputable def nus : ℝ := (nm.singularPart (nm.map cp)).real univ
lemma nus_eq : nus = nm.real (Big nm (nm.map cp)) := by
  rw [nus,sing_eq,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    measureReal_def]
lemma sn_nonneg (w : List Bool) : 0 ≤ sn w := measureReal_nonneg
lemma sn_le (w : List Bool) : sn w ≤ nu w := by
  rw [← nm_cy]; exact measureReal_mono inter_subset_left
lemma sn_snoc (w : List Bool) : sn (w++[true])+sn (w++[false]) = sn w := by
  have h := measureReal_union (μ := nm)
    ((cy_disj w).mono (inter_subset_left (t := Big nm (nm.map cp)))
      (inter_subset_left (t := Big nm (nm.map cp)))) ((cy_meas _).inter (Big_meas _ _))
  rw [← union_inter_distrib_right,← cy_split] at h
  exact h.symm
lemma sn_sum (m : ℕ) : Sg m sn = nus := by
  rw [Sg_mass sn_snoc,sn,cy_nil,univ_inter,nus_eq]

/-- **Theorem 2, first claim**: ν_s is the ν-probability that L_n(x)/L_n(Cx) is not bounded. -/
theorem nus_sup :
    nus = nm.real {x | ¬BddAbove (range fun n => (LL n x:ℝ)/LL n (cp x))} := by
  rw [nus_eq]; congr 1; ext x
  have key (n : ℕ) : nm.real (cy (ρ n x)) = (LL (n+1) x:ℝ)/(2*3^n) ∧
      (nm.map cp).real (cy (ρ n x)) = (LL (n+1) (cp x):ℝ)/(2*3^n) := by
    rw [cpm_cy,nm_cy,nm_cy,nu,nu,J_length,DZ.Ray.length_pre,LL_eq,LL_eq,DZ.Ray.pre_cp]
    exact ⟨rfl,rfl⟩
  have pos (n : ℕ) : (0:ℝ) < LL (n+1) (cp x) := by
    rw [LL_eq]; exact_mod_cast (S_pos _).2
  have eqv (T : ℝ) (n : ℕ) : T*(nm.map cp).real (cy (ρ n x)) < nm.real (cy (ρ n x)) ↔
      T < (LL (n+1) x:ℝ)/LL (n+1) (cp x) := by
    rw [(key n).1,(key n).2,mul_div_assoc',div_lt_div_iff_of_pos_right (by positivity),
      lt_div_iff₀ (pos n)]
  simp only [Big,mem_ofPred_eq,eqv]
  constructor
  · rintro h ⟨M,hM⟩
    obtain ⟨T,hT⟩ := exists_nat_ge M
    obtain ⟨n,hn⟩ := h T
    exact absurd (hM ⟨n+1,rfl⟩) (not_le.2 (lt_of_le_of_lt hT hn))
  · intro h T
    by_contra q
    push Not at q
    refine h ⟨max T 1,?_⟩
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simp [DZ.Ray.LL_zero]
    | succ n => exact (q n).trans (le_max_left _ _)

/-- *Change of law*: s_σ(2v) ≥ (2/3)s_ν(v). -/
lemma ss_ge (v : List Bool) : 2/3*sn v ≤ ss (true::v) := by
  set N := Big nm (nm.map cp) with hN
  have mN : MeasurableSet N := Big_meas _ _
  set A : Set R := tl ⁻¹' N ∩ cy [true] with hA
  have mA : MeasurableSet A := (meas_tl mN).inter (cy_meas _)
  have c1 : κ true ⁻¹' A = N := by
    ext x; simp only [hA,mem_preimage,mem_inter_iff,DZ.Ray.tl_cons]
    exact ⟨fun h => h.1,fun h => ⟨h,by simp [cy,DZ.Ray.pre]⟩⟩
  have c2 : κ false ⁻¹' A = ∅ := by
    ext x; simp [hA,cy,pre_cons]
  have nul : (sm.map cp) A = 0 := by
    have n0 : nm (cp ⁻¹' N) = 0 := by
      rw [← Measure.map_apply meas_cp mN]; exact Big_null nm (nm.map cp)
    have e1 : κ false ⁻¹' (cp ⁻¹' A) = cp ⁻¹' N := by
      rw [← c1]; ext x
      have : cp (κ false x) = κ true (cp x) := by funext n; cases n <;> rfl
      simp only [mem_preimage,this]
    have e2 : κ true ⁻¹' (cp ⁻¹' A) = ∅ := by
      rw [← preimage_empty (f := cp),← c2]; ext x
      have : cp (κ true x) = κ false (cp x) := by funext n; cases n <;> rfl
      simp only [mem_preimage,this]
    have r := sm_rec (meas_cp mA)
    rw [e1,e2,measureReal_empty,(measureReal_eq_zero_iff).2 (sm_ac n0)] at r
    rw [Measure.map_apply meas_cp mA]
    exact (measureReal_eq_zero_iff).1 (by rw [r]; norm_num)
  have t := Big_top sm (sm.map cp) nul (cy (true::v))
  have r := sm_rec (mA.inter (cy_meas (true::v)))
  rw [preimage_inter (s := A),preimage_inter (s := A),c1,c2,empty_inter,measureReal_empty,cons_cy,
    ite_eq_left rfl,inter_comm N] at r
  rw [r,inter_comm (Big _ _)] at t
  change 2/3*nm.real (cy v ∩ N) ≤ sm.real _
  linarith

/-- J₁ = lim J_{1,m}, J₂ = lim J_{2,m}. -/
noncomputable def J1i : ℝ := ⨆ m, J1 m
noncomputable def J2i : ℝ := ⨆ m, J2 m
lemma J1_bdd : BddAbove (range J1) := ⟨log 2,by rintro _ ⟨m,rfl⟩; exact J1_le m⟩
lemma J2_bdd : BddAbove (range J2) := ⟨log 2,by rintro _ ⟨m,rfl⟩; exact J2_le m⟩
/-- (2.4) with the limits. -/
lemma J_inf (m : ℕ) : J1i-J1 m+2*(J2i-J2 m) ≤ Bm m :=
  le_of_tendsto' (((tendsto_atTop_ciSup J1_mono J1_bdd).sub_const _).add
    (((tendsto_atTop_ciSup J2_mono J2_bdd).sub_const _).const_mul 2)) fun n => J_tail m n

lemma sn_cost (m : ℕ) : Sg m (fun w => sn w*log ((nu w+nu (J w))/nu w)) ≤ J2i-J2 m := by
  have := sing_cost nm (fun w => by rw [nm_cy]; exact nu_pos w) m (K := J2i-J2 m) (fun N => by
    simp only [nm_cy]; exact sub_le_sub_right (le_ciSup J2_bdd _) _)
  simp only [nm_cy] at this; exact this
lemma ss_cost (m : ℕ) : Sg m (fun w => ss w*log ((sg w+sg (J w))/sg w)) ≤ J1i-J1 m := by
  have := sing_cost sm (fun w => by rw [sm_cy]; exact sg_pos w) m (K := J1i-J1 m) (fun N => by
    simp only [sm_cy]; exact sub_le_sub_right (le_ciSup J1_bdd _) _)
  simp only [sm_cy] at this; exact this
lemma log_share {p : List Bool → ℝ} (h : ∀ w, 0 < p w) (w : List Bool) :
    0 ≤ log ((p w+p (J w))/p w) :=
  Real.log_nonneg (by rw [le_div_iff₀ (h w)]; have := h (J w); linarith)

/-- c_m(w) = 2 log(1/p)+(2/3) log(1/a) with p = ν[w]/(ν[w]+ν[Cw]), a = σ[v]/(σ[v]+σ[Cv]),
v = 2w₁…w_{m-1}. -/
noncomputable def cm (w : List Bool) : ℝ := 2*log (1/(nu w/(nu w+nu (J w))))+
  2/3*log (1/(sg (true::w.dropLast)/(sg (true::w.dropLast)+sg (J (true::w.dropLast)))))
/-- **(3.3)** Σ_{|w|=m} s_ν(w)c_m(w) ≤ B_m for m ≥ 1. -/
theorem sn_cm (m : ℕ) : Sg (m+1) (fun w => sn w*cm w) ≤ Bm (m+1) := by
  refine le_trans ?_ (J_inf (m+1))
  have a := sn_cost (m+1)
  have b := ss_cost (m+1)
  have c : Sg m (fun v => 2/3*(sn v*log ((sg (true::v)+sg (J (true::v)))/sg (true::v)))) ≤
      Sg (m+1) (fun w => ss w*log ((sg w+sg (J w))/sg w)) := by
    have q : 0 ≤ Sg m fun v => ss (false::v)*log ((sg (false::v)+sg (J (false::v)))/sg (false::v)) :=
      Sg_nonneg fun v _ => mul_nonneg measureReal_nonneg (log_share sg_pos _)
    refine le_trans ?_ (le_add_of_nonneg_right q)
    refine Sg_mono fun v _ => ?_
    have := mul_le_mul_of_nonneg_right (ss_ge v) (log_share sg_pos (true::v))
    linarith
  have e : Sg (m+1) (fun w => sn w*cm w) =
      2*Sg (m+1) (fun w => sn w*log ((nu w+nu (J w))/nu w))+
      Sg m (fun v => 2/3*(sn v*log ((sg (true::v)+sg (J (true::v)))/sg (true::v)))) := by
    have e1 : (fun w => sn w*cm w) = fun w => 2*(sn w*log ((nu w+nu (J w))/nu w))+
        2/3*(sn w*log ((sg (true::w.dropLast)+sg (J (true::w.dropLast)))/sg (true::w.dropLast))) := by
      funext w; rw [cm,one_div_div,one_div_div]; ring
    rw [e1,Sg_add,Sg_mul,Sg_snoc m (fun w => 2/3*(sn w*log ((sg (true::w.dropLast)+
      sg (J (true::w.dropLast)))/sg (true::w.dropLast))))]
    congr 1
    refine Sg_congr fun v _ => ?_
    simp only [dropLast_concat]
    rw [← sn_snoc v]; ring
  rw [e]; linarith

/-- **Theorem 2, the bound**, for any upper bounds u, a of the shares; the note takes the largest
shares u_m, a_m. -/
theorem theorem_two (m : ℕ) {u a : ℝ} (hu : u < 1) (ha : a ≤ 1)
    (h1 : ∀ w : List Bool, w.length = m+1 → nu w/(nu w+nu (J w)) ≤ u)
    (h2 : ∀ w : List Bool, w.length = m+1 → sg w/(sg w+sg (J w)) ≤ a) :
    nus ≤ Bm (m+1)/(2*log (1/u)+2/3*log (1/a)) := by
  have pos {p : List Bool → ℝ} (h : ∀ w, 0 < p w) (w) : 0 < p w/(p w+p (J w)) :=
    div_pos (h w) (add_pos (h w) (h _))
  have u0 : 0 < u := (pos nu_pos _).trans_le (h1 (replicate (m+1) true) (by simp))
  have a0 : 0 < a := (pos sg_pos _).trans_le (h2 (replicate (m+1) true) (by simp))
  have l1 : 0 < log (1/u) := Real.log_pos (by rwa [lt_div_iff₀ u0,one_mul])
  have l2 : 0 ≤ log (1/a) := Real.log_nonneg (by rwa [le_div_iff₀ a0,one_mul])
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (sn_cm m)
  rw [← sn_sum (m+1),mul_comm,← Sg_mul]
  refine Sg_mono fun w hw => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sn_nonneg w)
  have k1 := Real.log_le_log (by positivity) (one_div_le_one_div_of_le (pos nu_pos w) (h1 w hw))
  have k2 := Real.log_le_log (by positivity) (one_div_le_one_div_of_le
    (pos sg_pos (true::w.dropLast)) (h2 (true::w.dropLast) (by simp [hw])))
  rw [cm]; linarith
end Kol.Ca
