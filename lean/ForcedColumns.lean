import ForcedMix

/-! forced-columns, the claim: under an ergodic law fixed by the derivative which sees a word W whose
exchange occurs only finitely often, late occurrences of a word of length n and mass at least δ/n
share their entire starting column, once n is large. -/
namespace Kol.Forced
open Set MeasureTheory Filter Topology TT TZ OM FG DZ
variable {μ : Measure (ℤ → Bool)} {V W : List Bool} {n M : ℕ}

/-- The rows which read V at the origin. -/
def Cyl (V : List Bool) : Set (ℤ → Bool) := {y | wd y 0 V.length = V}

/-- A copy of V starts within n/12 to the right of -n/2. -/
def Vis (V : List Bool) (n : ℕ) : Set (ℤ → Bool) :=
  ⋃ t ∈ Finset.range (n/12), {y | wd y (-(n/2:ℕ)+(t:ℕ)) n = V}

lemma meas_Vis : MeasurableSet (Vis V n) :=
  .biUnion (Finset.range (n/12)).countable_toSet fun _ _ => measurableSet_wd _ _ (· = V)

lemma at_mass (h : μ ∈ MX) (vn : V.length = n) (a : ℤ) :
    μ.real {y | wd y a n = V} = μ.real (Cyl V) := by
  have mC : MeasurableSet (Cyl V) := measurableSet_wd _ _ (· = V)
  rw [← (mp_zsh h a).measureReal_preimage mC.nullMeasurableSet]
  congr 1; ext y
  simp only [Cyl,mem_preimage,mem_ofPred_eq,wd_zsh,zero_add,vn]

/-- Copies of V are far apart, so that the placements are disjoint. -/
lemma vis_mass (h : μ ∈ MX) (vn : V.length = n) (n1 : 12 ≤ n) :
    ((n/12:ℕ):ℝ)*μ.real (Cyl V) = μ.real (Vis V n) := by
  have := h.1
  have e (t : ℕ) : μ.real ({y | wd y (-(n/2:ℕ)+(t:ℤ)) n = V} ∩ Xs) = μ.real (Cyl V) := by
    rw [← at_mass h vn (-(n/2:ℕ)+(t:ℤ))]
    exact congrArg ENNReal.toReal (measure_inter_conull h.2.2)
  have d : PairwiseDisjoint (Finset.range (n/12) : Set ℕ)
      fun t : ℕ => {y | wd y (-(n/2:ℕ)+(t:ℤ)) n = V} ∩ Xs := by
    have key : ∀ s t : ℕ, s < t → t < n/12 → ∀ y ∈ Xs, wd y (-(n/2:ℕ)+(s:ℤ)) n = V →
        wd y (-(n/2:ℕ)+(t:ℤ)) n ≠ V := fun s t st ht y hy a b => by
      refine apart hy (n := n) (p := t-s) (by omega) (by omega) (by omega) (-(n/2:ℕ)+(s:ℤ)) ?_
      rw [a,show -((n/2:ℕ):ℤ)+s+((t-s:ℕ):ℤ) = -((n/2:ℕ):ℤ)+t by omega,b]
    intro s hs t ht ne
    have hs := Finset.mem_range.1 hs
    have ht := Finset.mem_range.1 ht
    refine Set.disjoint_left.2 fun y a b => ?_
    rcases lt_or_gt_of_ne ne with l | l
    · exact key s t l ht y a.2 a.1 b.1
    · exact key t s l hs y a.2 b.1 a.1
  have s := measureReal_biUnion_finset (μ := μ) d fun t _ =>
    (measurableSet_wd _ _ (· = V)).inter measurableSet_Xs
  rw [Finset.sum_congr rfl fun t _ => e t] at s
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at s
  rw [← s,← iUnion₂_inter]
  exact congrArg ENNReal.toReal (measure_inter_conull h.2.2)

/-- One horizontal step changes the event by at most one placement. -/
lemma vis_step (h : μ ∈ MX) (vn : V.length = n) :
    μ.real (Vis V n \ zsh 1 ⁻¹' Vis V n) ≤ μ.real (Cyl V) := by
  have := h.1
  rw [← at_mass h vn (-(n/2:ℕ))]
  refine measureReal_mono fun y hy => ?_
  obtain ⟨t,ht,q⟩ := mem_iUnion₂.1 hy.1
  have ht := Finset.mem_range.1 ht
  rcases Nat.eq_zero_or_pos t with rfl | t1
  · simpa using q
  · refine absurd (mem_iUnion₂.2 ⟨t-1,Finset.mem_range.2 (by omega),?_⟩) hy.2
    simp only [mem_ofPred_eq] at q ⊢
    rw [wd_zsh,show -((n/2:ℕ):ℤ)+((t-1:ℕ):ℤ)+1 = -((n/2:ℕ):ℤ)+t by omega,q]

/-- **Conditioning on run starts**: the event that V is near the origin is asymptotically
independent of the run starts at any fixed level, uniformly over the words V of length n. -/
theorem condition (e : ErgLaw μ) (j : ℕ) {ε : ℝ} (e0 : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ V : List Bool, V.length = n →
      |μ.real (Vis V n ∩ Aset j)-μ.real (Vis V n)*μ.real (Aset j)| ≤ ε := by
  have h := e.mem_MX
  have := e.prob
  obtain ⟨η,η0,H⟩ := mix h e.erg (measurableSet_Aset j) e0
  obtain ⟨N,hN⟩ := exists_nat_ge (24/η)
  refine ⟨max N 60,fun n hn V vn => ?_⟩
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have big : 24/η ≤ (n:ℝ) := hN.trans (by exact_mod_cast (show N ≤ n by omega))
  have e24 : (n:ℝ) ≤ 24*((n/12:ℕ):ℝ) := by exact_mod_cast (show n ≤ 24*(n/12) by omega)
  have vm := vis_mass h vn (by omega)
  have v0 : 0 ≤ μ.real (Cyl V) := measureReal_nonneg
  have le1 : μ.real (Vis V n) ≤ 1 := measureReal_le_one
  have small : μ.real (Cyl V) ≤ η := by
    rw [div_le_iff₀' η0] at big
    by_contra q
    have q := not_le.1 q
    have : (n:ℝ)*μ.real (Cyl V) ≤ 24 := by nlinarith
    nlinarith
  have step := (vis_step h vn).trans small
  have mG : MeasurableSet (Vis V n) := meas_Vis
  have a := H _ mG step
  have mp : MeasurePreserving (zsh 1) μ μ := h.2.1
  have pre := mp.measureReal_preimage mG.nullMeasurableSet
  have flip : μ.real ((Vis V n)ᶜ \ zsh 1 ⁻¹' (Vis V n)ᶜ) ≤ η := by
    have s1 := measureReal_sdiff_add_inter (μ := μ) (s := Vis V n) ((measurable_zsh 1) mG)
    have s2 := measureReal_sdiff_add_inter (μ := μ) (s := zsh 1 ⁻¹' Vis V n) mG
    rw [inter_comm] at s2
    have : (Vis V n)ᶜ \ zsh 1 ⁻¹' (Vis V n)ᶜ = zsh 1 ⁻¹' Vis V n \ Vis V n := by
      ext; simp [and_comm]
    rw [this]; linarith
  have b := H _ mG.compl flip
  have c := measureReal_sdiff_add_inter (μ := μ) (s := Aset j) mG
  rw [probReal_compl_eq_one_sub mG,show (Vis V n)ᶜ ∩ Aset j = Aset j \ Vis V n by
    ext; simp [and_comm]] at b
  rw [inter_comm] at c
  rw [abs_le]; constructor <;> linarith

lemma meas_Near (m : ℤ) : MeasurableSet {y | Near W m y} := by
  have : {y | Near W m y} = ⋃ a : ℤ, ⋃ _ : -m ≤ a ∧ a+W.length ≤ m, {y | wd y a W.length = W} := by
    ext; simp [Near,and_assoc]
  rw [this]
  exact .iUnion fun a => .iUnion fun _ => measurableSet_wd _ _ (· = W)

/-- Almost every row has a copy of W near the origin. -/
lemma near_full (e : ErgLaw μ) (hW : μ (Cyl W) ≠ 0) :
    Tendsto (fun m : ℕ => μ.real {y | Near W m y}ᶜ) atTop (𝓝 0) := by
  have := e.prob
  have mo : Monotone fun m : ℕ => {y | Near W m y} := fun a b ab y ⟨s,h1,h2,h3⟩ =>
    ⟨s,by omega,by omega,h3⟩
  have un : μ (⋃ m : ℕ, {y | Near W m y})ᶜ = 0 := by
    have o : W ∈ Lg μ.support := by
      by_contra c
      refine hW (measure_mono_null (t := μ.supportᶜ) (fun y hy s => c ⟨y,s,0,hy⟩) ?_)
      exact mem_ae_iff.1 Measure.support_mem_ae
    refine measure_mono_null (t := {y | ∃ a : ℤ, wd y a W.length = W}ᶜ) (fun y hy c => hy ?_)
      (ae_iff.1 (e.ae_occurs o))
    obtain ⟨a,ha⟩ := c
    exact mem_iUnion.2 ⟨a.natAbs+W.length,a,by omega,by omega,ha⟩
  have t := tendsto_measure_iUnion_atTop (μ := μ) mo
  rw [(prob_compl_eq_zero_iff (.iUnion fun m : ℕ => meas_Near m)).1 un] at t
  have t := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t
  have := t.const_sub 1
  simp only [ENNReal.toReal_one,sub_self] at this
  exact this.congr fun m => (probReal_compl_eq_one_sub (meas_Near m)).symm

lemma dz_mem {z : ℤ → Bool} {T : ℕ} (hz : z ∈ Xs) (h : z ∈ Aset T) :
    ∀ l ≤ T, Dz^[l] z ∈ Xs ∧ Dz^[l] z ∈ Aset (T-l)
  | 0,_ => ⟨hz,h⟩
  | l+1,hl => by
    obtain ⟨a,b⟩ := dz_mem hz h l (by omega)
    rw [show T-l = T-(l+1)+1 by omega] at b
    rw [Function.iterate_succ_apply']
    exact ⟨Dz_mem_Xs a (mem_Bs_iff.1 b.1),b.2⟩

/-- For a word V of large length n and mass at least δ/n, some row and one of its derivatives both
have V near the origin, with W near the origin at every level. -/
theorem sample (e : ErgLaw μ) (f : Palm μ = μ) (hW : μ (Cyl W) ≠ 0) {δ : ℝ} (d0 : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∀ V : List Bool, V.length = n → δ/n ≤ μ.real (Cyl V) →
      ∃ z d, 1 ≤ d ∧ (∀ l ≤ d, Dz^[l] z ∈ Xs) ∧
        (∀ l < d, Dz^[l] z ∈ Bs ∧ Near W (n/3:ℕ) (Dz^[l] z)) ∧
        z ∈ Vis V n ∧ Dz^[d] z ∈ Vis V n := by
  have h := e.mem_MX
  have := e.prob
  set β := μ.real Bs
  have b0 : 0 < β := by
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
    exact ENNReal.toReal_ne_zero.2 ⟨MX.Bs_pos h,measure_ne_top _ _⟩
  have b1 : β ≤ 1 := measureReal_le_one
  obtain ⟨T,hT⟩ := exists_nat_gt (96/δ)
  have T0 : (0:ℝ) < T+1 := by positivity
  have hT : 96 < (T+1)*δ := by rw [div_lt_iff₀ d0] at hT; nlinarith
  set c := β^T
  have c0 : 0 < c := by positivity
  have mx := fun i : ℕ => mix h e.erg (measurableSet_Aset i) (show 0 < c*δ/48 by positivity)
  choose η η0 hη using mx
  obtain ⟨θ,θ0,hθ⟩ : ∃ θ > 0, ∀ i ∈ Finset.range (T+1), θ ≤ η i := by
    refine ⟨(Finset.range (T+1)).inf' ⟨0,by simp⟩ η,?_,fun i hi => Finset.inf'_le _ hi⟩
    exact (Finset.lt_inf'_iff _).2 fun i _ => η0 i
  have nr := ((near_full e hW).comp (Nat.tendsto_div_const_atTop (n := 3) (by norm_num))).eventually_lt_const
    (show 0 < c/(T+1)^2 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (nr.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (24/θ) |>.and (eventually_ge_atTop 60)))
  refine ⟨N,fun n hn V vn mass => ?_⟩
  obtain ⟨near,big,n60⟩ := hN n hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e24 : (n:ℝ)/24 ≤ ((n/12:ℕ):ℝ) := by
    have : n ≤ 24*(n/12) := by omega
    have : (n:ℝ) ≤ 24*((n/12:ℕ):ℝ) := by exact_mod_cast this
    linarith
  have vm := vis_mass h vn (by omega)
  have v0 : 0 ≤ μ.real (Cyl V) := measureReal_nonneg
  have G1 : δ/24 ≤ μ.real (Vis V n) := by
    rw [← vm]
    calc δ/24 = n/24*(δ/n) := by field_simp
      _ ≤ _ := by gcongr
  have small : μ.real (Cyl V) ≤ θ := by
    have a : (n:ℝ)/24*μ.real (Cyl V) ≤ 1 :=
      (mul_le_mul_of_nonneg_right e24 v0).trans (vm.trans_le measureReal_le_one)
    have b : 24 ≤ θ*n := by rwa [div_le_iff₀' θ0] at big
    by_contra q
    have q := not_le.1 q
    nlinarith
  set G := Vis V n
  have mG : MeasurableSet G := meas_Vis
  set H := {y | Near W (n/3:ℕ) y}
  have mH : MeasurableSet H := meas_Near _
  set Q := Aset T ∩ Xs ∩ ⋂ l ∈ Finset.range (T+1), Dz^[l] ⁻¹' H
  have mI : ∀ l, Measurable (Dz^[l]) := fun l => measurable_Dz.iterate l
  have mQ : MeasurableSet Q := ((measurableSet_Aset T).inter measurableSet_Xs).inter
    (.biInter (Finset.range (T+1)).countable_toSet fun l _ => mI l mH)
  by_contra! none
  have dis : PairwiseDisjoint (Finset.range (T+1) : Set ℕ) fun j => Q ∩ Dz^[j] ⁻¹' G := by
    have key : ∀ i j : ℕ, i < j → j ≤ T → ∀ z ∈ Q, Dz^[i] z ∈ G → Dz^[j] z ∉ G := by
      intro i j ij jT z hz a b
      have q := dz_mem hz.1.2 hz.1.1
      have it : ∀ l, Dz^[l] (Dz^[i] z) = Dz^[l+i] z := fun l => (Function.iterate_add_apply _ _ _ _).symm
      refine none (Dz^[i] z) (j-i) (by omega) (fun l hl => ?_) (fun l hl => ?_) a ?_
      · rw [it]; exact (q _ (by omega)).1
      · rw [it]
        have r := (q (l+i) (by omega)).2
        rw [show T-(l+i) = T-(l+i)-1+1 by omega] at r
        exact ⟨r.1,mem_iInter₂.1 hz.2 (l+i) (Finset.mem_range.2 (by omega))⟩
      · rw [it,Nat.sub_add_cancel ij.le]; exact b
    intro i hi j hj ne
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    refine Set.disjoint_left.2 fun z a b => ?_
    rcases lt_or_gt_of_ne ne with l | l
    · exact key i j l (by omega) z a.1 a.2 b.2
    · exact key j i l (by omega) z a.1 b.2 a.2
  have up : ∑ j ∈ Finset.range (T+1), μ.real (Q ∩ Dz^[j] ⁻¹' G) ≤ c := by
    rw [← measureReal_biUnion_finset dis fun j _ => mQ.inter (mI j mG),show c = μ.real (Aset T) from (level h f T).symm]
    exact measureReal_mono (iUnion₂_subset fun j _ => fun z hz => hz.1.1.1)
  have pw : ∀ j ≤ T, c ≤ β^j ∧ β^j ≤ 1 := fun j hj =>
    ⟨pow_le_pow_of_le_one b0.le b1 hj,pow_le_one₀ b0.le b1⟩
  have bad : μ.real (Aset T \ Q) ≤ c/(T+1) := by
    have s : Aset T \ Q ⊆ (⋃ l ∈ Finset.range (T+1), Aset T ∩ Dz^[l] ⁻¹' Hᶜ) ∪ Xsᶜ := by
      intro z hz
      by_contra q
      simp only [mem_union,mem_iUnion,not_or,not_exists] at q
      refine hz.2 ⟨⟨hz.1,not_not.1 q.2⟩,mem_iInter₂.2 fun l hl => ?_⟩
      by_contra r
      exact q.1 l hl ⟨hz.1,r⟩
    have x0 : μ.real Xsᶜ = 0 := by rw [measureReal_def,h.2.2]; rfl
    refine (measureReal_mono s).trans ((measureReal_union_le _ _).trans ?_)
    rw [x0,add_zero]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have each : ∀ l ∈ Finset.range (T+1), μ.real (Aset T ∩ Dz^[l] ⁻¹' Hᶜ) ≤ c/(T+1)^2 := by
      intro l hl
      have lT : l ≤ T := by have := Finset.mem_range.1 hl; omega
      have q := lvl h f mH.compl (T-l) l
      rw [show l+(T-l) = T by omega] at q
      rw [q]
      refine le_trans ?_ near.le
      calc _ ≤ 1*μ.real (Aset (T-l) ∩ Hᶜ) := by gcongr; exact (pw l lT).2
        _ ≤ _ := by rw [one_mul]; exact measureReal_mono inter_subset_right
    refine (Finset.sum_le_sum each).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; field_simp
  have low : ∀ j ∈ Finset.range (T+1), c*δ/48-c/(T+1) ≤ μ.real (Q ∩ Dz^[j] ⁻¹' G) := by
    intro j hj
    have jT : j ≤ T := by have := Finset.mem_range.1 hj; omega
    have q := lvl h f mG (T-j) j
    rw [show j+(T-j) = T by omega] at q
    have r := hη (T-j) G mG (((vis_step h vn).trans small).trans (hθ _ (Finset.mem_range.2 (by omega))))
    rw [level h f,inter_comm] at r
    have s : Aset T ∩ Dz^[j] ⁻¹' G ⊆ (Q ∩ Dz^[j] ⁻¹' G) ∪ (Aset T \ Q) := fun z hz => by
      by_cases k : z ∈ Q
      · exact .inl ⟨k,hz.2⟩
      · exact .inr ⟨hz.1,k⟩
    have t := (measureReal_mono (μ := μ) s).trans (measureReal_union_le _ _)
    rw [q] at t
    have p1 : β^j*β^(T-j) = c := by rw [← pow_add,show j+(T-j) = T by omega]
    have p2 := pw j jT
    have p3 : 0 < β^j := by positivity
    have w1 : β^j*(μ.real G*β^(T-j)) ≤ β^j*(μ.real (Aset (T-j) ∩ G)+c*δ/48) := by gcongr
    have w2 : β^j*(μ.real G*β^(T-j)) = c*μ.real G := by rw [← p1]; ring
    have w3 : β^j*(c*δ/48) ≤ c*δ/48 := mul_le_of_le_one_left (by positivity) p2.2
    have w4 : c*(δ/24) ≤ c*μ.real G := by gcongr
    rw [mul_add] at w1
    linarith
  have tot := (Finset.sum_le_sum low).trans up
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at tot
  push_cast at tot
  have : ((T:ℝ)+1)*(c*δ/48-c/(T+1)) = c*((T+1)*δ/48-1) := by field_simp
  rw [this] at tot
  nlinarith

/-- A word of positive mass occurs arbitrarily late in K. -/
lemma often (e : ErgLaw μ) (vn : V.length = n) (p : μ.real (Cyl V) ≠ 0) (S : ℕ) :
    ∃ x ≥ S, seg x (x+n) = V := by
  obtain ⟨y,hy,hV⟩ : ∃ y ∈ FC.Yh, y ∈ Cyl V := by
    by_contra! c
    exact p (by rw [measureReal_def,measure_mono_null (t := FC.Yhᶜ) (fun y a b => c y b a) e.carried]; rfl)
  obtain ⟨s,hs⟩ := (mem_Yh_iff.1 hy) (-(S:ℤ)) (S+n)
  have hV : wd y 0 V.length = V := hV
  rw [length_wd,wd_add,neg_add_cancel,← vn,hV,← seg_append (show s ≤ s+S by omega) (by omega)] at hs
  refine ⟨s+S,by omega,?_⟩
  have := (List.append_inj hs (by rw [length_seg,length_wd]; omega)).2
  rw [show s+S+n = s+(S+V.length) by omega,this]

/-- **The claim.** μ is an ergodic law on the hull with Dμ = μ, W has positive mass, and past M its
exchange does not occur in K. For large n, all occurrences past M of a word V of length n and mass at
least δ/n have the same entire starting column, and there are arbitrarily late occurrences. -/
theorem claim (e : ErgLaw μ) (f : Palm μ = μ) (hW : μ (Cyl W) ≠ 0)
    (late : ∀ a ≥ M, seg a (a+W.length) ≠ DZ.cw W) {δ : ℝ} (d0 : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∀ V : List Bool, V.length = n → δ/n ≤ μ.real (Cyl V) →
      (∀ x y, M ≤ x → M ≤ y → seg x (x+n) = V → seg y (y+n) = V → ∀ r, phs r x = phs r y) ∧
      ∀ S, ∃ x ≥ S, seg x (x+n) = V := by
  obtain ⟨N,hN⟩ := sample e f hW d0
  refine ⟨max N 60,fun n hn V vn mass => ⟨fun x y hx hy ex' ey r => ?_,often e vn ?_⟩⟩
  · obtain ⟨z,d,d1,hz,h,a,b⟩ := hN n (by omega) V vn mass
    obtain ⟨s,hs,es⟩ := mem_iUnion₂.1 a
    obtain ⟨t,ht,et⟩ := mem_iUnion₂.1 b
    exact two_copies late hz (by omega) d1 vn h (Finset.mem_range.1 hs) (Finset.mem_range.1 ht) es et
      r x y hx hy ex' ey
  · have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact ((div_pos d0 this).trans_le mass).ne'

#print axioms claim
#print axioms condition
