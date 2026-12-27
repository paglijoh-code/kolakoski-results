import BhPart
import BhWin

/-! balanced-hull, Theorem 2: selectors with long memory. -/
namespace Kol.Bh
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub)

variable {H A A' : Sh BX} {c : ℕ → Sh BX} {ω : ℕ → Bool} {y z u v : ℤ → Bool} {j l : ℕ} {d : ℝ}

/-- R_j: the least radius of a window that decides the letters of the step from member j. -/
noncomputable def rad (c : ℕ → Sh BX) (j : ℕ) : ℕ := sInf {r | Det (c j) (c (j+1)) r}

lemma Det.up {r s : ℕ} (h : Det A A' r) (q : r ≤ s) : Det A A' s := fun y hy z hz e =>
  h y hy z hz (Bl_iff.2 fun k a b => Bl_iff.1 e k (by omega) (by omega))

lemma rad_det (C : Chain H c) (j : ℕ) : Det (c j) (c (j+1)) (rad c j) := by
  obtain ⟨r,hr⟩ := exists_det (C.step j) (C.min _)
  exact Nat.sInf_mem (s := {r | Det (c j) (c (j+1)) r}) ⟨r,hr r le_rfl⟩

/-- At a free step the radius is 0. -/
lemma rad_free (C : Chain H c) (h : DZ.Sym (c (j+1)).1) : rad c j = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl fun y hy z hz _ e =>
    ⟨fun _ => lift_both h (by rwa [C.step]) e,fun _ => lift_both h (by rwa [C.step]) e⟩)

/-- λ_j(l): the least number of descendants after j steps of a word of length l, over all
histories of points of the first member. -/
noncomputable def lam (c : ℕ → Sh BX) (j l : ℕ) : ℕ :=
  sInf {n | ∃ y ∈ (c 0).1, ∃ ω, ∃ k : ℤ, (n : ℤ) = pos' c ω y j (k+l)-pos' c ω y j k}

lemma lam_mem (C : Chain H c) (j l : ℕ) :
    ∃ y ∈ (c 0).1, ∃ ω, ∃ k : ℤ, (lam c j l : ℤ) = pos' c ω y j (k+l)-pos' c ω y j k := by
  obtain ⟨y,hy⟩ := (C.min 0).ne
  refine Nat.sInf_mem (s := {n : ℕ | ∃ y ∈ (c 0).1, ∃ ω, ∃ k : ℤ,
    (n : ℤ) = pos' c ω y j (k+l)-pos' c ω y j k})
    ⟨(pos' c (fun _ => true) y j (0+l)-pos' c (fun _ => true) y j 0).toNat,y,hy,_,0,
      Int.toNat_of_nonneg ?_⟩
  exact sub_nonneg.2 ((pos_mono C hy j).monotone (by omega))

lemma lam_le (C : Chain H c) (hy : y ∈ (c 0).1) (k : ℤ) :
    (lam c j l : ℤ) ≤ pos' c ω y j (k+l)-pos' c ω y j k := by
  have q : 0 ≤ pos' c ω y j (k+l)-pos' c ω y j k :=
    sub_nonneg.2 ((pos_mono C hy j).monotone (by omega))
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le q
  rw [hn]
  exact_mod_cast Nat.sInf_le (show n ∈ {n : ℕ | ∃ y ∈ (c 0).1, ∃ ω, ∃ k : ℤ,
    (n : ℤ) = pos' c ω y j (k+l)-pos' c ω y j k} from ⟨y,hy,ω,k,hn.symm⟩)

lemma mono_ge {f : ℤ → ℤ} (h : StrictMono f) (k : ℤ) (n : ℕ) : (n : ℤ) ≤ f (k+n)-f k := by
  induction n with
  | zero => simp
  | succ n ih => have := h (show k+(n : ℤ) < k+(n+1 : ℕ) by omega); push_cast at this ⊢; omega

lemma le_lam (C : Chain H c) (j l : ℕ) : l ≤ lam c j l := by
  obtain ⟨y,hy,ω,k,e⟩ := lam_mem C j l
  have := mono_ge (pos_mono (ω := ω) C hy j) k l
  omega

lemma lam_mono (C : Chain H c) (j : ℕ) {l m : ℕ} (h : l ≤ m) : lam c j l ≤ lam c j m := by
  obtain ⟨y,hy,ω,k,e⟩ := lam_mem C j m
  have a := lam_le (ω := ω) (j := j) (l := l) C hy k
  have := (pos_mono (ω := ω) C hy j).monotone (show k+(l : ℤ) ≤ k+m by omega)
  omega

/-- A window of radius l decides the letters of the steps before J if the radii stay below λ. -/
lemma letters (C : Chain H c) (hu : u ∈ (c 0).1) (hv : v ∈ (c 0).1) {J : ℕ}
    (r : ∀ i < J, rad c i ≤ lam c i l) (q : Bl l u = Bl l v) :
    ∀ j < J, ∀ ω e, hist c ω u j ∈ Al (c (j+1)) e ↔ hist c ω v j ∈ Al (c (j+1)) e := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj ω e
    have g := (agree (a := -l) (b := l+1) (ω := ω) C hu hv (by omega) (by omega)
      (fun k a b => Bl_iff.1 q k a (by omega)) j
      fun i hi => ch_congr (ih i hi (by omega) ω) _).2
    refine rad_det C j _ (hist_mem C hu j) _ (hist_mem C hv j) (Bl_iff.2 fun k a b => g k ?_ ?_) e
    · have t := lam_le (ω := ω) (j := j) (l := l) C hu (-l)
      rw [neg_add_cancel,pos_zero] at t
      have := r j hj; omega
    · have t := lam_le (ω := ω) (j := j) (l := l) C hu 1
      have o := pos_mono (ω := ω) C hu j (show (0 : ℤ) < 1 by omega)
      rw [pos_zero] at o
      rw [add_comm (1 : ℤ)] at t
      have := r j hj; omega

/-- **Theorem 2(a).** -/
theorem two_a (h : Bal H) (C : Chain H c) (l J : ℕ) : ∃ j ≥ J, lam c j l < rad c j := by
  by_contra! no
  let m := max l ((Finset.range J).sup (rad c))
  have r (j : ℕ) : rad c j ≤ lam c j m := by
    rcases Nat.lt_or_ge j J with q | q
    · exact ((Finset.le_sup (f := rad c) (Finset.mem_range.2 q)).trans (le_max_right _ _)).trans
        (le_lam C j m)
    · exact (no j q).trans (lam_mono C j (le_max_left _ _))
  refine no_window h C m fun n y hy z hz e => ?_
  have e := win_eq.1 e
  have := same (a := -m) (b := m+1) C hy hz (by omega) (by omega)
    (fun k a b => Bl_iff.1 e k a (by omega))
    (fun ω j => letters C hy hz (J := j+1) (fun i _ => r i) e j (by omega) ω) n 0 (fun _ => true) 0
    (show -(m : ℤ) ≤ 0 by omega) (show (0 : ℤ) < m+1 by omega)
  rwa [zsh_zero,zsh_zero] at this

lemma rs_sum {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (a : ℤ) (n : ℕ) :
    rs x (a+n) = rs x a+∑ i ∈ Finset.range n, (val (Dz x (a+i)) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih,← rs_succ_eq hx h0]
    push_cast; rw [add_assoc]

/-- Long words of H have letter sums of at least (p/q)·length, for p/q below 3/2. -/
lemma long_sum (h : Bal H) {p q : ℕ} (hq : 2*p < 3*q) : ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ H.1,
    (p : ℤ)*n ≤ q*∑ i ∈ Finset.range n, (val (y i) : ℤ) := by
  have cv : Continuous fun y : ℤ → Bool => (q : ℤ)*val (y 0)-p :=
    (continuous_of_discreteTopology (f := fun b : Bool => (q : ℤ)*val b-p)).comp (continuous_apply 0)
  obtain ⟨N,hN⟩ := late_sums (Y := H) cv fun μ hμ => by
    have := hμ.1
    have b : 1+μ.real {x | x 0 = true} = 3/2 := h.mean μ hμ
    have e (y : ℤ → Bool) : (((q : ℤ)*val (y 0)-p : ℤ) : ℝ) =
        ((q : ℝ)-p)+q*({x : ℤ → Bool | x 0 = true}.indicator (1 : (ℤ → Bool) → ℝ) y) := by
      cases t : y 0
      · simp [indicator,t,val]
      · simp [indicator,t,val]; ring
    simp only [e]
    have i : ∫ x, (((q : ℝ)-p)+q*({x : ℤ → Bool | x 0 = true}.indicator (1 : (ℤ → Bool) → ℝ) x)) ∂μ =
        ∫ _x, ((q : ℝ)-p) ∂μ+
          ∫ x, q*({x : ℤ → Bool | x 0 = true}.indicator (1 : (ℤ → Bool) → ℝ) x) ∂μ :=
      integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator
        measurableSet_TwA).const_mul _)
    have i2 : ∫ x, {x : ℤ → Bool | x 0 = true}.indicator (1 : (ℤ → Bool) → ℝ) x ∂μ = μ.real TwA :=
      integral_indicator_one measurableSet_TwA
    rw [i,integral_const_mul,i2]
    have k : μ.real TwA = 1/2 := by change 1+μ.real TwA = 3/2 at b; linarith
    have : (2 : ℝ)*p < 3*q := by exact_mod_cast hq
    simp only [integral_const,probReal_univ,one_smul,k]
    linarith
  refine ⟨N,fun n hn y hy => ?_⟩
  have := hN n hn y hy
  simp only [zsh_one_iterate,zsh_apply,zero_add,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at this
  linarith

/-- λ_j(l) grows at least like (p/q)^j. -/
lemma lam_grow (h : Bal H) (C : Chain H c) {p q : ℕ} (q0 : 0 < q) (hq : 2*p < 3*q) :
    ∃ l, ∀ j, ((p : ℝ)/q)^j ≤ lam c j l := by
  obtain ⟨N,hN⟩ := long_sum h hq
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  let l := max N 1
  refine ⟨l,fun j => ?_⟩
  obtain ⟨y,hy,ω,k,e⟩ := lam_mem C j l
  have g : ∀ j, ((p : ℝ)/q)^j ≤ ((pos' c ω y j (k+l)-pos' c ω y j k : ℤ) : ℝ) := by
    intro j
    induction j with
    | zero =>
      change _ ≤ ((k+l-k : ℤ) : ℝ)
      rw [pow_zero,add_sub_cancel_left]
      exact_mod_cast (le_max_right N 1)
    | succ j ih =>
      have ge := mono_ge (pos_mono (ω := ω) C hy j) k l
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg l).trans ge)
      rw [hn] at ih ge
      have hX := mem_X (hist_mem (ω := ω) C hy j)
      obtain ⟨T,I,-⟩ := lf_ok hX (ch (c (j+1)) (ω j) (hist c ω y j))
      have s := rs_sum T I (pos' c ω y j k) n
      rw [show pos' c ω y j k+n = pos' c ω y j (k+l) by omega,Dz_lf hX] at s
      have w := hN n (by have := le_max_left N 1; omega) (zsh (pos' c ω y j k) (hist c ω y j))
        ((OM.inv_all H.2.inv _ _).2 (C.sub j (hist_mem C hy j)))
      simp only [zsh_apply] at w
      have t : pos' c ω y (j+1) (k+l)-pos' c ω y (j+1) k =
          ∑ i ∈ Finset.range n, (val (hist c ω y j (i+pos' c ω y j k)) : ℤ) := by
        change rs _ (pos' c ω y j (k+l))-rs _ (pos' c ω y j k) = _
        rw [show hist c ω y (j+1) =
          lf (ch (c (j+1)) (ω j) (hist c ω y j)) (hist c ω y j) from rfl,s,add_sub_cancel_left]
        exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
      rw [t,pow_succ]
      have w' : (p : ℝ)*n ≤ q*((∑ i ∈ Finset.range n,
        (val (hist c ω y j (i+pos' c ω y j k)) : ℤ) : ℤ) : ℝ) := by exact_mod_cast w
      have ih : ((p : ℝ)/q)^j ≤ n := by exact_mod_cast ih
      calc ((p : ℝ)/q)^j*(p/q) ≤ n*(p/q) := by gcongr
        _ = p*n/q := by ring
        _ ≤ _ := by rw [div_le_iff₀ q0']; linarith
  have := g j
  rw [← e] at this
  exact_mod_cast this

/-- **Theorem 2(b).** -/
theorem two_b (h : Bal H) (C : Chain H c) (d0 : 0 < d) (d1 : d < 3/2) (M : ℝ) (J : ℕ) :
    ∃ j ≥ J, M*d^j < rad c j := by
  obtain ⟨r,r1,r2⟩ := exists_rat_btwn (max_lt d1 (show (1 : ℝ) < 3/2 by norm_num))
  have r0 : (1 : ℝ) < r := (le_max_right _ _).trans_lt r1
  have rd : d < r := (le_max_left _ _).trans_lt r1
  have rn : 0 ≤ r := by exact_mod_cast (zero_le_one.trans r0.le)
  obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 rn)
  have q0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have re : (r : ℝ) = p/r.den := by
    rw [Rat.cast_def,hp]; push_cast; rfl
  have hq : 2*p < 3*r.den := by
    rw [re,div_lt_iff₀ q0] at r2
    have : (2 : ℝ)*p < 3*r.den := by linarith
    exact_mod_cast this
  obtain ⟨l,hl⟩ := lam_grow h C r.den_pos hq
  have t := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div d0).2 rd)).eventually_gt_atTop M
  obtain ⟨K,hK⟩ := eventually_atTop.1 t
  obtain ⟨j,hj,g⟩ := two_a h C l (max J K)
  refine ⟨j,(le_max_left _ _).trans hj,?_⟩
  have a := hK j ((le_max_right _ _).trans hj)
  rw [div_pow,lt_div_iff₀ (by positivity)] at a
  have b := hl j
  rw [← re] at b
  exact a.trans_le (b.trans (by exact_mod_cast g.le))

/-- The series of (1 + R_j)·d^{-j} diverges. -/
theorem two_b_sum (h : Bal H) (C : Chain H c) (d0 : 0 < d) (d1 : d < 3/2) :
    ¬ Summable fun j => (1+(rad c j : ℝ))/d^j := by
  intro s
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (s.tendsto_atTop_zero.eventually_lt_const one_pos)
  obtain ⟨j,hj,g⟩ := two_b h C d0 d1 1 J
  have := hJ j hj
  rw [div_lt_one (by positivity)] at this
  linarith

/-- limsup R_j^{1/j} ≥ 3/2. -/
theorem two_b_root (h : Bal H) (C : Chain H c) (d1 : d < 3/2) (J : ℕ) :
    ∃ j ≥ J, d < (rad c j : ℝ)^((1 : ℝ)/j) := by
  have m0 : (0 : ℝ) < max d 1 := lt_max_of_lt_right one_pos
  obtain ⟨j,hj,g⟩ := two_b h C m0 (max_lt d1 (by norm_num)) 1 (max J 1)
  have j0 : j ≠ 0 := by have := (le_max_right J 1).trans hj; omega
  refine ⟨j,(le_max_left _ _).trans hj,(le_max_left d 1).trans_lt ?_⟩
  rw [one_mul] at g
  have := Real.rpow_lt_rpow (by positivity) g (show (0 : ℝ) < 1/j by positivity)
  rw [one_div,Real.pow_rpow_inv_natCast m0.le j0] at this
  rwa [one_div]

lemma cyl_open {U : Set (ℤ → Bool)} (hU : IsOpen U) (hy : y ∈ U) :
    ∃ r, ∀ z, win r z = win r y → z ∈ U := by
  obtain ⟨I,s,hs,q⟩ := isOpen_pi_iff.1 hU y hy
  refine ⟨I.sup Int.natAbs,fun z hz => q fun i hi => ?_⟩
  have b : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
  rw [Bl_iff.1 (win_eq.1 hz) i (by omega) (by omega)]
  exact (hs i hi).2

/-- **Theorem 2(c)**, first part: in every nonempty open part of the first member there are two
points with the same wishes ω and different letters at a locked step. -/
theorem two_c (h : Bal H) (C : Chain H c) {U : Set (ℤ → Bool)} (hU : IsOpen U)
    (ne : (U ∩ (c 0).1).Nonempty) : ∃ u ∈ U ∩ (c 0).1, ∃ v ∈ U ∩ (c 0).1, ∃ ω j,
      ¬ DZ.Sym (c (j+1)).1 ∧ ch (c (j+1)) (ω j) (hist c ω u j) ≠
        ch (c (j+1)) (ω j) (hist c ω v j) := by
  by_contra! no
  obtain ⟨w,wU,wc⟩ := ne
  obtain ⟨r,hr⟩ := cyl_open hU wU
  obtain ⟨N,hN⟩ := Ll.syndetic (C.min 0) r
  refine no_window h C (N+r) fun n y hy z hz e => ?_
  have e := Bl_iff.1 (win_eq.1 e)
  obtain ⟨a,a1,a2,ha⟩ := hN w wc y hy
  have ha' : win r (zsh a z) = win r w := by
    rw [← ha]
    exact win_eq.2 (Bl_iff.2 fun k k1 k2 => by
      rw [zsh_apply,zsh_apply]; exact (e _ (by push_cast; omega) (by push_cast; omega)).symm)
  have mem {x : ℤ → Bool} (hx : x ∈ (c 0).1) : zsh a x ∈ (c 0).1 := (OM.inv_all (c 0).2.inv _ _).2 hx
  have := same (a := min (-a) 0) (b := max (-a) 0+1) C (mem hy) (mem hz) (by omega) (by omega)
    (fun k k1 k2 => by
      rw [zsh_apply,zsh_apply]; exact e _ (by push_cast; omega) (by push_cast; omega))
    (fun ω j t => by
      by_cases s : DZ.Sym (c (j+1)).1
      · exact ⟨fun _ => lift_both s (by rw [C.step]; exact hist_mem C (mem hz) j) t,
          fun _ => lift_both s (by rw [C.step]; exact hist_mem C (mem hy) j) t⟩
      · rw [al_locked (C.step j) (C.min _) s (hist_mem C (mem hy) j) (ω j),
          al_locked (C.step j) (C.min _) s (hist_mem C (mem hz) j) (ω j),
          no _ ⟨hr _ ha,mem hy⟩ _ ⟨hr _ ha',mem hz⟩ ω j s])
    n 0 (fun _ => true) (-a) (show min (-a) 0 ≤ -a by omega) (show -a < max (-a) 0+1 by omega)
  change F c n 0 (zsh (-a) (zsh a y)) = F c n 0 (zsh (-a) (zsh a z)) at this
  rwa [zsh_zsh,zsh_zsh,neg_add_cancel,zsh_zero,zsh_zero] at this

/-- κ: the letters of all steps, for a chain with locked steps only. -/
noncomputable def kap (c : ℕ → Sh BX) (y : ℤ → Bool) : ℕ → Bool := fun j =>
  ch (c (j+1)) false (hist c (fun _ => false) y j)

lemma ch_locked (s : T A' = A) (hm : MinSub A'.1) (hs : ¬ DZ.Sym A'.1) (hz : z ∈ A.1) (b b' : Bool) :
    ch A' b z = ch A' b' z :=
  (al_locked s hm hs hz b' _).1 (ch_mem s hz b)

/-- With locked steps only, the history does not depend on the wishes. -/
lemma hist_locked (C : Chain H c) (L : ∀ j, ¬ DZ.Sym (c (j+1)).1) (hy : y ∈ (c 0).1) :
    ∀ j, hist c ω y j = hist c (fun _ => false) y j
  | 0 => rfl
  | j+1 => by
    change lf (ch _ (ω j) (hist c ω y j)) (hist c ω y j) = lf (ch _ false _) _
    rw [hist_locked C L hy j,
      ch_locked (C.step j) (C.min _) (L j) (hist_mem C hy j) (ω j) false]

lemma kap_cont (C : Chain H c) : ContinuousOn (kap c) (c 0).1 := by
  refine continuousOn_pi.2 fun j y hy => ?_
  let l := (Finset.range (j+1)).sup (rad c)
  have r (i : ℕ) (hi : i < j+1) : rad c i ≤ lam c i l :=
    (Finset.le_sup (f := rad c) (Finset.mem_range.2 hi)).trans (le_lam C i l)
  refine (tendsto_const_nhds (x := kap c y j)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((isClopen_win (win l y)).isOpen.mem_nhds rfl)] with z hz e
  have e : win l z = win l y := e
  exact ch_congr (letters C hy hz r (win_eq.1 e.symm) j (by omega) fun _ => false) _

/-- **Theorem 2(c)**, second part: no isolated point. -/
theorem two_c_perfect (h : Bal H) (C : Chain H c) (L : ∀ j, ¬ DZ.Sym (c (j+1)).1)
    {U : Set (ℤ → Bool)} (hU : IsOpen U) : Preperfect (kap c '' (U ∩ (c 0).1)) := by
  rintro _ ⟨y,⟨yU,yc⟩,rfl⟩
  refine accPt_iff_nhds.2 fun V hV => ?_
  obtain ⟨V',sub,oV,yV⟩ := mem_nhds_iff.1 hV
  obtain ⟨W,oW,eW⟩ := continuousOn_iff'.1 (kap_cont C) V' oV
  have yW : y ∈ W := (eW.subset ⟨yV,yc⟩).1
  obtain ⟨u,hu,v,hv,ω,j,-,ne⟩ := two_c h C (hU.inter oW) ⟨y,⟨yU,yW⟩,yc⟩
  have k {x : ℤ → Bool} (hx : x ∈ (c 0).1) : ch (c (j+1)) (ω j) (hist c ω x j) = kap c x j := by
    rw [hist_locked C L hx]
    exact ch_locked (C.step j) (C.min _) (L j) (hist_mem C hx j) _ _
  rw [k hu.2,k hv.2] at ne
  have m {x : ℤ → Bool} (hx : x ∈ U ∩ W ∩ (c 0).1) : kap c x ∈ V ∩ kap c '' (U ∩ (c 0).1) :=
    ⟨sub (eW.symm.subset ⟨hx.1.2,hx.2⟩).1,mem_image_of_mem _ ⟨hx.1.1,hx.2⟩⟩
  by_cases q : kap c u = kap c y
  · exact ⟨_,m hv,fun s => ne (by rw [q,s])⟩
  · exact ⟨_,m hu,q⟩

/-- **Theorem 2(c)**, third part: uncountably many sequences on a clopen part. -/
theorem two_c_uncountable (h : Bal H) (C : Chain H c) (L : ∀ j, ¬ DZ.Sym (c (j+1)).1)
    {U : Set (ℤ → Bool)} (hU : IsOpen U) (cl : IsClosed (U ∩ (c 0).1))
    (ne : (U ∩ (c 0).1).Nonempty) : ¬ (kap c '' (U ∩ (c 0).1)).Countable := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → Bool)
  have p : Perfect (kap c '' (U ∩ (c 0).1)) :=
    ⟨(cl.isCompact.image_of_continuousOn ((kap_cont C).mono inter_subset_right)).isClosed,
      two_c_perfect h C L hU⟩
  obtain ⟨f,sub,-,inj⟩ := p.exists_nat_bool_injection (ne.image _)
  intro q
  have : (range f).Countable := q.mono sub
  rw [← image_univ] at this
  have := countable_univ_iff.1 (countable_of_injective_of_countable_image inj.injOn this)
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n,hn⟩ := hg fun k => !g k k
  have := congrFun hn n
  simp at this

end Kol.Bh
#print axioms Kol.Bh.two_a
#print axioms Kol.Bh.two_b_sum
#print axioms Kol.Bh.two_b_root
#print axioms Kol.Bh.two_c
#print axioms Kol.Bh.two_c_uncountable
