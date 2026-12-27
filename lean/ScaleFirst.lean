import ScaleCopies

/-! # Many later copies at the expansion scale: the first repeated word of each length -/
namespace Kol.Scale
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.EndsTest Filter Real Topology

variable {n x y i j : ℕ} {δ : ℝ}

/-- X₁(n): the least cut starting an n-word that has a later copy. -/
noncomputable def X1 (n : ℕ) : ℕ := sInf {x | ∃ y > x, seg y (y+n) = seg x (x+n)}
/-- X₂(n): the least cut whose n-word has an earlier copy. -/
noncomputable def X2 (n : ℕ) : ℕ := sInf {y | ∃ x < y, seg y (y+n) = seg x (x+n)}

/-- Both sets are nonempty. -/
theorem repeats (n : ℕ) : ∃ x y, x < y ∧ seg y (y+n) = seg x (x+n) := by
  have fin : {l : List Bool | l.length = n}.Finite := List.finite_length_eq _ _
  obtain ⟨x,-,y,-,ne,e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun x : ℕ => seg x (x+n)) (fun x _ => by
      change (seg x (x+n)).length = n
      rw [length_seg]; omega) fin
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · exact ⟨x,y,l,e.symm⟩
  · exact ⟨y,x,l,e⟩

/-- Some finite prefix of the parities at cut 3 has no later match. -/
def Sep : Prop := ∃ h, ∀ c > 3, phs h c ≠ phs h 3

/-- The exponent log 3/log(3/2). -/
noncomputable def ρ : ℝ := log 3/log (3/2)

lemma l32 : 0 < log (3/2) := log_pos (by norm_num)

lemma nn_low (j : ℕ) : (Kol.u j:ℝ)^δ*((Kol.u j : ℝ)/Kol.u (j-kk j)) < nn δ j+1 :=
  Nat.lt_floor_add_one _

lemma one_rp (h : 0 ≤ δ) (j : ℕ) : 1 ≤ (Kol.u j:ℝ)^δ := by
  rw [rp]; exact one_le_exp (mul_nonneg (lpos j) h)

lemma u_mono : Monotone Kol.u := fun _ _ h => Kol.Pairs.row_mono h

theorem small : ∃ δ > 0, ∀ᶠ j in atTop, ∀ n ≤ nn δ j, X1 n < Kol.u j ∧ (Sep → X2 n < Kol.u j) := by
  classical
  obtain ⟨δ,δ0,H⟩ := claim
  refine ⟨δ,δ0,?_⟩
  filter_upwards [H,log_u_top.eventually_gt_atTop 0] with j hj l0 n hn
  have less : (Kol.u j:ℝ)^(1-δ) < Kol.u j := by
    rw [rp]
    conv_rhs => rw [← exp_log (u_pos j)]
    exact exp_lt_exp.mpr (by nlinarith)
  have m1 : 1 ≤ mm δ j := Nat.le_floor (by exact_mod_cast one_rp δ0.le j)
  have n1 : 1 ≤ nn δ j := by
    refine Nat.le_floor ?_
    have : 1 ≤ (Kol.u j : ℝ)/Kol.u (j-kk j) := by
      rw [one_le_div (u_pos _)]
      exact_mod_cast u_mono (Nat.sub_le _ _)
    push_cast
    nlinarith [one_rp δ0.le j]
  have pick (Q : ℕ → Prop)
      (h : (((Finset.range (Kol.u j)).filter fun x => ¬ Q x).card : ℝ) ≤ (Kol.u j:ℝ)^(1-δ)) :
      ∃ x < Kol.u j, Q x := by
    by_contra! w
    rw [Finset.filter_true_of_mem fun x hx => w x (Finset.mem_range.mp hx),Finset.card_range] at h
    linarith
  have cut {x y : ℕ} (e : seg y (y+nn δ j) = seg x (x+nn δ j)) : seg y (y+n) = seg x (x+n) := by
    have := MR.seg_sub e le_rfl (show y+n ≤ y+nn δ j by omega)
    rwa [Nat.sub_self,Nat.zero_add] at this
  constructor
  · obtain ⟨x,l,C,c,f,-⟩ := pick _ (by convert hj.1)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    exact (Nat.sInf_le (show x ∈ {x | ∃ y > x, seg y (y+n) = seg x (x+n)} from
      ⟨y,(f y hy).2.1,cut (f y hy).2.2⟩)).trans_lt l
  · intro s
    obtain ⟨x,-,-,C,c,f,-⟩ := pick _ (by convert hj.2 s)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    have q := f y hy
    exact (Nat.sInf_le (show y ∈ {y | ∃ x < y, seg y (y+n) = seg x (x+n)} from
      ⟨x,q.2.1,cut q.2.2.1⟩)).trans_lt (by omega)

/-- The exponent 1/ρ+δ/2 reached by n_j. -/
noncomputable def σ (δ : ℝ) : ℝ := log (3/2)/log 3+δ/2

lemma sig_pos (h : 0 < δ) : 0 < σ δ := by
  have := l32; have := l3; unfold σ; positivity

lemma sig_lt (h : 0 < δ) : 1/σ δ < ρ := by
  have a := l32
  have b := l3
  rw [one_div,inv_lt_comm₀ (sig_pos h) (by unfold ρ; positivity),ρ,inv_div]
  unfold σ; linarith

/-- If n_j stays below X^(1/ρ+δ/2) then the rows grow at a rate below 3/2. -/
lemma slow (δ0 : 0 < δ) (H : ∀ᶠ j in atTop, (nn δ j:ℝ) < (Kol.u j:ℝ)^σ δ) :
    ∃ c < log (3/2), ∃ B, ∀ j : ℕ, log (Kol.u j) ≤ c*j+B := by
  have a := l32
  have b := l3
  set r := log (3/2)/log 3 with hr
  have r0 : 0 < r := by positivity
  set s := max 0 (r-δ/2) with hs
  have s0 : 0 ≤ s := le_max_left _ _
  have sr : s < r := max_lt r0 (by linarith)
  have sl : s*log 3 < log (3/2) := by
    have := mul_lt_mul_of_pos_right sr b
    rwa [hr,div_mul_cancel₀ _ b.ne'] at this
  obtain ⟨c,c1,c2⟩ := exists_between sl
  have c0 : 0 < c := (mul_nonneg s0 b.le).trans_lt c1
  have E := kk_top.eventually_ge_atTop (max 1 ((s*log 3+log 2)/(c-s*log 3)))
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (H.and E)
  refine ⟨c,c2,((J:ℝ)+1)*log 2,fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases w : j < J
    · have := log_u_le j
      have l := l2
      have : (j:ℝ) ≤ J := by exact_mod_cast w.le
      have := mul_nonneg c0.le (Nat.cast_nonneg (α := ℝ) j)
      nlinarith
    obtain ⟨h1,h2⟩ := hJ j (by omega)
    have k1 := (le_max_left _ _).trans h2
    have k2 := (le_max_right _ _).trans h2
    rw [div_le_iff₀ (by linarith)] at k2
    have k1 : 1 ≤ kk j := by exact_mod_cast k1
    have j0 : 0 < j := by
      by_contra! w
      rw [show j = 0 by omega] at k1
      exact absurd k1 (by unfold kk; decide +kernel)
    have step := ih (j-kk j) (by omega)
    have low := nn_low (δ := δ) j
    have big := one_rp (sig_pos δ0).le j
    set L := log (Kol.u j) with hL
    set M := log (Kol.u (j-kk j)) with hM
    have L0 : 0 ≤ L := lpos j
    have e1 : (Kol.u j:ℝ)^δ*((Kol.u j : ℝ)/Kol.u (j-kk j)) = exp (L*δ+L-M) := by
      rw [rp,exp_sub,exp_add,hL,hM,exp_log (u_pos j),exp_log (u_pos _)]; ring
    have e2 : (Kol.u j:ℝ)^σ δ*2 = exp (L*σ δ+log 2) := by
      rw [rp,exp_add,exp_log (by norm_num)]
    have lt : exp (L*δ+L-M) < exp (L*σ δ+log 2) := by rw [← e1,← e2]; linarith
    have lt := exp_lt_exp.mp lt
    have L3 := lt_kk j
    rw [← hL] at L3
    by_cases kj : kk j ≤ j
    · rw [Nat.cast_sub kj] at step
      have g1 : L-M ≤ s*L+log 2 := by
        have := mul_le_mul_of_nonneg_right (le_max_right 0 (r-δ/2)) L0
        unfold σ at lt
        rw [← hr] at lt
        rw [← hs] at this
        nlinarith
      have g2 := mul_le_mul_of_nonneg_left L3.le s0
      nlinarith
    · exfalso
      have a1 := kk_le j
      have a2 := log_u_le j
      have : (j:ℝ)+1 ≤ kk j := by exact_mod_cast (show j+1 ≤ kk j by omega)
      have : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
      have := l2
      nlinarith

lemma root (j : ℕ) : (Kol.u j:ℝ)^(1/(j:ℝ)) = exp (log (Kol.u j)/j) := by
  rw [rp]; congr 1; ring

/-- Infinitely often n_j ≥ X^(1/ρ+δ/2). -/
lemma often (δ0 : 0 < δ) (H : 3/2 ≤ limsup (fun j : ℕ => (Kol.u j:ℝ)^(1/(j:ℝ))) atTop) :
    ∃ᶠ j in atTop, (Kol.u j:ℝ)^σ δ ≤ nn δ j := by
  by_contra w
  rw [not_frequently] at w
  obtain ⟨c,cl,B,hB⟩ := slow δ0 (w.mono fun j h => not_le.mp h)
  obtain ⟨c',c1,c2⟩ := exists_between cl
  have up : ∀ᶠ j : ℕ in atTop, (Kol.u j:ℝ)^(1/(j:ℝ)) ≤ exp c' := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (B/(c'-c)),
      eventually_gt_atTop 0] with j h h0
    rw [root]
    apply exp_le_exp.mpr
    have h0 : (0:ℝ) < j := by exact_mod_cast h0
    rw [div_le_iff₀ (by linarith)] at h
    rw [div_le_iff₀ h0]
    have := hB j
    linarith
  have co : IsCoboundedUnder (· ≤ ·) atTop (fun j : ℕ => (Kol.u j:ℝ)^(1/(j:ℝ))) :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun j => rpow_nonneg (u_pos j).le _
  have := limsup_le_of_le co up
  have := exp_lt_exp.mpr c2
  rw [exp_log (by norm_num)] at this
  linarith

lemma back {N : ℝ} (δ0 : 0 < δ) (h : (Kol.u j:ℝ)^σ δ ≤ N) : (Kol.u j:ℝ) ≤ N^(1/σ δ) := by
  have p := sig_pos δ0
  have := rpow_le_rpow (rpow_nonneg (u_pos j).le _) h (by positivity : 0 ≤ 1/σ δ)
  rwa [← rpow_mul (u_pos j).le,mul_one_div_cancel p.ne',rpow_one] at this

/-- If limsup N_j^(1/j) ≥ 3/2 then X₁(n), and with a separating prefix also X₂(n), are at most
n^(ρ-ε) for arbitrarily large n. -/
theorem first_often (H : 3/2 ≤ limsup (fun j : ℕ => (Kol.u j:ℝ)^(1/(j:ℝ))) atTop) :
    ∃ ε > 0, ∃ᶠ n : ℕ in atTop, (X1 n:ℝ) ≤ (n:ℝ)^(ρ-ε) ∧ (Sep → (X2 n:ℝ) ≤ (n:ℝ)^(ρ-ε)) := by
  obtain ⟨δ,δ0,h⟩ := small
  refine ⟨ρ-1/σ δ,sub_pos.mpr (sig_lt δ0),?_⟩
  rw [frequently_atTop]
  intro N
  have big := (tendsto_exp_atTop.comp (log_u_top.atTop_mul_const (sig_pos δ0))).eventually_ge_atTop
    (N:ℝ)
  obtain ⟨j,f,g,b⟩ := ((often δ0 H).and_eventually (h.and big)).exists
  simp only [comp_apply] at b
  rw [← rp] at b
  have up := back δ0 f
  rw [sub_sub_cancel]
  refine ⟨nn δ j,by exact_mod_cast b.trans f,?_,fun s => ?_⟩
  · exact (Nat.cast_le.mpr (g _ le_rfl).1.le).trans up
  · exact (Nat.cast_le.mpr ((g _ le_rfl).2 s).le).trans up

/-- With a limiting growth rate at least 3/2 the lower bound for n_j holds at all large j. -/
lemma always {r : ℝ} (δ0 : 0 < δ) (r1 : 3/2 ≤ r)
    (H : Tendsto (fun j : ℕ => (Kol.u j:ℝ)^(1/(j:ℝ))) atTop (𝓝 r)) :
    ∀ᶠ j in atTop, (Kol.u j:ℝ)^σ δ ≤ nn δ j := by
  have a := l32
  have b := l3
  have rp0 : 0 < r := by linarith
  have lim : Tendsto (fun j : ℕ => log (Kol.u j)/j) atTop (𝓝 (log r)) := by
    refine ((continuousAt_log rp0.ne').tendsto.comp H).congr fun j => by simp only [comp_apply]; rw [root,log_exp]
  have lr : log (3/2) ≤ log r := log_le_log (by norm_num) r1
  set l := log (3/2) with hl
  set η := δ*l/(2*(δ+4)) with hη
  have η0 : 0 < η := by positivity
  have ηe : η*(2*(δ+4)) = δ*l := div_mul_cancel₀ _ (by positivity)
  have near := (Metric.tendsto_atTop.mp lim) η η0
  obtain ⟨J,hJ⟩ := near
  have bd (i : ℕ) (hi : J+1 ≤ i) : (log r-η)*i ≤ log (Kol.u i) ∧ log (Kol.u i) ≤ (log r+η)*i := by
    have i0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have := abs_lt.mp (by simpa [Real.dist_eq] using hJ i (by omega))
    constructor
    · rw [← le_div_iff₀ i0]; linarith
    · rw [← div_le_iff₀ i0]; linarith
  set D := ((J:ℝ)+2)*log 2 with hD
  have D0 : 0 ≤ D := by have := l2; positivity
  have ub (i : ℕ) : log (Kol.u i) ≤ (log r+η)*i+D := by
    by_cases w : J+1 ≤ i
    · have := (bd i w).2; linarith
    · have p := log_u_le i
      have q : (i:ℝ) ≤ J := by exact_mod_cast (show i ≤ J by omega)
      have := l2
      have : 0 ≤ (log r+η)*i := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      nlinarith
  filter_upwards [eventually_ge_atTop (J+1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((D+l+log 2)/(δ*l/4)),
    eventually_ge_atTop 1] with j j1 j2 j3
  rw [div_le_iff₀ (by positivity)] at j2
  have low := nn_low (δ := δ) j
  have big := one_rp (sig_pos δ0).le j
  have lo := (bd j j1).1
  have hi := ub (j-kk j)
  have L3 := lt_kk j
  have kj : kk j ≤ j := by
    by_contra! w
    have a1 := kk_le j
    have a2 := log_u_le j
    have : (j:ℝ)+1 ≤ kk j := by exact_mod_cast (show j+1 ≤ kk j by omega)
    have : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
    have := l2
    nlinarith
  rw [Nat.cast_sub kj] at hi
  set L := log (Kol.u j) with hL
  set M := log (Kol.u (j-kk j)) with hM
  have e1 : (Kol.u j:ℝ)^δ*((Kol.u j : ℝ)/Kol.u (j-kk j)) = exp (L*δ+L-M) := by
    rw [rp,exp_sub,exp_add,hL,hM,exp_log (u_pos j),exp_log (u_pos _)]; ring
  have e2 : (Kol.u j:ℝ)^σ δ*2 = exp (L*σ δ+log 2) := by
    rw [rp,exp_add,exp_log (by norm_num)]
  have le : L*σ δ+log 2 ≤ L*δ+L-M := by
    have k0 : (0:ℝ) ≤ kk j := Nat.cast_nonneg _
    have g1 : L-M ≥ log r*kk j-2*η*j-D := by nlinarith
    have g2 : l*kk j ≤ log r*kk j := mul_le_mul_of_nonneg_right lr k0
    have g3 : L*(l/log 3) ≤ l*kk j+l := by
      rw [mul_div_assoc',div_le_iff₀ b]
      nlinarith
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have g4 : (l-η)*j ≤ L := (mul_le_mul_of_nonneg_right (by linarith) j0).trans lo
    have g5 := mul_le_mul_of_nonneg_left g4 (show 0 ≤ δ/2 by linarith)
    have g6 : δ/2*((l-η)*j)-2*η*j = δ*l/4*j := by
      have : δ/2*((l-η)*j)-2*η*j = (δ*l/2-η*(2*(δ+4))/4)*j := by ring
      rw [this,ηe]; ring
    unfold σ
    rw [← hl]
    linarith
  have := exp_le_exp.mpr le
  rw [← e1,← e2] at this
  linarith

/-- If N_j^(1/j) has a limit at least 3/2 the same bounds hold for all large n. -/
theorem first_always {r : ℝ} (r1 : 3/2 ≤ r)
    (H : Tendsto (fun j : ℕ => (Kol.u j:ℝ)^(1/(j:ℝ))) atTop (𝓝 r)) :
    ∃ ε > 0, ∀ᶠ n : ℕ in atTop, (X1 n:ℝ) ≤ (n:ℝ)^(ρ-ε) ∧ (Sep → (X2 n:ℝ) ≤ (n:ℝ)^(ρ-ε)) := by
  classical
  obtain ⟨δ,δ0,h⟩ := small
  have gap := sub_pos.mpr (sig_lt δ0)
  have sp := sig_pos δ0
  refine ⟨(ρ-1/σ δ)/2,by linarith,?_⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h.and (always δ0 r1 H))
  have two := ((tendsto_rpow_atTop (show 0 < (ρ-1/σ δ)/2 by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2:ℝ)
  filter_upwards [two,tendsto_natCast_atTop_atTop.eventually_gt_atTop ((Kol.u J:ℝ)^σ δ),
    eventually_gt_atTop 0] with n t big n0
  simp only [comp_apply] at t
  have ex : ∃ j, (n:ℝ) ≤ (Kol.u j:ℝ)^σ δ := by
    have := (tendsto_exp_atTop.comp (log_u_top.atTop_mul_const sp)).eventually_ge_atTop (n:ℝ)
    obtain ⟨j,hj⟩ := this.exists
    exact ⟨j,by rw [rp]; exact hj⟩
  let j := Nat.find ex
  have f : (n:ℝ) ≤ (Kol.u j:ℝ)^σ δ := Nat.find_spec ex
  have Jj : J < j := by
    by_contra! w
    have : (Kol.u j:ℝ)^σ δ ≤ (Kol.u J:ℝ)^σ δ :=
      rpow_le_rpow (u_pos j).le (by exact_mod_cast u_mono w) sp.le
    linarith
  have pre := not_le.mp (Nat.find_min ex (show j-1 < j by omega))
  have pb := back δ0 pre.le
  have dbl := Kol.Pairs.u_double (j-1) 1
  rw [Nat.sub_add_cancel (by omega),pow_one] at dbl
  have dbl : (Kol.u j:ℝ) ≤ 2*Kol.u (j-1) := by exact_mod_cast dbl
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have up : (Kol.u j:ℝ) ≤ (n:ℝ)^(ρ-(ρ-1/σ δ)/2) := by
    rw [show ρ-(ρ-1/σ δ)/2 = (ρ-1/σ δ)/2+1/σ δ by ring,rpow_add nr]
    have := rpow_pos_of_pos nr (1/σ δ)
    nlinarith
  obtain ⟨g,q⟩ := hJ j Jj.le
  have g := g n (by exact_mod_cast f.trans q)
  exact ⟨(Nat.cast_le.mpr g.1.le).trans up,fun s => (Nat.cast_le.mpr (g.2 s).le).trans up⟩

/-- Keane's conjecture gives the limiting growth 3/2. -/
theorem keane_growth (H : Tendsto (fun x : ℕ => ((pre x).count true : ℝ)/x) atTop (𝓝 (1/2))) :
    Tendsto (fun j : ℕ => (Kol.u j:ℝ)^(1/(j:ℝ))) atTop (𝓝 (3/2)) := by
  have rat : Tendsto (fun j : ℕ => (Kol.u (j+1):ℝ)/Kol.u j) atTop (𝓝 (3/2)) := by
    have := (H.comp u_top).const_add 1
    rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at this
    refine this.congr fun j => ?_
    have e : Kol.u (j+1) = Kol.u j+(pre (Kol.u j)).count true := by
      rw [show Kol.u (j+1) = P (Kol.u j) from iterate_succ_apply' _ _ _]
      change valsum (pre _) = _
      rw [valsum_eq,length_pre]
    have := u_pos j
    simp only [comp_apply]
    rw [e]; push_cast; field_simp
  have ces := (((continuousAt_log (by norm_num : (3/2:ℝ) ≠ 0)).tendsto.comp rat).cesaro)
  have zero : Tendsto (fun j : ℕ => log 2/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have s := ces.add zero
  rw [add_zero] at s
  have E := (continuous_exp.tendsto _).comp s
  rw [exp_log (by norm_num)] at E
  refine E.congr fun j => ?_
  rw [root]
  simp only [comp_apply]
  congr 1
  have sum : ∑ i ∈ Finset.range j, log ((Kol.u (i+1):ℝ)/Kol.u i) = log (Kol.u j)-log 2 := by
    rw [Finset.sum_congr rfl fun i _ => log_div (u_pos (i+1)).ne' (u_pos i).ne',
      Finset.sum_range_sub (fun i => log (Kol.u i))]
    rfl
  rw [sum]; ring

theorem first_keane (H : Tendsto (fun x : ℕ => ((pre x).count true : ℝ)/x) atTop (𝓝 (1/2))) :
    ∃ ε > 0, ∀ᶠ n : ℕ in atTop, (X1 n:ℝ) ≤ (n:ℝ)^(ρ-ε) ∧ (Sep → (X2 n:ℝ) ≤ (n:ℝ)^(ρ-ε)) :=
  first_always le_rfl (keane_growth H)

#print axioms repeats
#print axioms first_often
#print axioms first_always
#print axioms first_keane
end Kol.Scale
