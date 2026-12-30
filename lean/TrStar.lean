import TrSix

/-! first-repeats, Lemma 6: no vertex keeps a share, if Σ ν_a < ∞ or Σ Δ_h < ∞. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr
variable {a b c h i j l m n s x y : ℕ} {u v w : ℕ × ℕ}

/-- G(v, a): the gap between the biases of the two parts of a split after a steps; 0 for a vertex with one child. -/
noncomputable def Gp (v : ℕ × ℕ) (a : ℕ) : ℝ :=
  if mid (P v.1) (P v.2) < P v.2 then
    |F a (P v.1,mid (P v.1) (P v.2))-F a (mid (P v.1) (P v.2),P v.2)| else 0
/-- E_{Q_{j+a+1}} G(V_j, a)². -/
noncomputable def nv (a j : ℕ) : ℝ := ∑ v ∈ row j, q j (a+1) v*Gp v a^2
/-- ν_a. -/
noncomputable def nu (a : ℕ) : ℝ := √(⨆ j, nv a j)

lemma Gp_nonneg (v : ℕ × ℕ) (a : ℕ) : 0 ≤ Gp v a := by unfold Gp; split_ifs <;> simp
lemma Gp_le (hv : Pc v) (a : ℕ) : Gp v a ≤ 2 := by
  unfold Gp; split_ifs with c
  · obtain ⟨p1,p2⟩ := (mid_spec hv).2.2.1 c
    have := abs_sub (F a (P v.1,mid (P v.1) (P v.2))) (F a (mid (P v.1) (P v.2),P v.2))
    linarith [F_abs p1 a,F_abs p2 a]
  · norm_num
lemma nv_nonneg (a j : ℕ) : 0 ≤ nv a j :=
  Finset.sum_nonneg fun _ hv => mul_nonneg (q_nonneg _ hv) (sq_nonneg _)
lemma nv_le (a j : ℕ) : nv a j ≤ 4 := by
  have : (4:ℝ) = ∑ v ∈ row j, q j (a+1) v*4 := by rw [← Finset.sum_mul,q_sum,one_mul]
  rw [this]
  refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (q_nonneg _ hv)
  nlinarith [Gp_nonneg v a,Gp_le (row_pc hv) a]
lemma nv_bdd (a : ℕ) : BddAbove (Set.range (nv a)) := ⟨4,by rintro _ ⟨j,rfl⟩; exact nv_le a j⟩
lemma nu_nonneg (a : ℕ) : 0 ≤ nu a := Real.sqrt_nonneg _
/-- One vertex: G(v, a) ≤ ν_a/√(share of v). -/
lemma Gp_nu (hv : v ∈ row j) (a : ℕ) : Gp v a*√(q j (a+1) v) ≤ nu a := by
  have h1 : q j (a+1) v*Gp v a^2 ≤ ⨆ j, nv a j :=
    (Finset.single_le_sum (f := fun v => q j (a+1) v*Gp v a^2)
      (fun u hu => mul_nonneg (q_nonneg _ hu) (sq_nonneg _)) hv).trans (le_ciSup (nv_bdd a) j)
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (q_nonneg _ hv),Real.sqrt_sq (Gp_nonneg v a)] at h2
  unfold nu; linarith

/-- The other part of a split, with its growth. -/
lemma sib (hv : Pc v) (hw : w ∈ kids v) : ∃ r β : ℕ → ℝ, ∀ a, 0 ≤ r a ∧ 1 ≤ β a ∧ L (a+1) v = L a w+r a ∧
    r (a+1) = r a*β a ∧ |(3+F a w)/2-β a| ≤ Gp v a/2 := by
  have grow : ∀ {z : ℕ × ℕ}, Pc z → ∀ a, 1 ≤ (3+F a z)/2 := fun hz a => by
    linarith [(abs_le.1 (F_abs hz a)).1]
  rcases mem_kids.1 hw with ⟨c,e⟩ | ⟨c,rfl⟩
  · obtain ⟨p1,p2⟩ := (mid_spec hv).2.2.1 c
    have ad : ∀ a, L (a+1) v = L a (P v.1,mid (P v.1) (P v.2))+L a (mid (P v.1) (P v.2),P v.2) := fun a => by
      simp only [L,iterate_succ_apply]; ring
    have g : ∀ a, Gp v a = |F a (P v.1,mid (P v.1) (P v.2))-F a (mid (P v.1) (P v.2),P v.2)| := fun a => by
      unfold Gp; rw [ite_eq_left c]
    rcases e with rfl | rfl
    · refine ⟨fun a => L a (mid (P v.1) (P v.2),P v.2),fun a => (3+F a (mid (P v.1) (P v.2),P v.2))/2,fun a =>
        ⟨by linarith [L_pos p2 a],grow p2 a,ad a,(L_growth p2 a).trans (mul_div_assoc _ _ _),?_⟩⟩
      rw [g,← sub_div,abs_div,abs_two]
      refine le_of_eq ?_
      congr 2; ring
    · refine ⟨fun a => L a (P v.1,mid (P v.1) (P v.2)),fun a => (3+F a (P v.1,mid (P v.1) (P v.2)))/2,fun a =>
        ⟨by linarith [L_pos p1 a],grow p1 a,by rw [ad a]; ring,(L_growth p1 a).trans (mul_div_assoc _ _ _),?_⟩⟩
      rw [g,← sub_div,abs_div,abs_two,abs_sub_comm]
      refine le_of_eq ?_
      congr 2; ring
  · have p := (mid_spec hv).2.2.2 c
    refine ⟨fun _ => 0,fun a => (3+F a (P v.1,P v.2))/2,fun a => ⟨le_rfl,grow p a,?_,by simp,?_⟩⟩
    · simp only [L,iterate_succ_apply]; ring
    · rw [sub_self,abs_zero]; linarith [Gp_nonneg v a]

/-- One step of the share of a part. -/
lemma part_step {x r α β g : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (ha : 1 ≤ α) (hb : 1 ≤ β) (hg : |α-β| ≤ g) :
    |Real.log (x*α/(x*α+r*β))-Real.log (x/(x+r))| ≤ r/(x+r)*g ∧ r*β/(x*α+r*β) ≤ r/(x+r)*Real.exp g := by
  have s : 0 < x+r := by linarith
  have a1 : x ≤ x*α := le_mul_of_one_le_right hx.le ha
  have b1 : r ≤ r*β := le_mul_of_one_le_right hr hb
  have t : 0 < x*α+r*β := by linarith
  have a2 : x+r ≤ α*(x+r) := le_mul_of_one_le_left s.le ha
  have g0 : 0 ≤ g := (abs_nonneg _).trans hg
  obtain ⟨g1,g2⟩ := abs_le.1 hg
  have rg : 0 ≤ r*g := mul_nonneg hr g0
  constructor
  · have e : Real.log (x*α/(x*α+r*β))-Real.log (x/(x+r)) = Real.log (α*(x+r)/(x*α+r*β)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    rw [e,abs_le]
    have p : 0 < α*(x+r)/(x*α+r*β) := by positivity
    have up : r*(α-β) ≤ r*g := mul_le_mul_of_nonneg_left g2 hr
    have dn : r*(β-α) ≤ r*g := mul_le_mul_of_nonneg_left (by linarith) hr
    constructor
    · have := Real.one_sub_inv_le_log_of_pos p
      refine le_trans ?_ this
      rw [inv_div]
      have : (x*α+r*β)/(α*(x+r)) ≤ 1+r/(x+r)*g := by
        rw [div_le_iff₀ (by linarith)]
        have q1 : (1+r/(x+r)*g)*(α*(x+r)) = α*(x+r)+r*g*α := by field_simp
        rw [q1]
        have : r*g ≤ r*g*α := le_mul_of_one_le_right rg ha
        linarith
      linarith
    · refine (Real.log_le_sub_one_of_pos p).trans ?_
      have : α*(x+r)/(x*α+r*β) ≤ 1+r/(x+r)*g := by
        rw [div_le_iff₀ t]
        have q1 : r*g ≤ r/(x+r)*g*(x*α+r*β) := by
          calc r*g = r/(x+r)*g*(x+r) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
  · have h1 : β*(x+r) ≤ (1+g)*(x*α+r*β) := by
      have : x*(β-α) ≤ x*g := mul_le_mul_of_nonneg_left (by linarith) hx.le
      have : x*g ≤ (x*α+r*β)*g := mul_le_mul_of_nonneg_right (by linarith) g0
      linarith
    have h2 : 1+g ≤ Real.exp g := by linarith [Real.add_one_le_exp g]
    rw [div_le_iff₀ t]
    calc r*β = r/(x+r)*(β*(x+r)) := by field_simp
      _ ≤ r/(x+r)*((1+g)*(x*α+r*β)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ r/(x+r)*(Real.exp g*(x*α+r*β)) := by gcongr
      _ = _ := by ring

/-- Many steps. -/
lemma drift {p s g : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hg : ∀ i, 0 ≤ g i)
    (h1 : ∀ i, |Real.log (p (i+1))-Real.log (p i)| ≤ s i*g i) (h2 : ∀ i, s (i+1) ≤ s i*Real.exp (g i)) (m : ℕ) :
    |Real.log (p m)-Real.log (p 0)| ≤ s 0*Real.exp (∑ i ∈ Finset.range m, g i)*∑ i ∈ Finset.range m, g i ∧
      s m ≤ s 0*Real.exp (∑ i ∈ Finset.range m, g i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a,b⟩ := ih
    rw [Finset.sum_range_succ]
    set Z := ∑ i ∈ Finset.range m, g i
    have z : 0 ≤ Z := Finset.sum_nonneg fun i _ => hg i
    have up : s 0*Real.exp Z ≤ s 0*Real.exp (Z+g m) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hg m])) (hs 0)
    refine ⟨?_,?_⟩
    · have t := abs_sub_le (Real.log (p (m+1))) (Real.log (p m)) (Real.log (p 0))
      have c1 := (h1 m).trans (mul_le_mul_of_nonneg_right (b.trans up) (hg m))
      have c2 := a.trans (mul_le_mul_of_nonneg_right up z)
      rw [mul_add]; linarith
    · rw [Real.exp_add,← mul_assoc]
      exact (h2 m).trans (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)

/-- The share of w' in its parent w. -/
noncomputable def pt (w' w : ℕ × ℕ) (a : ℕ) : ℝ := L a w'/L (a+1) w

lemma q_pos (h : ℕ) (hv : v ∈ row j) : 0 < q j h v :=
  div_pos (by linarith [L_pos (row_pc hv) h]) (by linarith [A_pos (j+h)])

lemma q_part (hw : w ∈ row l) (w' : ℕ × ℕ) (a : ℕ) : q (l+1) a w' = pt w' w a*q l (a+1) w := by
  unfold q pt
  rw [show l+1+a = l+(a+1) by omega]
  have := L_pos (row_pc hw) (a+1)
  field_simp

/-- first-repeats, (4.1) summed: the share of a part moves little while its parent keeps the share c. -/
theorem part_drift (hw : w ∈ row l) {w' : ℕ × ℕ} (hw' : w' ∈ kids w) (a0 m : ℕ) {c T : ℝ} (hc : 0 < c)
    (hq : ∀ i < m, c ≤ q l (a0+i+1) w) (hT : ∑ i ∈ Finset.range m, nu (a0+i) ≤ T) :
    0 < pt w' w a0 ∧ pt w' w a0 ≤ 1 ∧ 0 < pt w' w (a0+m) ∧
      |Real.log (pt w' w (a0+m))-Real.log (pt w' w a0)| ≤
        (1-pt w' w a0)*Real.exp (T/(2*√c))*(T/(2*√c)) := by
  have pw := row_pc hw
  have pw' := (kids_pc pw hw').1
  obtain ⟨r,β,hr⟩ := sib pw hw'
  have Lp : ∀ a, 0 < L a w' := fun a => by linarith [L_pos pw' a]
  have LP : ∀ a, 0 < L a w := fun a => by linarith [L_pos pw a]
  have sq : 0 < √c := Real.sqrt_pos.2 hc
  -- cut the sequence after m steps
  let g : ℕ → ℝ := fun i => Gp w (a0+i)/2
  have st : ∀ i, |Real.log (pt w' w (a0+(i+1)))-Real.log (pt w' w (a0+i))| ≤ r (a0+i)/L (a0+i+1) w*g i ∧
      r (a0+(i+1))/L (a0+(i+1)+1) w ≤ r (a0+i)/L (a0+i+1) w*Real.exp (g i) := fun i => by
    obtain ⟨r0,b1,e1,e2,e3⟩ := hr (a0+i)
    obtain ⟨-,-,f1,-,-⟩ := hr (a0+(i+1))
    have := part_step (Lp (a0+i)) r0
      (show 1 ≤ (3+F (a0+i) w')/2 by linarith [(abs_le.1 (F_abs pw' (a0+i))).1]) b1 e3
    have k1 : L (a0+(i+1)) w' = L (a0+i) w'*((3+F (a0+i) w')/2) := by
      rw [← Nat.add_assoc,L_growth pw']; ring
    have k2 : r (a0+(i+1)) = r (a0+i)*β (a0+i) := e2
    unfold pt
    rw [f1,k1,k2,e1]
    exact this
  obtain ⟨d,-⟩ := drift (p := fun i => pt w' w (a0+i)) (s := fun i => r (a0+i)/L (a0+i+1) w) (g := g)
    (fun i => div_nonneg (hr _).1 (LP _).le) (fun i => by have := Gp_nonneg w (a0+i); positivity)
    (fun i => (st i).1) (fun i => (st i).2) m
  have gs : ∑ i ∈ Finset.range m, g i ≤ T/(2*√c) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hT (by positivity))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have a := Gp_nu hw (a0+i)
    have b := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hq i (Finset.mem_range.1 hi))) (Gp_nonneg w (a0+i))
    change Gp w (a0+i)/2 ≤ _
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have g0 : 0 ≤ ∑ i ∈ Finset.range m, g i :=
    Finset.sum_nonneg fun i _ => by have := Gp_nonneg w (a0+i); positivity
  have e0 : r a0/L (a0+1) w = 1-pt w' w a0 := by
    unfold pt; rw [eq_sub_iff_add_eq,← add_div,div_eq_one_iff_eq (LP _).ne',(hr a0).2.2.1]; ring
  have s0 : 0 ≤ 1-pt w' w a0 := by rw [← e0]; exact div_nonneg (hr _).1 (LP _).le
  refine ⟨div_pos (Lp _) (LP _),by linarith,div_pos (Lp _) (LP _),?_⟩
  simp only [Nat.add_zero] at d
  rw [e0] at d
  refine d.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 gs) s0) gs g0 ?_)
  exact mul_nonneg s0 (Real.exp_pos _).le

lemma sum_tail (hs : Summable nu) {H b : ℕ} (hb : H ≤ b) (m : ℕ) :
    ∑ i ∈ Finset.range m, nu (b+i) ≤ ∑' i, nu (H+i) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hb
  have sm : Summable fun i => nu (H+i) := by
    simpa only [Nat.add_comm H] using (summable_nat_add_iff H).2 hs
  have := sm.sum_le_tsum (Finset.range (c+m)) fun i _ => nu_nonneg _
  rw [Finset.sum_range_add] at this
  have p : 0 ≤ ∑ i ∈ Finset.range c, nu (H+i) := Finset.sum_nonneg fun i _ => nu_nonneg _
  simp only [← Nat.add_assoc] at this
  linarith

lemma root_share (h : ℕ) : q 0 h root = 1 := by
  unfold q; rw [Nat.zero_add]; exact div_self (lt_of_lt_of_le one_pos (A_pos h)).ne'

/-- Every vertex keeps some share, if Σ ν_a < ∞. -/
theorem keeps (hs : Summable nu) : ∀ j, ∀ v ∈ row j, ∃ c > 0, ∀ h, c ≤ q j h v := by
  intro j
  induction j with
  | zero =>
    intro v hv
    rw [Finset.mem_singleton.1 hv]
    exact ⟨1,one_pos,fun h => (root_share h).ge⟩
  | succ l ih =>
    intro w' hw'
    obtain ⟨w,hw,k⟩ := Finset.mem_biUnion.1 hw'
    obtain ⟨c,c0,hc⟩ := ih w hw
    let T := ∑' i, nu (0+i)
    let σ := T/(2*√c)
    have dr := fun m => part_drift hw k 0 m c0 (fun i _ => hc (0+i+1)) (sum_tail hs le_rfl m)
    have p0 := (dr 0).1
    refine ⟨pt w' w 0*Real.exp (-((1-pt w' w 0)*Real.exp σ*σ))*c,by positivity,fun h => ?_⟩
    rw [q_part hw]
    refine mul_le_mul ?_ (hc _) c0.le (by have := (dr h).2.2.1; rw [Nat.zero_add] at this; exact this.le)
    obtain ⟨-,-,p,d⟩ := dr h
    rw [Nat.zero_add] at p d
    have := (abs_le.1 d).1
    rw [← Real.log_le_log_iff (by positivity) p,Real.log_mul p0.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith

lemma half_exp : Real.exp 1 = Real.exp (1/2)^2 ∧ Real.exp (1/2) < 1.65 := by
  have e : Real.exp 1 = Real.exp (1/2)^2 := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨e,?_⟩
  have := Real.exp_one_lt_d9
  rw [e] at this
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)

/-- The claim in the proof of Lemma 6(a): a share of 100T² moves by less than a factor e from then on. -/
theorem holds (hs : Summable nu) {H h0 : ℕ} (hH : H ≤ h0) (m : ℕ) : ∀ l ≤ j, ∀ w ∈ row l,
    100*(∑' i, nu (H+i))^2 ≤ q l (j+h0-l) w →
    |Real.log (q l (j+h0-l+m) w)-Real.log (q l (j+h0-l) w)| ≤
      Real.exp (1/2)^3*(∑' i, nu (H+i))*(1/√(q l (j+h0-l) w)-1) := by
  set T := ∑' i, nu (H+i) with hT
  have T0 : 0 ≤ T := tsum_nonneg fun i => nu_nonneg _
  obtain ⟨e1,e2⟩ := half_exp
  have e0 := Real.exp_pos (1/2)
  have small : ∀ u : ℝ, 0 < u → 100*T^2 ≤ u → 10*T ≤ √u := fun u hu h => by
    refine Real.le_sqrt_of_sq_le ?_; linarith
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro l
  induction l with
  | zero =>
    intro _ w hw _
    rw [Finset.mem_singleton.1 hw,root_share,root_share]; simp
  | succ l ih =>
    intro hl w' hw' big
    obtain ⟨w,hw,kd⟩ := Finset.mem_biUnion.1 hw'
    obtain ⟨a0,ha⟩ : ∃ a0, j+h0-(l+1) = a0 := ⟨_,rfl⟩
    have hb : j+h0-l = a0+1 := by omega
    have H0 : H ≤ a0 := by omega
    have ih' := ih (by omega) w hw
    have IH' := fun i hi => IH i hi l (by omega) w hw
    rw [hb] at ih' IH'
    rw [ha,q_part hw] at big ⊢
    rw [q_part hw,show a0+m+1 = a0+1+m by omega]
    set u0 := q l (a0+1) w with hu
    have u0p : 0 < u0 := q_pos _ hw
    obtain ⟨p0,p1,-,-⟩ := part_drift hw kd a0 0 one_pos (fun i hi => absurd hi (Nat.not_lt_zero i))
      (sum_tail hs H0 0)
    set p := pt w' w a0 with hp
    have big0 : 100*T^2 ≤ u0 := big.trans (mul_le_of_le_one_left u0p.le p1)
    have sm := small u0 u0p big0
    have su : 0 < √u0 := Real.sqrt_pos.2 u0p
    have hq : ∀ i < m, u0/Real.exp 1 ≤ q l (a0+i+1) w := fun i hi => by
      have a := IH' i hi big0
      rw [show a0+1+i = a0+i+1 by omega] at a
      have b : Real.exp (1/2)^3*T*(1/√u0-1) ≤ 1 := by
        have c1 : Real.exp (1/2)^3 ≤ 5 := by
          calc _ ≤ (1.65:ℝ)^3 := pow_le_pow_left₀ e0.le e2.le 3
            _ ≤ 5 := by norm_num
        have c2 : T*(1/√u0) ≤ 1/10 := by rw [mul_one_div,div_le_iff₀ su]; linarith
        have c3 : T*(1/√u0-1) ≤ 1/10 := by linarith
        calc _ = Real.exp (1/2)^3*(T*(1/√u0-1)) := by ring
          _ ≤ Real.exp (1/2)^3*(1/10) := mul_le_mul_of_nonneg_left c3 (by positivity)
          _ ≤ 1 := by linarith
      have c := (abs_le.1 (a.trans b)).1
      rw [← Real.log_le_log_iff (by positivity) (q_pos _ hw),Real.log_div u0p.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      linarith
    obtain ⟨-,-,p2,d⟩ := part_drift hw kd a0 m (by positivity) hq (sum_tail hs H0 m)
    rw [← hT,← hp] at d
    have r1 : √(u0/Real.exp 1) = √u0/Real.exp (1/2) := by
      rw [Real.sqrt_div u0p.le,e1,Real.sqrt_sq e0.le]
    rw [r1] at d
    set σ := T/(2*(√u0/Real.exp (1/2))) with hσ
    have s1 : σ = Real.exp (1/2)*T/(2*√u0) := by rw [hσ]; field_simp
    have s2 : σ ≤ 1 := by
      rw [s1,div_le_one (by positivity)]
      have : Real.exp (1/2)*T ≤ 1.65*T := mul_le_mul_of_nonneg_right e2.le T0
      linarith
    have s3 : 0 ≤ σ := by positivity
    have q1 : 0 ≤ 1-p := by linarith
    have d2 : (1-p)*Real.exp σ*σ ≤ Real.exp (1/2)^3*T*((1-p)/(2*√u0)) := by
      calc (1-p)*Real.exp σ*σ ≤ (1-p)*Real.exp 1*σ := by gcongr
        _ = _ := by rw [e1,s1]; ring
    have d3 : (1-p)/(2*√u0) ≤ 1/√(p*u0)-1/√u0 := by
      rw [Real.sqrt_mul p0.le]
      have sp : 0 < √p := Real.sqrt_pos.2 p0
      have sp1 : √p ≤ 1 := Real.sqrt_le_one.2 p1
      have pe : p = √p^2 := (Real.sq_sqrt p0.le).symm
      have : 1/(√p*√u0)-1/√u0 = (1-√p)/√p/√u0 := by field_simp
      rw [this,show (1-p)/(2*√u0) = (1-p)/2/√u0 by rw [div_div]]
      refine div_le_div_of_nonneg_right ?_ su.le
      rw [div_le_div_iff₀ two_pos sp]
      nlinarith [mul_nonneg (sub_nonneg.2 sp1) (sub_nonneg.2 sp1),mul_nonneg sp.le (sub_nonneg.2 sp1),
        mul_nonneg (mul_nonneg sp.le (sub_nonneg.2 sp1)) (sub_nonneg.2 sp1)]
    have par := ih' big0
    rw [Real.log_mul p2.ne' (q_pos _ hw).ne',Real.log_mul p0.ne' u0p.ne']
    have K0 : 0 ≤ Real.exp (1/2)^3*T := by positivity
    have d4 := mul_le_mul_of_nonneg_left d3 K0
    have tr := abs_add_le (Real.log (pt w' w (a0+m))-Real.log p) (Real.log (q l (a0+1+m) w)-Real.log u0)
    rw [show Real.log (pt w' w (a0+m))+Real.log (q l (a0+1+m) w)-(Real.log p+Real.log u0) =
      Real.log (pt w' w (a0+m))-Real.log p+(Real.log (q l (a0+1+m) w)-Real.log u0) by ring]
    refine tr.trans ((add_le_add (d.trans (d2.trans d4)) par).trans (le_of_eq ?_))
    ring

lemma q_early (hv : v ∈ row j) (h : ℕ) : q j h v ≤ 2^(h+1)/A j := by
  have := A_pos j
  exact div_le_div₀ (by positivity) (L_le (row_pc hv) h) (by linarith) (A_mono (by omega))

lemma q_double (hv : v ∈ row j) (h : ℕ) : q j (h+1) v ≤ 2*q j h v := by
  have p := A_pos (j+h)
  have l := L_pos (row_pc hv) h
  unfold q
  rw [← mul_div_assoc]
  exact div_le_div₀ (by linarith) (L_double (row_pc hv) h) (by linarith) (A_mono (by omega))

/-- first-repeats, Lemma 6(a). -/
theorem six_a (hs : Summable nu) (H : ℕ) (hv : v ∈ row j) (h : ℕ) :
    q j h v ≤ Real.exp 1*max (2^(H+1)/A j) (200*(∑' i, nu (H+i))^2) := by
  classical
  set T := ∑' i, nu (H+i)
  set X := max (2^(H+1)/A j) (200*T^2) with hX
  have Ap := A_pos j
  have X0 : 0 ≤ X := le_max_of_le_right (by positivity)
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have XX : X ≤ Real.exp 1*X := le_mul_of_one_le_left X0 e1
  by_cases c : h ≤ H
  · refine (q_early hv h).trans (le_trans ?_ (le_trans (le_max_left _ _) XX))
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by linarith)
  by_cases ex : ∃ g, H ≤ g ∧ g ≤ h ∧ 100*T^2 ≤ q j g v
  · obtain ⟨g1,g2,g3⟩ := Nat.find_spec ex
    have mn := fun i hi => Nat.find_min ex (m := i) hi
    generalize Nat.find ex = g at g1 g2 g3 mn
    have gX : q j g v ≤ X := by
      rcases g1.eq_or_lt with rfl | l
      · exact (q_early hv H).trans (le_max_left _ _)
      · obtain ⟨f,rfl⟩ : ∃ f, g = f+1 := ⟨g-1,by omega⟩
        have : ¬100*T^2 ≤ q j f v := fun z => mn f (by omega) ⟨by omega,by omega,z⟩
        exact ((q_double hv f).trans (by linarith [not_le.1 this])).trans (le_max_right _ _)
    have := holds (j := j) hs g1 (h-g) j le_rfl v hv
    rw [Nat.add_sub_cancel_left,show g+(h-g) = h by omega] at this
    have d := this g3
    have qp := q_pos g hv
    have sq := Real.sqrt_pos.2 qp
    have T0 : 0 ≤ T := tsum_nonneg fun i => nu_nonneg _
    have b : Real.exp (1/2)^3*T*(1/√(q j g v)-1) ≤ 1 := by
      have c1 : Real.exp (1/2)^3 ≤ 5 := by
        calc _ ≤ (1.65:ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos _).le half_exp.2.le 3
          _ ≤ 5 := by norm_num
      have c0 : 10*T ≤ √(q j g v) := Real.le_sqrt_of_sq_le (by linarith)
      have c2 : T*(1/√(q j g v)) ≤ 1/10 := by rw [mul_one_div,div_le_iff₀ sq]; linarith
      calc _ = Real.exp (1/2)^3*(T*(1/√(q j g v)-1)) := by ring
        _ ≤ Real.exp (1/2)^3*(1/10) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 1 := by linarith
    have u := (abs_le.1 (d.trans b)).2
    have : q j h v ≤ Real.exp 1*q j g v := by
      rw [← Real.log_le_log_iff (q_pos _ hv) (by positivity),Real.log_mul (Real.exp_pos _).ne' qp.ne',
        Real.log_exp]
      linarith
    exact this.trans (mul_le_mul_of_nonneg_left gX (by linarith))
  · have : ¬100*T^2 ≤ q j h v := fun z => ex ⟨h,by omega,le_rfl,z⟩
    have : 200*T^2 ≤ X := le_max_right _ _
    have := sq_nonneg T
    linarith

/-- first-repeats, Lemma 6(b). -/
theorem six_b (hs : Summable Dl) (H : ℕ) (hv : v ∈ row j) (h : ℕ) :
    q j h v ≤ 2^(H+1)/A j+(∑' i, Dl (H+i))/4 := by
  classical
  have Ap := A_pos j
  have T0 : 0 ≤ ∑' i, Dl (H+i) := tsum_nonneg fun i => Dl_nonneg _
  by_cases c : h ≤ H
  · refine (q_early hv h).trans ?_
    have : (2:ℝ)^(h+1)/A j ≤ 2^(H+1)/A j :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by linarith)
    linarith
  obtain ⟨t,rfl⟩ : ∃ t, h = H+t := ⟨h-H,by omega⟩
  have one : ∀ g, Pr j g {v} = q j g v := fun g => by
    unfold Pr
    convert Finset.sum_singleton (fun v => q j g v) v
    ext z; simp only [Finset.mem_filter,Set.mem_singleton_iff,Finset.mem_singleton]
    exact ⟨fun h => h.2,fun h => ⟨h ▸ hv,h⟩⟩
  have st : ∀ t, q j (H+t) v ≤ q j H v+(∑ i ∈ Finset.range t, Dl (H+i))/4 := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have := (abs_le.1 (tv j (H+t) {v})).2
      rw [one,one] at this
      rw [Finset.sum_range_succ,← Nat.add_assoc]; linarith
  have sm : Summable fun i => Dl (H+i) := by
    simpa only [Nat.add_comm H] using (summable_nat_add_iff H).2 hs
  have := sm.sum_le_tsum (Finset.range t) fun i _ => Dl_nonneg _
  linarith [st t,q_early hv H]

/-- (∗): no vertex keeps a share. -/
def Star : Prop := ∀ ε > 0, ∃ B, ∀ v ∈ row B, ∀ h, q B h v < ε

lemma A_top : Tendsto A atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [A_eq]
  have := N_big n
  have : ((n+2:ℕ):ℝ) ≤ N n := Nat.cast_le.2 this
  push_cast at this; linarith

lemma tail_zero {f : ℕ → ℝ} : Tendsto (fun H => ∑' i, f (H+i)) atTop (𝓝 0) := by
  simpa only [Nat.add_comm] using tendsto_sum_nat_add f

lemma early_zero (H : ℕ) : Tendsto (fun j => (2:ℝ)^(H+1)/A j) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop A_top

theorem star_nu (hs : Summable nu) : Star := fun ε he => by
  have e := Real.exp_pos 1
  have t : Tendsto (fun H => 200*(∑' i, nu (H+i))^2) atTop (𝓝 0) := by
    simpa using (tail_zero (f := nu)).pow 2 |>.const_mul 200
  obtain ⟨H,hH⟩ := (t.eventually_lt_const (show 0 < ε/Real.exp 1 by positivity)).exists
  obtain ⟨B,hB⟩ := ((early_zero H).eventually_lt_const (show 0 < ε/Real.exp 1 by positivity)).exists
  refine ⟨B,fun v hv h => (six_a hs H hv h).trans_lt ?_⟩
  have := max_lt hB hH
  rw [lt_div_iff₀ e] at this
  linarith

theorem star_Dl (hs : Summable Dl) : Star := fun ε he => by
  obtain ⟨H,hH⟩ := ((tail_zero (f := Dl)).eventually_lt_const he).exists
  obtain ⟨B,hB⟩ := ((early_zero H).eventually_lt_const (show 0 < ε/2 by positivity)).exists
  refine ⟨B,fun v hv h => (six_b hs H hv h).trans_lt ?_⟩
  linarith

end Kol.Tr
