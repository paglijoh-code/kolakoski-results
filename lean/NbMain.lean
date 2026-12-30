import NbCount

/-!
# extreme-neighbours: Theorems 1 and 2

Theorem 2 is proved without the invariant law of the note: in a long tile whose bias is close to d the
loss in poor tiles is bounded through `mass`, summed over the letters at height H+n.
Theorem 1 is Theorem 2 with H fixed and n → ∞.
-/

namespace Kol.Nb
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Oh Filter Topology

variable {θ l L Cp : ℝ} {H n : ℕ}

/-- Changing the last first letter changes the sign of the bias. -/
lemma psi_flip (n : ℕ) (x : Ray) : ∃ y, psi (n+1) y = -psi (n+1) x := by
  let y : Ray := fun i => if i = n then !x i else x i
  have e : ex n y = ex n x := Ex_congr _ _ fun i hi => ite_eq_right (by omega)
  refine ⟨y,?_⟩
  rw [psi_succ,psi_succ,show y n = !x n from ite_eq_left rfl,eps_not]
  unfold rr
  rw [e]; push_cast; ring

/-- There are arbitrarily high tiles of a 2 with bias above d-ε. -/
lemma high {ε : ℝ} (he : 0 < ε) (N : ℕ) : ∃ T, N ≤ T ∧ ∃ x, DX-ε < psi T x := by
  have f := frequently_lt_of_lt_limsup del_below.isCoboundedUnder_le
    (show DX-ε < limsup del atTop by rw [corollary_three_a]; linarith)
  obtain ⟨T,hT,hN⟩ := (f.and_eventually (eventually_ge_atTop (N+1))).exists
  obtain ⟨x,hx⟩ := exists_lt_of_lt_ciSup hT
  refine ⟨T,by omega,?_⟩
  obtain ⟨T,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ T by omega)
  obtain k | k := lt_abs.1 hx
  · exact ⟨x,k⟩
  · obtain ⟨y,hy⟩ := psi_flip T x
    exact ⟨y,by rw [hy]; exact k⟩

/-- **Theorem 2**, before taking logarithms. -/
theorem block_core (G : Gr l L Cp) (hl : 1 < l) (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) :
    ∃ H₀ : ℕ, ∀ H, H₀ ≤ H → ∀ n, l^(H+n) ≤ 4*rho*Cp*L^H*rho^n*sig^pc θ H n := by
  have d0 : 0 < DX := lt_of_le_of_ne DX_nonneg hd.symm
  set g := (1-θ)*DX with hg
  have g0 : 0 < g := mul_pos (by linarith) d0
  set ε := g/16 with hε
  have e0 : 0 < ε := by positivity
  obtain ⟨A,hA⟩ := long_words (show DX < DX+ε by linarith)
  have hC : ∀ u, DB.Smooth u → (d u : ℝ) ≤ (DX+ε)*u.length+A := fun u hu => by
    have q := mul_nonneg (add_pos d0 e0).le (Nat.cast_nonneg (α := ℝ) u.length)
    obtain k | k := le_total A u.length
    · linarith [(abs_le.1 (hA u hu k)).2,Nat.cast_nonneg (α := ℝ) A]
    · linarith [(abs_le.1 (DZ.Ray.abs_dR u)).2,(Nat.cast_le (α := ℝ)).2 k]
  have A0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨H1,hH1⟩ := eventually_atTop.1 (del_ev (show DX < DX+ε by linarith))
  obtain ⟨H2,hH2⟩ := pow_unbounded_of_one_lt (8*A/g) hl
  refine ⟨max 3 (max H1 H2),fun H hH n => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨H3,hH1',hH2'⟩ := hH
  have dp : ∀ h, H ≤ h → 0 < θ*del h := fun h hh => mul_pos h0 (by
    have := corollary_three_c hd (show 3 ≤ h by omega); linarith)
  have hg' : ∀ h, H ≤ h → θ*del h ≤ DX+ε-g := fun h hh => by
    have a := mul_le_mul_of_nonneg_left (hH1 h (by omega)) h0.le
    have b := mul_le_mul_of_nonneg_right h1.le e0.le
    rw [hg]; linarith
  have lH : A ≤ g/8*l^H := by
    have a := hH2.le.trans (pow_le_pow_right₀ hl.le hH2')
    rw [div_le_iff₀ g0] at a; linarith
  have l0 : 0 < l := by linarith
  have less (k : ℕ) : 4/5*l^k < l^k := by linarith [pow_pos l0 k]
  obtain ⟨N1,low⟩ := G.grow l0 (H+n) (less _)
  obtain ⟨N2,low'⟩ := G.grow l0 H (less _)
  obtain ⟨N,hN⟩ := tall (max 1 (max N1 N2 : ℕ))
  obtain ⟨T,hT,x,hx⟩ := high e0 (N+(H+n))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show H+n ≤ T by omega)
  have hm := hN m (by omega) x
  set v := ex m x with hv
  have vp : (0 : ℝ) < v.length := by linarith [(le_max_left _ _).trans hm]
  have v12 : max N1 N2 ≤ v.length := Nat.cast_le.1 ((le_max_right _ _).trans hm)
  have sv : DB.Smooth v := smooth_Ex (smooth_one true) m x
  have eT : ex (m+(H+n)) x = Ex (H+n) v (sh m x) := Ex_add m (H+n) [true] x
  set z := sh m x
  have eD : Oh.D (H+n) v z = psi (m+(H+n)) x*M (H+n) v z := by
    unfold Oh.D M; rw [← eT]; exact d_ex _ _
  have ms := ext_mass (mass (H := H) (X := Cp*L^H) A0 g0.le hC (fun a y => G.up H a y) hg' n) v z
  have K1 := ext_le (kp_le_two dp n) v z
  have big := low v sv (by omega) z
  have eN : 4/5*l^H*M n v z ≤ M (H+n) v z := by
    have := low' (Ex n v z) (smooth_Ex sv n z)
      (Nat.cast_le.1 ((Nat.cast_le.2 (by omega : N2 ≤ v.length)).trans (M_ge v z n))) (sh n z)
    refine this.trans (le_of_eq ?_)
    change ((Ex H (Ex n v z) (sh n z)).length : ℝ) = ((Ex (H+n) v z).length : ℝ)
    rw [← Ex_add,Nat.add_comm n H]
  set Len := M (H+n) v z
  have Len0 : 0 ≤ Len := M_nonneg _ _ _
  have hAN : A*M n v z ≤ g/4*Len := by
    have a := mul_le_mul_of_nonneg_right lH (M_nonneg n v z)
    have b := mul_le_mul_of_nonneg_left eN (by positivity : 0 ≤ g/4*(5/8))
    have : 0 ≤ g*(l^H*M n v z) := mul_nonneg g0.le (mul_nonneg (by positivity) (M_nonneg _ _ _))
    linarith
  have hx' := mul_le_mul_of_nonneg_right hx.le Len0
  rw [← eD] at hx'
  have X0 : 0 ≤ Cp*L^H := (M_nonneg H [true] z).trans (G.up H true z)
  have K2 := mul_le_mul_of_nonneg_right K1 X0
  set K := ext (kp θ H n) v z
  have half : 5/8*Len ≤ K*(Cp*L^H) := by
    refine le_of_mul_le_mul_left ?_ g0
    have : ε*Len = g*Len/16 := by rw [hε]; ring
    linarith
  refine le_of_mul_le_mul_right ?_ vp
  linarith

lemma Gr.pos (G : Gr l L Cp) : 0 < Cp := by
  have a := G.up 0 true fun _ => true
  have : M 0 [true] (fun _ => true) = 1 := by simp [M,Ex]
  rw [this] at a; simp at a; linarith

/-- **Theorem 2.** -/
theorem theorem_two (G : Gr l L Cp) (hl : 1 < l) (hL : 0 < L) (h0 : 0 < θ) (h1 : θ < 1)
    (hd : DX ≠ 0) : ∃ H₀ : ℕ, ∀ H, H₀ ≤ H → ∀ n : ℕ,
    n*Real.log (l/rho)-H*Real.log (L/l)-Real.log (4*rho*Cp) ≤ pc θ H n*Real.log (2/rho) := by
  obtain ⟨H₀,h⟩ := block_core G hl h0 h1 hd
  refine ⟨H₀,fun H hH n => ?_⟩
  have rp := rho_pos
  have cp := G.pos
  have l0 : 0 < l := by linarith
  have s0 : 0 < sig := by linarith [sig_one]
  have a := Real.log_le_log (by positivity) (h H hH n)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_pow] at a
  rw [Real.log_div l0.ne' rp.ne',Real.log_div hL.ne' l0.ne']
  push_cast at a
  change _ ≤ (pc θ H n : ℝ)*Real.log sig
  linarith

/-- κ. -/
noncomputable def kap (l L : ℝ) : ℝ := Real.log (L/l)/Real.log (l/rho)
/-- C. -/
noncomputable def CC (l Cp : ℝ) : ℝ := 1+Real.log (4*rho*Cp)/Real.log (l/rho)
/-- β. -/
noncomputable def bet (l : ℝ) : ℝ := Real.log (l/rho)/Real.log (2/rho)

/-- **Theorem 2, the consequence**: a block with n ≥ κH+C contains a paired height. -/
theorem theorem_two_block (G : Gr l L Cp) (hl : rho < l) (hL : 0 < L) (h0 : 0 < θ) (h1 : θ < 1)
    (hd : DX ≠ 0) : ∃ H₀ : ℕ, ∀ H, H₀ ≤ H → ∀ n : ℕ, kap l L*H+CC l Cp ≤ n →
      ∃ h, H ≤ h ∧ h < H+n ∧ Pair θ h := by
  obtain ⟨H₀,h⟩ := theorem_two G (by linarith [rho_low]) hL h0 h1 hd
  refine ⟨H₀,fun H hH n hn => ?_⟩
  have a := h H hH n
  have lp : 0 < Real.log (l/rho) := Real.log_pos (by rwa [one_lt_div rho_pos])
  have sp : 0 < Real.log (2/rho) := Real.log_pos sig_one
  have b := mul_le_mul_of_nonneg_right hn lp.le
  have e : (kap l L*H+CC l Cp)*Real.log (l/rho) =
      H*Real.log (L/l)+Real.log (l/rho)+Real.log (4*rho*Cp) := by
    unfold kap CC; field_simp; ring
  rw [e] at b
  have c : 0 < (pc θ H n : ℝ) := pos_of_mul_pos_left (by linarith) sp.le
  have c : 0 < pc θ H n := Nat.cast_pos.1 c
  classical
  unfold pc at c
  obtain ⟨i,hi⟩ := Finset.card_pos.1 c
  rw [Finset.mem_filter,Finset.mem_range] at hi
  exact ⟨H+i,by omega,by omega,hi.2⟩

/-- **Theorem 2, read backwards**: free blocks [H,(1+κ)H+C] at arbitrarily high H give balance. -/
theorem theorem_two_balance (G : Gr l L Cp) (hl : rho < l) (hL : 0 < L) (h0 : 0 < θ) (h1 : θ < 1)
    (F : ∀ N : ℕ, ∃ H, N ≤ H ∧ ∀ h : ℕ, H ≤ h → (h : ℝ) ≤ (1+kap l L)*H+CC l Cp → ¬Pair θ h) :
    DX = 0 := by
  by_contra hd
  obtain ⟨H₀,h⟩ := theorem_two_block G hl hL h0 h1 hd
  obtain ⟨H,hH,f⟩ := F H₀
  obtain ⟨n,hn⟩ := h H hH ⌈kap l L*H+CC l Cp⌉₊ (Nat.le_ceil _)
  refine f n hn.1 ?_ hn.2.2
  have p : 0 < ⌈kap l L*H+CC l Cp⌉₊ := by omega
  have a := Nat.ceil_lt_add_one (Nat.ceil_pos.1 p).le
  have b : (n : ℝ)+1 ≤ H+(⌈kap l L*H+CC l Cp⌉₊ : ℝ) := by exact_mod_cast hn.2.1
  linarith

/-- B(n): the number of paired heights among 0, …, n-1. -/
noncomputable def BB (θ : ℝ) (n : ℕ) : ℕ := pc θ 0 n

lemma pc_BB (θ : ℝ) (H n : ℕ) : pc θ H n ≤ BB θ (H+n) := by
  classical
  unfold BB pc
  refine Finset.card_le_card_of_injOn (fun i => H+i) (fun i hi => ?_) fun i _ j _ e => by
    simpa using e
  simp only [Finset.coe_filter,Finset.mem_range,Set.mem_ofPred_eq] at hi ⊢
  exact ⟨by omega,by rw [Nat.zero_add]; exact hi.2⟩
lemma BB_le (θ : ℝ) (n : ℕ) : BB θ n ≤ n := by
  classical
  unfold BB pc; exact (Finset.card_filter_le _ _).trans (by simp)
lemma BB_ratio (θ : ℝ) (n : ℕ) : (BB θ n : ℝ)/n ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (BB_le θ n)) (Nat.cast_nonneg _)

/-- **Theorem 1**: if balance fails, the paired heights have lower density at least β. -/
theorem theorem_one (G : Gr l L Cp) (hl : 1 < l) (hL : 0 < L) (h0 : 0 < θ) (h1 : θ < 1)
    (hd : DX ≠ 0) : bet l ≤ liminf (fun n : ℕ => (BB θ n : ℝ)/n) atTop := by
  obtain ⟨H,h⟩ := theorem_two G hl hL h0 h1 hd
  have sp : 0 < Real.log (2/rho) := Real.log_pos sig_one
  have co : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => (BB θ n : ℝ)/n) :=
    (isBoundedUnder_of ⟨1,BB_ratio θ⟩ : IsBoundedUnder (· ≤ ·) atTop _).isCoboundedUnder_ge
  set X := H*Real.log (l/rho)+H*Real.log (L/l)+Real.log (4*rho*Cp)
  refine le_of_forall_pos_le_add fun ε he => ?_
  rw [← sub_le_iff_le_add]
  refine le_liminf_of_le co ?_
  obtain ⟨N,hN⟩ := exists_nat_ge (X/(ε*Real.log (2/rho)))
  filter_upwards [eventually_ge_atTop (H+N+1)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show H ≤ n by omega)
  have a := h H le_rfl m
  have b := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (pc_BB θ H m)) sp.le
  have p : (0 : ℝ) < (H+m : ℕ) := Nat.cast_pos.2 (by omega)
  have q : (N : ℝ) ≤ (H+m : ℕ) := Nat.cast_le.2 (by omega)
  rw [div_le_iff₀ (by positivity)] at hN
  have q' := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ ε*Real.log (2/rho))
  rw [le_div_iff₀ p]
  refine le_of_mul_le_mul_right ?_ sp
  have e : bet l*Real.log (2/rho) = Real.log (l/rho) := div_mul_cancel₀ _ sp.ne'
  have : (bet l-ε)*((H+m : ℕ) : ℝ)*Real.log (2/rho) = ((H+m : ℕ) : ℝ)*Real.log (l/rho)-
      ((H+m : ℕ) : ℝ)*(ε*Real.log (2/rho)) := by rw [← e]; ring
  rw [this]
  push_cast at *
  linarith

/-- **Hypothesis (P)** implies uniform balance. -/
theorem hypothesis_P (G : Gr l L Cp) (hl : 1 < l) (hL : 0 < L) (h0 : 0 < θ) (h1 : θ < 1)
    (P : liminf (fun n : ℕ => (BB θ n : ℝ)/n) atTop < bet l) : DX = 0 := by
  by_contra hd; exact (theorem_one G hl hL h0 h1 hd).not_gt P

/-- Condition (2) of Corollary 4 at the height h. -/
def Two (θ : ℝ) (h : ℕ) : Prop := 1 ≤ h ∧ min (fb false h) (fb true h) < θ*max (fb false h) (fb true h)

open Classical in
/-- **Corollary 4**, density form. -/
theorem corollary_four_density (G : Gr l L Cp) (hl : 1 < l) (hL : 0 < L) (h0 : 0 < θ) (h1 : θ < 1)
    (P : 1-bet l < limsup (fun n : ℕ => (((Finset.range n).filter (Two θ)).card : ℝ)/n) atTop) :
    DX = 0 := by
  by_contra hd
  refine P.not_ge ?_
  have T := theorem_one G hl hL h0 h1 hd
  have bo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (BB θ n : ℝ)/n) :=
    isBoundedUnder_of ⟨0,fun n => by positivity⟩
  have co : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (((Finset.range n).filter (Two θ)).card : ℝ)/n) :=
    (isBoundedUnder_of ⟨0,fun n => by positivity⟩ :
      IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
  refine le_of_forall_pos_le_add fun ε he => limsup_le_of_le co ?_
  filter_upwards [eventually_lt_of_lt_liminf (show bet l-ε < _ by linarith) bo,
    eventually_gt_atTop 0] with n hn np
  have p : (0 : ℝ) < n := Nat.cast_pos.2 np
  have c : ((Finset.range n).filter (Two θ)).card+BB θ n ≤ n := by
    have e := Finset.card_filter_add_card_filter_not (s := Finset.range n) (Two θ)
    rw [Finset.card_range] at e
    have : BB θ n ≤ ((Finset.range n).filter fun i => ¬Two θ i).card := by
      unfold BB pc
      refine Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => ?_)
      rw [Nat.zero_add] at hi
      exact fun k => corollary_four_unpaired k.2 hi
    omega
  have c : (((Finset.range n).filter (Two θ)).card : ℝ)+BB θ n ≤ n := by exact_mod_cast c
  rw [lt_div_iff₀ p] at hn
  rw [div_le_iff₀ p]; linarith

/-- **Corollary 4**, block form. -/
theorem corollary_four_block (G : Gr l L Cp) (hl : rho < l) (hL : 0 < L) (h0 : 0 < θ) (h1 : θ < 1)
    (F : ∀ N : ℕ, ∃ H, N ≤ H ∧ ∀ h : ℕ, H ≤ h → (h : ℝ) ≤ (1+kap l L)*H+CC l Cp → Two θ h) :
    DX = 0 := theorem_two_balance G hl hL h0 h1 fun N => by
  obtain ⟨H,a,b⟩ := F N
  exact ⟨H,a,fun h x y => corollary_four_unpaired (b h x y).2⟩

/-! ### The constants of the first row -/

lemma log_lt {x y : ℝ} (p q : ℕ) (hy : 0 < y) (h : y^p < x^q) :
    p*Real.log y < q*Real.log x := by
  rw [← Real.log_pow,← Real.log_pow]; exact Real.log_lt_log (by positivity) h

/-- log(a/ρ) against log(b/ρ), through the upper bound for ρ. -/
lemma log_div_lt {a b : ℝ} (ha : 0 < a) (p k : ℕ) (h : a^p*1.324718^k < b^(p+k)) :
    p*Real.log (a/rho) < (p+k : ℕ)*Real.log (b/rho) := by
  have r := rho_pos
  refine log_lt p (p+k) (by positivity) ?_
  rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
  have : rho^k ≤ 1.324718^k := by gcongr; exact rho_high
  calc a^p*rho^(p+k) = a^p*rho^k*rho^p := by ring
    _ ≤ a^p*1.324718^k*rho^p := by gcongr
    _ < _ := by gcongr

lemma ratio_low {l : ℝ} (h : 0 < l) : l/1.324718 ≤ l/rho :=
  div_le_div_of_nonneg_left h.le rho_pos rho_high

/-- log y against log(l/ρ). -/
lemma log_ratio {l y : ℝ} (hl : 0 < l) (hy : 0 < y) (p q : ℕ) (h : y^p < (l/1.324718)^q) :
    p*Real.log y < q*Real.log (l/rho) :=
  log_lt p q hy (h.trans_le (pow_le_pow_left₀ (by positivity) (ratio_low hl) q))

theorem bet_hand : 0.2634 < bet 1.4766 := by
  have a := log_div_lt (a := 2) (b := 1.4766) (by norm_num) 44 123 (by norm_num)
  unfold bet
  have sp : 0 < Real.log (2/rho) := Real.log_pos sig_one
  rw [lt_div_iff₀ sp]
  push_cast at a
  linarith

theorem kap_hand : kap 1.4766 1.5234 < 0.288 := by
  have lp : 0 < Real.log (1.4766/rho) :=
    Real.log_pos (by rw [one_lt_div rho_pos]; linarith [rho_high])
  have a := log_ratio (l := 1.4766) (y := 1.5234/1.4766) (by norm_num) (by norm_num) 66 19
    (by norm_num)
  unfold kap
  rw [div_lt_iff₀ lp]
  push_cast at a
  linarith

/-- **Theorem 1 by hand**: the lower density is greater than .2634. -/
theorem theorem_one_hand (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) :
    0.2634 < liminf (fun n : ℕ => (BB θ n : ℝ)/n) atTop := by
  obtain ⟨Cp,G⟩ := gr_hand
  exact bet_hand.trans_le (theorem_one G (by norm_num) (by norm_num) h0 h1 hd)

/-- **Theorem 2 by hand**: a block [H, 1.288H+C] without a paired height, at arbitrarily high H,
gives balance. The constant C is the same for all θ. -/
theorem theorem_two_hand : ∃ C : ℝ, ∀ θ : ℝ, 0 < θ → θ < 1 →
    (∀ N : ℕ, ∃ H, N ≤ H ∧ ∀ h : ℕ, H ≤ h → (h : ℝ) ≤ 1.288*H+C → ¬Pair θ h) → DX = 0 := by
  obtain ⟨Cp,G⟩ := gr_hand
  refine ⟨CC 1.4766 Cp,fun θ h0 h1 F => theorem_two_balance G (by linarith [rho_high])
    (by norm_num) h0 h1 fun N => ?_⟩
  obtain ⟨H,a,b⟩ := F N
  refine ⟨H,a,fun h x y => b h x (y.trans ?_)⟩
  have := mul_le_mul_of_nonneg_right kap_hand.le (Nat.cast_nonneg (α := ℝ) H)
  linarith

end Kol.Nb
