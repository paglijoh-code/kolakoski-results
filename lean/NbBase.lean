import OhCor
import FLWord

/-!
# extreme-neighbours: paired heights, Proposition 3, Corollary 4, and the finite letter band

`Oh.del h` is f_h and `Oh.DX` is d. A column is a ray; only its first h letters matter for `psi h`.
`Lc.g true c` is the column g₂c of the right neighbour, `C c` the column with every letter changed.
-/

namespace Kol.Nb
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Oh Filter Topology

variable {θ : ℝ} {h m n : ℕ} {c w y z : Ray} {u v : List Bool}

/-- The same strict sign. -/
def Same (a b : ℝ) : Prop := (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)

/-- The height h is paired for θ. -/
def Pair (θ : ℝ) (h : ℕ) : Prop := ∃ c : Ray, Same (psi h c) (psi h (Lc.g true c)) ∧
  θ*del h ≤ |psi h c| ∧ θ*del h ≤ |psi h (Lc.g true c)|

/-- **(3)**: the left neighbour, read backwards, has the column C(g₂c). -/
theorem three (h : ℕ) (c : Ray) : psi h (C (Lc.g true c)) = psi h c := psi_rev h c

/-- Pairs in terms of complementary columns. -/
theorem pair_iff : Pair θ h ↔ ∃ w : Ray, Same (psi h w) (psi h (C w)) ∧
    θ*del h ≤ |psi h w| ∧ θ*del h ≤ |psi h (C w)| := by
  constructor
  · rintro ⟨c,s,a,b⟩
    refine ⟨Lc.g true c,?_,b,by rw [three]; exact a⟩
    rw [three]; exact s.imp And.symm And.symm
  · rintro ⟨w,s,a,b⟩
    refine ⟨C (Lc.g true (C w)),?_,?_,?_⟩
    · rw [three,g_inv]; exact s.imp And.symm And.symm
    · rw [three]; exact b
    · rw [g_inv]; exact a

lemma gap (h0 : 0 ≤ θ) (hp : ¬Pair θ h) (c : Ray) (hc : θ*del h ≤ |psi h c|) :
    |psi h c|-θ*del h ≤ |psi h (Lc.g true c)-psi h (C (Lc.g true c))| := by
  rw [three]
  by_contra! k
  have k' := abs_lt.1 k
  have t : 0 ≤ θ*del h := mul_nonneg h0 (del_nonneg h)
  have p0 : 0 < |psi h c| := by linarith [abs_nonneg (psi h (Lc.g true c)-psi h c)]
  refine hp ⟨c,?_⟩
  obtain p | p := lt_or_gt_of_ne (abs_pos.1 p0)
  · rw [abs_of_neg p] at k' hc ⊢
    have q : psi h (Lc.g true c) < 0 := by linarith
    refine ⟨Or.inr ⟨p,q⟩,hc,?_⟩
    rw [abs_of_neg q]; linarith
  · rw [abs_of_pos p] at k' hc ⊢
    have q : 0 < psi h (Lc.g true c) := by linarith
    refine ⟨Or.inl ⟨p,q⟩,hc,?_⟩
    rw [abs_of_pos q]; linarith

/-- An unpaired height: (1-θ)f_h ≤ e_{h-1}. -/
lemma unpaired_gap (h0 : 0 ≤ θ) (hp : ¬Pair θ (m+1)) :
    (1-θ)*del (m+1) ≤ ee m := by
  have key : del (m+1) ≤ θ*del (m+1)+ee m := del_le fun c => by
    obtain q | q := le_total (θ*del (m+1)) |psi (m+1) c|
    · have := gap h0 hp c q
      have e := eta_le (m+1) (Lc.g true c)
      rw [eta_ee] at e
      linarith
    · linarith [ee_nonneg m]
  linarith

/-- **Proposition 3.** -/
theorem proposition_three (h0 : 0 < θ) (h1 : θ < 1) (hh : 3 ≤ h) (hp : ¬Pair θ h) :
    DX ≤ 7/3*ee (h-1)/(1-θ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h by omega)
  rw [Nat.add_sub_cancel,le_div_iff₀ (by linarith)]
  have a := unpaired_gap h0.le hp
  have b := mul_le_mul_of_nonneg_right (theorem_two_DX hh) (by linarith : 0 ≤ 1-θ)
  linarith

/-- **Proposition 3, the consequence**: the hypothesis says liminf e_{h-1} = 0 along the unpaired
heights. -/
theorem proposition_three_balance (h0 : 0 < θ) (h1 : θ < 1)
    (H : ∀ ε : ℝ, 0 < ε → ∃ᶠ h in atTop, ¬Pair θ h ∧ ee (h-1) < ε) : DX = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) DX_nonneg
  have p : 0 < 1-θ := by linarith
  obtain ⟨h,⟨a,b⟩,hh⟩ := ((H (3/7*(ε*(1-θ))) (by positivity)).and_eventually
    (eventually_ge_atTop 3)).exists
  refine (proposition_three h0 h1 hh a).trans ?_
  rw [div_le_iff₀ p]; linarith

/-- If balance fails but e_m → 0, all large heights are paired. -/
theorem all_paired (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) (e : Tendsto ee atTop (𝓝 0)) :
    ∀ᶠ h in atTop, Pair θ h := by
  by_contra k
  refine hd (proposition_three_balance h0 h1 fun ε he => ?_)
  exact (not_eventually.1 k).and_eventually
    (((tendsto_sub_atTop_nat 1).eventually (e.eventually (gt_mem_nhds he))).mono fun _ q => q)

/-! ### Corollary 4 -/

/-- f_h¹¹ (b = 1) and f_h²² (b = 2): the largest bias over the columns that start with b. -/
noncomputable def fb (b : Bool) (h : ℕ) : ℝ := ⨆ u : Ray, |psi h (co b u)|

lemma le_fb (b : Bool) (h : ℕ) (u : Ray) : |psi h (co b u)| ≤ fb b h :=
  le_ciSup (f := fun u : Ray => |psi h (co b u)|) ⟨1,by rintro _ ⟨y,rfl⟩; exact abs_psi h _⟩ u
lemma le_fb' (h : ℕ) (y : Ray) : |psi h y| ≤ fb (y 0) h := by
  conv_lhs => rw [← co_tl y]
  exact le_fb _ _ _
/-- f_h is the larger of the two. -/
theorem del_fb (h : ℕ) : del h = max (fb false h) (fb true h) := by
  apply le_antisymm
  · refine del_le fun y => (le_fb' h y).trans ?_
    cases y 0
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (ciSup_le fun u => psi_del h _) (ciSup_le fun u => psi_del h _)

/-- **Corollary 4, condition (2)**: such a height is unpaired. -/
theorem corollary_four_unpaired (H : min (fb false h) (fb true h) < θ*max (fb false h) (fb true h)) :
    ¬Pair θ h := by
  rw [pair_iff]
  rw [← del_fb] at H
  rintro ⟨w,-,a,b⟩
  have a' := a.trans (le_fb' h w)
  have b' := b.trans (le_fb' h (C w))
  rw [show C w 0 = !w 0 from rfl] at b'
  generalize w 0 = b at a' b'
  refine H.not_ge (le_min ?_ ?_) <;> cases b <;> assumption

/-! ### The letter band for finite words -/

/-- |#2-#1| ≤ D|u|+K for all smooth words u. -/
def Bd (D K : ℝ) : Prop := ∀ u, DB.Smooth u → |(d u : ℝ)| ≤ D*u.length+K

/-- The next row is as long as the sum of the letters. -/
lemma len_E (b : Bool) (u : List Bool) : 2*((E b u).length : ℝ) = 3*u.length+d u := by
  have a := DZ.length_E' b u
  have c := DZ.count_add u
  have e : (d u : ℤ) = 2*(u.count true : ℤ)-u.length := by unfold d; omega
  rw [a,e]; push_cast; ring

lemma smooth_E (b : Bool) (hu : DB.Smooth u) : DB.Smooth (E b u) :=
  smooth_Ex hu 1 fun _ => b

/-- One step of the fixed point iteration of [FL, Lemma 4], for finite words. -/
lemma band_step {D K G : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ 1) (hK : 0 ≤ K) (B : Bd D K)
    (e : (1-8/(3+D)^2)/(3-D) ≤ G) (g1 : G ≤ 1) : Bd G ((3*K+5)/2+24) := by
  have q0 : 0 ≤ 1-8/(3+D)^2 := by
    rw [sub_nonneg,div_le_one (by positivity)]; nlinarith
  have q1 : 1-8/(3+D)^2 ≤ 1 := by linarith [show 0 ≤ 8/(3+D)^2 by positivity]
  have G0 : 0 ≤ G := (div_nonneg q0 (by linarith)).trans e
  have p : 0 < 3+D := by linarith
  intro u hu
  obtain l | ⟨v,z,hv,l,a⟩ := above hu 3
  · have := DZ.Ray.abs_dR u
    have := mul_nonneg G0 (Nat.cast_nonneg (α := ℝ) u.length)
    norm_num at l
    have : (u.length : ℝ) ≤ 8 := by exact_mod_cast l
    linarith
  have hw := FL.word_band (CX.smooth_nt v hv) (z 2) (z 1) (z 0)
  set w2 := E (z 0) v with e2
  set w1 := E (z 1) w2 with e1
  have s2 : DB.Smooth w2 := smooth_E _ hv
  have s1 : DB.Smooth w1 := smooth_E _ s2
  have eD : Oh.D 3 v z = (d (E (z 2) w1) : ℝ) := rfl
  have eM : Oh.M 3 v z = ((E (z 2) w1).length : ℝ) := rfl
  rw [eD] at a; rw [eM] at l
  have hw' : |2*(d (E (z 2) w1) : ℝ)| ≤ (w1.length : ℝ)-2*v.length+5 := by exact_mod_cast hw
  rw [abs_mul,abs_two] at hw'
  have b1 := (abs_le.1 (B w1 s1)).1
  have b2 := (abs_le.1 (B w2 s2)).2
  have b3 := (abs_le.1 (B v hv)).2
  have l1 := len_E (z 2) w1
  have U1 : (0 : ℝ) ≤ (E (z 2) w1).length := Nat.cast_nonneg _
  have l2 := len_E (z 1) w2
  have l3 := len_E (z 0) v
  rw [← e1] at l2; rw [← e2] at l3
  generalize ((E (z 2) w1).length : ℝ) = U at *
  generalize (w1.length : ℝ) = W at *
  generalize (w2.length : ℝ) = X at *
  generalize (v.length : ℝ) = V at *
  have x1 : (2*W-K)/(3+D) ≤ X := by rw [div_le_iff₀ p]; linarith
  have x2 : (2*X-K)/(3+D) ≤ V := by rw [div_le_iff₀ p]; linarith
  have x3 : W ≤ (2*U+K)/(3-D) := by rw [le_div_iff₀ (by linarith)]; linarith
  have x4 : (2*((2*W-K)/(3+D))-K)/(3+D) ≤ V := le_trans (by gcongr) x2
  have x5 : (2*((2*W-K)/(3+D))-K)/(3+D) = 4/(3+D)^2*W-K*(2/(3+D)^2+1/(3+D)) := by field_simp; ring
  have x6 : 2/(3+D)^2+1/(3+D) ≤ 1 := by
    have : 2/(3+D)^2 ≤ 2/9 := by gcongr; nlinarith
    have : 1/(3+D) ≤ 1/3 := by gcongr; linarith
    linarith
  have x7 := mul_le_mul_of_nonneg_left x6 hK
  have x8 : W-2*V ≤ (1-8/(3+D)^2)*W+2*K := by
    have : 8/(3+D)^2*W = 2*(4/(3+D)^2*W) := by ring
    linarith
  have U0 : 0 ≤ 2*U+K := by linarith
  have x9 : (1-8/(3+D)^2)*W ≤ G*(2*U+K) := by
    refine (mul_le_mul_of_nonneg_left x3 q0).trans ?_
    rw [← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right e U0
  have y1 := mul_le_mul_of_nonneg_right g1 hK
  have y2 := mul_le_mul_of_nonneg_left l G0
  norm_num at a
  linarith

/-- **[FL, Lemma 4] for finite words**: |#2-#1| ≤ .0468|u|+K, so the sum of the letters lies between
1.4766|u|-K and 1.5234|u|+K. -/
theorem band_word : ∃ K : ℝ, 0 ≤ K ∧ Bd (468/10000) K := by
  have st {D G : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ 1) (e : (1-8/(3+D)^2)/(3-D) ≤ G) (g1 : G ≤ 1) :
      (∃ K : ℝ, 0 ≤ K ∧ Bd D K) → ∃ K : ℝ, 0 ≤ K ∧ Bd G K := fun ⟨_,k,b⟩ =>
    ⟨_,by linarith,band_step h0 h1 k b e g1⟩
  have a0 : ∃ K : ℝ, 0 ≤ K ∧ Bd 1 K := ⟨0,le_rfl,fun u _ => by simpa using DZ.Ray.abs_dR u⟩
  have h0 := st (G := 1/3) (by norm_num) le_rfl (by norm_num) (by norm_num) a0
  have h1 := st (G := 21/200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0
  have h2 := st (G := 14699/250000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  have h3 := st (G := 9857/200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  have h4 := st (G := 9463/200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3
  have h5 := st (G := 46907/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4
  have h6 := st (G := 23411/500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5
  have h7 := st (G := 9361/200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6
  have h8 := st (G := 46801/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h7
  exact st (G := 468/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h8

/-! ### Lemma 1: growth -/

/-- The constants λ, Λ, C₊ of the note: the mean letter of a smooth word of length ℓ lies between
λ-o(1) and Λ+o(1), and every n-tile has length at most C₊Λⁿ. -/
structure Gr (l L Cp : ℝ) : Prop where
  low : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ u, DB.Smooth u → N ≤ u.length → (l-δ)*u.length ≤ valsum u
  high : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ u, DB.Smooth u → N ≤ u.length → (valsum u : ℝ) ≤ (L+δ)*u.length
  up : ∀ n a y, M n [a] y ≤ Cp*L^n

lemma len_M (n : ℕ) (v : List Bool) (y : Ray) : M (n+1) v y = valsum (Ex n v y) := by
  unfold M; rw [Ex_snoc,length_E]

lemma sum_d (u : List Bool) : 2*(valsum u : ℝ) = 3*u.length+d u := by
  have := len_E true u; rwa [length_E] at this

/-- A bound D|u|+K for the discrepancy gives λ = (3-D)/2, Λ = (3+D)/2 and C₊ = 1+K/(1+D). -/
theorem Bd.gr {D K : ℝ} (B : Bd D K) (h0 : 0 ≤ D) (hK : 0 ≤ K) :
    Gr ((3-D)/2) ((3+D)/2) (1+K/(1+D)) := by
  have far {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ u : List Bool, N ≤ u.length → K ≤ δ*u.length := by
    obtain ⟨N,hN⟩ := exists_nat_ge (K/δ)
    refine ⟨N,fun u hu => ?_⟩
    rw [div_le_iff₀ hδ] at hN
    have := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).2 hu) hδ.le
    linarith
  constructor
  · intro δ hδ
    obtain ⟨N,hN⟩ := far hδ
    refine ⟨N,fun u su hu => ?_⟩
    have := (abs_le.1 (B u su)).1
    have := sum_d u
    linarith [hN u hu]
  · intro δ hδ
    obtain ⟨N,hN⟩ := far hδ
    refine ⟨N,fun u su hu => ?_⟩
    have := (abs_le.1 (B u su)).2
    have := sum_d u
    linarith [hN u hu]
  · intro n a y
    have e : K/(1+D)*(1+D) = K := div_mul_cancel₀ _ (by linarith)
    have c0 : 0 ≤ K/(1+D) := div_nonneg hK (by linarith)
    set c := K/(1+D)
    have : M n [a] y+c ≤ (1+c)*((3+D)/2)^n := by
      induction n with
      | zero => simp [M,Ex]
      | succ n ih =>
        have a' : |(d (Ex n [a] y) : ℝ)| ≤ D*M n [a] y+K := B _ (smooth_Ex (smooth_one a) n y)
        have a' := (abs_le.1 a').2
        have b := sum_d (Ex n [a] y)
        rw [← len_M] at b
        change 2*M (n+1) [a] y = 3*M n [a] y+_ at b
        have i := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ (3+D)/2)
        rw [pow_succ']
        nlinarith
    linarith

variable {l L Cp : ℝ}

lemma M_ge (v : List Bool) (y : Ray) : ∀ n, (v.length : ℝ) ≤ M n v y
  | 0 => le_rfl
  | n+1 => (M_ge v y n).trans (by
    rw [len_M]; exact Nat.cast_le.2 (length_le_valsum _))

/-- **Lemma 1**, lower half: liminf L/M ≥ λⁿ, uniformly. -/
theorem Gr.grow (G : Gr l L Cp) (hl : 0 < l) (n : ℕ) {t : ℝ} (ht : t < l^n) : ∃ N : ℕ,
    ∀ v, DB.Smooth v → N ≤ v.length → ∀ y, t*v.length ≤ M n v y := by
  have c : Tendsto (fun δ : ℝ => (l-δ)^n) (𝓝[>] 0) (𝓝 (l^n)) := by
    have : ContinuousAt (fun δ : ℝ => (l-δ)^n) 0 := by fun_prop
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  obtain ⟨δ,⟨h1,h2⟩,h3⟩ := (((c.eventually (lt_mem_nhds ht)).and (nhdsWithin_le_nhds
    (gt_mem_nhds hl))).and self_mem_nhdsWithin).exists
  obtain ⟨N,hN⟩ := G.low δ h3
  refine ⟨N,fun v hv hv' y => ?_⟩
  have key : ∀ m, (l-δ)^m*v.length ≤ M m v y := by
    intro m
    induction m with
    | zero => simp [M,Ex]
    | succ m ih =>
      have a := hN _ (smooth_Ex hv m y) (Nat.cast_le.1 ((Nat.cast_le.2 hv').trans (M_ge v y m)))
      rw [← len_M] at a
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans a
  exact (mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg _)).trans (key n)

/-- **Lemma 1**, upper half: limsup L/M ≤ Λⁿ, uniformly. -/
theorem Gr.grow' (G : Gr l L Cp) (hL : 0 < L) (n : ℕ) {t : ℝ} (ht : L^n < t) : ∃ N : ℕ,
    ∀ v, DB.Smooth v → N ≤ v.length → ∀ y, M n v y ≤ t*v.length := by
  have c : Tendsto (fun δ : ℝ => (L+δ)^n) (𝓝[>] 0) (𝓝 (L^n)) := by
    have : ContinuousAt (fun δ : ℝ => (L+δ)^n) 0 := by fun_prop
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  obtain ⟨δ,h1,h3⟩ := ((c.eventually (gt_mem_nhds ht)).and self_mem_nhdsWithin).exists
  have h3 : 0 < δ := h3
  obtain ⟨N,hN⟩ := G.high δ h3
  refine ⟨N,fun v hv hv' y => ?_⟩
  have key : ∀ m, M m v y ≤ (L+δ)^m*v.length := by
    intro m
    induction m with
    | zero => simp [M,Ex]
    | succ m ih =>
      have a := hN _ (smooth_Ex hv m y) (Nat.cast_le.1 ((Nat.cast_le.2 hv').trans (M_ge v y m)))
      rw [← len_M] at a
      rw [pow_succ',mul_assoc]
      exact a.trans (mul_le_mul_of_nonneg_left ih (by linarith))
  exact (key n).trans (mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg _))

/-- **The first row of the table**: λ = 1.4766, Λ = 1.5234 and some C₊. -/
theorem gr_hand : ∃ Cp : ℝ, Gr 1.4766 1.5234 Cp := by
  obtain ⟨K,hK,B⟩ := band_word
  have := B.gr (by norm_num) hK
  norm_num at this ⊢
  exact ⟨_,this⟩

end Kol.Nb
