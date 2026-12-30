import NbEn

/-!
# extreme-neighbours, Theorem 5

If balance fails, the series Σ 1/(M(t)(1+log M(t))) over the unpaired heights converges. So bounded M
leaves finitely many unpaired heights, and M(T)(1+log M(T)) = O(T) gives them density zero.
The energies are those of one long tile; no invariant law is used.
-/

namespace Kol.Nb
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Oh Filter Topology

variable {θ l L Cp : ℝ} {H n t : ℕ}

/-! ### A sum over windows -/

lemma window {J : ℕ → ℕ} {w : ℕ → ℝ} {A0 : ℝ} (U : Finset ℕ) (S : ℕ)
    (w0 : ∀ i, 0 ≤ w i) (Jp : ∀ t ∈ U, 0 < J t)
    (Jm : ∀ t ∈ U, ∀ i, t ≤ i → J t ≤ J i)
    (JA : ∀ t ∈ U, ∀ i, t ≤ i → i < t+J t → (J i : ℝ) ≤ A0*J t)
    (HU : ∀ t ∈ U, H ≤ t ∧ t+J t ≤ S) (A00 : 0 ≤ A0) :
    ∑ t ∈ U, (∑ i ∈ Finset.Ico t (t+J t), w i)/J t ≤ A0*∑ i ∈ Finset.Ico H S, w i := by
  have e : ∀ t ∈ U, (∑ i ∈ Finset.Ico t (t+J t), w i)/J t =
      ∑ i ∈ Finset.Ico H S, if t ≤ i ∧ i < t+J t then w i/J t else 0 := fun t ht => by
    rw [Finset.sum_div,← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    have := HU t ht
    simp only [Finset.mem_Ico,Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl e,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter]
  set V := U.filter fun t => t ≤ i ∧ i < t+J t with hV
  obtain h | h := V.eq_empty_or_nonempty
  · rw [h,Finset.sum_empty]; exact mul_nonneg A00 (w0 i)
  have Ji : 0 < J i := by
    obtain ⟨t,ht⟩ := h
    rw [hV,Finset.mem_filter] at ht
    exact (Jp t ht.1).trans_le (Jm t ht.1 i ht.2.1)
  have Ji' : (0 : ℝ) < J i := Nat.cast_pos.2 Ji
  have card : V.card ≤ J i := by
    have : V ⊆ Finset.Ico (i+1-J i) (i+1) := fun t ht => by
      rw [hV,Finset.mem_filter] at ht
      have := Jm t ht.1 i ht.2.1
      rw [Finset.mem_Ico]; omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this; omega
  have one : ∀ t ∈ V, w i/J t ≤ A0*w i/J i := fun t ht => by
    rw [hV,Finset.mem_filter] at ht
    have p : (0 : ℝ) < J t := Nat.cast_pos.2 (Jp t ht.1)
    rw [div_le_div_iff₀ p Ji']
    have := mul_le_mul_of_nonneg_left (JA t ht.1 i ht.2.1 ht.2.2) (w0 i)
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ one).trans ?_
  rw [nsmul_eq_mul]
  have q : 0 ≤ A0*w i/J i := div_nonneg (mul_nonneg A00 (w0 i)) Ji'.le
  calc (V.card : ℝ)*(A0*w i/J i) ≤ J i*(A0*w i/J i) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) q
    _ = A0*w i := by field_simp

/-! ### The number of steps j_t -/

/-- j_t. -/
noncomputable def jt (l : ℝ) (t : ℕ) : ℕ := ⌈Real.log (3380*ra t)/Real.log l⌉₊

section
variable (hl : 1 < l)
include hl

lemma jt_pow (t : ℕ) : 3380*ra t ≤ l^jt l t := by
  have ll := Real.log_pos hl
  have p : 0 < 3380*ra t := by linarith [ra_one t]
  rw [← Real.log_le_log_iff p (by positivity),Real.log_pow]
  exact (div_le_iff₀ ll).1 (Nat.le_ceil _)
lemma jt_pos (t : ℕ) : 0 < jt l t :=
  Nat.ceil_pos.2 (div_pos (Real.log_pos (by linarith [ra_one t])) (Real.log_pos hl))
lemma jt_lt (t : ℕ) : (jt l t : ℝ) ≤ Real.log (3380*ra t)/Real.log l+1 :=
  (Nat.ceil_lt_add_one (Nat.ceil_pos.1 (jt_pos hl t)).le).le
lemma jt_mono {i : ℕ} (h1 : 1 ≤ t) (h : t ≤ i) : jt l t ≤ jt l i := by
  have := Real.log_pos hl
  have := ra_one t
  unfold jt; gcongr; exact ra_mono h1 h
lemma jt_slow {i : ℕ} (h : t ≤ i) (h' : i < t+jt l t) :
    (jt l i : ℝ) ≤ (2+Real.log 2/Real.log l)*jt l t := by
  have ll := Real.log_pos hl
  have l2 := Real.log_pos (one_lt_two (α := ℝ))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have p := ra_one t
  have p' := ra_one (t+k)
  have a : Real.log (3380*ra (t+k)) ≤ k*Real.log 2+Real.log (3380*ra t) := by
    rw [← Real.log_pow,← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    linarith [ra_pow t k]
  have b : Real.log (3380*ra t)/Real.log l ≤ jt l t := Nat.le_ceil _
  have c := jt_lt hl (t+k)
  have k1 : (k : ℝ) ≤ jt l t := Nat.cast_le.2 (by omega)
  have j1 : (1 : ℝ) ≤ jt l t := by exact_mod_cast jt_pos hl t
  have e : Real.log (3380*ra (t+k))/Real.log l ≤
      k*(Real.log 2/Real.log l)+Real.log (3380*ra t)/Real.log l := by
    rw [← mul_div_assoc,← add_div]; gcongr
  have := mul_le_mul_of_nonneg_right k1 (div_pos l2 ll).le
  linarith
lemma jt_log (t : ℕ) : (jt l t : ℝ) ≤
    (1+(1+Real.log 3380)/Real.log l)*(1+Real.log (ra t)) := by
  have ll := Real.log_pos hl
  have p := ra_one t
  have c := jt_lt hl t
  rw [Real.log_mul (by norm_num) (by positivity),add_div] at c
  have q := Real.log_nonneg p
  have r : 0 < Real.log 3380 := Real.log_pos (by norm_num)
  have e : (1+(1+Real.log 3380)/Real.log l)*(1+Real.log (ra t)) = Real.log 3380/Real.log l+
      Real.log (ra t)/Real.log l+1+(1/Real.log l+Real.log (ra t)+
      Real.log 3380/Real.log l*Real.log (ra t)) := by field_simp; ring
  rw [e]
  have : 0 ≤ 1/Real.log l+Real.log (ra t)+Real.log 3380/Real.log l*Real.log (ra t) := by positivity
  linarith

end

/-! ### The energies of one long tile -/

/-- Growth at all heights up to S at once. -/
lemma Gr.grow_all (G : Gr l L Cp) (hl : 1 < l) (S : ℕ) : ∃ N : ℕ, ∀ h ≤ S, ∀ v, DB.Smooth v →
    N ≤ v.length → ∀ y, 4/5*l^h*v.length ≤ M h v y := by
  have l0 : 0 < l := by linarith
  have less (k : ℕ) : 4/5*l^k < l^k := by linarith [pow_pos l0 k]
  choose N hN using fun h => G.grow l0 h (less h)
  refine ⟨(Finset.range (S+1)).sup N,fun h hh v sv hv y => hN h v sv (le_trans ?_ hv) y⟩
  exact Finset.le_sup (f := N) (Finset.mem_range.2 (by omega))

/-- Energy at height H from above. -/
lemma en_le {g A : ℝ} (g0 : 0 ≤ g) (g2 : g ≤ 2) (A0 : 0 ≤ A)
    (hD : ∀ e y, |D t [e] y| ≤ g*M t [e] y+A) : ∀ (v : List Bool) (y : Ray),
    en t v y ≤ g^2*M t v y+3*A*v.length
  | [],y => by simp [en,M_nil]
  | c::v,y => by
    rw [show c::v = [c]++v from rfl,en_app,M_app,length_append,length_singleton,en_one]
    have r := en_le g0 g2 A0 hD v (cr [c] y)
    have p := M_pos t c y
    have a := hD c y
    have b := D_le_M t [c] y
    have : D t [c] y^2/M t [c] y ≤ g^2*M t [c] y+3*A := by
      rw [div_le_iff₀ p,← sq_abs]
      have h1 := mul_le_mul_of_nonneg_left a (abs_nonneg (D t [c] y))
      have h2 := mul_le_mul_of_nonneg_left a (mul_nonneg g0 p.le)
      have h3 := mul_le_mul_of_nonneg_left b A0
      have h4 := mul_le_mul_of_nonneg_right g2 (mul_nonneg A0 p.le)
      nlinarith
    push_cast; linarith

/-- Energy from below. -/
lemma en_ge (g : ℝ) (t : ℕ) (v : List Bool) (y : Ray) : 2*g*D t v y-g^2*M t v y ≤ en t v y := by
  have := var_nonneg g t v y
  unfold var at this; linarith

/-- **Theorem 5**, before summation by parts: for every η > 0 the gains above H₀ are small in total. -/
theorem five_core (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) : ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η →
    ∃ H₀ : ℕ, ∀ H, H₀ ≤ H → ∀ U : Finset ℕ, (∀ t ∈ U, H ≤ t ∧ ¬Pair θ t) →
      ∑ t ∈ U, 1/(ra t*(1+Real.log (ra t))) ≤ A*η := by
  obtain ⟨Cp,G⟩ := gr_hand
  obtain ⟨l,hl'⟩ : ∃ l : ℝ, l = 1.4766 := ⟨_,rfl⟩
  rw [← hl'] at G
  have hl : 1 < l := by rw [hl']; norm_num
  have l0 : 0 < l := by linarith
  have ll := Real.log_pos hl
  have l2 := Real.log_pos (one_lt_two (α := ℝ))
  have l3 : 0 < Real.log 3380 := Real.log_pos (by norm_num)
  have d0 : 0 < DX := lt_of_le_of_ne DX_nonneg hd.symm
  have d1 : DX ≤ 1 := DX_le (c := 1) (C := 0) fun u _ => by
    have := DZ.Ray.abs_dR u; linarith
  set r := (1-θ)*DX/3 with hr
  have r0 : 0 < r := by have : 0 < 1-θ := by linarith
                        positivity
  set A0 := 2+Real.log 2/Real.log l
  set A1 := 1+(1+Real.log 3380)/Real.log l
  have A00 : 0 < A0 := by positivity
  have A10 : 0 < A1 := by positivity
  refine ⟨A1*(52/r^2*(A0*6)),by positivity,fun η hη => ?_⟩
  set ε := min (min η 1) (r/12) with hε
  have e0 : 0 < ε := by positivity
  have e1 : ε ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ r/12 := min_le_right _ _
  set g := DX+ε with hg
  obtain ⟨A,hA⟩ := long_words (show DX < g by linarith)
  have A0' : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hC : ∀ u, DB.Smooth u → |(d u : ℝ)| ≤ g*u.length+A := fun u hu => by
    have q := mul_nonneg (add_pos d0 e0).le (Nat.cast_nonneg (α := ℝ) u.length)
    obtain k | k := le_total A u.length
    · linarith [hA u hu k]
    · linarith [DZ.Ray.abs_dR u,(Nat.cast_le (α := ℝ)).2 k]
  have hDa : ∀ t e y, |D t [e] y| ≤ g*M t [e] y+A := fun t e y => hC _ (smooth_Ex (smooth_one e) t y)
  obtain ⟨H1,hH1⟩ := eventually_atTop.1 (del_ev (show DX < g by linarith))
  obtain ⟨H2,hH2⟩ := pow_unbounded_of_one_lt (15*A/(4*ε)) hl
  refine ⟨max 1 (max H1 H2),fun H hH U hU => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨H3,hH1',hH2'⟩ := hH
  -- the top
  set S := H+U.sup fun t => t+jt l t with hS
  have US : ∀ t ∈ U, t+jt l t ≤ S := fun t ht => by
    have := Finset.le_sup (f := fun t => t+jt l t) ht
    omega
  obtain ⟨N1,low⟩ := G.grow_all hl S
  obtain ⟨N,hN⟩ := tall (max 26 N1 : ℕ)
  obtain ⟨T,hT,x,hx⟩ := high e0 (N+S)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show S ≤ T by omega)
  have hm := Nat.cast_le.1 (hN m (by omega) x)
  set v := ex m x with hv
  have sv : DB.Smooth v := smooth_Ex (smooth_one true) m x
  have eT : ex (m+S) x = Ex S v (sh m x) := Ex_add m S [true] x
  set z := sh m x
  have eD : D S v z = psi (m+S) x*M S v z := by unfold D M; rw [← eT]; exact d_ex _ _
  set Len := M S v z with hLen
  have Lp : 0 < Len := by
    have a := M_ge v z S
    have : (26 : ℝ) ≤ v.length := by exact_mod_cast (le_max_left _ _).trans hm
    linarith
  have hD : (DX-ε)*Len ≤ D S v z := by rw [eD]; exact mul_le_mul_of_nonneg_right hx.le Lp.le
  -- the rows
  let W : ℕ → List Bool := fun t => Ex (S-t) v z
  let zz : ℕ → Ray := fun t => sh (S-t) z
  have sW : ∀ t, DB.Smooth (W t) := fun t => smooth_Ex sv _ z
  have lW : ∀ t, max 26 N1 ≤ (W t).length := fun t =>
    hm.trans (Nat.cast_le.1 (M_ge v z (S-t)))
  have MW : ∀ t ≤ S, M t (W t) (zz t) = Len := fun t ht => by
    rw [M_add,Nat.add_sub_cancel' ht]
  have DW : ∀ t ≤ S, D t (W t) (zz t) = D S v z := fun t ht => by
    rw [D_add,Nat.add_sub_cancel' ht]
  set e : ℕ → ℝ := fun t => en t (W t) (zz t) with he
  have step : ∀ t j, t+j ≤ S → ej t j (W (t+j)) (zz (t+j)) = e t := fun t j h => by
    have := ej_add t (S-(t+j)) j v z
    rw [show S-(t+j)+j = S-t by omega] at this
    exact this.symm
  have cnt : ∀ t, H ≤ t → t ≤ S → 3*A*(W t).length ≤ ε*Len := fun t h h' => by
    have a := low t h' (W t) (sW t) ((le_max_right _ _).trans (lW t)) (zz t)
    rw [MW t h'] at a
    have b := hH2.le.trans (pow_le_pow_right₀ hl.le (hH2'.trans h))
    rw [div_le_iff₀ (by positivity)] at b
    have c := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) (W t).length)
    have := mul_le_mul_of_nonneg_left a e0.le
    linarith
  -- total energy
  have HS : H ≤ S := by omega
  have total : e H-e S ≤ 6*ε*Len := by
    have a := en_le (add_pos d0 e0).le (by linarith : g ≤ 2) A0' (hDa H) (W H) (zz H)
    have b := en_ge DX S (W S) (zz S)
    rw [MW S le_rfl,DW S le_rfl] at b
    rw [MW H HS] at a
    have c := cnt H le_rfl HS
    have i := mul_le_mul_of_nonneg_left hD d0.le
    have j : (4*DX+ε)*(ε*Len) ≤ 5*(ε*Len) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    change en H (W H) (zz H)-en S (W S) (zz S) ≤ _
    have k : g^2 = DX^2+2*DX*ε+ε^2 := by rw [hg]; ring
    rw [k] at a
    linarith
  -- one unpaired height
  have single : ∀ t ∈ U, r^2/(52*ra t)*Len ≤ e t-e (t+jt l t) := fun t ht => by
    have rp := ra_one t
    have tS := US t ht
    have h := hU t ht
    set j := jt l t
    have a0 : 0 < θ*DX+r := by positivity
    have k := gain (j := j) (G := g) h.2 a0 (b := θ*DX+r+r) (by
        have := mul_le_mul_of_nonneg_left (hH1 t (by omega)) h0.le
        have := mul_le_mul_of_nonneg_right h1.le e0.le
        rw [hg] at *; linarith) r0 rfl (by rw [hg,hr] at *; linarith) A0'
      (fun e y => (le_abs_self _).trans (hDa _ e y)) (W (t+j)) (zz (t+j))
    rw [step t j tS,MW _ tS,DW _ tS] at k
    refine le_trans ?_ k
    have s1 := cnt (t+j) (by omega) tS
    -- few short tiles
    have s2 : 104*(hi t*(W (t+j)).length) ≤ Len := by
      have p := M_lo t (sW t) ((le_max_left _ _).trans (lW t)) (zz t)
      rw [MW t (by omega)] at p
      have q := low j (by omega) (W (t+j)) (sW _) ((le_max_right _ _).trans (lW _)) (zz (t+j))
      have q' : M j (W (t+j)) (zz (t+j)) = (W t).length := by
        change ((Ex j (Ex (S-(t+j)) v z) (sh (S-(t+j)) z)).length : ℝ) = _
        rw [← Ex_add,show S-(t+j)+j = S-t by omega]
      rw [q'] at q
      have u := jt_pow hl t
      have u' : lo t*ra t = hi t := mul_div_cancel₀ _ (lo_pos t).ne'
      have w0 : (0 : ℝ) ≤ (W (t+j)).length := Nat.cast_nonneg _
      have x1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u w0) (lo_pos t).le
      have x2 := mul_le_mul_of_nonneg_left q (lo_pos t).le
      have x3 : lo t*(3380*ra t*(W (t+j)).length) = 3380*(hi t*(W (t+j)).length) := by
        rw [← u']; ring
      rw [x3] at x1
      linarith
    have s3 : (g*Len-D S v z+A*(W (t+j)).length)/r ≤ Len/4 := by
      rw [div_le_iff₀ r0]
      have := mul_le_mul_of_nonneg_right e3 Lp.le
      have := mul_pos r0 Lp
      rw [hg]; linarith
    have c0 : 0 ≤ r^2/(26*ra t) := by positivity
    calc r^2/(52*ra t)*Len = r^2/(26*ra t)*(Len/2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) c0
  -- summation
  set w : ℕ → ℝ := fun i => if i < S then (e i-e (i+1))/Len else 0 with hw
  have w0 : ∀ i, 0 ≤ w i := fun i => by
    rw [hw]; dsimp only
    split_ifs with h
    · refine div_nonneg (sub_nonneg.2 ?_) Lp.le
      rw [← step i 1 h]; exact refine_le i 1 _ _
    · exact le_rfl
  have tel : ∀ a b, a ≤ b → b ≤ S → ∑ i ∈ Finset.Ico a b, w i = (e a-e b)/Len := fun a b h h' => by
    induction b, h using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      rw [Finset.sum_Ico_succ_top h,ih (by omega),hw]; dsimp only
      rw [ite_eq_left (by omega : b < S)]; ring
  have win := window (H := H) (J := jt l) (w := w) (A0 := A0) U S w0 (fun t _ => jt_pos hl t)
    (fun t ht i h => jt_mono hl (H3.trans (hU t ht).1) h) (fun t _ i h h' => jt_slow hl h h')
    (fun t ht => ⟨(hU t ht).1,US t ht⟩) A00.le
  rw [tel H S HS le_rfl] at win
  have each : ∀ t ∈ U, 1/(ra t*(1+Real.log (ra t))) ≤
      A1*(52/r^2)*((∑ i ∈ Finset.Ico t (t+jt l t), w i)/jt l t) := fun t ht => by
    have rp := ra_one t
    have rp0 : 0 < ra t := by linarith
    have q := Real.log_nonneg rp
    have jp : (0 : ℝ) < jt l t := Nat.cast_pos.2 (jt_pos hl t)
    have s := single t ht
    have s' : r^2/(52*ra t) ≤ (e t-e (t+jt l t))/Len := (le_div_iff₀ Lp).2 s
    rw [tel t _ (by omega) (US t ht)]
    calc 1/(ra t*(1+Real.log (ra t))) ≤ A1/(ra t*jt l t) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [mul_le_mul_of_nonneg_left (jt_log hl t) rp0.le]
      _ = A1*(52/r^2)*(r^2/(52*ra t)/jt l t) := by field_simp
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum]
  have fin : (e H-e S)/Len ≤ 6*η := by
    rw [div_le_iff₀ Lp]
    exact total.trans (mul_le_mul_of_nonneg_right (by linarith) Lp.le)
  calc A1*(52/r^2)*_ ≤ A1*(52/r^2)*(A0*((e H-e S)/Len)) := by gcongr
    _ ≤ A1*(52/r^2)*(A0*(6*η)) := by gcongr
    _ = _ := by ring

/-- The summand of Theorem 5. -/
noncomputable def uw (t : ℕ) : ℝ := 1/(ra t*(1+Real.log (ra t)))
lemma uw_pos (t : ℕ) : 0 < uw t := by
  have := ra_one t
  have := Real.log_nonneg this
  unfold uw; positivity

/-- **Theorem 5**, tail form: the sums over unpaired heights t ≥ H tend to 0 as H → ∞. -/
theorem theorem_five_tail (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℕ, ∀ U : Finset ℕ, (∀ t ∈ U, H₀ ≤ t ∧ ¬Pair θ t) → ∑ t ∈ U, uw t ≤ η := by
  obtain ⟨A,A0,h⟩ := five_core h0 h1 hd
  obtain ⟨H,hH⟩ := h (η/A) (by positivity)
  refine ⟨H,fun U hU => (hH H le_rfl U hU).trans (le_of_eq (mul_div_cancel₀ _ A0.ne'))⟩

/-- **Theorem 5**: the series Σ 1/(M(t)(1+log M(t))) over the unpaired heights converges. -/
theorem theorem_five (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) :
    Summable fun t : {t : ℕ // ¬Pair θ t} => uw t := by
  classical
  rw [summable_iff_vanishing_norm]
  intro ε he
  obtain ⟨H,hH⟩ := theorem_five_tail h0 h1 hd (half_pos he)
  refine ⟨(Finset.range H).subtype fun t => ¬Pair θ t,fun U hU => ?_⟩
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ => (uw_pos _).le)]
  have := hH (U.map (Function.Embedding.subtype _)) fun t ht => by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.1 ht
    refine ⟨?_,s.2⟩
    by_contra! k
    exact Finset.disjoint_left.1 hU hs (Finset.mem_subtype.2 (Finset.mem_range.2 k))
  rw [Finset.sum_map] at this
  exact this.trans_lt (half_lt_self he)

/-- **Theorem 5, bounded ratio**: only finitely many heights are unpaired. -/
theorem five_bounded (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) {R : ℝ} (hR : ∀ t, ra t ≤ R) :
    {t | ¬Pair θ t}.Finite := by
  have R1 : 1 ≤ R := (ra_one 0).trans (hR 0)
  have q := Real.log_nonneg R1
  have p : 0 < 1/(R*(1+Real.log R)) := by positivity
  obtain ⟨H,hH⟩ := theorem_five_tail h0 h1 hd (half_pos p)
  refine (Set.finite_lt_nat H).subset fun t ht => ?_
  by_contra k
  have := hH {t} fun s hs => by
    rw [Finset.mem_singleton] at hs; subst hs; exact ⟨not_lt.1 k,ht⟩
  rw [Finset.sum_singleton] at this
  have r := ra_one t
  have r' := Real.log_nonneg r
  have : 1/(R*(1+Real.log R)) ≤ uw t := by
    unfold uw
    refine one_div_le_one_div_of_le (by positivity) ?_
    have := Real.log_le_log (by linarith) (hR t)
    exact mul_le_mul (hR t) (by linarith) (by linarith) (by linarith)
  linarith

open Classical in
/-- **Theorem 5, slow ratio**: M(T)(1+log M(T)) = O(T) gives the unpaired heights density zero. -/
theorem five_density (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) {c : ℝ}
    (hc : ∀ᶠ T : ℕ in atTop, ra T*(1+Real.log (ra T)) ≤ c*T) :
    Tendsto (fun T : ℕ => (((Finset.range T).filter fun t => ¬Pair θ t).card : ℝ)/T) atTop
      (𝓝 0) := by
  have c0 : 0 < c := by
    obtain ⟨T,h,hT⟩ := (hc.and (eventually_gt_atTop 0)).exists
    have r := ra_one T
    have r' := Real.log_nonneg r
    have : 0 < c*T := lt_of_lt_of_le (by positivity) h
    exact pos_of_mul_pos_left this (Nat.cast_nonneg _)
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨H,hH⟩ := theorem_five_tail h0 h1 hd (show 0 < ε/(4*c) by positivity)
  obtain ⟨N,hN⟩ := exists_nat_ge (4*(H+1)/ε)
  obtain ⟨N',hN'⟩ := eventually_atTop.1 hc
  refine ⟨max (N+1) (max N' 1),fun T hT => ?_⟩
  simp only [max_le_iff] at hT
  have Tp : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ Tp]
  set V := (Finset.Ico (H+1) T).filter fun t => ¬Pair θ t with hV
  have card : ((Finset.range T).filter fun t => ¬Pair θ t).card ≤ H+1+V.card := by
    have : ((Finset.range T).filter fun t => ¬Pair θ t) ⊆ Finset.range (H+1) ∪ V := fun t ht => by
      rw [Finset.mem_filter,Finset.mem_range] at ht
      rw [Finset.mem_union,Finset.mem_range,hV,Finset.mem_filter,Finset.mem_Ico]
      by_cases k : t < H+1
      · exact Or.inl k
      · exact Or.inr ⟨⟨by omega,ht.1⟩,ht.2⟩
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range]
  have s := hH V fun t ht => by
    rw [hV,Finset.mem_filter,Finset.mem_Ico] at ht
    exact ⟨by omega,ht.2⟩
  have each : ∀ t ∈ V, 1/(c*T) ≤ uw t := fun t ht => by
    rw [hV,Finset.mem_filter,Finset.mem_Ico] at ht
    have r := ra_one t
    have r' := Real.log_nonneg r
    have m := ra_mono (show 1 ≤ t by omega) ht.1.2.le
    unfold uw
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ (hN' T hT.2.1))
    have := Real.log_le_log (by linarith) m
    exact mul_le_mul m (by linarith) (by linarith) (by linarith)
  have b := (Finset.card_nsmul_le_sum V _ _ each).trans s
  rw [nsmul_eq_mul,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)] at b
  have b' : 4*(V.card : ℝ) ≤ ε*T := le_of_mul_le_mul_right (by linarith) c0
  rw [div_le_iff₀ he] at hN
  have nT : (N : ℝ) ≤ T := Nat.cast_le.2 (by omega)
  have := mul_le_mul_of_nonneg_right nT he.le
  have card' : (((Finset.range T).filter fun t => ¬Pair θ t).card : ℝ) ≤ H+1+V.card := by
    exact_mod_cast card
  have := mul_pos he Tp
  linarith

end Kol.Nb
