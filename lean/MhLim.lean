import MhLink

/-! `results/measures/matched-share`: the least share of long blocks tends to the least share of an
invariant law, at every height. -/
namespace Kol.Mh
open Kol.TT Kol.TZ Kol.FG Kol.Es Kol.Sr Set MeasureTheory Filter Topology
open Kol.Kc (empirical_clopen)
open Kol.OM (cpl)
variable {x y z : ℤ → Bool} {μ ν ξ η : Measure (ℤ → Bool)} {n t : ℕ} {u ts : List Bool} {rev : Bool}

/-- The shares of the blocks of at least `N` ancestor letters at height `t`. -/
def Shares (rev : Bool) (t N : ℕ) : Set ℝ :=
  {s | ∃ x ∈ Xs, ∃ n, N ≤ n ∧ ∃ ts : List Bool, ts.length = t ∧ s = shr rev x n ts}

/-- The least share among the blocks of at least `N` ancestor letters. -/
noncomputable def least (rev : Bool) (t N : ℕ) : ℝ := sInf (Shares rev t N)

/-- The least share of an invariant smooth law. -/
noncomputable def low (rev : Bool) (t : ℕ) : ℝ := ⨅ μ : MX, G rev t μ

lemma gm_nonneg {C : List Bool → ℝ} (h : ∀ y, 0 ≤ C y) (rev : Bool) (t : ℕ) : 0 ≤ gm rev t C :=
  div_nonneg (Finset.sum_nonneg fun y _ => le_min (add_nonneg (h _) (h _)) (add_nonneg (h _) (h _)))
    (by norm_num)

lemma gm_div (rev : Bool) (t : ℕ) (C : List Bool → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    gm rev t (fun y => C y/a) = gm rev t C/a := by
  unfold gm
  rw [div_right_comm,Finset.sum_div (KS t) _ a]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_div,← add_div,min_div_div_right ha]

lemma G_nonneg (rev : Bool) (t : ℕ) (μ : Measure (ℤ → Bool)) : 0 ≤ G rev t μ :=
  gm_nonneg (fun _ => measureReal_nonneg) _ _

lemma G_eq (rev : Bool) (t : ℕ) (hμ : μ ∈ MX) : G rev t μ = F t (if rev then star μ else μ) := by
  cases rev
  · exact G_false t μ
  · exact G_true t hμ

lemma G_le_one (rev : Bool) (t : ℕ) (hμ : μ ∈ MX) : G rev t μ ≤ 1 := by
  rw [G_eq rev t hμ]
  cases rev
  · exact F_le_one hμ t
  · exact F_le_one (star_MX hμ) t

lemma low_le (rev : Bool) (t : ℕ) (hμ : μ ∈ MX) : low rev t ≤ G rev t μ :=
  ciInf_le (f := fun μ : MX => G rev t μ) ⟨0,by rintro _ ⟨ν,rfl⟩; exact G_nonneg _ _ _⟩ ⟨μ,hμ⟩

lemma shr_nonneg (rev : Bool) (x : ℤ → Bool) (n : ℕ) (ts : List Bool) : 0 ≤ shr rev x n ts := by
  unfold shr share; positivity

lemma shares_bdd (rev : Bool) (t N : ℕ) : BddBelow (Shares rev t N) :=
  ⟨0,by rintro _ ⟨x,_,n,_,ts,_,rfl⟩; exact shr_nonneg _ _ _ _⟩

lemma least_mono (rev : Bool) (t : ℕ) : Monotone (least rev t) := fun a b h => by
  refine csInf_le_csInf (shares_bdd rev t a)
    ⟨_,Kz,Kz_mem_Xs,b,le_rfl,List.replicate t false,List.length_replicate,rfl⟩ ?_
  rintro _ ⟨x,hx,n,hn,r⟩; exact ⟨x,hx,n,h.trans hn,r⟩

/-- The sites from 0 on, as an average over shifts. -/
lemma sites_range (t : ℕ) (z : ℤ → Bool) (L : ℕ) (u : List Bool) : sites t z (Finset.Ico 0 (L:ℤ)) u =
    ∑ i ∈ Finset.range L, {y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh (i:ℤ) z) := by
  unfold sites
  refine (Finset.sum_nbij' (fun i : ℕ => (i:ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_).symm
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
  · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
  · intro i _; rfl
  · intro i hi; rw [Finset.mem_Ico] at hi; exact Int.toNat_of_nonneg hi.1
  · intro i _; rfl

lemma En_ge (hz : z ∈ Xs) (h : tl t z = 0) (n : ℕ) : (n:ℤ) ≤ Dk.En t z n := by
  have := Dk.En_add t hz 0 n
  rwa [Dk.En_zero,h,zero_add] at this

/-- Long blocks do not have a smaller share than some law, up to an error that tends to zero. -/
lemma lower (rev : Bool) (t : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N, low rev t-ε ≤ least rev t N := by
  by_contra q
  push Not at q
  have (N : ℕ) : ∃ z ∈ Xs, ∃ n, N+1 ≤ n ∧ tl t z = 0 ∧ shr rev (DD^[t] z) n (ps t z) < low rev t-ε := by
    obtain ⟨_,⟨x,hx,n,hn,ts,l,rfl⟩,s⟩ := exists_lt_of_csInf_lt (s := Shares rev t (N+1))
      ⟨_,Kz,Kz_mem_Xs,N+1,le_rfl,List.replicate t false,List.length_replicate,rfl⟩ (q (N+1))
    obtain ⟨z,hz,a,b,c⟩ := lift hx ts
    rw [l] at a b c
    exact ⟨z,hz,n,hn,c,by rwa [a,b]⟩
  choose z hz n hn h s using this
  let L (N : ℕ) : ℕ := (Dk.En t (z N) (n N)).toNat
  have hL (N) : N+1 ≤ L N := by have := En_ge (hz N) (h N) (n N); have := hn N; change _ ≤ Int.toNat _; omega
  have eL (N) : ((L N:ℕ):ℤ) = Dk.En t (z N) (n N) :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans (En_ge (hz N) (h N) (n N)))
  have tL : Tendsto L atTop atTop := tendsto_atTop_mono (fun N => (Nat.le_succ N).trans (hL N)) tendsto_id
  obtain ⟨μ,hμ,φ,hφ,T⟩ := empirical_clopen z hz L (fun j => (Nat.le_add_left _ _).trans (hL j)) tL
  have T' (u : List Bool) := T _ (isClopen_kz t u)
  have g : Tendsto (fun j => gm rev t (fun u => (∑ i ∈ Finset.range (L (φ j)),
      {y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh (i:ℤ) (z (φ j))))/L (φ j))) atTop (𝓝 (G rev t μ)) :=
    (tendsto_finsetSum _ fun y _ => ((T' _).add (T' _)).min ((T' _).add (T' _))).div_const _
  have e : Tendsto (fun j => low rev t-ε+18*3^t/(L (φ j):ℝ)) atTop (𝓝 (low rev t-ε+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tL.comp hφ.tendsto_atTop)))
  have := le_of_tendsto_of_tendsto' g e fun j => by
    have p : (0:ℝ) < L (φ j) := by exact_mod_cast (Nat.succ_pos _).trans_le (hL _)
    rw [gm_div _ _ _ p.le,div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
    have b := (shr_bounds rev (hz (φ j)) (h (φ j)) (n (φ j))).2
    rw [← eL] at b
    simp only [Int.toNat_natCast] at b
    have c := mul_le_mul_of_nonneg_right (s (φ j)).le p.le
    have r : sites t (z (φ j)) (Finset.Ico 0 ((L (φ j):ℕ):ℤ)) = fun u => ∑ i ∈ Finset.range (L (φ j)),
      {y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh (i:ℤ) (z (φ j))) := funext fun u => sites_range _ _ _ _
    rw [r] at b
    linarith
  have := low_le rev t hμ
  linarith

/-- The mean share of windows of a law. -/
lemma exists_window (rev : Bool) (t : ℕ) (hμ : μ ∈ MX) {M : ℕ} (hM : 0 < M) :
    ∃ x ∈ Xs, gm rev t (sites t x (Finset.Ico 0 (M:ℤ))) ≤ G rev t μ*M := by
  have := MX.prob hμ
  have mk (u : List Bool) : MeasurableSet {y | kz t y = u} := measurableSet_kz_eq t u
  have i (u) (j : ℤ) : Integrable (fun x => {y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh j x)) μ :=
    (mp_zsh hμ j).integrable_comp_of_integrable ((integrable_const 1).indicator (mk u))
  have v (u) (j : ℤ) : ∫ x, {y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh j x) ∂μ = μ.real {y | kz t y = u} := by
    have e : (fun x => {y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh j x)) =
        (zsh j ⁻¹' {y | kz t y = u}).indicator fun _ => (1:ℝ) := rfl
    rw [e,integral_indicator_const _ (measurable_zsh _ (mk u)),smul_eq_mul,mul_one,
      (mp_zsh hμ j).measureReal_preimage (mk u).nullMeasurableSet]
  have I (u) : Integrable (fun x => sites t x (Finset.Ico 0 (M:ℤ)) u) μ := integrable_finsetSum _ fun j _ => i u j
  have V (u) : ∫ x, sites t x (Finset.Ico 0 (M:ℤ)) u ∂μ = M*μ.real {y | kz t y = u} := by
    unfold sites
    rw [integral_finsetSum _ fun j _ => i u j,Finset.sum_congr rfl fun j _ => v u j,Finset.sum_const,
      Int.card_Ico,sub_zero,Int.toNat_natCast,nsmul_eq_mul]
  have J (y : List Bool) : Integrable (fun x => min (sites t x (Finset.Ico 0 (M:ℤ)) y+
      sites t x (Finset.Ico 0 (M:ℤ)) (rho rev y)) (sites t x (Finset.Ico 0 (M:ℤ)) (fz y)+
      sites t x (Finset.Ico 0 (M:ℤ)) (fz (rho rev y)))) μ := ((I _).add (I _)).inf ((I _).add (I _))
  obtain ⟨x,hx,h⟩ := exists_notMem_null_le_integral
    (f := fun x => gm rev t (sites t x (Finset.Ico 0 (M:ℤ)))) (μ := μ)
    ((integrable_finsetSum _ fun y _ => J y).div_const 2) hμ.2.2
  refine ⟨x,not_not.1 hx,h.trans ?_⟩
  unfold gm G gm
  rw [integral_div,integral_finsetSum _ fun y _ => J y,div_mul_eq_mul_div,Finset.sum_mul]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
  have pM : (0:ℝ) < M := by exact_mod_cast hM
  rw [min_mul_of_nonneg _ _ pM.le,add_mul,add_mul]
  refine le_min ?_ ?_
  · refine (integral_mono (J y) ((I _).add (I _)) fun x => min_le_left _ _).trans_eq ?_
    rw [integral_add' (I _) (I _),V,V]; ring
  · refine (integral_mono (J y) ((I _).add (I _)) fun x => min_le_right _ _).trans_eq ?_
    rw [integral_add' (I _) (I _),V,V]; ring

lemma tile_len (hz : z ∈ Xs) (k : ℤ) : Dk.En t z (k+1)-Dk.En t z k ≤ 2*3^t := by
  have m := Dk.En_mono t hz (lt_add_one k)
  have i := Dk.En_zsh t hz (z := Dk.En t z k) (i := k) ⟨le_rfl,m⟩
  have i0 := i 0
  have i1 := i 1
  rw [Dk.En_zero,add_zero] at i0; rw [Dk.En_one] at i1
  have g := ln_int t (zsh_mem_Xs hz (Dk.En t z k))
  have s : ∑ u ∈ KS t, (Lty u:ℝ) = 2*3^t := Xb.sum_L t
  have l := Finset.single_le_sum (f := fun u => (Lty u:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (kz_mem_KS t (zsh (Dk.En t z k) z))
  rw [s] at l
  have l' : (Lty (kz t (zsh (Dk.En t z k) z)):ℤ) ≤ 2*3^t := by exact_mod_cast l
  omega

/-- A law gives blocks of any length with nearly its share. -/
lemma upper (rev : Bool) (t N : ℕ) (hμ : μ ∈ MX) : least rev t N ≤ G rev t μ := by
  set K : ℕ := 2*3^t with hK
  have K0 : 1 ≤ K := by have : 0 < 3^t := by positivity
                        omega
  have key (j : ℕ) : least rev t N ≤ G rev t μ+3*K/((N+j)*K+1:ℕ) := by
    set L0 := (N+j)*K+1
    obtain ⟨x,hx,h⟩ := exists_window rev t hμ (M := L0+2*K) (by omega)
    set z := zsh (tl t x) x with hz'
    have hz : z ∈ Xs := zsh_mem_Xs hx _
    have a := TZ.tl_nonpos_th_pos t hx
    have t0 : tl t z = 0 := by rw [hz',(tile_zsh t hx ⟨le_rfl,by omega⟩).1,sub_self]
    have tx : -(K:ℤ) ≤ tl t x := by
      have := tile_len (t := t) hx 0
      rw [zero_add,Dk.En_one,Dk.En_zero] at this
      have e : (K:ℤ) = 2*3^t := by rw [hK]; push_cast; rfl
      omega
    have ex : ∃ n : ℕ, (L0:ℤ)+2*K < tl t x+Dk.En t z (n+1) :=
      ⟨L0+3*K,by have := En_ge hz t0 (L0+3*K+1); push_cast at this ⊢; omega⟩
    obtain ⟨n,hn,hm⟩ : ∃ n : ℕ, (L0:ℤ)+2*K < tl t x+Dk.En t z (n+1) ∧
        tl t x+Dk.En t z n ≤ L0+2*K := by
      classical
      refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
      cases e : Nat.find ex with
      | zero =>
        have := Dk.En_zero t z
        rw [t0] at this
        push_cast; rw [this]; omega
      | succ m =>
        have := Nat.find_min ex (m := m) (by omega)
        push_cast; omega
    have gap := tile_len (t := t) hz n
    have e : (K:ℤ) = 2*3^t := by rw [hK]; push_cast; rfl
    rw [← e] at gap
    set E := Dk.En t z n with hE
    have E1 : (L0:ℤ)+K < E := by omega
    have nN : N ≤ n := by
      have b (n : ℕ) : Dk.En t z n ≤ n*K := by
        induction n with
        | zero => have := Dk.En_zero t z; rw [t0] at this; push_cast; rw [this,zero_mul]
        | succ n ih =>
          have := tile_len (t := t) hz n
          rw [← e] at this
          push_cast; rw [add_mul]; omega
      have := b n
      by_contra q
      have c : (n:ℤ)*K ≤ N*K := by gcongr; omega
      have d : (L0:ℤ) = (N+j)*K+1 := by simp only [L0]; push_cast; rfl
      have : (0:ℤ) ≤ j*K := by positivity
      rw [add_mul] at d
      omega
    have mem : shr rev (DD^[t] z) n (ps t z) ∈ Shares rev t N :=
      ⟨_,it_Xs' t hz,n,nN,_,length_ps t z,rfl⟩
    have le := csInf_le (shares_bdd rev t N) mem
    refine le.trans ?_
    have b := (shr_bounds rev hz t0 n).1
    rw [← hE] at b
    have s : gm rev t (sites t z (Finset.Ico 0 E)) ≤ gm rev t (sites t x (Finset.Ico 0 ((L0+2*K : ℕ):ℤ)))+2*K := by
      refine (gm_mono rev t (E := sites t x (Finset.Ico 0 ((L0+2*K : ℕ):ℤ)))
        (D := sites t x (Finset.Ico (tl t x) 0)) (sites_nonneg _ _ _) fun u => ?_).trans ?_
      · have r : sites t z (Finset.Ico 0 E) u = sites t x (Finset.Ico (tl t x) (tl t x+E)) u := by
          unfold sites
          have w := Finset.sum_Ico_add' (fun s => ({y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh s x))) 0 E
            (tl t x)
          rw [zero_add,add_comm E] at w
          rw [← w]
          exact Finset.sum_congr rfl fun s _ => by rw [hz',zsh_zsh]
        rw [r,add_comm (sites t x (Finset.Ico 0 _) u)]
        unfold sites
        rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive ..)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_)
          fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
        rw [Finset.mem_union]
        simp only [Finset.mem_Ico] at hs ⊢
        push_cast; omega
      · rw [sites_sum,Int.card_Ico]
        have : ((0-tl t x).toNat:ℝ) ≤ K := by exact_mod_cast (show (0-tl t x).toNat ≤ K by omega)
        linarith
    have Er : ((E.toNat:ℕ):ℝ) = (E:ℝ) := by
      have : ((E.toNat:ℕ):ℤ) = E := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [Er] at b
    have E2 : (L0:ℝ)+K < E := by exact_mod_cast E1
    have p : (0:ℝ) < L0 := by simp only [L0]; positivity
    have k0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
    have E0 : (0:ℝ) < E := by linarith
    have g1 := G_le_one rev t hμ
    have g0 := G_nonneg rev t μ
    have m : G rev t μ*((L0+2*K : ℕ):ℝ) ≤ G rev t μ*E+K := by
      push_cast
      nlinarith
    have : shr rev (DD^[t] z) n (ps t z)*E ≤ G rev t μ*E+3*K := by linarith
    have q : shr rev (DD^[t] z) n (ps t z) ≤ G rev t μ+3*K/E := by
      rw [← sub_le_iff_le_add',le_div_iff₀ E0,sub_mul]; linarith
    refine q.trans (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_left (by positivity) p (by linarith)
  have T : Tendsto (fun j : ℕ => G rev t μ+3*K/((N+j)*K+1:ℕ)) atTop (𝓝 (G rev t μ+0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_))
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    change j ≤ _
    nlinarith
  rw [add_zero] at T
  exact ge_of_tendsto' T key

/-- **c_t(∞) and d_t(∞)**: at every height the least share of blocks of at least `N` ancestor letters
tends to the least share of an invariant smooth law. -/
theorem least_tendsto (rev : Bool) (t : ℕ) : Tendsto (least rev t) atTop (𝓝 (low rev t)) := by
  have : Nonempty MX := ⟨⟨nu,nu_mem⟩⟩
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => Eventually.of_forall fun N =>
    (le_ciInf fun μ : MX => upper rev t N μ.2).trans_lt ha⟩
  obtain ⟨N,h⟩ := lower rev t (half_pos (sub_pos.2 ha))
  filter_upwards [eventually_ge_atTop N] with M hM
  have := least_mono rev t hM
  linarith

end Kol.Mh
