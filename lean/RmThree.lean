import RmFail

/-! structure/rate-and-morphicity, §6.3–6.7: Lemma 9, Lemma 10 and Theorem 3. -/
namespace Kol.Rm
open Finset Filter Topology Kol.Lc.Cut
open Kol.Lc (Ray)
open Kol.Lc.Schr (Ag)
open Kol.FS (Ex)
open Kol.Tr (dd gg)
open Kol.Hist (Col)
variable {a b s e p q n d L h : ℕ} {ε t τ β m σ : ℝ}

/-- **Lemma 9 (a word and a sign fix the column).** -/
theorem lemma_nine {U : List Bool} {y z : Ray} (hy : ∀ h, 1 ≤ h → 0 < σ*be (Ex h U y))
    (hz : ∀ h, 1 ≤ h → 0 < σ*be (Ex h U z)) : y = z := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_contra c
    have c' : y n = !z n := by cases h1 : y n <;> cases h2 : z n <;> simp_all
    have e : Ex n U y = Ex n U z := Ex_congr n U fun i hi => ih i hi
    have h1 := hy (n+1) (by omega)
    have h2 := hz (n+1) (by omega)
    rw [Ex_snoc] at h1 h2
    rw [e,c',E_not_map] at h1
    have : be ((E (z n) (Ex n U z)).map (!·)) = -be (E (z n) (Ex n U z)) := by
      unfold be; rw [d_map_not,List.length_map]; push_cast; ring
    rw [this] at h1; linarith

lemma ex_win (s L h : ℕ) : be (Ex h (seg s (s+L)) (Col s)) = bI (P^[h] s) (P^[h] (s+L)) := by
  rw [← bI_be ((Tr.it_le h).2 (Nat.le_add_right s L)),← FS.ex_seg h s (s+L) (Nat.le_add_right s L)]; rfl

lemma row_tile (H : ℕ) : Tile (Tr.N H) (Tr.N (H+1)) := ⟨H,2,two_letter,rfl,(it_three H).symm⟩

lemma row_up (H h : ℕ) : P^[h] (Tr.N H) = Tr.N (H+h) := (Tr.it_add h H 2)

lemma row_bI (H : ℕ) : bI (Tr.N H) (Tr.N (H+1)) = mr H := by
  rw [← bI_be (N_le H),← row_ex]; rfl

lemma row_len (H : ℕ) : (H:ℝ) ≤ (Tr.N (H+1):ℝ)-Tr.N H := by
  have big : ∀ i, i+5+Tr.N (i+4) ≤ Tr.N (i+5) := by
    intro i
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      have c := P_growth (N_le (i+4))
      rw [← N_succ,← N_succ] at c
      change 4*(Tr.N (i+5)-Tr.N (i+4)) ≤ 3*(Tr.N (i+6)-Tr.N (i+5))+2 at c
      change i+1+5+Tr.N (i+5) ≤ Tr.N (i+6)
      omega
  have g : H+Tr.N H ≤ Tr.N (H+1) := by
    match H with
    | 0 | 1 | 2 | 3 => decide +kernel
    | i+4 => have : i+5+Tr.N (i+4) ≤ Tr.N (i+4+1) := big i
             omega
  have : ((H+Tr.N H:ℕ):ℝ) ≤ Tr.N (H+1) := Nat.cast_le.2 g
  rw [Nat.cast_add] at this; linarith

/-! ### 6.3 Flat rows -/

theorem flat_of_k2 (hK : K2t τ) (hτ : 0 < τ) : Flat := by
  have main : ∀ α > 0, ∀ t > 0, t ≤ 2 → ∃ H0, ∀ H ≥ H0, ∀ a b : ℕ, Tr.N H ≤ a → a ≤ b → b ≤ Tr.N (H+1) →
      α*((Tr.N (H+1):ℝ)-Tr.N H) ≤ (b:ℝ)-a → |dd b-dd a-((b:ℝ)-a)*mr H| ≤ t*((b:ℝ)-a) := by
    intro α a0 t t0 t2
    obtain ⟨C,hC⟩ := hK (t/2) (by positivity)
    have lim : Tendsto (fun d : ℕ => C*(d:ℝ)^(-τ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hτ).comp tendsto_natCast_atTop_atTop).const_mul C
    obtain ⟨D,hD⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (show 0 < t*α/8 by positivity)))
    obtain ⟨H0,h0⟩ := exists_nat_ge (16*((D:ℝ)+1)/(t*α))
    refine ⟨H0,fun H hH a b h1 h2 h3 h4 => ?_⟩
    have I1 : (H:ℝ) ≤ (Tr.N (H+1):ℝ)-Tr.N H := by
      exact row_len H
    have I0 : 0 < (Tr.N (H+1):ℝ)-Tr.N H := sub_pos.2 (Nat.cast_lt.2 (N_lt H))
    have ab : a < b := by
      have : (0:ℝ) < (b:ℝ)-a := (mul_pos a0 I0).trans_le h4
      exact_mod_cast sub_pos.1 this
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h2
    have nn : ((a+n:ℕ):ℝ)-a = n := by push_cast; ring
    rw [nn] at h4 ⊢
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    by_contra c
    push Not at c
    have dev : t ≤ |bI a (a+n)-mr H| := by
      have e := bI_mul ab
      rw [nn] at e
      rw [← e,← mul_comm (mr H),← sub_mul,abs_mul,Nat.abs_cast] at c
      exact (lt_of_mul_lt_mul_right c n0.le).le
    have big : 16*((D:ℝ)+1) ≤ t*n := by
      have k1 := (div_le_iff₀ (show 0 < t*α by positivity)).1 (h0.trans (Nat.cast_le.2 hH))
      have k2 := mul_le_mul_of_nonneg_left h4 t0.le
      have k3 := mul_le_mul_of_nonneg_left I1 (show 0 ≤ t*α by positivity)
      linarith
    have sv := lemma_seven (d := D+1) (abs_psi H (Col 2)) t0 dev (by omega) (by push_cast; exact big)
    have dn : D+1 ≤ n := by
      have : ((D+1:ℕ):ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this
    have k := hC _ _ (row_tile H) (D+1) (by omega) (by omega)
    rw [row_bI] at k
    have small := hD (D+1) (by omega)
    have inj : ((range n).filter fun s => s+(D+1) ≤ n ∧ t/2 ≤ |bI (a+s) (a+s+(D+1))-mr H|).card ≤
        ((Ico (Tr.N H) (Tr.N (H+1))).filter fun s => s+(D+1) ≤ Tr.N (H+1) ∧
          t/2 ≤ |bI s (s+(D+1))-mr H|).card := by
      refine card_le_card_of_injOn (fun s => a+s) (fun s hs => ?_) (fun x _ y _ e => ?_)
      · obtain ⟨s1,s2,s3⟩ := mem_filter.1 hs
        have := mem_range.1 s1
        exact mem_filter.2 ⟨mem_Ico.2 ⟨by dsimp only; omega,by dsimp only; omega⟩,by dsimp only; omega,s3⟩
      · dsimp only at e; omega
    have t1 := (sv.trans (Nat.cast_le.2 inj)).trans k
    have t2 := mul_lt_mul_of_pos_right small I0
    have t3 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ t/8 by positivity)
    linarith
  intro α a0 t t0
  obtain ⟨H0,h⟩ := main α a0 (min t 2) (by positivity) (min_le_right _ _)
  refine ⟨H0,fun H hH a b h1 h2 h3 h4 => (h H hH a b h1 h2 h3 h4).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.2 (Nat.cast_le.2 h2))

/-! ### 6.4 The row biases converge -/

/-- The words that code a cluster value. -/
def Code (L : ℕ) (ε : ℝ) (H : ℕ → ℕ) (m : ℝ) (U : List Bool) (y : Ray) : Prop := U.length = L ∧
  (∀ h, |be (Ex h U y)-m| ≤ ε) ∧ ∀ i h, H i ≤ h → |be (Ex h U y)-m| ≤ ε/(i+1)

lemma code_of (hs : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0)) {H : ℕ → ℕ}
    (hL : ∀ a b, Tile a b → a+max 8 (2*L) ≤ b → ∃ s, a ≤ s ∧ s+L ≤ b ∧
      (∀ h, Dv a b L h s < ε) ∧ ∀ i h, H i ≤ h → Dv a b L h s < ε/(i+1))
    (hm : MapClusterPt m atTop mr) : ∃ U y, Code L ε H m U y := by
  obtain ⟨F,hF,Fm⟩ := mapClusterPt_iff_ultrafilter.1 hm
  have big : ∀ᶠ j in (F : Filter ℕ), Tr.N j+max 8 (2*L) ≤ Tr.N (j+1) := by
    refine hF (eventually_atTop.2 ⟨max 8 (2*L),fun j hj => ?_⟩)
    have : ((max 8 (2*L):ℕ):ℝ) ≤ (Tr.N (j+1):ℝ)-Tr.N j := (Nat.cast_le.2 hj).trans (row_len j)
    have : ((Tr.N j+max 8 (2*L):ℕ):ℝ) ≤ Tr.N (j+1) := by rw [Nat.cast_add]; linarith
    exact_mod_cast this
  have big' := big.mono fun j hj => hL _ _ (row_tile j) hj
  choose! s s1 s2 s3 s4 using fun j (h : ∃ s, Tr.N j ≤ s ∧ s+L ≤ Tr.N (j+1) ∧
      (∀ h, Dv (Tr.N j) (Tr.N (j+1)) L h s < ε) ∧ ∀ i h, H i ≤ h → Dv (Tr.N j) (Tr.N (j+1)) L h s < ε/(i+1)) => h
  obtain ⟨U,U1,hU⟩ : ∃ U : List Bool, U.length = L ∧ ∀ᶠ j in (F : Filter ℕ), seg (s j) (s j+L) = U := by
    have := (Ultrafilter.eventually_exists_mem_iff (f := F) (List.finite_length_eq Bool L)
      (P := fun U j => seg (s j) (s j+L) = U)).1 (.of_forall fun j => ⟨_,by
        change (seg _ _).length = L; rw [length_seg]; omega,rfl⟩)
    obtain ⟨U,h1,h2⟩ := this
    exact ⟨U,h1,h2⟩
  have ey (n : ℕ) : ∃ c : Bool, ∀ᶠ j in (F : Filter ℕ), Col (s j) n = c := by
    have := (Ultrafilter.eventually_exists_iff (f := F) (P := fun (c : Bool) j => Col (s j) n = c)).1
      (.of_forall fun j => ⟨_,rfl⟩)
    exact this
  choose y hy using ey
  have lim (h : ℕ) : Tendsto (fun j => mr (j+h)) F (𝓝 m) := by
    induction h with
    | zero => exact Fm
    | succ h ih =>
      have d0 : Tendsto (fun j => mr (j+h+1)-mr (j+h)) F (𝓝 0) :=
        ((tendsto_zero_iff_abs_tendsto_zero _).2 ((tendsto_add_atTop_iff_nat (f := fun H => |mr (H+1)-mr H|) h).2 hs)).mono_left hF
      have := d0.add ih
      simp only [zero_add,sub_add_cancel] at this
      exact this
  have ag (h : ℕ) : ∀ᶠ j in (F : Filter ℕ), be (Ex h U y) = bI (P^[h] (s j)) (P^[h] (s j+L)) := by
    have fin : ∀ᶠ j in (F : Filter ℕ), ∀ i ∈ range h, Col (s j) i = y i :=
      (eventually_all_finset _).2 fun i _ => hy i
    filter_upwards [fin,hU] with j h1 h2
    rw [← ex_win,h2]
    rw [Ex_congr h U fun i hi => h1 i (mem_range.2 hi)]
  have lim' (h : ℕ) : Tendsto (fun j => |bI (P^[h] (s j)) (P^[h] (s j+L))-bI (P^[h] (Tr.N j)) (P^[h] (Tr.N (j+1)))|)
      F (𝓝 |be (Ex h U y)-m|) := by
    have c : Tendsto (fun j => |be (Ex h U y)-mr (j+h)|) F (𝓝 |be (Ex h U y)-m|) :=
      ((lim h).const_sub _).abs
    refine c.congr' ?_
    filter_upwards [ag h] with j hj
    rw [hj,row_up,row_up,show j+1+h = j+h+1 by omega,row_bI]
  exact ⟨U,y,U1,fun h => le_of_tendsto (lim' h) (big'.mono fun j hj => (s3 j hj h).le),
    fun i h hi => le_of_tendsto (lim' h) (big'.mono fun j hj => (s4 j hj i h hi).le)⟩

lemma code_unique {H : ℕ → ℕ} {m' : ℝ} {U : List Bool} {y z : Ray} (e0 : 0 < ε) (h1 : Code L ε H m U y)
    (h2 : Code L ε H m' U z) (hσ : |σ| = 1) (g1 : 2*ε ≤ σ*m) (g2 : 2*ε ≤ σ*m') : m = m' := by
  have sg {x : ℝ} {y : Ray} (h : Code L ε H x U y) (g : 2*ε ≤ σ*x) : ∀ n, 1 ≤ n → 0 < σ*be (Ex n U y) := by
    intro n _
    have a := (abs_le.1 (show |σ*(be (Ex n U y)-x)| ≤ ε by rw [abs_mul,hσ,one_mul]; exact h.2.1 n)).1
    linarith
  have e := lemma_nine (sg h1 g1) (sg h2 g2)
  subst e
  have cl : ∀ i : ℕ, |m-m'| ≤ 2*ε*(1/((i:ℝ)+1)) := by
    intro i
    have a := h1.2.2 i (H i) le_rfl
    have b := h2.2.2 i (H i) le_rfl
    have c := abs_sub_le m (be (Ex (H i) U y)) m'
    rw [abs_sub_comm m (be _)] at c
    have : ε/((i:ℝ)+1) = ε*(1/((i:ℝ)+1)) := by ring
    linarith
  have := ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*ε)) cl
  rw [mul_zero] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

/-- Only finitely many cluster values are at distance at least δ from 0. -/
theorem clusters_finite (hK : K2t τ) (hτ : 0 < τ) (hs : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0))
    {δ : ℝ} (d0 : 0 < δ) : {m | MapClusterPt m atTop mr ∧ δ ≤ |m|}.Finite := by
  obtain ⟨ε,e0,e4,e2,hr⟩ := pick hτ (half_pos d0)
  obtain ⟨L,_,H,hL⟩ := starts hK hτ e4 e0 hr
  have side (σ : ℝ) (hσ : |σ| = 1) : {m | MapClusterPt m atTop mr ∧ δ ≤ σ*m}.Finite := by
    choose! U y hU using fun m (h : MapClusterPt m atTop mr ∧ δ ≤ σ*m) => code_of hs hL h.1
    refine Set.Finite.of_injOn (f := U) (t := {U : List Bool | U.length = L}) (fun m hm => (hU m hm).1) ?_
      (List.finite_length_eq Bool L)
    intro m hm m' hm' e
    have h2 := hU m' hm'
    rw [← e] at h2
    exact code_unique e0 (hU m hm) h2 hσ (by linarith [hm.2]) (by linarith [hm'.2])
  refine ((side 1 (by norm_num)).union (side (-1) (by norm_num))).subset ?_
  rintro m ⟨h1,h2⟩
  rcases abs_cases m with ⟨c,_⟩ | ⟨c,_⟩
  · exact .inl ⟨h1,by rw [one_mul,← c]; exact h2⟩
  · exact .inr ⟨h1,by rw [neg_one_mul,← c]; exact h2⟩

theorem rows_converge (hK : K2t τ) (hτ : 0 < τ) (hs : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0)) :
    ∃ m, Tendsto mr atTop (𝓝 m) := by
  have between {a b x : ℝ} (g : (∃ᶠ n in atTop, mr n < a) ∧ ∃ᶠ n in atTop, b < mr n) (h1 : a ≤ x) (h2 : x ≤ b) :
      MapClusterPt x atTop mr := by
    refine mapClusterPt_iff_frequently.2 fun s hs' => frequently_atTop.2 fun N => ?_
    obtain ⟨η,e0,he⟩ := Metric.mem_nhds_iff.1 hs'
    obtain ⟨J,hJ⟩ := eventually_atTop.1 (hs.eventually (gt_mem_nhds (half_pos e0)))
    obtain ⟨j,j1,j2⟩ := Op.pass g.2 g.1 h1 h2 (max N J) fun n hn => (hJ n (le_of_max_le_right hn)).le
    exact ⟨j,le_of_max_le_left j1,he (by rw [Metric.mem_ball,Real.dist_eq]; linarith)⟩
  have no {a b κ : ℝ} (ab : a < b) (κ0 : 0 < κ) (hk : ∀ x, a ≤ x → x ≤ b → κ ≤ |x|) :
      ¬ ((∃ᶠ n in atTop, mr n < a) ∧ ∃ᶠ n in atTop, b < mr n) := fun g =>
    (Set.Icc_infinite ab) ((clusters_finite hK hτ hs κ0).subset fun x hx =>
      ⟨between g hx.1 hx.2,hk x hx.1 hx.2⟩)
  refine tendsto_of_no_upcrossings (s := Set.univ) dense_univ (fun a _ b _ ab g => ?_)
    ⟨1,eventually_map.2 (Eventually.of_forall fun n => (abs_le.1 (abs_psi n _)).2)⟩
    ⟨-1,eventually_map.2 (Eventually.of_forall fun n => (abs_le.1 (abs_psi n _)).1)⟩
  rcases lt_or_ge 0 b with b0 | b0
  · refine no (κ := b/2) (a := max a (b/2)) (b := b) (max_lt ab (by linarith)) (by linarith) (fun x h1 _ => ?_)
      ⟨g.1.mono fun n h => h.trans_le (le_max_left _ _),g.2⟩
    exact ((le_max_right _ _).trans h1).trans (le_abs_self x)
  · have a0 : a < 0 := by linarith
    refine no (κ := -a/2) (a := a) (b := min b (a/2)) (lt_min ab (by linarith)) (by linarith) (fun x _ h2 => ?_)
      ⟨g.1,g.2.mono fun n h => (min_le_left _ _).trans_lt h⟩
    have := h2.trans (min_le_right _ _)
    linarith [neg_abs_le x]

/-! ### 6.5 Finitely many columns -/

/-- 𝒢, the columns of the good cuts. -/
def Good (L : ℕ) (σ : ℝ) : Set Ray := {y | ∃ U : List Bool, U.length = L ∧ ∀ h, 1 ≤ h → 0 < σ*be (Ex h U y)}

lemma good_finite (L : ℕ) (σ : ℝ) : (Good L σ).Finite := by
  have : Good L σ ⊆ ⋃ U ∈ {U : List Bool | U.length = L}, {y | ∀ h, 1 ≤ h → 0 < σ*be (Ex h U y)} := by
    rintro y ⟨U,h1,h2⟩; exact Set.mem_biUnion h1 h2
  refine ((List.finite_length_eq Bool L).biUnion fun U _ => Set.Subsingleton.finite ?_).subset this
  intro y hy z hz; exact lemma_nine hy hz

/-- **(G)** -/
lemma good_start {θ : ℝ} (hσ : |σ| = 1) (he : ε ≤ θ/4) (θ0 : 0 < θ)
    (hL : ∀ a b, Tile a b → a+max 8 (2*L) ≤ b → ∃ s, a ≤ s ∧ s+L ≤ b ∧ ∀ h, Dv a b L h s < ε)
    (hT : Tile a b) (ab : a+max 8 (2*L) ≤ b) (hb : ∀ h, 3/4*θ ≤ σ*bI (P^[h] a) (P^[h] b)) :
    ∃ s, a ≤ s ∧ s ≤ b ∧ Col s ∈ Good L σ := by
  obtain ⟨s,s1,s2,s3⟩ := hL a b hT ab
  refine ⟨s,s1,by omega,seg s (s+L),by rw [length_seg]; omega,fun h _ => ?_⟩
  rw [ex_win]
  have a := (abs_lt.1 (show |σ*(bI (P^[h] s) (P^[h] (s+L))-bI (P^[h] a) (P^[h] b))| < ε by
    rw [abs_mul,hσ,one_mul]; exact s3 h)).1
  linarith [hb h]

/-- x is at distance at most w from a cut with a column of G. -/
def Near (G : Set Ray) (w x : ℕ) : Prop := ∃ p, Col p ∈ G ∧ p ≤ x+w ∧ x ≤ p+w

lemma Near.mono {G : Set Ray} {w w' x : ℕ} (h : Near G w x) (l : w ≤ w') : Near G w' x := by
  obtain ⟨p,h1,h2,h3⟩ := h; exact ⟨p,h1,by omega,by omega⟩

/-- (6.3) on the long range of heights used in Lemma 10. -/
lemma long_sum (hK : K1) {η : ℝ} (h0 : 0 < η) : ∃ S, ∀ s ≥ S, ∀ h ≥ s, ∀ w p q : ℕ, w ≤ 16^s → p ≤ q+(w+2) →
    q ≤ p+(w+2) → |psi h (Col p)-psi h (Col q)| ≤ η := by
  obtain ⟨n0,hn⟩ := eventually_atTop.1 (hK.eventually (gt_mem_nhds (show 0 < η/20 by positivity)))
  refine ⟨max n0 2,fun s hs h hh w p q hw h1 h2 => ?_⟩
  have g : ((w+2:ℕ):ℝ) ≤ (4/3)^(11*h) := by
    have a1 : w+2 ≤ 16^h+2 := Nat.add_le_add_right (hw.trans (Nat.pow_le_pow_right (by norm_num) hh)) 2
    have a2 : (256:ℝ) ≤ 16^h := by
      have : (16:ℝ)^2 ≤ 16^h := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have a3 : (16:ℝ)^h*(5/4)^h ≤ (4/3)^(11*h) := by
      rw [← mul_pow,pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) h
    have a4 : (5/4:ℝ)^2 ≤ (5/4)^h := pow_le_pow_right₀ (by norm_num) (by omega)
    have a5 : ((w+2:ℕ):ℝ) ≤ 16^h+2 := by exact_mod_cast a1
    nlinarith
  refine (six_three h p q h1 h2 g).trans ?_
  have cv : Icc h (h+11*h) ⊆ ((Icc h (2*h)) ∪ (Icc (2*h) (2*(2*h)))) ∪
      ((Icc (4*h) (2*(4*h))) ∪ (Icc (8*h) (2*(8*h)))) := by
    intro i hi
    have := mem_Icc.1 hi
    simp only [mem_union,mem_Icc]; omega
  have un (A B : Finset ℕ) : ∑ i ∈ A ∪ B, om i ≤ ∑ i ∈ A, om i+∑ i ∈ B, om i := by
    rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun i _ => om_nonneg i)
  have t := sum_le_sum_of_subset_of_nonneg cv fun i _ _ => om_nonneg i
  have t1 := un ((Icc h (2*h)) ∪ (Icc (2*h) (2*(2*h)))) ((Icc (4*h) (2*(4*h))) ∪ (Icc (8*h) (2*(8*h))))
  have t2 := un (Icc h (2*h)) (Icc (2*h) (2*(2*h)))
  have t3 := un (Icc (4*h) (2*(4*h))) (Icc (8*h) (2*(8*h)))
  have b1 := hn h (by omega)
  have b2 := hn (2*h) (by omega)
  have b3 := hn (4*h) (by omega)
  have b4 := hn (8*h) (by omega)
  linarith

/-- **Lemma 10 (the distance shrinks)**, with s(w) = ⌈¼log₂w⌉ = ⌈log₁₆w⌉. -/
theorem lemma_ten (hK : K1) {θ : ℝ} (hσ : |σ| = 1) (he : ε ≤ θ/4) (θ0 : 0 < θ)
    (hL : ∀ a b, Tile a b → a+max 8 (2*L) ≤ b → ∃ s, a ≤ s ∧ s+L ≤ b ∧ ∀ h, Dv a b L h s < ε)
    {H1 : ℕ} (hH : ∀ h ≥ H1, ∀ p, Col p ∈ Good L σ → 7/8*θ ≤ σ*psi h (Col p)) :
    ∃ W : ℕ, 2 ≤ W ∧ ∀ w ≥ W, ∀ q, Near (Good L σ) w q → ∀ n, P^[Nat.clog 16 w] q ≤ n →
      n ≤ P^[Nat.clog 16 w] (q+1) → Near (Good L σ) (Nat.sqrt w) n := by
  obtain ⟨S,hS⟩ := long_sum hK (show 0 < θ/8 by positivity)
  obtain ⟨T,hT⟩ : ∃ T : ℕ, ∀ s ≥ T, ((max 8 (2*L):ℕ):ℝ) ≤ (4/3)^(s-3) := by
    obtain ⟨T,h⟩ := eventually_atTop.1
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4/3)).eventually_ge_atTop ((max 8 (2*L):ℕ):ℝ))
    exact ⟨T+3,fun s hs => h _ (by omega)⟩
  let S0 := max (max S H1) (max T 3)
  refine ⟨max 1296 (16^S0),(by norm_num : 2 ≤ 1296).trans (le_max_left _ _),fun w hw q hq n n1 n2 => ?_⟩
  have w1 : 1296 ≤ w := (le_max_left _ _).trans hw
  set s := Nat.clog 16 w with hs
  have sS : S0 ≤ s := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 16)).1
    (((le_max_right _ _).trans hw).trans (Nat.le_pow_clog (by norm_num) w))
  have ws : w ≤ 16^s := Nat.le_pow_clog (by norm_num) w
  have s3 : 3 ≤ s := by omega
  have sw : 16^(s-1) < w := Nat.pow_pred_clog_lt_self 16 (by omega)
  obtain ⟨p,p0,p1,p2⟩ := hq
  obtain ⟨r,r1,r2,r3⟩ : ∃ r, q ≤ r ∧ r ≤ q+2 ∧ k r = true := by
    by_contra c
    push Not at c
    have c0 := Bool.eq_false_iff.2 (c q (by omega) (by omega))
    have c1 := Bool.eq_false_iff.2 (c (q+1) (by omega) (by omega))
    have c2 := Bool.eq_false_iff.2 (c (q+2) (by omega) (by omega))
    rcases no_111 q with e | e | e
    · rw [c0] at e; cases e
    · rw [c1] at e; cases e
    · rw [c2] at e; cases e
  have sg (h : ℕ) (hh : s ≤ h) : 3/4*θ ≤ σ*psi h (Col r) := by
    have a := hS s (by omega) h hh w p r ws (by omega) (by omega)
    have b := hH h (by omega) p p0
    have c := (abs_le.1 (show |σ*(psi h (Col p)-psi h (Col r))| ≤ θ/8 by rw [abs_mul,hσ,one_mul]; exact a)).2
    linarith
  have tl : Tile (P^[s] r) (P^[s] (r+1)) := ⟨s,r,r3,rfl,rfl⟩
  have len : P^[s] r+max 8 (2*L) ≤ P^[s] (r+1) := by
    have a := one_b (Col r) s3
    rw [tileK r3,length_seg] at a
    have b := hT s (by omega)
    have : ((max 8 (2*L):ℕ):ℝ) ≤ ((P^[s] (r+1)-P^[s] r:ℕ):ℝ) := by linarith
    have : max 8 (2*L) ≤ P^[s] (r+1)-P^[s] r := by exact_mod_cast this
    omega
  obtain ⟨f,f1,f2,f3⟩ := good_start hσ he θ0 hL tl len fun h => by
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,bI_psi r3]
    exact sg (h+s) (by omega)
  have u1 := (Tr.it_le s).2 r1
  have u2 := (Tr.it_le s).2 (show r+1 ≤ q+3 by omega)
  have u3 := (Tr.it_le s).2 (show q+1 ≤ q+3 by omega)
  have u4 := it_sub s (show q ≤ q+3 by omega)
  rw [show q+3-q = 3 by omega] at u4
  have sq : 2^s*3 ≤ Nat.sqrt w := by
    refine Nat.le_sqrt.2 ?_
    have x1 : 16*16^(s-1) = (2^s)^4 := by
      rw [← pow_succ',show s-1+1 = s by omega,← pow_mul,mul_comm,pow_mul]; norm_num
    have x2 : ((2^s)^2)^2 < 16*w := by
      rw [← pow_mul]; change (2^s)^4 < 16*w
      rw [← x1]; omega
    by_contra c
    push Not at c
    have x3 : w < 9*(2^s)^2 := by linarith [show 2^s*3*(2^s*3) = 9*(2^s)^2 by ring]
    generalize (2^s)^2 = z at x2 x3
    nlinarith
  exact ⟨f,f3,by omega,by omega⟩

theorem finite_of (hK : K1) (hK2 : K2t τ) (hτ : 0 < τ) (hm : Tendsto mr atTop (𝓝 m)) (m0 : m ≠ 0) :
    (Set.range PL.col).Finite := by
  have ho := hK.zero
  have ma : 0 < |m| := abs_pos.2 m0
  set θ := |m|/2 with hθ
  have θ0 : 0 < θ := by positivity
  obtain ⟨σ,hσ,σm⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ*m = 2*θ := by
    rcases abs_cases m with ⟨c,_⟩ | ⟨c,_⟩
    · exact ⟨1,by norm_num,by rw [hθ,c]; ring⟩
    · exact ⟨-1,by norm_num,by rw [hθ,c]; ring⟩
  obtain ⟨ε,e0,e4,e2,hr⟩ := pick hτ (show 0 < θ/4 by positivity)
  obtain ⟨L,_,_,hL'⟩ := starts hK2 hτ e4 e0 hr
  have hL : ∀ a b, Tile a b → a+max 8 (2*L) ≤ b → ∃ s, a ≤ s ∧ s+L ≤ b ∧ ∀ h, Dv a b L h s < ε := by
    intro a b h1 h2
    obtain ⟨s,s1,s2,s3,_⟩ := hL' a b h1 h2
    exact ⟨s,s1,s2,s3⟩
  obtain ⟨H2,hH2⟩ := eventually_atTop.1 (((hm.sub_const m).abs).eventually
    (ge_mem_nhds (show |m-m| < θ/8 by rw [sub_self,abs_zero]; positivity)))
  have big (h : ℕ) (hh : H2 ≤ h) : 15/8*θ ≤ σ*mr h := by
    have := (abs_le.1 (show |σ*(mr h-m)| ≤ θ/8 by rw [abs_mul,hσ,one_mul]; exact hH2 h hh)).1
    linarith
  obtain ⟨H1,hH1⟩ := six_four_fin ho (good_finite L σ) θ0
  obtain ⟨W,W2,hW⟩ := lemma_ten hK hσ e2 θ0 hL (H1 := max H1 H2) fun h hh p hp => by
    have a := hH1 h (le_of_max_le_left hh) p hp
    have b := big h (le_of_max_le_right hh)
    have := (abs_le.1 (show |σ*(psi h (Col p)-mr h)| ≤ θ by rw [abs_mul,hσ,one_mul]; exact a)).1
    linarith
  set G := Good L σ
  -- a good cut exists
  obtain ⟨g0,hg0⟩ : ∃ g, Col g ∈ G := by
    have len : Tr.N (max H2 (max 8 (2*L)))+max 8 (2*L) ≤ Tr.N (max H2 (max 8 (2*L))+1) := by
      have a := row_len (max H2 (max 8 (2*L)))
      have b : ((max 8 (2*L):ℕ):ℝ) ≤ (max H2 (max 8 (2*L)):ℕ) := Nat.cast_le.2 (le_max_right _ _)
      have : ((Tr.N (max H2 (max 8 (2*L)))+max 8 (2*L):ℕ):ℝ) ≤ Tr.N (max H2 (max 8 (2*L))+1) := by
        rw [Nat.cast_add]; linarith
      exact_mod_cast this
    obtain ⟨s,_,_,h⟩ := good_start hσ e2 θ0 hL (row_tile _) len fun h => by
      rw [row_up,row_up,show max H2 (max 8 (2*L))+1+h = max H2 (max 8 (2*L))+h+1 by omega,row_bI]
      linarith [big (max H2 (max 8 (2*L))+h) (by omega)]
    exact ⟨s,h⟩
  let Row (j w : ℕ) : Prop := ∀ x, Tr.N j ≤ x → x ≤ Tr.N (j+1) → Near G w x
  have down {j w : ℕ} (hw : W ≤ w) (h : Row j w) : Row (j+Nat.clog 16 w) (Nat.sqrt w) := by
    intro x x1 x2
    obtain ⟨q,q1,q2⟩ := cov (Nat.clog 16 w) x
    rw [← row_up] at x1
    rw [show j+Nat.clog 16 w+1 = j+1+Nat.clog 16 w by omega,← row_up] at x2
    have b1 : Tr.N j ≤ q := Nat.lt_succ_iff.1 ((Tr.it_lt _).1 (x1.trans_lt q2))
    have b2 : q ≤ Tr.N (j+1) := (Tr.it_le _).1 (q1.trans x2)
    exact hW w hw q (h q b1 b2) x q1 q2.le
  have fall : ∀ w j, Row j w → ∃ i, Row i W := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro j h
      rcases le_total w W with c | c
      · exact ⟨j,fun x h1 h2 => (h x h1 h2).mono c⟩
      · exact ih _ (Nat.sqrt_lt_self (by omega)) _ (down c h)
  obtain ⟨j,hj⟩ := fall (g0+Tr.N 1) 0 fun x _ h2 => ⟨g0,hg0,by omega,(show x ≤ Tr.N 1 from h2).trans (by omega)⟩
  set s0 := Nat.clog 16 W
  have s1 : 1 ≤ s0 := Nat.clog_pos (by norm_num) W2
  have rows (i : ℕ) : Row (j+i*s0) W := by
    induction i with
    | zero => simpa using hj
    | succ i ih =>
      have := down le_rfl ih
      rw [show j+(i+1)*s0 = j+i*s0+s0 by ring]
      exact fun x h1 h2 => (this x h1 h2).mono (Nat.sqrt_le_self W)
  -- the columns of the rows between
  let Sc : ℕ → Set Ray := fun r => {c | ∃ i x, Tr.N (j+i*s0+r) ≤ x ∧ x ≤ Tr.N (j+i*s0+r+1) ∧ Col x = c}
  have fin (r : ℕ) : (Sc r).Finite := by
    induction r with
    | zero =>
      refine (Op.col_near (good_finite L σ) W).subset ?_
      rintro _ ⟨i,x,h1,h2,rfl⟩
      obtain ⟨p,p1,p2,p3⟩ := rows i x h1 h2
      exact ⟨x,p,p1,p3,p2,rfl⟩
    | succ r ih =>
      have im : {c | ∃ q, Col q ∈ Sc r ∧ Col (P q) = c}.Finite := by
        refine (ih.image fun y n => y (n+1)).subset ?_
        rintro _ ⟨q,hq,rfl⟩; exact ⟨Col q,hq,rfl⟩
      refine (im.union (Op.col_up im)).subset ?_
      rintro _ ⟨i,x,h1,h2,rfl⟩
      obtain ⟨q,q1,q2⟩ := exists_run x
      have b1 : Tr.N (j+i*s0+r) ≤ q := by
        rw [show j+i*s0+(r+1) = j+i*s0+r+1 by omega,N_succ] at h1
        exact Nat.lt_succ_iff.1 (RO.P_lt_iff.1 (h1.trans_lt q2))
      have b2 : q ≤ Tr.N (j+i*s0+r+1) := by
        rw [show j+i*s0+(r+1)+1 = j+i*s0+r+1+1 by omega,N_succ] at h2
        exact not_lt.1 fun l => absurd (RO.P_lt_iff.2 l) (not_lt.2 (q1.trans h2))
      have mq : Col q ∈ Sc r := ⟨i,q,b1,b2,rfl⟩
      have := P_succ_le q
      rcases (show x = P q ∨ x = P q+1 by omega) with rfl | rfl
      · exact .inl ⟨q,mq,rfl⟩
      · exact .inr ⟨P q,⟨q,mq,rfl⟩,rfl⟩
  refine (((Set.finite_Iio (Tr.N j)).image Col).union (Set.Finite.biUnion (Set.finite_Iio s0) fun r _ => fin r)).subset ?_
  rintro _ ⟨x,rfl⟩
  by_cases c : x < Tr.N j
  · exact .inl ⟨x,c,rfl⟩
  · right
    have ex : ∃ J, x ≤ Tr.N (J+1) := ⟨x,by have := Tr.N_big (x+1); omega⟩
    classical
    obtain ⟨J,J1,J2,J3⟩ : ∃ J, j ≤ J ∧ Tr.N J ≤ x ∧ x ≤ Tr.N (J+1) := by
      have g := Nat.find_spec ex
      by_cases z : Nat.find ex ≤ j
      · have mono : Tr.N (Nat.find ex+1) ≤ Tr.N (j+1) := monotone_nat_of_le_succ N_le (by omega)
        exact ⟨j,le_rfl,by omega,g.trans mono⟩
      · have := Nat.find_min ex (m := Nat.find ex-1) (by omega)
        rw [show Nat.find ex-1+1 = Nat.find ex by omega] at this
        exact ⟨Nat.find ex,by omega,by omega,g⟩
    refine Set.mem_biUnion (x := (J-j)%s0) (Set.mem_Iio.2 (Nat.mod_lt _ s1)) ⟨(J-j)/s0,x,?_,?_,rfl⟩
    all_goals
      have := Nat.div_add_mod' (J-j) s0
      rwa [show j+(J-j)/s0*s0+(J-j)%s0 = J by omega]

/-- **Theorem 3.** -/
theorem theorem_three (h1 : K1) (h2 : K2) :
    ∃ φ : ℝ, Tendsto DB.q atTop (𝓝 φ) ∧ (φ = 1/2 ↔ ¬ PL.Morphic k) := by
  obtain ⟨τ,hτ,h2⟩ := h2
  have hs := om_steps h1.zero
  obtain ⟨m,hm⟩ := rows_converge h2 hτ hs
  have mean := (mean_rows (flat_of_k2 h2 hτ) hs m).2 hm
  refine ⟨(1+m)/2,Op.share_iff.2 mean,?_⟩
  constructor
  · intro e hK
    have : m = 0 := by linarith
    subst this
    exact Op.morphic_not_half hK mean
  · intro hK
    have : m = 0 := by
      by_contra m0
      exact hK (Mor.columns_iff.2 (finite_of h1 h2 hτ hm m0))
    rw [this]; norm_num

/-- Theorem 1 by way of Theorem 3, as in the note. -/
theorem theorem_one' (hF : CondF) : ∃ φ : ℝ, Tendsto DB.q atTop (𝓝 φ) ∧ (φ = 1/2 ↔ ¬ PL.Morphic k) :=
  theorem_three (k1_of_F hF) ⟨1,one_pos,k2_of_F hF one_pos⟩

end Kol.Rm
