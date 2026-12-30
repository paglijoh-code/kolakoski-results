import MhSlow

/-! `results/measures/matched-share`, statement (1): a slowly vanishing bound for the matched share of
blocks of a chosen length already gives unique ergodicity. -/
namespace Kol.Mh
open Kol.TT Kol.TZ Kol.FG Set Filter Topology
open Kol.Kc (UE cut)
variable {T : List Bool → ℝ} {m a B K : ℝ} {v w s : List Bool} {n t : ℕ}

/-- `q_t`: the least share, with reversal, among all blocks of exactly `n` ancestor letters at
height `t`. -/
noncomputable def exact (t n : ℕ) : ℝ :=
  sInf {s | ∃ x ∈ Xs, ∃ ts : List Bool, ts.length = t ∧ s = shr true x n ts}

lemma exact_nonneg (t n : ℕ) : 0 ≤ exact t n :=
  Real.sInf_nonneg (by rintro _ ⟨x,_,ts,_,rfl⟩; exact shr_nonneg _ _ _ _)

lemma exact_le (hw : DB.Smooth w) (h : w.length = n) (hs : s.length = t) :
    exact t n ≤ share fz (rho true) Lty (cut w s) := by
  obtain ⟨x,hx,b,e⟩ := DZ.mem_Lg_Xs.2 hw
  refine csInf_le ⟨0,by rintro _ ⟨x,_,ts,_,rfl⟩; exact shr_nonneg _ _ _ _⟩ ⟨_,zsh_mem_Xs hx b,s,hs,?_⟩
  unfold shr blk
  rw [wd_zsh,zero_add,← h,e]

lemma share_le_one (l : List (List Bool)) : share fz (rho true) Lty l ≤ 1 := by
  classical
  refine div_le_one_of_le₀ (Nat.cast_le.2 (Finset.sup_le fun σ _ => ?_)) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (Fin.sum_univ_fun_getElem l Lty)
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

lemma exact_le_one (t n : ℕ) : exact t n ≤ 1 :=
  (exact_le (hw := Kz_mem_Xs 0 n) (length_wd _ _ _) (List.length_replicate (n := t) (a := true))).trans
    (share_le_one _)

/-- The greatest mean of the observable on smooth words of length at least `K`. -/
noncomputable def Av (T : List Bool → ℝ) (K : ℝ) : ℝ :=
  sSup {r | ∃ v, DB.Smooth v ∧ v ≠ [] ∧ K ≤ v.length ∧ r = |T v|/v.length}

lemma Av_ne (T : List Bool → ℝ) (K : ℝ) :
    {r | ∃ v, DB.Smooth v ∧ v ≠ [] ∧ K ≤ (v.length:ℝ) ∧ r = |T v|/v.length}.Nonempty := by
  obtain ⟨N,h⟩ := exists_nat_ge K
  refine ⟨_,wd Kz 0 (N+1),Kz_mem_Xs _ _,fun e => ?_,?_,rfl⟩
  · have := congrArg List.length e; rw [length_wd] at this; simp at this
  · rw [length_wd]; push_cast; linarith

lemma Ob.quot (h : Ob T m) (v : List Bool) : |T v|/v.length ≤ 2 := by
  rcases eq_or_ne v [] with rfl | c
  · simp
  · rw [div_le_iff₀ (by exact_mod_cast List.length_pos_iff.2 c)]; exact h.le v

lemma Av_bdd (h : Ob T m) (K : ℝ) :
    BddAbove {r | ∃ v, DB.Smooth v ∧ v ≠ [] ∧ K ≤ (v.length:ℝ) ∧ r = |T v|/v.length} :=
  ⟨2,by rintro _ ⟨v,_,_,_,rfl⟩; exact h.quot v⟩

lemma Av_le_two (h : Ob T m) (K : ℝ) : Av T K ≤ 2 :=
  csSup_le (Av_ne T K) (by rintro _ ⟨v,_,_,_,rfl⟩; exact h.quot v)

lemma Av_nonneg (T : List Bool → ℝ) (K : ℝ) : 0 ≤ Av T K :=
  Real.sSup_nonneg (by rintro _ ⟨v,_,_,_,rfl⟩; positivity)

lemma Av_anti (h : Ob T m) : Antitone (Av T) := fun _ _ l =>
  csSup_le_csSup (Av_bdd h _) (Av_ne T _) (by rintro _ ⟨v,a,b,c,r⟩; exact ⟨v,a,b,l.trans c,r⟩)

lemma le_Av (h : Ob T m) (w : List Bool) (hw : DB.Smooth w) (k : K ≤ w.length) : |T w| ≤ Av T K*w.length := by
  rcases eq_or_ne w [] with rfl | c
  · rw [h.nil]; simp
  · rw [← div_le_iff₀ (by exact_mod_cast List.length_pos_iff.2 c)]
    exact le_csSup (Av_bdd h K) ⟨w,hw,c,k,rfl⟩

/-- The means at the scales `(6/5)^t` and `(4B)^t`. -/
lemma step (h : Ob T m) (hB : 1 < B) (hn : 4 ≤ n) (hn' : (n:ℝ) ≤ B^t) : Av T ((4*B)^t) ≤
    (1-exact t n)*Av T ((6/5)^t)+(8+6*m)*(9/10)^t := by
  refine csSup_le (Av_ne T _) ?_
  rintro _ ⟨v,hv,v0,k,rfl⟩
  have p : (0:ℝ) < v.length := by exact_mod_cast List.length_pos_iff.2 v0
  have m0 := h.pos
  have t2 := two_scales h (fun w hw c => le_Av h w hw c) (Av_nonneg T ((6/5)^t)) (by positivity)
    (exact_le_one t n) hn (fun w s a b c => exact_le a b c) hv
  rw [div_le_iff₀ p]
  refine t2.trans ?_
  have h2 : (0:ℝ) < 2^t := by positivity
  have hh : (0:ℝ) < (1/2)^t := by positivity
  have e2 : (2:ℝ)^t*(1/2)^t = 1 := by rw [← mul_pow]; norm_num
  have a1 : (n:ℝ)*2^t ≤ v.length*(1/2)^t := by
    have : (n:ℝ)*2^t*2^t ≤ v.length := by
      refine le_trans ?_ k
      rw [show (4:ℝ)*B = B*2*2 by ring,mul_pow,mul_pow]
      gcongr
    calc (n:ℝ)*2^t = (n*2^t*2^t)*(1/2)^t := by linear_combination -(n:ℝ)*2^t*e2
      _ ≤ _ := mul_le_mul_of_nonneg_right this hh.le
  have a2 : (1:ℝ) ≤ v.length*(1/2)^t := by
    have : (2:ℝ)^t ≤ v.length := (pow_le_pow_left₀ (by norm_num) (by linarith) t).trans k
    calc (1:ℝ) = 2^t*(1/2)^t := e2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right this hh.le
  have b1 : (1/2:ℝ)^t ≤ (9/10)^t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have b2 : (3/4:ℝ)^t ≤ (9/10)^t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have b3 : (6/5:ℝ)^t*(3/4)^t = (9/10)^t := by rw [← mul_pow]; norm_num
  have c1 := mul_le_mul_of_nonneg_left b1 p.le
  have c2 := mul_le_mul_of_nonneg_left b2 (mul_nonneg p.le m0)
  have c3 := mul_le_mul_of_nonneg_left (a2.trans c1) m0
  have key : (v.length:ℝ)*((2*(6/5)^t+2*m)*(2*(3/4)^t)) = 4*(v.length*(9/10)^t)+4*(v.length*m*(3/4)^t) := by
    rw [← b3]; ring
  rw [mul_add,key]
  linarith

/-- The values at places `j` and `j+h` telescope. -/
lemma tele {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i) (h2 : ∀ i, u i ≤ 2) (h N : ℕ) :
    ∑ j ∈ Finset.range N, (u j-u (j+h)) ≤ 2*h := by
  have a := Finset.sum_range_add u N h
  have b := Finset.sum_range_add u h N
  rw [Nat.add_comm h N,a] at b
  have c : ∑ i ∈ Finset.range h, u i ≤ 2*h := by
    refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  have d : 0 ≤ ∑ i ∈ Finset.range h, u (N+i) := Finset.sum_nonneg fun i _ => h0 _
  rw [Finset.sum_sub_distrib]
  simp only [Nat.add_comm _ h]
  linarith

/-- The heights from `2^j` up to `2^(j+1)`. -/
def bin (j : ℕ) : Finset ℕ := Finset.Ico (2^j) (2^(j+1))

lemma bin_ne (j : ℕ) : (bin j).Nonempty := ⟨2^j,by rw [bin,Finset.mem_Ico,pow_succ]; have : 0 < 2^j := by positivity
                                                   omega⟩

/-- The greatest value of `q_t` over a dyadic range of heights. -/
noncomputable def top (n : ℕ → ℕ) (j : ℕ) : ℝ := (bin j).sup' (bin_ne j) fun t => exact t (n t)

/-- **Statement (1).** If the smooth shift is not uniquely ergodic, then for every `B > 1` and every
choice of lengths `4 ≤ n_t ≤ B^t` the greatest values of `q_t` over the dyadic ranges are summable. -/
theorem dyadic (hU : ¬ UE) (hB : 1 < B) {n : ℕ → ℕ} (hn : ∀ᶠ t in atTop, 4 ≤ n t ∧ (n t:ℝ) ≤ B^t) :
    Summable (top n) := by
  obtain ⟨T,m,a,m0,a0,ob,ha⟩ := observable hU
  have aA (K : ℝ) : a ≤ Av T K := by
    obtain ⟨N,hN⟩ := exists_nat_ge K
    obtain ⟨v,hv,l,b⟩ := ha (N+1)
    have p : (0:ℝ) < v.length := by exact_mod_cast (Nat.succ_pos N).trans_le l
    have := b.trans (le_Av (K := K) ob v hv (hN.trans (by exact_mod_cast (Nat.le_succ N).trans l)))
    exact le_of_mul_le_mul_right this p
  obtain ⟨t0,ht0⟩ := eventually_atTop.1 hn
  choose t ht e using fun j => Finset.exists_mem_eq_sup' (bin_ne j) fun t => exact t (n t)
  have lo (j) : 2^j ≤ t j := (Finset.mem_Ico.1 (ht j)).1
  have hi (j) : t j < 2^(j+1) := (Finset.mem_Ico.1 (ht j)).2
  have jt (j) : j ≤ t j := (Nat.lt_two_pow_self).le.trans (lo j)
  obtain ⟨H,hH⟩ := pow_unbounded_of_one_lt (4*B) (by norm_num : (1:ℝ) < 6/5)
  rw [← summable_nat_add_iff t0]
  set u : ℕ → ℝ := fun j => Av T ((6/5)^t (j+t0)) with hu
  have one (j : ℕ) : a*top n (j+t0) ≤ (u j-u (j+(H+1)))+(8+6*m)*(9/10)^j := by
    set r := t (j+t0) with hr
    obtain ⟨n4,nB⟩ := ht0 r ((Nat.le_add_left _ _).trans (jt _))
    have s := step (t := r) ob hB n4 nB
    have E : top n (j+t0) = exact r (n r) := e (j+t0)
    have d : u (j+(H+1)) ≤ Av T ((4*B)^r) := by
      refine Av_anti ob ?_
      have g : H*r ≤ t (j+(H+1)+t0) := by
        refine le_trans ?_ (lo _)
        rw [show j+(H+1)+t0 = H+(j+t0+1) by omega,pow_add]
        exact Nat.mul_le_mul (Nat.lt_two_pow_self).le (hi _).le
      calc (4*B)^r ≤ ((6/5:ℝ)^H)^r := pow_le_pow_left₀ (by linarith) hH.le r
        _ = (6/5)^(H*r) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) g
    have w : (9/10:ℝ)^r ≤ (9/10)^j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Nat.le_add_right _ _).trans (jt _))
    have w' := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 8+6*m)
    have z := mul_le_mul_of_nonneg_right (aA ((6/5)^r)) (exact_nonneg r (n r))
    rw [E]
    change _ ≤ (Av T ((6/5)^r)-_)+_
    linarith
  have G : Summable fun j : ℕ => (9/10:ℝ)^j := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine summable_of_sum_range_le (c := (2*((H+1 : ℕ):ℝ)+(8+6*m)*∑' j : ℕ, (9/10:ℝ)^j)/a) (fun j => ?_) fun N => ?_
  · rw [show top n (j+t0) = exact _ _ from e (j+t0)]; exact exact_nonneg _ _
  · rw [le_div_iff₀ a0,mul_comm,Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ => one j).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_le_add (tele (fun _ => Av_nonneg _ _) (fun _ => Av_le_two ob _) _ _)
      (mul_le_mul_of_nonneg_left (G.sum_le_tsum _ fun _ _ => by positivity) (by positivity))

/-- **If the sum of `q_t/t` diverges, the smooth shift is uniquely ergodic.** -/
theorem of_sum (hB : 1 < B) {n : ℕ → ℕ} (hn : ∀ᶠ t in atTop, 4 ≤ n t ∧ (n t:ℝ) ≤ B^t)
    (h : ¬ Summable fun t : ℕ => exact t (n t)/t) : UE := by
  by_contra hU
  refine h ?_
  have S := dyadic hU hB hn
  have f0 (t : ℕ) : 0 ≤ exact t (n t)/t := div_nonneg (exact_nonneg _ _) (Nat.cast_nonneg _)
  have top0 (j : ℕ) : 0 ≤ top n j :=
    (exact_nonneg _ _).trans (Finset.le_sup' (fun t => exact t (n t)) (bin_ne j).choose_spec)
  have k (N : ℕ) : ∑ t ∈ Finset.range (2^N), exact t (n t)/t ≤ ∑ j ∈ Finset.range N, top n j := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos (Nat.le_succ N))]
      refine add_le_add ih ?_
      have p : (0:ℝ) < 2^N := by positivity
      refine (Finset.sum_le_sum (g := fun _ => top n N/2^N) fun t ht => ?_).trans_eq ?_
      · have l : ((2^N : ℕ):ℝ) ≤ t := by exact_mod_cast (Finset.mem_Ico.1 ht).1
        push_cast at l
        exact div_le_div₀ (top0 N) (Finset.le_sup' (fun t => exact t (n t)) ht) p l
      · rw [Finset.sum_const,Nat.card_Ico,pow_succ,show 2^N*2-2^N = 2^N by omega,nsmul_eq_mul]
        push_cast; field_simp
  refine summable_of_sum_range_le (c := ∑' j, top n j) f0 fun N => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_two_pow_self).le) fun t _ _ => f0 t).trans
    ((k N).trans (S.sum_le_tsum _ fun j _ => top0 j))

/-- **A bound `q_t ≥ c/log t`** from some height on gives unique ergodicity. -/
theorem of_log (hB : 1 < B) {n : ℕ → ℕ} (hn : ∀ᶠ t in atTop, 4 ≤ n t ∧ (n t:ℝ) ≤ B^t) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t : ℕ in atTop, c/Real.log t ≤ exact t (n t)) : UE := by
  by_contra hU
  have S := dyadic hU hB hn
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have s : Summable fun j : ℕ => c/Real.log 2*(j:ℝ)⁻¹ := by
    rw [← summable_nat_add_iff N]
    refine ((summable_nat_add_iff N).2 S).of_nonneg_of_le (fun j => by positivity) fun j => ?_
    have a := hN (2^(j+N)) ((Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le)
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at a
    refine (le_of_eq ?_).trans (a.trans (Finset.le_sup' (fun t => exact t (n t))
      (Finset.mem_Ico.2 ⟨le_rfl,Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)⟩)))
    rw [mul_comm ((j+N : ℕ):ℝ),← div_div,div_eq_mul_inv (c/Real.log 2)]
  exact Real.not_summable_natCast_inv ((summable_mul_left_iff (by positivity)).1 s)

/-- The example `n_t = 2^t`. -/
theorem of_log_two {c : ℝ} (hc : 0 < c) (h : ∀ᶠ t : ℕ in atTop, c/Real.log t ≤ exact t (2^t)) : UE :=
  of_log (B := 2) (by norm_num) (n := fun t => 2^t) (by
    filter_upwards [eventually_ge_atTop 2] with t ht
    exact ⟨(Nat.pow_le_pow_right two_pos ht : 2^2 ≤ 2^t),by push_cast; exact le_rfl⟩) hc h

end Kol.Mh
