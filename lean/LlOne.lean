import LlSlow
import LlHand

/-! limit-laws, Corollary 5 and Proposition 6. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (cpl cpl_cpl MinSub Lg Lg_Yh Lg_mono exists_minSub CondII)
open Kol.FS (Ms der dc_base Freq Per law_MX flip emb emb_iter Share Band plus)
open Kol.DZ.Ray (Law_MX)

variable {μ η : Measure (ℤ → Bool)} {φ α β C θ : ℝ} {p s e : ℕ}

lemma count_cnt {a b : ℕ} (h : a ≤ b) :
    ((seg a b).count true : ℕ) = FS.cnt (fun i => seg i (i+[true].length) = [true]) a b := by
  have x := FS.cnt_split (fun i => seg i (i+[true].length) = [true]) h
  have y := count_hits a
  have z := count_hits b
  rw [← seg_append (Nat.zero_le a) h,count_append] at z
  unfold FS.hits at y z
  omega

/-- A bound on the number of 2s with an exponent below 1 gives the frequency. -/
lemma freq_of_law (h : FS.Law φ θ) (t : θ < 1) : Freq [true] φ := by
  obtain ⟨C,hC⟩ := h
  have a : Tendsto (fun M : ℕ => C*(M : ℝ)^(-(1-θ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show 0 < 1-θ by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul C
    rwa [mul_zero] at this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ a)
  filter_upwards [eventually_ge_atTop 1] with M hM
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Real.dist_eq,← count_hits,div_sub' M0.ne',abs_div,abs_of_pos M0,div_le_iff₀ M0]
  have e : (M : ℝ)^(-(1-θ))*M = (M : ℝ)^θ := by
    conv_lhs => rw [← Real.rpow_one (M : ℝ),← Real.rpow_mul M0.le,← Real.rpow_add M0]
    congr 1; ring
  rw [mul_assoc,e,mul_comm (M : ℝ) φ]
  exact hC M hM

/-- The mean letter of the only law on a member with a positive share is 1+φ. -/
lemma share_mean (fin : Finite (Ms FC.Yh)) (B : Ms FC.Yh) (sh : Share fin B)
    (hf : Freq [true] φ) (hη : η ∈ DZ.Law B.1) (one : ∃! ν, ν ∈ DZ.Law B.1) : mb η = 1+φ := by
  have key (r : ℝ) (r0 : 0 < r) : ∃ N : ℕ, ∀ a b, a ≤ b → seg a b ∈ Lg B.1 →
      |(FS.cnt (fun i => seg i (i+[true].length) = [true]) a b : ℝ)-(mb η-1)*((b : ℝ)-a)| ≤
        r*((b : ℝ)-a)+N*(1+|mb η-1|) := by
    obtain ⟨N,hN⟩ := even_mean (Y := emb B) (fun ν hν => congrArg mb (one.unique hν hη)) r0
    refine ⟨N,fun a b h w => ?_⟩
    have ab : (a : ℝ) ≤ b := by exact_mod_cast h
    have m0 := abs_nonneg (mb η-1)
    have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [← count_cnt h]
    by_cases l : N ≤ b-a
    · have := hN _ w (by rwa [length_seg])
      rw [valsum_eq,length_seg,Nat.cast_add,Nat.cast_sub h] at this
      rw [show ((b : ℝ)-a+(count true (seg a b) : ℝ)-mb η*((b : ℝ)-a)) =
        (count true (seg a b) : ℝ)-(mb η-1)*((b : ℝ)-a) by ring] at this
      have : 0 ≤ (N : ℝ)*(1+|mb η-1|) := by positivity
      linarith
    · have c : (count true (seg a b) : ℝ) ≤ (b : ℝ)-a := by
        have := count_le_length (a := true) (l := seg a b)
        rw [length_seg] at this
        rw [← Nat.cast_sub h]; exact_mod_cast this
      have d : (b : ℝ)-a ≤ N := by rw [← Nat.cast_sub h]; exact_mod_cast (by omega : b-a ≤ N)
      calc _ ≤ |(count true (seg a b) : ℝ)|+|(mb η-1)*((b : ℝ)-a)| := abs_sub _ _
        _ = (count true (seg a b) : ℝ)+|mb η-1| * ((b : ℝ)-a) := by
          rw [abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ)-a by linarith),
            abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ N+|mb η-1| * N := add_le_add (c.trans d) (mul_le_mul_of_nonneg_left d m0)
        _ ≤ _ := by nlinarith
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun r r0 => ?_
    obtain ⟨N,hN⟩ := key r r0
    have := (FS.compare fin sh hf (mb η-1-r) (N*(1+|mb η-1|))).1 fun a b h w => by
      linarith [(abs_le.1 (hN a b h w)).1]
    linarith
  · refine le_of_forall_pos_le_add fun r r0 => ?_
    obtain ⟨N,hN⟩ := key r r0
    have := (FS.compare fin sh hf (mb η-1+r) (N*(1+|mb η-1|))).2 fun a b h w => by
      linarith [(abs_le.1 (hN a b h w)).2]
    linarith

/-- The only law on a subsystem with CA = A has the mean letter 3/2. -/
lemma free_mean (A : Ms FC.Yh) (s : flip A.1 = A.1) (hη : η ∈ DZ.Law A.1)
    (one : ∃! ν, ν ∈ DZ.Law A.1) : mb η = 3/2 := by
  have M := Law_MX (Y := emb A) hη
  refine mb_symm M (one.unique ?_ hη)
  have c := Ray.cpl_MX M
  refine ⟨c.1,c.2.1,?_⟩
  rw [Measure.map_apply measurable_cpl A.2.2.closed.measurableSet.compl]
  have : cpl ⁻¹' A.1ᶜ = A.1ᶜ := by rw [preimage_compl]; exact congrArg compl s
  rw [this]; exact hη.2.2

/-- One law on each member of a cycle through A. -/
lemma one_of (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A)
    (h : (∃ i, flip (D^[i] A).1 = (D^[i] A).1) → ∃ i, (Er (emb (D^[i] A))).Finite) (i : ℕ) :
    ∃! ν, ν ∈ DZ.Law (D^[i] A).1 := by
  obtain ⟨c,C,val⟩ := cyc_of A hp per
  have o := C.one (fun ⟨j,s⟩ => by
    obtain ⟨i,f⟩ := h ⟨_,(sym_flip _).1 (by rwa [val] at s)⟩
    refine ⟨p*i-i,?_⟩
    rwa [val,back_iter hp per]) (p*i-i)
  rwa [val,back_iter hp per] at o

lemma returns (fin : Finite (Ms FC.Yh)) (A : Ms FC.Yh) : ∃ p, 1 ≤ p ∧ D^[p] A = A := by
  have : Finite (Ms BY.Z) := fin
  obtain ⟨p,hp,h⟩ := FS.per_of_finite BY A
  exact ⟨p,hp,h⟩

lemma whole (A : Ms FC.Yh) (h : A.1 = Xs) : FC.Yh = Xs :=
  Subset.antisymm OM.Yh_sub_Xs (h ▸ A.2.1)

/-- If all mean letters are 3/2 the cycle is {X}. -/
lemma all_half (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A)
    (one : ∀ i, ∃! ν, ν ∈ DZ.Law (D^[i] A).1)
    (h : ∀ i, ∀ ν ∈ DZ.Law (D^[i] A).1, mb ν = 3/2) : A.1 = Xs := by
  by_contra ne
  obtain ⟨η,hη,-⟩ := one 0
  refine not_half A ne hp per hη (law_period A per hη (one 0)) one ?_
  rw [Finset.prod_congr rfl fun i _ => h i _ (law_iter A hη i),Finset.prod_const,Finset.card_range]

/-- **Corollary 5**, for any numbers as in (1.4) and any exponent below log b₋/log b₊. -/
theorem corollary_five (fin : Finite (Ms FC.Yh)) (a1 : 1 < α) (b1 : 1 < β) (t0 : 0 ≤ θ)
    (t1 : θ < 1) (rate : β^θ < α) (band : Band α β C) (law : FS.Law φ θ)
    (h : (∃ A : Ms FC.Yh, flip A.1 = A.1) →
      ∃ A : Ms FC.Yh, (∃ i, flip (D^[i] A).1 = (D^[i] A).1) ∧ (Er (emb A)).Finite) :
    PL.Morphic PL.kap ∨ ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w := by
  rcases FS.proposition_one_b fin with ⟨⟨n,hn⟩,-⟩ | ⟨-,e,-⟩ | ⟨-,ne,a,-⟩
  · exact Or.inl (PL.lock_morphic hn)
  · refine Or.inr fun w hw => ?_
    have := mem_Lg_Xs.2 hw
    rw [← e] at this
    exact Lg_Yh this
  · exfalso
    obtain ⟨A,⟨j,s⟩,f⟩ := h a
    obtain ⟨p,hp,per⟩ := returns fin A
    have one := one_of A hp per fun _ => ⟨0,f⟩
    have mean (i : ℕ) : ∀ ν ∈ DZ.Law (D^[i] A).1, mb ν = 1+φ := fun ν hν =>
      share_mean fin _ (FS.stay_share fin a1 b1 t0 rate band law _) (freq_of_law law t1) hν (one i)
    obtain ⟨ν,hν,-⟩ := one j
    have m := mean j ν hν
    rw [free_mean _ s hν (one j)] at m
    exact ne (whole A (all_half A hp per one fun i ν hν => (mean i ν hν).trans m.symm))

/-- Every long block of K grows by a factor α at each step, up to a constant. -/
def Long (α : ℝ) : Prop := ∃ c > 0, ∃ m : ℕ, ∀ s e : ℕ, s+m ≤ e → ∀ n,
  c*α^n ≤ (P^[n] e : ℝ)-P^[n] s

lemma long_of_band (a1 : 1 < α) (band : Band α β C) : Long α := by
  have a0 : 0 < α-1 := by linarith
  set κ := max C 0/(α-1)
  have κ0 : 0 ≤ κ := by positivity
  have kk : max C 0 = κ*(α-1) := (div_mul_cancel₀ _ a0.ne').symm
  obtain ⟨m,hm⟩ := exists_nat_ge (κ+1)
  refine ⟨1,one_pos,m,fun s e l n => ?_⟩
  suffices H : α^n+κ ≤ (P^[n] e : ℝ)-P^[n] s by linarith
  induction n with
  | zero =>
    have : (s : ℝ)+m ≤ e := by exact_mod_cast l
    change α^0+κ ≤ (e : ℝ)-s
    rw [pow_zero]; linarith
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have b := (band _ _ (FS.iter_mono (show s ≤ e by omega) n)).1
    have q := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ α)
    have := le_max_left C 0
    rw [pow_succ']
    linarith

/-- At density 1/2 with a rate the only law on a member has the mean letter 3/2. -/
theorem half_mean (fin : Finite (Ms FC.Yh)) (t0 : 0 ≤ θ) (t1 : θ < 1) (rate : (3/2 : ℝ)^θ < α)
    (long : Long α) (law : FS.Law (1/2) θ) (A : Ms FC.Yh) (hη : η ∈ DZ.Law A.1)
    (one : ∃! ν, ν ∈ DZ.Law A.1) : mb η = 3/2 := by
  obtain ⟨c,c0,m,hm⟩ := long
  obtain ⟨L,hL⟩ := FS.stays fin
  have a0 : 0 < α := lt_of_le_of_lt (by positivity) rate
  obtain ⟨ε,ε0,hε⟩ : ∃ ε > 0, (3/2+ε : ℝ)^θ < α := by
    have t : Tendsto (fun x : ℝ => (3/2+x)^θ) (𝓝[>] 0) (𝓝 ((3/2+0)^θ)) :=
      ((Continuous.rpow_const (by fun_prop) fun _ => Or.inr t0).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [add_zero] at t
    obtain ⟨x,h1,h2⟩ := ((t.eventually (gt_mem_nhds rate)).and self_mem_nhdsWithin).exists
    exact ⟨x,h2,h1⟩
  set g := (3/2+ε : ℝ)^θ
  have g0 : 0 < g := by positivity
  obtain ⟨w,hw,l⟩ := FS.some_word A.2.2.ne (L+m+2)
  obtain ⟨s,hs⟩ := Lg_Yh (Lg_mono A.2.1 hw)
  rw [l] at hs
  set e := s+(L+m+2)
  have H := (hL A s e (by omega) (hs ▸ hw)).1
  have low := hm s e (by omega)
  have se (n : ℕ) : P^[n] s ≤ P^[n] e := FS.iter_mono (by omega) n
  have big (n : ℕ) := FS.iter_grow (show 2 ≤ e by omega) n
  obtain ⟨q,q0,per⟩ : ∃ q > 0, ∀ j, (plus fin)^[q*j] A = A := by
    have := fin
    obtain ⟨q,hq,h⟩ := (FS.step fin).symm.injective.mem_periodicPts A
    exact ⟨q,hq,fun j => h.mul_const j⟩
  -- y grows at most like (3/2+ε)^n
  obtain ⟨G,G0,hG⟩ : ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ n in atTop, ((P^[n] e : ℕ) : ℝ)^θ ≤ G*g^n := by
    obtain ⟨K,hK⟩ := prefix_sum (freq_of_law law t1) ε0
    have u (n : ℕ) : (P^[K+n] e : ℝ) ≤ (3/2+ε)^n*P^[K] e := by
      induction n with
      | zero => simp
      | succ n ih =>
        have a := (abs_le.1 (hK (P^[K+n] e) (by have := big (K+n); omega))).2
        rw [← Nat.add_assoc,Function.iterate_succ_apply',pow_succ',mul_assoc]
        have := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 3/2+ε by linarith)
        linarith
    refine ⟨((P^[K] e : ℕ) : ℝ)^θ/g^K,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop K] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    calc _ ≤ ((3/2+ε)^j*(P^[K] e : ℝ))^θ := Real.rpow_le_rpow (Nat.cast_nonneg _) (u j) t0
      _ = g^j*((P^[K] e : ℕ) : ℝ)^θ := by
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith),mul_comm (j : ℝ) θ,Real.rpow_mul (by linarith),
          Real.rpow_natCast]
      _ = _ := by rw [pow_add]; field_simp
  obtain ⟨D₀,hD⟩ := law
  set D' := max D₀ 0
  have D0 : 0 ≤ D' := le_max_right _ _
  have cl (M N : ℕ) (h : M ≤ N) (h1 : 1 ≤ N) :
      |((seg 0 M).count true : ℝ)-1/2*M| ≤ D'*(N : ℝ)^θ := by
    rcases Nat.eq_zero_or_pos M with rfl | p
    · rw [seg_self]; simp only [count_nil,Nat.cast_zero,mul_zero,sub_zero,abs_zero]; positivity
    · refine (hD M p).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) D0)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) t0
  have goal : ∀ r > 0, |mb η-3/2| ≤ r+r := fun r r0 => by
    obtain ⟨N,hN⟩ := even_mean (Y := emb A) (fun ν hν => congrArg mb (one.unique hν hη)) r0
    have t : Tendsto (fun n : ℕ => 2*D'*G/c*(g/α)^n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ g/α)
        ((div_lt_one a0).2 hε)).const_mul (2*D'*G/c)
      rwa [mul_zero] at this
    have a1 : 1 < α := (Real.one_le_rpow (by norm_num) t0).trans_lt rate
    have big2 : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ c*α^n :=
      ((tendsto_pow_atTop_atTop_of_one_lt a1).const_mul_atTop c0).eventually_ge_atTop _
    obtain ⟨n₀,hn⟩ := eventually_atTop.1 (hG.and ((t.eventually (gt_mem_nhds r0)).and big2))
    set n := q*n₀
    obtain ⟨h1,h2,h3⟩ := hn n (Nat.le_mul_of_pos_left _ q0)
    have W := H n
    rw [per] at W
    have x := low n
    have x0 : 0 < (P^[n] e : ℝ)-P^[n] s := lt_of_lt_of_le (by positivity) x
    have a := hN _ W (by
      rw [length_seg]
      have : (N : ℝ) ≤ ((P^[n] e-P^[n] s : ℕ) : ℝ) := by rw [Nat.cast_sub (se n)]; linarith
      exact_mod_cast this)
    rw [valsum_eq,length_seg,Nat.cast_add,Nat.cast_sub (se n)] at a
    have b1 := abs_le.1 (cl _ _ (se n) (by have := big n; omega))
    have b2 := abs_le.1 (cl _ _ (le_refl (P^[n] e)) (by have := big n; omega))
    have sp : ((seg 0 (P^[n] e)).count true : ℝ) =
        (seg 0 (P^[n] s)).count true+(seg (P^[n] s) (P^[n] e)).count true := by
      rw [← seg_append (Nat.zero_le _) (se n),count_append]; push_cast; ring
    have y : 2*D'*((P^[n] e : ℕ) : ℝ)^θ ≤ r*((P^[n] e : ℝ)-P^[n] s) := by
      calc _ ≤ 2*D'*(G*g^n) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2*D'*G/c*(g/α)^n*(c*α^n) := by rw [div_pow]; field_simp
        _ ≤ r*(c*α^n) := mul_le_mul_of_nonneg_right h2.le (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left x r0.le
    have a := abs_le.1 a
    refine le_of_mul_le_mul_right ?_ x0
    rw [← abs_of_pos x0,← abs_mul,abs_of_pos x0,abs_le]
    constructor <;> linarith [a.1,a.2,b1.1,b1.2,b2.1,b2.2]
  have : |mb η-3/2| ≤ 0 := le_of_forall_pos_le_add fun r r0 => by
    have := goal (r/2) (by positivity); linarith
  linarith [abs_nonpos_iff.1 this]

/-- One member with finitely many ergodic laws, or a cycle without free step: then A = X. -/
lemma half_whole (fin : Finite (Ms FC.Yh)) (t0 : 0 ≤ θ) (t1 : θ < 1) (rate : (3/2 : ℝ)^θ < α)
    (long : Long α) (law : FS.Law (1/2) θ) (A : Ms FC.Yh)
    (h : (∃ i, flip (D^[i] A).1 = (D^[i] A).1) → ∃ i, (Er (emb (D^[i] A))).Finite) :
    A.1 = Xs := by
  obtain ⟨p,hp,per⟩ := returns fin A
  have one := one_of A hp per h
  exact all_half A hp per one fun i ν hν => half_mean fin t0 t1 rate long law _ hν (one i)

lemma flip_X : flip Xs = Xs := by
  have a : flip Xs ⊆ Xs := fun x hx => by
    have := cpl_mem_Xs hx
    rwa [cpl_cpl] at this
  exact Subset.antisymm a fun x hx => cpl_mem_Xs hx

/-- **Proposition 6(a)**, with "no parity lock" for "not morphic". -/
theorem six_a (fin : Finite (Ms FC.Yh)) (t0 : 0 ≤ θ) (t1 : θ < 1) (rate : (3/2 : ℝ)^θ < α)
    (long : Long α) (law : FS.Law (1/2) θ) :
    ¬ CondII ∧ (∀ A : Ms FC.Yh, ∃ i, flip (D^[i] A).1 = (D^[i] A).1) ∧
    ((FC.Yh = Xs ∧ MinSub Xs) ∨ (3 ≤ Nat.card (Ms FC.Yh) ∧ ∀ A : Ms FC.Yh,
      (∀ n > 0, D^[n] A = A → 3 ≤ n ∧ 1 ≤ FS.free A n ∧ 2*FS.free A n < n) ∧ ¬ LR A.1)) := by
  have free (A : Ms FC.Yh) : ∃ i, flip (D^[i] A).1 = (D^[i] A).1 := by
    by_contra q
    have := half_whole fin t0 t1 rate long law A fun x => absurd x q
    refine q ⟨0,?_⟩
    change flip A.1 = A.1
    rw [this,flip_X]
  obtain ⟨A₀,sub,hA⟩ := exists_minSub BY.ne BY.closed BY.inv
  have some : ∃ A : Ms FC.Yh, flip A.1 = A.1 := ⟨_,(free ⟨A₀,sub,hA⟩).choose_spec⟩
  rcases FS.proposition_one_b fin with ⟨-,h⟩ | ⟨c,e,m⟩ | ⟨c,ne,-,cyc⟩
  · obtain ⟨A,s⟩ := some
    exact absurd s (h A)
  · exact ⟨c,free,Or.inl ⟨e,m⟩⟩
  · refine ⟨c,free,Or.inr ⟨?_,fun A => ⟨fun n n0 per => ?_,fun lr => ?_⟩⟩⟩
    · have := fin
      obtain ⟨A,s⟩ := some
      obtain ⟨p,hp,per⟩ := returns fin A
      have q := (cyc A s _ (Function.IsPeriodicPt.minimalPeriod_pos hp per)
        (Function.isPeriodicPt_minimalPeriod _ A)).1
      have inj : Function.Injective fun i : Fin 3 => D^[(i : ℕ)] A := fun i j h =>
        Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (mem_Iio.2 (by omega))
          (mem_Iio.2 (by omega)) h)
      simpa using Nat.card_le_card_of_injective _ inj
    · obtain ⟨i,s⟩ := free A
      have := FS.lemma_two_two ne A n0 per
      have q := cyc _ s n n0 (per_iter A per i)
      refine ⟨q.1,?_,this⟩
      rw [FS.free]
      refine Finset.card_pos.2 ⟨i % n,Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ n0),?_⟩⟩
      change flip (D^[i % n] A).1 = (D^[i % n] A).1
      rwa [Function.IsPeriodicPt.iterate_mod_apply per]
    · obtain ⟨ν,hν,u⟩ := one_law (Y := emb A) lr
      refine ne (whole A (half_whole fin t0 t1 rate long law A fun _ => ⟨0,?_⟩))
      exact (finite_singleton ν).subset fun ξ hξ => u ξ hξ.1

/-- **Proposition 6(b).** -/
theorem six_b (fin : Finite (Ms FC.Yh)) (t0 : 0 ≤ θ) (t1 : θ < 1) (rate : (3/2 : ℝ)^θ < α)
    (long : Long α) (law : FS.Law (1/2) θ) (A : Ms FC.Yh) (h : (Er (emb A)).Finite) :
    FC.Yh = Xs ∧ MinSub Xs ∧ ∀ μ, μ ∈ DZ.Law Xs ↔ μ = nu := by
  have e := half_whole fin t0 t1 rate long law A fun _ => ⟨0,h⟩
  have M : MinSub Xs := e ▸ A.2.2
  obtain ⟨p,hp,per⟩ := returns fin A
  have one := one_of A hp per (fun _ => ⟨0,h⟩) 0
  change ∃! ν, ν ∈ DZ.Law A.1 at one
  rw [e] at one
  exact ⟨whole A e,M,fun μ => ⟨fun k => one.unique k nu_mem,fun k => k ▸ nu_mem⟩⟩

/-- **Proposition 6**, the converse. -/
theorem six_converse (e : FC.Yh = Xs) (h : ∀ μ, μ ∈ DZ.Law Xs → μ = nu) :
    MinSub Xs ∧ ∃ A : Ms FC.Yh, A.1 = Xs ∧ (Er (emb A)).Finite := by
  have at_nu (A : Ms FC.Yh) : nu ∈ DZ.Law A.1 := by
    obtain ⟨μ,hμ⟩ := nonempty_law (emb A)
    have := h μ (law_MX OM.Yh_sub_Xs ⟨hμ.1,hμ.2.1,
      measure_mono_null (compl_subset_compl.2 A.2.1) hμ.2.2⟩)
    exact this ▸ hμ
  have sym (A : Ms FC.Yh) : flip A.1 = A.1 := by
    have s : flip A.1 ⊆ FC.Yh := by
      exact ((FS.flip_mono (A.2.1.trans OM.Yh_sub_Xs)).trans flip_X.subset).trans e.symm.subset
    have a := (at_nu A).2.2
    have b := (at_nu (FS.neg A s)).2.2
    have c : nu (A.1 ∩ flip A.1)ᶜ = 0 := by
      rw [compl_inter]; exact measure_union_null a b
    obtain ⟨x,hx⟩ : (A.1 ∩ flip A.1).Nonempty := by
      by_contra q
      rw [not_nonempty_iff_eq_empty.1 q,compl_empty,measure_univ] at c
      exact one_ne_zero c
    exact (FS.eq_of_mem A.2.2 (FS.neg A s).2.2 hx.1 hx.2).symm
  obtain ⟨A₀,sub,hA⟩ := exists_minSub BY.ne BY.closed BY.inv
  have w := free_X ⟨A₀,sub,hA⟩ fun i => sym _
  refine ⟨w ▸ hA,⟨A₀,sub,hA⟩,w,(finite_singleton nu).subset fun ξ hξ => h ξ ?_⟩
  exact Law_MX hξ.1

/-- Corollary 5 with the exponent 0.832, without a computation. -/
theorem five_hand (fin : Finite (Ms FC.Yh)) (law : FS.Law φ 0.832)
    (h : (∃ A : Ms FC.Yh, flip A.1 = A.1) →
      ∃ A : Ms FC.Yh, (∃ i, flip (D^[i] A).1 = (D^[i] A).1) ∧ (Er (emb A)).Finite) :
    PL.Morphic PL.kap ∨ ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w := by
  refine corollary_five fin (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ band_hand
    law h
  refine lt_of_pow_lt_pow_left₀ 125 (by norm_num) ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
    show (0.832 : ℝ)*((125 : ℕ) : ℝ) = ((104 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  norm_num

lemma rate_half : (3/2 : ℝ)^(0.906 : ℝ) < 13/9 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (0.906 : ℝ) ≤ 29/32 by
    norm_num)).trans_lt (lt_of_pow_lt_pow_left₀ 32 (by norm_num) ?_)
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
    show (29/32 : ℝ)*((32 : ℕ) : ℝ) = ((29 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  norm_num

/-- Proposition 6(a) with the exponent 0.906, without a computation. -/
theorem six_a_hand (fin : Finite (Ms FC.Yh)) (law : FS.Law (1/2) 0.906) :
    ¬ CondII ∧ (∀ A : Ms FC.Yh, ∃ i, flip (D^[i] A).1 = (D^[i] A).1) ∧
    ((FC.Yh = Xs ∧ MinSub Xs) ∨ (3 ≤ Nat.card (Ms FC.Yh) ∧ ∀ A : Ms FC.Yh,
      (∀ n > 0, D^[n] A = A → 3 ≤ n ∧ 1 ≤ FS.free A n ∧ 2*FS.free A n < n) ∧ ¬ LR A.1)) :=
  six_a fin (by norm_num) (by norm_num) rate_half (long_of_band (by norm_num) band_hand) law

/-- Proposition 6(b) with the exponent 0.906, without a computation. -/
theorem six_b_hand (fin : Finite (Ms FC.Yh)) (law : FS.Law (1/2) 0.906) (A : Ms FC.Yh)
    (h : (Er (emb A)).Finite) : FC.Yh = Xs ∧ MinSub Xs ∧ ∀ μ, μ ∈ DZ.Law Xs ↔ μ = nu :=
  six_b fin (by norm_num) (by norm_num) rate_half (long_of_band (by norm_num) band_hand) law A h

end Kol.Ll
#print axioms Kol.Ll.five_hand
#print axioms Kol.Ll.six_a_hand
#print axioms Kol.Ll.six_b_hand
#print axioms Kol.Ll.six_converse
