import TrType

/-! first-conflict, sections 3 to 5: Lemmas 6, 7 and 11, Theorems 1 and 4, Corollaries 2 and 3. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr
variable {a b c h i j n s x y r : ℕ} {u v w : ℕ × ℕ} {m ε : ℝ}

/-- The set T is as in (F) for ε. -/
def Carry (T : Set Ty) (ε : ℝ) : Prop := ∀ j h, 1-ε ≤ Pr j h {v | ty v ∈ T}

/-! ### Lemma 7 -/

lemma conf_all (hm : ¬ PL.Morphic k) (n : ℕ) : Conf n := by
  by_contra c
  refine hm (Mor.morphic_iff.2 ⟨n,fun i j e => ?_⟩)
  by_contra ne
  exact c ⟨i,j,e,ne⟩

lemma mean_error (hd : Mean m) {δ : ℝ} (hδ : 0 < δ) : ∃ B ≥ 0, ∀ t : ℕ, |dd t-m*t| ≤ δ*t+B := by
  obtain ⟨X,hX⟩ := Metric.tendsto_atTop.1 hd δ hδ
  refine ⟨(1+|m|)*X,by positivity,fun t => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | t0
  · have := dd_abs 0
    have e : dd 0 = 0 := by simpa using this
    rw [e]; simp only [Nat.cast_zero,mul_zero,sub_zero,abs_zero,zero_add]; positivity
  have t1 : (0:ℝ) < t := by exact_mod_cast t0
  rcases le_or_gt X t with l | l
  · have := hX t l
    rw [Real.dist_eq,show dd t/t-m = (dd t-m*t)/t by field_simp,abs_div,abs_of_pos t1,
      div_lt_iff₀ t1] at this
    have : 0 ≤ (1+|m|)*X := by positivity
    linarith
  · have a := abs_sub (dd t) (m*t)
    rw [abs_mul,abs_of_pos t1] at a
    have b := dd_abs t
    have c : (t:ℝ) ≤ X := by exact_mod_cast l.le
    have := abs_nonneg m
    have : 0 ≤ δ*t := by positivity
    nlinarith

/-- first-conflict, Lemma 7: L(n)/n → ∞. -/
theorem seven (hm : ¬ PL.Morphic k) (hd : Mean m) (m0 : m ≠ 0) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ C*n < l := by
  have mp : 0 < |m| := abs_pos.2 m0
  set C' := max C 1 with hC
  have c1 : 1 ≤ C' := le_max_right _ _
  obtain ⟨B,B0,hB⟩ := mean_error hd (show 0 < |m|/(8*C') by positivity)
  filter_upwards [eventually_gt_atTop ⌈4*B/|m|⌉₊] with n hn
  obtain ⟨l,⟨a,b,la,lb,e,p⟩,hl⟩ := least_finite (conf_iff.1 (conf_all hm n))
  refine ⟨l,hl,?_⟩
  by_contra! q
  have hn' : 4*B/|m| < n := Nat.lt_of_ceil_lt hn
  rw [div_lt_iff₀ mp] at hn'
  obtain ⟨t,t1,t2,g⟩ := expand_not e p
  have tn : (n:ℝ) ≤ t := by
    have := RO.sub_le_P_sub a n
    exact_mod_cast (show n ≤ t by omega)
  have opp : dd (P a+t)-dd (P a) = -(dd (P b+t)-dd (P b)) := by
    rw [dd_seg (by omega),dd_seg (by omega),g,DZ.Ray.d_not]; push_cast; ring
  have pa : (P a+t:ℝ) ≤ 2*l := by
    have := Fr.P_two (a+n); exact_mod_cast (show P a+t ≤ 2*l by omega)
  have pb : (P b+t:ℝ) ≤ 2*l := by
    have := Fr.P_two (b+n); exact_mod_cast (show P b+t ≤ 2*l by omega)
  have e1 := hB (P a+t)
  have e2 := hB (P a)
  have e3 := hB (P b+t)
  have e4 := hB (P b)
  push_cast at e1 e3
  set δ := |m|/(8*C') with hδ
  have dp : 0 < δ := by positivity
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have f1 : δ*(P a+t) ≤ δ*(2*l) := mul_le_mul_of_nonneg_left pa dp.le
  have f2 : δ*P a ≤ δ*(2*l) := mul_le_mul_of_nonneg_left (by linarith) dp.le
  have f3 : δ*(P b+t) ≤ δ*(2*l) := mul_le_mul_of_nonneg_left pb dp.le
  have f4 : δ*P b ≤ δ*(2*l) := mul_le_mul_of_nonneg_left (by linarith) dp.le
  have lC : (l:ℝ) ≤ C'*n := q.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have g1 : δ*(8*l) ≤ |m| * n := by
    calc δ*(8*l) ≤ δ*(8*(C'*n)) := mul_le_mul_of_nonneg_left (by linarith) dp.le
      _ = |m| * n := by rw [hδ]; field_simp
  have g2 : |2*(m*t)| ≤ δ*(8*l)+4*B := by
    rw [abs_le] at e1 e2 e3 e4 ⊢
    constructor <;> linarith [e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,e4.1,e4.2]
  rw [abs_mul,abs_mul,abs_of_nonneg t0,abs_two] at g2
  have : |m| * n ≤ |m| * t := mul_le_mul_of_nonneg_left tn mp.le
  linarith

/-! ### Lemma 11 -/

lemma root_only (hu : u ∈ row j) (h1 : u.1 ≤ 1) : u = root := by
  have := (desc_pc root_pc hu).2.1
  rw [root,it_one] at this
  have l := (row_pc hu).lt
  exact desc_one root_pc hu (root_row j) (s := 1) h1 (by omega) le_rfl (by decide)

lemma ge_two (hu : u ∈ row j) (ne : u ≠ root) : 2 ≤ u.1 := by
  by_contra c; exact ne (root_only hu (by omega))

/-- The good ancestors: a type in T, not K₂ at its place. -/
def Gd (T : Set Ty) : Set (ℕ × ℕ) := {v | ty v ∈ T ∧ v ≠ root}
/-- The vertices of row r whose ancestor at depth j is in X. -/
def Up (r j : ℕ) (X : Set (ℕ × ℕ)) : Set (ℕ × ℕ) := {w | ∃ v ∈ row j, v ∈ X ∧ w ∈ desc (r-j) v}

lemma Pr_root (j h : ℕ) : Pr j h {root} ≤ (3/4)^j := by
  classical
  have : Pr j h {root} = q j h root := by
    unfold Pr
    convert Finset.sum_singleton (fun v => q j h v) root
    ext v; simp only [Finset.mem_filter,Set.mem_singleton_iff,Finset.mem_singleton]
    exact ⟨fun h => h.2,fun h => ⟨h ▸ root_row j,h⟩⟩
  rw [this]
  change A h/A (j+h) ≤ _
  have p := A_pos (j+h)
  rw [div_le_iff₀ (by linarith)]
  have a := A_pow j h
  rw [Nat.add_comm h j] at a
  have e : (3/4:ℝ)^j*(4/3)^j = 1 := by rw [← mul_pow]; norm_num
  calc A h = (3/4)^j*((4/3)^j*A h) := by rw [← mul_assoc,e,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)

lemma Pr_Gd {T : Set Ty} (hT : Carry T (1/4)) (j h : ℕ) : 3/4-(3/4)^j ≤ Pr j h (Gd T) := by
  have a := Pr_mono (j := j) (X := {v | ty v ∈ T}) (Y := Gd T ∪ {root}) (fun v _ hv => by
    by_cases c : v = root
    · exact Or.inr c
    · exact Or.inl ⟨hv,c⟩) h
  have b := Pr_union j h (Gd T) {root}
  have := hT j h
  have := Pr_root j h
  linarith

/-- Two vertices of one type on one path, the lower one with a large image. -/
lemma pair_of {T : Set Ty} (fin : T.Finite) (hT : Carry T (1/4)) {r : ℕ}
    (hr : 4/3*((T.ncard:ℝ)+4) ≤ r+1) (h : ℕ) :
    ∃ i k u v, u ∈ row i ∧ u ≠ root ∧ v ∈ desc k u ∧ 1 ≤ k ∧ i+k ≤ r ∧ ty u = ty v ∧
      4*(3/4)^(r+1)/((r+1)*2^r)*A (r+h) ≤ L (r-(i+k)+h) v := by
  classical
  set κ : ℝ := 4*(3/4)^(r+1) with hκ
  have κ0 : 0 < κ := by positivity
  let cnt : ℕ × ℕ → ℕ := fun w => ((Finset.range (r+1)).filter fun j => w ∈ Up r j (Gd T)).card
  have r0 : (0:ℝ) < r+1 := by positivity
  have low : (T.ncard:ℝ)+κ ≤ ∑ j ∈ Finset.range (r+1), Pr r h (Up r j (Gd T)) := by
    have a : ∀ j ∈ Finset.range (r+1), 3/4-(3/4:ℝ)^j ≤ Pr r h (Up r j (Gd T)) := fun j hj => by
      have jr : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have := Pr_desc (j := j) (i := r-j) (X := Gd T) (Y := Up r j (Gd T))
        (fun v hv hx u hu => ⟨v,hv,hx,hu⟩) h
      rw [Nat.add_sub_cancel' jr] at this
      exact (Pr_Gd hT j _).trans this
    refine le_trans ?_ (Finset.sum_le_sum a)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      geom_sum_eq (by norm_num)]
    push_cast
    rw [hκ]
    have : ((3/4:ℝ)^(r+1)-1)/(3/4-1) = 4-4*(3/4)^(r+1) := by ring
    rw [this]; linarith
  have swap : ∑ j ∈ Finset.range (r+1), Pr r h (Up r j (Gd T)) = ∑ w ∈ row r, q r h w*cnt w := by
    unfold Pr
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  have big : ∃ w ∈ row r, T.ncard < cnt w ∧ κ/((r+1)*2^r) ≤ q r h w := by
    by_contra! no
    have each : ∀ w ∈ row r, q r h w*cnt w ≤ q r h w*T.ncard+(if T.ncard < cnt w then q r h w*(r+1) else 0) := by
      intro w hw
      have p := q_nonneg h hw
      split_ifs with c
      · have : cnt w ≤ r+1 := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
        have : (cnt w:ℝ) ≤ r+1 := by exact_mod_cast this
        have := mul_le_mul_of_nonneg_left this p
        have : 0 ≤ q r h w*T.ncard := by positivity
        linarith
      · have : (cnt w:ℝ) ≤ T.ncard := by exact_mod_cast not_lt.1 c
        have := mul_le_mul_of_nonneg_left this p
        linarith
    have a := Finset.sum_le_sum each
    rw [← swap,Finset.sum_add_distrib,← Finset.sum_mul,q_sum,one_mul,← Finset.sum_filter] at a
    have b : ∑ w ∈ row r with T.ncard < cnt w, q r h w*(r+1) < κ := by
      rcases Finset.eq_empty_or_nonempty ((row r).filter fun w => T.ncard < cnt w) with e | ne
      · rw [e,Finset.sum_empty]; exact κ0
      · calc _ < ∑ w ∈ row r with T.ncard < cnt w, κ/2^r := by
              refine Finset.sum_lt_sum_of_nonempty ne fun w hw => ?_
              obtain ⟨hw,c⟩ := Finset.mem_filter.1 hw
              have := mul_lt_mul_of_pos_right (no w hw c) r0
              refine this.trans_eq ?_
              field_simp
          _ ≤ 2^r*(κ/2^r) := by
              rw [Finset.sum_const,nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : ((row r).filter fun w => T.ncard < cnt w).card ≤ 2^r :=
                (Finset.card_filter_le _ _).trans (desc_card r root)
              exact_mod_cast this
          _ = κ := by field_simp
    linarith
  obtain ⟨w,hw,c,g⟩ := big
  have ch : ∀ j ∈ (Finset.range (r+1)).filter (fun j => w ∈ Up r j (Gd T)),
      ∃ v, v ∈ row j ∧ v ∈ Gd T ∧ w ∈ desc (r-j) v := fun j hj => (Finset.mem_filter.1 hj).2
  choose! f hf using ch
  obtain ⟨j1,h1,j2,h2,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := fin.toFinset) (f := fun j => ty (f j)) (by rwa [← Set.ncard_eq_toFinset_card T fin])
    (fun j hj => fin.mem_toFinset.2 (hf j hj).2.1.1)
  wlog l : j1 < j2 generalizing j1 j2
  · exact this j2 h2 j1 h1 ne.symm e.symm (by omega)
  obtain ⟨a1,a2,a3⟩ := hf j1 h1
  obtain ⟨b1,b2,b3⟩ := hf j2 h2
  have hj2 : j2 ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 h2).1)
  have d : f j2 ∈ desc (j2-j1) (f j1) := by
    rw [show r-j1 = (j2-j1)+(r-j2) by omega,desc_add] at a3
    obtain ⟨v,hv,wv⟩ := Finset.mem_biUnion.1 a3
    have hv' : v ∈ row j2 := by
      rw [show j2 = j1+(j2-j1) by omega,row_add]
      exact Finset.mem_biUnion.2 ⟨f j1,a1,hv⟩
    have x1 := desc_pc (row_pc hv') wv
    have x2 := desc_pc (row_pc b1) b3
    have x3 := x1.1.lt
    have : v = f j2 := img_one (h := r-j2) (s := w.1) root_pc hv' b1 x1.2.1 (by omega) x2.2.1 (by omega)
    rwa [← this]
  refine ⟨j1,j2-j1,f j1,f j2,a1,a2.2,d,by omega,by omega,e,?_⟩
  rw [show j1+(j2-j1) = j2 by omega]
  have p := A_pos (r+h)
  unfold q at g
  rw [le_div_iff₀ (by linarith)] at g
  refine g.trans ?_
  rw [← L_desc (row_pc b1)]
  exact Finset.single_le_sum (f := fun w => L h w) (fun x hx => by
    linarith [L_pos (desc_pc (row_pc b1) hx).1 h]) b3

/-- Lemma 11(a). -/
theorem eleven_a {T : Set Ty} (fin : T.Finite) (hT : Carry T (1/4)) {r : ℕ}
    (hr : 4/3*((T.ncard:ℝ)+4) ≤ r+1) :
    ∃ i k u v, u ∈ row i ∧ u ≠ root ∧ v ∈ desc k u ∧ 1 ≤ k ∧ k ≤ r ∧ ty u = ty v := by
  obtain ⟨i,k,u,v,h1,h2,h3,h4,h5,h6,-⟩ := pair_of fin hT hr 0
  exact ⟨i,k,u,v,h1,h2,h3,h4,by omega,h6⟩

lemma lower_right (hu : u ∈ row j) (ne : u ≠ root) (hv : v ∈ desc h u) (h1 : 1 ≤ h) : u.1 < v.1 := by
  have a := ge_two hu ne
  have b := (desc_pc (row_pc hu) hv).2.1
  have := iter_big a h
  omega

lemma A_unbounded (B : ℝ) : ∃ S, B ≤ A S := by
  obtain ⟨S,hS⟩ := pow_unbounded_of_one_lt B (show (1:ℝ) < 4/3 by norm_num)
  have := A_pow S 0
  rw [A_zero,Nat.zero_add,mul_one] at this
  exact ⟨S,by linarith⟩

/-- Lemma 11(b): early repeats with equal columns. -/
theorem eleven_b (hF : FF) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ x y, 1 ≤ x ∧ x < y ∧ ((y+n:ℕ):ℝ) ≤ C*n ∧
    seg x (x+n) = seg y (y+n) ∧ Col x = Col y := by
  classical
  obtain ⟨T,fin,hT⟩ := hF (1/4) (by norm_num)
  obtain ⟨r,hr⟩ := exists_nat_ge (4/3*((T.ncard:ℝ)+4))
  have hr' : 4/3*((T.ncard:ℝ)+4) ≤ r+1 := by linarith
  set c : ℝ := 4*(3/4)^(r+1)/((r+1)*2^r) with hc
  have c0 : 0 < c := by positivity
  refine ⟨2/c+1+N r,by positivity,fun n hn => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t,ht,hN⟩ : ∃ t, (n:ℝ) ≤ c*A (r+t) ∧ (N (r+t):ℝ) ≤ (2/c+1+N r)*n := by
    have ex : ∃ t, (n:ℝ) ≤ c*A (r+t) := by
      obtain ⟨S,hS⟩ := A_unbounded (n/c)
      refine ⟨S,?_⟩
      have := A_mono (show S ≤ r+S by omega)
      rw [div_le_iff₀ c0] at hS
      nlinarith
    have g := Nat.find_spec ex
    have l := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
    generalize Nat.find ex = t at g l
    refine ⟨t,g,?_⟩
    have p : 0 ≤ 2/c := by positivity
    have Np : (0:ℝ) ≤ N r := Nat.cast_nonneg _
    rcases t with _ | t
    · rw [Nat.add_zero]; nlinarith
    · have a := not_le.1 (l t (Nat.lt_succ_self t))
      have b := A_double (r+t)
      have e := A_eq (r+t+1)
      have : A (r+t) < n/c := by rwa [lt_div_iff₀ c0,mul_comm]
      have e2 : 2/c*n = 2*(n/c) := by ring
      rw [← Nat.add_assoc]
      nlinarith
  obtain ⟨i,k,u,v,h1,h2,h3,h4,h5,h6,h7⟩ := pair_of fin hT hr' t
  set h := r-(i+k)+t with hh
  have pu := row_pc h1
  have pv := (desc_pc pu h3).1
  obtain ⟨m,m1,m2,g,co⟩ := frame pu pv h6 h
  have mn : n ≤ m := by
    have : L h v = m := by unfold L; rw [m2]; push_cast; ring
    rw [this] at h7
    exact_mod_cast ht.trans h7
  have hv' : v ∈ row (i+k) := by rw [row_add]; exact Finset.mem_biUnion.2 ⟨u,h1,h3⟩
  have lr := lower_right h1 h2 h3 h4
  refine ⟨P^[h] u.1,P^[h] v.1,?_,(it_lt h).2 lr,?_,win_le mn g,co⟩
  · have := (it_le h).2 (show 1 ≤ u.1 by have := ge_two h1 h2; omega)
    rwa [it_one] at this
  · refine le_trans ?_ hN
    have a := (it_le h).2 (desc_pc root_pc hv').2.2
    rw [it_add] at a
    have : P^[i+k+h] root.2 = N (r+t) := by unfold N; rw [show i+k+h = r+t by omega]; rfl
    rw [this] at a
    exact_mod_cast (show P^[h] v.1+n ≤ N (r+t) by omega)

/-- The first repeats come at linear distance. -/
theorem eleven_R (hF : FF) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ C*n := by
  obtain ⟨C,C0,h⟩ := eleven_b hF
  refine ⟨C,C0,fun n hn => ?_⟩
  obtain ⟨x,y,-,l,g,e,-⟩ := h n hn
  exact (Nat.cast_le.2 (R_le l le_rfl e)).trans g

/-! ### Theorem 1 and Corollary 2 -/

/-- The rate in Theorem 1, from (F) alone. -/
theorem rate (hF : FF) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ l : ℕ, Fr.L n = l → Real.logb 2 ((l:ℝ)/n)-C ≤ bn n := by
  obtain ⟨C,C0,h⟩ := eleven_R hF
  refine ⟨1+Real.logb 2 C,fun n hn l hl => ?_⟩
  have n1 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a := theorem_four hn hl
  have b := iter_two (bn n+1) (R n-n)
  have Rn : n ≤ R n := by obtain ⟨a,b,_,e,_⟩ := R_spec n; omega
  have c : l ≤ 2^(bn n+1)*R n := by
    have : 1 ≤ 2^(bn n+1) := Nat.one_le_two_pow
    calc l ≤ n+2^(bn n+1)*(R n-n) := by omega
      _ ≤ 2^(bn n+1)*n+2^(bn n+1)*(R n-n) := by nlinarith
      _ = 2^(bn n+1)*R n := by rw [← Nat.mul_add,Nat.add_sub_cancel' Rn]
  have c' : (l:ℝ) ≤ 2^(bn n+1)*R n := by exact_mod_cast c
  have l1 : (0:ℝ) < l := by
    have := R_le_L n
    rw [hl] at this
    have : R n ≤ l := by exact_mod_cast this
    exact_mod_cast (show 0 < l by omega)
  have e : (l:ℝ)/n ≤ 2^(bn n+1)*C := by
    rw [div_le_iff₀ n1]
    calc (l:ℝ) ≤ 2^(bn n+1)*R n := c'
      _ ≤ 2^(bn n+1)*(C*n) := mul_le_mul_of_nonneg_left (h n hn) (by positivity)
      _ = _ := by ring
  have g := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) e
  rw [Real.logb_mul (by positivity) C0.ne',← Real.rpow_natCast,Real.logb_rpow (by norm_num) (by norm_num)] at g
  push_cast at g
  linarith

/-- first-conflict, Theorem 1. -/
theorem conflict_one (hs : Summable Dl) (hm : ¬ PL.Morphic k) (hd : ¬ Mean 0) :
    (∀ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ C*n < l) ∧
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ l : ℕ, Fr.L n = l ∧ Real.logb 2 ((l:ℝ)/n)-C ≤ bn n) ∧
      Tendsto bn atTop atTop := by
  obtain ⟨m,-,h1,h2⟩ := six_density hs
  have m0 : m ≠ 0 := fun e => hd (e ▸ h2)
  have A1 := fun C => seven hm h2 m0 C
  obtain ⟨C,hC⟩ := rate (six_types hs h1 m0)
  refine ⟨A1,⟨C,fun n hn => ?_⟩,tendsto_atTop.2 fun B => ?_⟩
  · obtain ⟨l,-,hl⟩ := least_finite (conf_iff.1 (conf_all hm n))
    exact ⟨l,hl,hC n hn l hl⟩
  · filter_upwards [A1 (2^((B:ℝ)+C)),eventually_ge_atTop 1] with n ⟨l,hl,g⟩ hn
    have n1 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have a := hC n hn l hl
    have b := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ((le_div_iff₀ n1).2 g.le)
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at b
    exact_mod_cast (show (B:ℝ) ≤ bn n by linarith)

/-- Theorem 1, first sentence. -/
theorem conflict_one' (hs : Summable Dl) (hm : ¬ PL.Morphic k) (hb : ¬ Tendsto bn atTop atTop) : Mean 0 := by
  by_contra hd; exact hb (conflict_one hs hm hd).2.2

lemma not_morphic_of (h : ∃ᶠ n in atTop, (R n:ℕ∞) = Fr.L n) : ¬ PL.Morphic k := by
  intro m
  obtain ⟨n,hn⟩ := Mor.morphic_iff.1 m
  obtain ⟨N,hN,e⟩ := frequently_atTop.1 h n
  obtain ⟨a,b,w,p⟩ := conf_iff.2 (show Fr.L N ≠ ⊤ by rw [← e]; exact ENat.natCast_ne_top _)
  exact p (hn a b (win_le hN w))

/-- first-conflict, Corollary 2. -/
theorem conflict_two (hs : Summable Dl) (h : ∃ᶠ n in atTop, (R n:ℕ∞) = Fr.L n) : Mean 0 := by
  refine conflict_one' hs (not_morphic_of h) fun t => ?_
  obtain ⟨n,e,g⟩ := (h.and_eventually (t.eventually_ge_atTop 1)).exists
  have := bn_zero e
  omega

/-! ### Lemma 6 -/

/-- The word of n letters after a cut and the column of the cut. -/
def wc (n x : ℕ) : Ty := (seg x (x+n),Col x)
/-- p(n, N). -/
noncomputable def pw (n N : ℕ) : ℕ := ((fun x => seg x (x+n)) '' Set.Iio N).ncard
/-- col(N). -/
noncomputable def cn (N : ℕ) : ℕ := (Col '' Set.Iio N).ncard

lemma pw_le (n N : ℕ) : pw n N ≤ (wc n '' Set.Iio N).ncard := by
  have : (fun x => seg x (x+n)) '' Set.Iio N = Prod.fst '' (wc n '' Set.Iio N) := by
    rw [Set.image_image]; rfl
  unfold pw; rw [this]
  exact Set.ncard_image_le ((Set.finite_Iio N).image _)
lemma cn_le (n N : ℕ) : cn N ≤ (wc n '' Set.Iio N).ncard := by
  have : Col '' Set.Iio N = Prod.snd '' (wc n '' Set.Iio N) := by rw [Set.image_image]; rfl
  unfold cn; rw [this]
  exact Set.ncard_image_le ((Set.finite_Iio N).image _)

lemma card_row (j : ℕ) : ((row j).card:ℝ) ≤ A j := by
  have := L_row j 0
  rw [Nat.add_zero] at this
  rw [← this,← nsmul_one,← Finset.sum_const]
  exact Finset.sum_le_sum fun v hv => L_pos (row_pc hv) 0

/-- The count in Lemma 6, for one row cut into the t-th images of depth j. -/
lemma six_count {T : Set Ty} {ε : ℝ} (hT : Carry T ε) {W : Finset (ℕ × ℕ)} {J : ℕ}
    (W1 : ∀ w ∈ W, ∃ i ≤ J, w ∈ row i) (W2 : ∀ v ∈ row j, ty v ∈ T → ∃ w ∈ W, ty w = ty v)
    {M : ℕ} (hM : M ≤ N (j+h)) :
    ((wc n '' Set.Iio M).ncard:ℝ) ≤ 1+ε*A (j+h)+n*A j+W.card*A (J+h) := by
  classical
  let Z : Finset Ty := {wc n 0}
  let B : Finset ℕ := ((row j).filter fun v => ty v ∉ T).biUnion fun v => Finset.Ico (P^[h] v.1) (P^[h] v.2)
  let X : Finset ℕ := (row j).biUnion fun v => Finset.Ico (P^[h] v.2-n) (P^[h] v.2)
  let G : Finset ℕ := W.biUnion fun v => Finset.Ico (P^[h] v.1) (P^[h] v.2)
  have sub : wc n '' Set.Iio M ⊆ ((Z ∪ B.image (wc n) ∪ X.image (wc n) ∪ G.image (wc n) : Finset Ty) : Set Ty) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Finset.mem_coe,Finset.mem_union,Finset.mem_union,Finset.mem_union]
    rcases Nat.eq_zero_or_pos x with rfl | x1
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_singleton_self _)))
    have hx : x < N (j+h) := (Set.mem_Iio.1 hx).trans_le hM
    obtain ⟨w,hw,w1,w2⟩ := desc_cover (v := root) (h := j+h) (s := x) (by rw [root,it_one]; exact x1) hx
    change w ∈ row (j+h) at hw
    rw [row_add] at hw
    obtain ⟨v,hv,hw⟩ := Finset.mem_biUnion.1 hw
    have pv := row_pc hv
    have d := desc_pc pv hw
    have v1 := d.2.1.trans w1
    have v2 := w2.trans_le d.2.2
    by_cases g : ty v ∈ T
    · by_cases e : x+n ≤ P^[h] v.2
      · obtain ⟨z,hz,ez⟩ := W2 v hv g
        obtain ⟨i,-,zi⟩ := W1 z hz
        obtain ⟨m,m1,m2,g,co⟩ := frame pv (row_pc zi) ez.symm h
        obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v1
        refine Or.inr (Finset.mem_image.2 ⟨P^[h] z.1+t,Finset.mem_biUnion.2 ⟨z,hz,
          Finset.mem_Ico.2 ⟨by omega,by omega⟩⟩,?_⟩)
        have := ty_in g co (show t ≤ t+n by omega) (by omega)
        unfold ty at this
        unfold wc
        simpa only [Nat.add_assoc] using this.symm
      · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨v,hv,
          Finset.mem_Ico.2 ⟨by omega,v2⟩⟩)))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨v,
        Finset.mem_filter.2 ⟨hv,g⟩,Finset.mem_Ico.2 ⟨v1,v2⟩⟩))))
  have c := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at c
  have c1 := Finset.card_union_le (Z ∪ B.image (wc n) ∪ X.image (wc n)) (G.image (wc n))
  have c2 := Finset.card_union_le (Z ∪ B.image (wc n)) (X.image (wc n))
  have c3 := Finset.card_union_le Z (B.image (wc n))
  have c4 : Z.card = 1 := Finset.card_singleton _
  have cB := Finset.card_image_le (s := B) (f := wc n)
  have cX := Finset.card_image_le (s := X) (f := wc n)
  have cG := Finset.card_image_le (s := G) (f := wc n)
  have im : ∀ v, Pc v → ((Finset.Ico (P^[h] v.1) (P^[h] v.2)).card:ℝ) = L h v := fun v hv => by
    rw [Nat.card_Ico,Nat.cast_sub ((it_le h).2 hv.lt.le)]; rfl
  have eB : (B.card:ℝ) ≤ ε*A (j+h) := by
    have a : (B.card:ℝ) ≤ ∑ v ∈ row j with ty v ∉ T, L h v := by
      refine (Nat.cast_le.2 Finset.card_biUnion_le).trans (le_of_eq ?_)
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun v hv => im v (row_pc (Finset.mem_filter.1 hv).1)
    have p := A_pos (j+h)
    have b := Pr_compl j h {v | ty v ∈ T}
    have e : Pr j h {v | ty v ∈ T}ᶜ = (∑ v ∈ row j with ty v ∉ T, L h v)/A (j+h) := by
      rw [Finset.sum_div]; unfold Pr q
      refine Finset.sum_congr (by ext; simp) fun v _ => rfl
    have := hT j h
    refine a.trans ?_
    rw [← div_le_iff₀ (by linarith),← e]; linarith
  have eX : (X.card:ℝ) ≤ n*A j := by
    have a : X.card ≤ (row j).card*n := Finset.card_biUnion_le_card_mul _ _ _ fun v _ => by
      rw [Nat.card_Ico]; omega
    have : (X.card:ℝ) ≤ (row j).card*n := by exact_mod_cast a
    have := mul_le_mul_of_nonneg_right (card_row j) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have eG : (G.card:ℝ) ≤ W.card*A (J+h) := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum,← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
    obtain ⟨i,hi,wi⟩ := W1 w hw
    rw [im w (row_pc wi)]
    refine le_trans ?_ (A_mono (show i+h ≤ J+h by omega))
    rw [← L_row]
    exact Finset.single_le_sum (f := fun w => L h w) (fun x hx => by linarith [L_pos (row_pc hx) h]) wi
  have : ((wc n '' Set.Iio M).ncard:ℝ) ≤ 1+B.card+X.card+G.card := by exact_mod_cast (by omega)
  linarith

/-- first-conflict, Lemma 6. -/
theorem conflict_six (hF : FF) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ, C*n ≤ M →
    ((wc n '' Set.Iio M).ncard:ℝ) ≤ ε*M := by
  classical
  obtain ⟨T,fin,hT⟩ := hF (ε/13) (by positivity)
  let rep : Ty → ℕ × ℕ := fun t => if e : ∃ i, ∃ v ∈ row i, ty v = t then e.choose_spec.choose else root
  have rep1 : ∀ t, ∃ i, rep t ∈ row i := fun t => by
    by_cases e : ∃ i, ∃ v ∈ row i, ty v = t
    · refine ⟨e.choose,?_⟩
      simp only [rep,dite_eq_left e]; exact e.choose_spec.choose_spec.1
    · refine ⟨0,?_⟩
      simp only [rep,dite_eq_right e]; exact root_row 0
  have rep2 : ∀ j, ∀ v ∈ row j, ty (rep (ty v)) = ty v := fun j v hv => by
    have e : ∃ i, ∃ u ∈ row i, ty u = ty v := ⟨j,v,hv,rfl⟩
    simp only [rep,dite_eq_left e]; exact e.choose_spec.choose_spec.2
  choose dp hdp using rep1
  set W := fin.toFinset.image rep
  set J := fin.toFinset.sup dp
  have W1 : ∀ w ∈ W, ∃ i ≤ J, w ∈ row i := fun w hw => by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.1 hw
    exact ⟨dp t,Finset.le_sup ht,hdp t⟩
  have W2 : ∀ j, ∀ v ∈ row j, ty v ∈ T → ∃ w ∈ W, ty w = ty v := fun j v hv ht =>
    ⟨rep (ty v),Finset.mem_image_of_mem _ (fin.mem_toFinset.2 ht),rep2 j v hv⟩
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (show 0 < ε/13/(W.card+1) by positivity)
    (show (3/4:ℝ) < 1 by norm_num)
  set j := J+i with hj
  have Aj := A_pos j
  refine ⟨13*A j/ε+A j+13/ε,by positivity,fun n hn M hM => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q1 : 0 ≤ 13*A j/ε := by positivity
  have q2 : 0 ≤ 13/ε := by positivity
  have M1 : 13*A j/ε*n ≤ M := by nlinarith
  have M2 : A j*n ≤ M := by nlinarith
  have M3 : 13/ε ≤ M := by nlinarith
  rw [div_le_iff₀ hε] at M3
  have M4 : (n:ℝ) ≤ M := by nlinarith
  have M4' : n ≤ M := by exact_mod_cast M4
  obtain ⟨r,r1,r2⟩ := row_of (show 3 ≤ M+n+1+1 by omega)
  have rj : j ≤ r+1 := by
    by_contra c
    have := A_mono (show r+1 ≤ j by omega)
    have e := A_eq (r+1)
    have : ((M+n+1+1:ℕ):ℝ) ≤ N (r+1) := by exact_mod_cast r1
    push_cast at this
    nlinarith
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le rj
  have c := six_count (n := n) hT W1 (W2 j) (h := h) (M := M) (by rw [← hh]; omega)
  have AS : A (j+h) ≤ 4*M := by
    have a := A_double r
    have e := A_eq r
    have : (N r:ℝ) ≤ M+n+1 := by exact_mod_cast Nat.lt_succ_iff.1 r2
    rw [← hh]; linarith
  have AJ : A (J+h) ≤ (3/4)^i*A (j+h) := by
    have a := A_pow i (J+h)
    rw [show J+h+i = j+h by omega] at a
    have e : (3/4:ℝ)^i*(4/3)^i = 1 := by rw [← mul_pow]; norm_num
    calc A (J+h) = (3/4)^i*((4/3)^i*A (J+h)) := by rw [← mul_assoc,e,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
  have t1 : ε/13*A (j+h) ≤ ε/13*(4*M) := mul_le_mul_of_nonneg_left AS (by positivity)
  have t2 : n*A j ≤ ε/13*M := by
    have : 13*A j/ε*n = (n*A j)/(ε/13) := by field_simp
    rw [this,div_le_iff₀ (by positivity)] at M1; linarith
  have t3 : W.card*A (J+h) ≤ ε/13*(4*M) := by
    have Ap := A_pos (j+h)
    rw [lt_div_iff₀ (by positivity)] at hi
    calc (W.card:ℝ)*A (J+h) ≤ W.card*((3/4)^i*A (j+h)) := mul_le_mul_of_nonneg_left AJ (by positivity)
      _ = W.card*(3/4)^i*A (j+h) := by ring
      _ ≤ ε/13*A (j+h) := mul_le_mul_of_nonneg_right (by
          have : (0:ℝ) < (3/4)^i := by positivity
          nlinarith) (by linarith)
      _ ≤ _ := t1
  have : 0 ≤ ε/13*M := by positivity
  linarith

/-! ### Corollary 3 and Theorem 4 -/

/-- first-conflict, Corollary 3(a), first test. -/
theorem conflict_three_a (hs : Summable Dl) {c : ℝ} (hc : 0 < c)
    (h : ∀ B : ℝ, ∃ n : ℕ, 1 ≤ n ∧ ∃ M : ℕ, B*n ≤ M ∧ c*M ≤ pw n M) : Mean 0 := by
  by_contra hd
  obtain ⟨m,-,h1,h2⟩ := six_density hs
  obtain ⟨C,C0,g⟩ := conflict_six (six_types hs h1 fun e => hd (e ▸ h2)) (half_pos hc)
  obtain ⟨n,hn,M,a,b⟩ := h C
  have := g n hn M a
  have l : (pw n M:ℝ) ≤ _ := Nat.cast_le.2 (pw_le n M)
  have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : 0 < c*M := mul_pos hc (lt_of_lt_of_le (by positivity) a)
  linarith

/-- Corollary 3(a), second test: R(n)/n unbounded. -/
theorem conflict_three_a' (hs : Summable Dl) (h : ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧ C*n < R n) : Mean 0 := by
  by_contra hd
  obtain ⟨m,-,h1,h2⟩ := six_density hs
  obtain ⟨C,-,g⟩ := eleven_R (six_types hs h1 fun e => hd (e ▸ h2))
  obtain ⟨n,hn,a⟩ := h C
  exact (g n hn).not_gt a

/-- first-conflict, Corollary 3(b). -/
theorem conflict_three_b (hs : Summable Dl) (hd : ¬ Mean 0) :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ x y, 1 ≤ x ∧ x < y ∧ ((y+n:ℕ):ℝ) ≤ C*n ∧ seg x (x+n) = seg y (y+n) ∧
      Col x = Col y) ∧ Tendsto (fun M => (cn M:ℝ)/M) atTop (𝓝 0) := by
  obtain ⟨m,-,h1,h2⟩ := six_density hs
  have hF := six_types hs h1 fun e => hd (e ▸ h2)
  obtain ⟨C,-,g⟩ := eleven_b hF
  refine ⟨⟨C,g⟩,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C,C0,g⟩ := conflict_six hF (half_pos hε)
  refine ⟨⌈C⌉₊+1,fun M hM => ?_⟩
  have M1 : C ≤ M := (Nat.le_ceil C).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ M))
  have a := g 1 le_rfl M (by rwa [Nat.cast_one,mul_one])
  have l : (cn M:ℝ) ≤ _ := Nat.cast_le.2 (cn_le 1 M)
  have M0 : (0:ℝ) < M := C0.trans_le M1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ M0]
  have : 0 < ε*M := by positivity
  linarith

open Classical in
/-- The cuts 1 ≤ x ≤ X whose column is in S. -/
noncomputable def hit (S : Set (ℕ → Bool)) (X : ℕ) : ℕ := ((Finset.Icc 1 X).filter fun x => Col x ∈ S).card

lemma hit_compl (S : Set (ℕ → Bool)) (X : ℕ) : hit S X+hit Sᶜ X = X := by
  classical
  unfold hit
  have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X) (fun x => Col x ∈ S)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at this
  convert this using 3
  ext x; simp

/-- The finite sets of columns that Theorem 4(a) and Corollary 5 use. -/
theorem columns' (hF : FF) {ε : ℝ} (hε : 0 < ε) : ∃ S : Set (ℕ → Bool), S.Finite ∧
    ∀ᶠ X : ℕ in atTop, (1-ε)*X ≤ hit S X := by
  classical
  obtain ⟨S,hS,g⟩ := columns hF hε
  refine ⟨S,hS,g.mono fun X hX => ?_⟩
  have : ((hit S X:ℕ):ℝ)+hit Sᶜ X = X := by exact_mod_cast hit_compl S X
  have e : (hit Sᶜ X:ℝ) ≤ ε*X := by unfold hit; convert hX using 3; ext x; simp
  linarith

lemma hit_sum {S : Set (ℕ → Bool)} (hS : S.Finite) (X : ℕ) : hit S X = ∑ y ∈ hS.toFinset, hit {y} X := by
  classical
  unfold hit
  rw [Finset.card_eq_sum_card_fiberwise (f := Col) (t := hS.toFinset) fun x hx =>
    hS.mem_toFinset.2 (Finset.mem_filter.1 hx).2]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.filter_filter]
  congr 1; ext x
  simp only [Finset.mem_filter,Set.mem_singleton_iff]
  have := hS.mem_toFinset.1 hy
  constructor
  · rintro ⟨a,b,c⟩; exact ⟨a,c⟩
  · rintro ⟨a,c⟩; exact ⟨a,c ▸ this,c⟩

/-- A finite set with a positive share contains one column with a positive share. -/
lemma one_column {S : Set (ℕ → Bool)} (hS : S.Finite) (h : ∃ᶠ X : ℕ in atTop, (X:ℝ)/2 ≤ hit S X) :
    ∃ y, ∃ s : ℕ, 1 ≤ s ∧ ∃ᶠ X : ℕ in atTop, (X:ℝ)/(2*s) ≤ hit {y} X := by
  classical
  have sp : 1 ≤ hS.toFinset.card := by
    obtain ⟨X,h1,h2⟩ := (h.and_eventually (eventually_ge_atTop 1)).exists
    rw [Nat.one_le_iff_ne_zero]
    intro e
    rw [hit_sum hS,Finset.card_eq_zero.1 e,Finset.sum_empty] at h1
    have : (1:ℝ) ≤ X := by exact_mod_cast h2
    norm_num at h1; linarith
  have sp' : (0:ℝ) < hS.toFinset.card := by exact_mod_cast sp
  obtain ⟨y,-,hy⟩ := pigeon hS (Q := fun y X => (X:ℝ)/(2*hS.toFinset.card) ≤ hit {y} X) (h.mono fun X hX => by
    by_contra! no
    rw [hit_sum hS,Nat.cast_sum] at hX
    have := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 sp) fun y hy => no y (hS.mem_toFinset.1 hy)
    rw [Finset.sum_const,nsmul_eq_mul] at this
    have e : (hS.toFinset.card:ℝ)*(X/(2*hS.toFinset.card)) = X/2 := by field_simp
    linarith)
  exact ⟨y,_,sp,hy⟩

/-- first-conflict, Theorem 4(a). -/
theorem conflict_four_a (hs : Summable Dl) (hd : ¬ Mean 0) :
    ∃ y, ∃ s : ℕ, 1 ≤ s ∧ ∃ᶠ X : ℕ in atTop, (X:ℝ)/(2*s) ≤ hit {y} X := by
  obtain ⟨m,-,h1,h2⟩ := six_density hs
  obtain ⟨S,hS,g⟩ := columns' (six_types hs h1 fun e => hd (e ▸ h2)) (show (0:ℝ) < 1/2 by norm_num)
  exact one_column hS (g.mono fun X hX => by linarith).frequently

/-- first-conflict, Theorem 4(b), with the sets T of (F). -/
theorem conflict_four_b (hs : Summable Dl) (hd : ¬ Mean 0) : (∃ T : Set Ty, T.Finite ∧ Carry T (1/4)) ∧
    ∀ T : Set Ty, T.Finite → Carry T (1/4) → ∃ i k u v, u ∈ row i ∧ u ≠ root ∧ v ∈ desc k u ∧ 1 ≤ k ∧
      (k:ℝ) < 4/3*(T.ncard+4) ∧ ty u = ty v := by
  obtain ⟨m,-,h1,h2⟩ := six_density hs
  refine ⟨six_types hs h1 (fun e => hd (e ▸ h2)) (1/4) (by norm_num),fun T fin hT => ?_⟩
  have p : (0:ℝ) < 4/3*(T.ncard+4) := by positivity
  obtain ⟨r,hr⟩ : ∃ r, ⌈4/3*((T.ncard:ℝ)+4)⌉₊ = r+1 := ⟨_,(Nat.succ_pred_eq_of_pos (Nat.ceil_pos.2 p)).symm⟩
  have a := Nat.le_ceil (4/3*((T.ncard:ℝ)+4))
  have b := Nat.ceil_lt_add_one p.le
  rw [hr] at a b
  push_cast at a b
  obtain ⟨i,k,u,v,x1,x2,x3,x4,x5,x6⟩ := eleven_a fin hT a
  exact ⟨i,k,u,v,x1,x2,x3,x4,lt_of_le_of_lt (Nat.cast_le.2 x5) (by linarith),x6⟩

end Kol.Tr
