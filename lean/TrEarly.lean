import TrStar
import FrWords

/-! first-repeats, Lemma 7, Theorem 5 and Proposition 8: early repeats come from long agreements. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr
variable {a b c h i j l m n s x y : ℕ} {u v w : ℕ × ℕ}

/-- One level down: the run boundaries strictly inside two equal words. -/
lemma down {al be : ℕ} (e : seg x (x+n) = seg y (y+n)) (h1 : x ≤ P al+3) (h2 : P be ≤ x+n+3) (ab : al+10 ≤ be) :
    ∃ x1 y1 n1, x1 ≤ al+3 ∧ be ≤ x1+n1+3 ∧ x < P x1 ∧ seg x1 (x1+n1) = seg y1 (y1+n1) ∧
      ∀ s ≤ n1, P (x1+s)+y = P (y1+s)+x ∧ P (x1+s) < x+n := by
  have eq := win_iff.1 e
  have g3 : ∀ z, P z+4 ≤ P (z+3) := SQ.P_add3
  obtain ⟨c,c1,c2⟩ := exists_run x
  have ca : c < al+3 := by
    by_contra q
    have := P_mono (not_lt.1 q); have := g3 al; omega
  have c3 := P_succ_le c
  have P7 := PL.P_add_le al 10
  have P8 := P_mono ab
  obtain ⟨r,r1,r2⟩ := exists_run (x+n-1)
  have rb : be ≤ r+3 := by
    by_contra q
    have a := g3 (be-3)
    rw [Nat.sub_add_cancel (by omega)] at a
    have := P_mono (show r+1 ≤ be-3 by omega)
    omega
  have cr : c+1 ≤ r := by omega
  obtain ⟨n1,rfl⟩ := Nat.exists_eq_add_of_le cr
  have inn : ∀ s ≤ n1, P (c+1+s) < x+n := fun s hs => by
    have := P_mono (show c+1+s ≤ c+1+n1 by omega); omega
  have i0 := inn 0 (Nat.zero_le _)
  rw [Nat.add_zero] at i0
  obtain ⟨t,ht⟩ : ∃ t, P (c+1) = x+(t+1) := ⟨P (c+1)-x-1,by omega⟩
  have ne : k (y+(t+1)-1) ≠ k (y+(t+1)) := by
    have := Restart.before (show 1 ≤ c+1 by omega)
    rw [ht,eq (t+1) (by omega),show x+(t+1)-1 = x+t by omega,eq t (by omega)] at this
    exact this
  obtain ⟨y1,hy⟩ := Restart.start (by omega) ne
  have wk : ∀ {s}, s < n1 → P (c+1+s)+y = P (y1+s)+x → k (c+1+s) = k (y1+s) := fun {s} hs g => by
    have i1 := inn (s+1) hs
    rw [← Nat.add_assoc,P_succ] at i1
    have v1 := val_pos (k (c+1+s))
    have a := Restart.second (c+1+s)
    have b := Restart.second (y1+s)
    have p1 := k_P (c+1+s)
    have p2 := k_P (y1+s)
    obtain ⟨o,ho⟩ : ∃ o, P (c+1+s) = x+o := ⟨P (c+1+s)-x,by
      have := P_mono (show c+1 ≤ c+1+s by omega); omega⟩
    have ho' : P (y1+s) = y+o := by omega
    rw [ho] at a p1 i1
    rw [ho'] at b p2
    rw [Nat.add_assoc,eq (o+1) (by omega),← Nat.add_assoc,b] at a
    rw [eq o (by omega),p2] at p1
    rw [p1] at a
    exact (Bool.not_inj (Bool.xor_right_inj.1 a)).symm
  have st : ∀ s ≤ n1, P (c+1+s)+y = P (y1+s)+x := fun s => by
    induction s with
    | zero => intro _; change P (c+1)+y = P y1+x; omega
    | succ s ih =>
      intro hs
      have g := ih (by omega)
      have := wk (by omega) g
      rw [← Nat.add_assoc,← Nat.add_assoc,P_succ,P_succ,this]; omega
  exact ⟨c+1,y1,n1,by omega,by omega,by omega,win_iff.2 fun s hs => wk hs (st s hs.le),
    fun s hs => ⟨st s hs,inn s hs⟩⟩

/-- h levels down. -/
theorem downs (h : ℕ) : ∀ {a b x y n : ℕ}, seg x (x+n) = seg y (y+n) → x ≤ P^[h] a+3 → P^[h] b ≤ x+n+3 →
    a+10 ≤ b → ∃ p r, p ≤ a+3 ∧ x ≤ P^[h] p ∧ P^[h] p+y = P^[h] r+x ∧ ∀ i < h, Col p i = Col r i := by
  induction h with
  | zero => exact fun {a b x y n} _ h1 _ _ => ⟨x,y,h1,le_rfl,Nat.add_comm x y,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ h ih =>
    intro a b x y n e h1 h2 ab
    rw [iterate_succ_apply'] at h1 h2
    have gap : ∀ t z, P^[h] z+t ≤ P^[h] (z+t) := fun t z => by
      induction h with
      | zero => exact le_rfl
      | succ h _ =>
        clear ih h1 h2
        have g : ∀ g, P^[g] z+t ≤ P^[g] (z+t) := fun g => by
          induction g with
          | zero => exact le_rfl
          | succ g ig =>
            rw [iterate_succ_apply',iterate_succ_apply']
            exact (PL.P_add_le _ t).trans (P_mono ig)
        exact g _
    have g1 := (gap 10 a).trans ((it_le h).2 ab)
    obtain ⟨x1,y1,n1,a1,a2,a3,e1,st⟩ := down e h1 h2 g1
    obtain ⟨p,r,p1,p2,p3,p4⟩ := ih e1 a1 a2 ab
    have g2 := (it_le h).2 p1
    have g3 := (gap 7 (a+3)).trans ((it_le h).2 (show a+3+7 ≤ b by omega))
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le p2
    have hs' : P^[h] r = y1+s := by omega
    have sn : s ≤ n1 := by omega
    obtain ⟨t1,t2⟩ := st s sn
    refine ⟨p,r,p1,?_,?_,fun i hi => ?_⟩
    · rw [iterate_succ_apply',hs]; exact a3.le.trans (P_mono (by omega))
    · rw [iterate_succ_apply',iterate_succ_apply',hs,hs']; exact t1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with g | rfl
      · exact p4 i g
      · change (P^[i] p).bodd = (P^[i] r).bodd
        rw [← k_P,← k_P,hs,hs']
        obtain ⟨o,ho⟩ : ∃ o, P (x1+s) = x+o := ⟨P (x1+s)-x,by
          have := P_mono (show x1 ≤ x1+s by omega); omega⟩
        rw [ho,show P (y1+s) = y+o by omega]
        exact win_iff.1 e o (by omega)

/-- first-repeats, Lemma 7. S is the least row with at least C₁n letters. -/
theorem lemma_seven (hS : Star) {C1 : ℝ} (hC : 1 ≤ C1) : ∃ B, ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ, x ≠ y →
    (x:ℝ)+n ≤ C1*n → (y:ℝ)+n ≤ C1*n → seg x (x+n) = seg y (y+n) →
    ∃ S, B ≤ S ∧ C1*n ≤ A S ∧ (∀ s < S, A s < C1*n) ∧ ∃ p r, p ≠ r ∧ p ≤ N B ∧ r ≤ N B ∧
      (∀ i < S-B, Col p i = Col r i) ∧ P^[S-B] p+y = P^[S-B] r+x := by
  classical
  obtain ⟨B,hB⟩ := hS (1/(100*C1)) (by positivity)
  refine ⟨B,?_⟩
  filter_upwards [eventually_gt_atTop ⌈A B⌉₊,eventually_ge_atTop 100] with n hn n100 x y ne hx hy e
  have hn' : A B < n := Nat.lt_of_ceil_lt hn
  have n1 : (100:ℝ) ≤ n := by exact_mod_cast n100
  have Cn : (n:ℝ) ≤ C1*n := le_mul_of_one_le_left (by linarith) hC
  have ex : ∃ S, C1*n ≤ A S := (A_top.eventually_ge_atTop _).exists
  have S1 := Nat.find_spec ex
  have S2 := fun i hi => not_le.1 (Nat.find_min ex (m := i) hi)
  generalize Nat.find ex = S at S1 S2
  have BS : B < S := by
    by_contra q; have := A_mono (not_lt.1 q); linarith
  have up : A S ≤ 2*(C1*n) := by
    obtain ⟨t,rfl⟩ : ∃ t, S = t+1 := ⟨S-1,by omega⟩
    linarith [A_double t,S2 t (by omega)]
  obtain ⟨h,rfl⟩ : ∃ h, S = B+h := ⟨S-B,by omega⟩
  -- every letter of row B has a short image
  have short : ∀ c, c < N B → (P^[h] (c+1):ℝ)-P^[h] c ≤ n/50 := fun c hc => by
    rcases Nat.eq_zero_or_pos c with rfl | c1
    · have : P^[h] 0 = 0 := iterate_fixed P_zero h
      rw [Nat.zero_add,it_one,this]; push_cast; linarith
    · obtain ⟨v,hv,v1,v2⟩ := desc_cover (v := root) (h := B) (s := c) (by rw [root,it_one]; exact c1) hc
      have a := hB v hv h
      have Ap : 0 < A (B+h) := lt_of_lt_of_le one_pos (A_pos _)
      unfold q at a
      rw [div_lt_iff₀ Ap] at a
      have b : 1/(100*C1)*A (B+h) ≤ n/50 := by
        calc _ ≤ 1/(100*C1)*(2*(C1*n)) := mul_le_mul_of_nonneg_left up (by positivity)
          _ = _ := by field_simp; norm_num
      have g1 : (P^[h] (c+1):ℝ) ≤ P^[h] v.2 := Nat.cast_le.2 ((it_le h).2 v2)
      have g2 : (P^[h] v.1:ℝ) ≤ P^[h] c := Nat.cast_le.2 ((it_le h).2 v1)
      unfold L at a
      linarith
  have top : P^[h] (N B) = N (B+h) := it_add h B 2
  have topR : C1*n+1 ≤ (N (B+h):ℝ) := by have := A_eq (B+h); linarith
  have exa : ∃ a, x ≤ P^[h] a := ⟨N B,by rw [top]; exact_mod_cast (show (x:ℝ) ≤ N (B+h) by linarith)⟩
  have a1 := Nat.find_spec exa
  have a2 := fun i hi => not_le.1 (Nat.find_min exa (m := i) hi)
  generalize Nat.find exa = a at a1 a2
  have a3 : (P^[h] a:ℝ) ≤ x+n/50 := by
    rcases Nat.eq_zero_or_pos a with rfl | p
    · have : P^[h] 0 = 0 := iterate_fixed P_zero h
      rw [this]; push_cast; positivity
    · obtain ⟨t,rfl⟩ : ∃ t, a = t+1 := ⟨a-1,by omega⟩
      have q1 := a2 t (Nat.lt_succ_self t)
      have q2 : (P^[h] t:ℝ) ≤ x := by exact_mod_cast q1.le
      have tN : t < N B := by
        rw [← it_lt h,top]; exact_mod_cast (show (P^[h] t:ℝ) < N (B+h) by linarith)
      linarith [short t tN]
  have steps : ∀ i : ℕ, i ≤ 10 → (P^[h] (a+i):ℝ) ≤ x+(i+1)*(n/50) := fun i => by
    induction i with
    | zero => intro _; rw [Nat.add_zero]; push_cast; linarith
    | succ i ih =>
      intro hi
      have g := ih (by omega)
      have i9 : (i:ℝ) ≤ 9 := by exact_mod_cast (show i ≤ 9 by omega)
      have g' : ((i:ℝ)+1)*(n/50) ≤ 10*(n/50) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have tN : a+i < N B := by
        rw [← it_lt h,top]; exact_mod_cast (show (P^[h] (a+i):ℝ) < N (B+h) by linarith)
      have := short _ tN
      rw [← Nat.add_assoc]; push_cast; linarith
  have b1 := steps 10 le_rfl
  push_cast at b1
  have b2 : P^[h] (a+10) ≤ x+n := by exact_mod_cast (show (P^[h] (a+10):ℝ) ≤ x+n by linarith)
  obtain ⟨p,r,p1,p2,p3,p4⟩ := downs h e (by omega) (show P^[h] (a+10) ≤ x+n+3 by omega) le_rfl
  have pb := (it_le h).2 (show p ≤ a+10 by omega)
  have xN : x+n ≤ N (B+h) := by exact_mod_cast (show (x:ℝ)+n ≤ N (B+h) by linarith)
  have yN : y+n ≤ N (B+h) := by exact_mod_cast (show (y:ℝ)+n ≤ N (B+h) by linarith)
  refine ⟨B+h,by omega,S1,S2,p,r,?_,?_,?_,?_,?_⟩
  · rintro rfl; omega
  · rw [← it_le h,top]; omega
  · rw [← it_le h,top]; omega
  · rw [Nat.add_sub_cancel_left]; exact p4
  · rw [Nat.add_sub_cancel_left]; exact p3

/-- The depth S - B is large when n is. -/
lemma far_depth {C1 : ℝ} (hC : 1 ≤ C1) (B T : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ S, C1*n ≤ A S → T ≤ S-B := by
  filter_upwards [eventually_gt_atTop ⌈A (B+T)⌉₊] with n hn S hS
  have hn' : A (B+T) < n := Nat.lt_of_ceil_lt hn
  have Cn : (n:ℝ) ≤ C1*n := le_mul_of_one_le_left (Nat.cast_nonneg _) hC
  by_contra q
  have := A_mono (show S ≤ B+T by omega)
  linarith

/-- L(n)/n → ∞, L(n) = ∞ allowed. -/
def FarL : Prop := ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, Fr.L n = l → C*n < l

/-- Lemma 7, first consequence. -/
theorem far_L (hS : Star) : FarL := fun C => by
  have hC : 1 ≤ max C 1 := le_max_right _ _
  obtain ⟨B,hB⟩ := lemma_seven hS hC
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ft_large (N B))
  filter_upwards [hB,far_depth hC B T] with n h1 h2 l hl
  by_contra! q
  obtain ⟨a,b,la,lb,e,pa⟩ := least_mem hl
  have Cn : C*n ≤ max C 1*n := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have la' : (a:ℝ)+n ≤ l := by exact_mod_cast la
  have lb' : (b:ℝ)+n ≤ l := by exact_mod_cast lb
  obtain ⟨S,-,S1,-,p,r,-,p1,r1,co,g⟩ := h1 a b (fun z => pa (by rw [z])) (by linarith) (by linarith) e
  have f := hT _ (h2 S S1)
  refine no_fork ((Nat.cast_le.2 p1).trans_lt f) ((Nat.cast_le.2 r1).trans_lt f) ⟨(phs_iff _).2 co,fun z => pa ?_⟩
  have o : (P^[S-B] p).bodd = (P^[S-B] r).bodd := (phs_iff _).1 z (S-B) (Nat.lt_succ_self _)
  have := congrArg Nat.bodd g
  rw [Nat.bodd_add,Nat.bodd_add,o] at this
  exact (Bool.xor_right_inj.1 this).symm

/-- Lemma 7, second consequence. -/
theorem far_R (hS : Star) (dc : DC) : Tendsto (fun n : ℕ => (R n:ℝ)/n) atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  have hC : 1 ≤ max C 1 := le_max_right _ _
  obtain ⟨B,hB⟩ := lemma_seven hS hC
  have ex : ∃ T, N B < rho T := by
    by_contra! q
    have : ∃ᶠ t in atTop, ∃ z ∈ (Set.Iic (N B) ×ˢ Set.Iic (N B)), z.1 ≠ z.2 ∧ phs t z.1 = phs t z.2 :=
      Eventually.frequently (Filter.univ_mem' fun t => by
        obtain ⟨p,l,e⟩ := rho_spec t
        exact ⟨(p,rho t),⟨l.le.trans (q t),q t⟩,l.ne,e⟩)
    obtain ⟨z,-,hz⟩ := pigeon ((Set.finite_Iic _).prod (Set.finite_Iic _)) this
    exact hz.exists.choose_spec.1 (dc _ _ (of_all (hz.mono fun t h => h.2)))
  obtain ⟨T,hT⟩ := ex
  filter_upwards [hB,far_depth hC B T,eventually_ge_atTop 1] with n h1 h2 n1
  have np : (0:ℝ) < n := by exact_mod_cast n1
  rw [le_div_iff₀ np]
  by_contra! q
  obtain ⟨a,b,ab,hb,e⟩ := R_spec n
  have Cn : C*n ≤ max C 1*n := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have lb' : (b:ℝ)+n = R n := by exact_mod_cast hb
  have la' : (a:ℝ) ≤ b := by exact_mod_cast ab.le
  obtain ⟨S,-,S1,-,p,r,ne,p1,r1,co,-⟩ := h1 a b ab.ne (by linarith) (by linarith) e
  have co' : phs T p = phs T r := (phs_iff _).2 fun i hi => co i (hi.trans_le (h2 S S1))
  rcases Nat.lt_or_gt_of_ne ne with g | g
  · exact absurd (rho_le g co') (by omega)
  · exact absurd (rho_le g co'.symm) (by omega)

/-- F^j(x) stays below P^j(x+3). -/
lemma F_three (j x : ℕ) : Fr.F^[j] x+3 ≤ P^[j] (x+3) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have a : P (Fr.F^[j] x)+4 ≤ P (Fr.F^[j] x+3) := SQ.P_add3 _
    have b := P_mono ih
    change P (Fr.F^[j] x)+1+3 ≤ _; omega

/-- first-repeats, Theorem 5, first sentence. -/
theorem five_linear (hs : Summable nu) (nd : ¬DC) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ C*n := by
  classical
  obtain ⟨p,r,l,e⟩ := not_DC.1 nd
  obtain ⟨J,hJ⟩ : ∃ J, 5 ≤ ell J p := by
    obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (6:ℝ) (show (1:ℝ) < 4/3 by norm_num)
    exact ⟨J,by exact_mod_cast (show (5:ℝ) ≤ ell J p by linarith [ell_four J p])⟩
  have ej := F_eq J p
  set s := P^[J] p+2 with hs'
  have big := N_big s
  obtain ⟨v,hv,v1,v2⟩ := desc_cover (v := root) (h := s) (s := s) (by rw [root,it_one]; omega)
    (show s < N s by omega)
  change v ∈ row s at hv
  have vl := (row_pc hv).le
  obtain ⟨c,c0,hc⟩ := keeps hs s v hv
  have long : ∀ h, c*A (s+h) ≤ ell (J+h) p := fun h => by
    have a := hc h
    unfold q at a
    rw [le_div_iff₀ (lt_of_lt_of_le one_pos (A_pos _))] at a
    refine a.trans ?_
    have g1 : P^[J+h] p ≤ P^[h] v.1 := by rw [← it_add]; exact (it_le h).2 (by omega)
    have g2 : P^[h] v.2 ≤ Fr.F^[J+h] p := by
      rw [Nat.add_comm J h,iterate_add_apply]
      exact ((it_le h).2 (by omega)).trans (iter_le_F h _)
    have g3 := F_eq (J+h) p
    unfold L
    rw [sub_le_iff_le_add]
    exact_mod_cast (show P^[h] v.2 ≤ ell (J+h) p+P^[h] v.1 by omega)
  have bg := N_big (r+3)
  have fin : ∀ h, (Fr.F^[J+h] r:ℝ) ≤ 2^(J+(r+3))*A (s+h)+1 := fun h => by
    have a := F_three (J+h) r
    have b : P^[J+h] (r+3) ≤ N (h+(J+(r+3))) := by
      rw [show h+(J+(r+3)) = r+3+(J+h) by omega]
      unfold N; rw [← it_add (J+h) (r+3) 2]; exact (it_le _).2 (by unfold N at bg; omega)
    have d := A_two (J+(r+3)) h
    have f := A_mono (show h ≤ s+h by omega)
    have g : (N (h+(J+(r+3))):ℝ) = A (h+(J+(r+3)))+1 := by rw [A_eq]; ring
    have : (Fr.F^[J+h] r:ℝ) ≤ N (h+(J+(r+3))) := by exact_mod_cast (show Fr.F^[J+h] r ≤ _ by omega)
    have := mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ 2^(J+(r+3)) by positivity)
    linarith
  set W : ℝ := 2^(J+(r+3)) with hW
  have W0 : 0 < W := by positivity
  have As := A_pos s
  refine ⟨W*A s+1+W*(2/c),fun n hn => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ex : ∃ h, (n:ℝ) ≤ c*A (s+h) := by
    obtain ⟨z,hz⟩ := eventually_atTop.1 (A_top.eventually_ge_atTop (n/c))
    refine ⟨z,?_⟩
    have := hz (s+z) (by omega)
    rwa [div_le_iff₀' c0] at this
  have g1 := Nat.find_spec ex
  have g2 := fun i hi => not_le.1 (Nat.find_min ex (m := i) hi)
  generalize Nat.find ex = h at g1 g2
  have up : (R n:ℝ) ≤ Fr.F^[J+h] r := by
    have : n ≤ ell (J+h) p := by exact_mod_cast g1.trans (long h)
    exact_mod_cast (R_mono this).trans (R_ell l e _)
  have t := up.trans (fin h)
  rcases h with _ | h
  · rw [Nat.add_zero] at t
    have a : W*A s+1 ≤ (W*A s+1)*n := le_mul_of_one_le_right (by positivity) n1
    have b : 0 ≤ W*(2/c)*n := by positivity
    linarith
  · have a := g2 h (Nat.lt_succ_self h)
    have b : A (s+(h+1)) ≤ 2/c*n := by
      have := A_double (s+h)
      rw [div_mul_eq_mul_div,le_div_iff₀ c0,← Nat.add_assoc]
      have := mul_le_mul_of_nonneg_left this c0.le
      linarith
    have d := mul_le_mul_of_nonneg_left b W0.le
    have f : 0 ≤ W*A s*n := by positivity
    linarith

/-- first-repeats, Theorem 5 (under Σ ν_a < ∞, which is open). -/
theorem theorem_five (hs : Summable nu) : (¬DC → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ C*n) ∧
    (DC → Tendsto (fun n : ℕ => (R n:ℝ)/n) atTop atTop) :=
  ⟨five_linear hs,far_R (star_nu hs)⟩

/-- If L(n)/n → ∞ and R(n) = O(n), then R(n) < L(n) for large n and b(n) → ∞ along the n with L(n) < ∞. -/
theorem late (hL : FarL) {C : ℝ} (hC : ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ C*n) :
    (∀ᶠ n in atTop, (R n:ℕ∞) < Fr.L n) ∧ ∀ B : ℕ, ∀ᶠ n in atTop, Fr.L n ≠ ⊤ → B < bn n := by
  constructor
  · filter_upwards [hL C,eventually_ge_atTop 1] with n h n1
    refine lt_of_le_of_ne (R_le_L n) fun e => ?_
    have := h (R n) e.symm
    linarith [hC n n1]
  · intro B
    obtain ⟨D,hD⟩ := theorem_four_limit B
    filter_upwards [hL (max D 0*C),eventually_ge_atTop 1] with n h n1 fin
    obtain ⟨l,-,hl⟩ := least_finite fin
    refine hD n n1 l hl ?_
    have a := h l hl
    have b : D*R n ≤ max D 0*R n := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    have c := mul_le_mul_of_nonneg_left (hC n n1) (le_max_right D 0)
    linarith

/-- first-repeats, Proposition 8. -/
theorem proposition_eight (h : Summable nu ∨ Summable Dl) : FarL ∧ (Summable nu → ¬DC →
    (∀ᶠ n in atTop, (R n:ℕ∞) < Fr.L n) ∧ ∀ B : ℕ, ∀ᶠ n in atTop, Fr.L n ≠ ⊤ → B < bn n) := by
  have f : FarL := far_L (h.elim star_nu star_Dl)
  refine ⟨f,fun hs nd => ?_⟩
  obtain ⟨C,hC⟩ := five_linear hs nd
  exact late f hC

end Kol.Tr
