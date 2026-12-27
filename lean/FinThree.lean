import FinMeas

/-! finitely-many-subsystems, Theorem 3(b), and the remark that (CR_K) can replace (ii) in
Theorem 2. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function Filter Topology
variable {a b m n N : ℕ} {u w : List Bool}

/-- All factors of K of length m, except finitely many occurrences, are words of X_K. -/
lemma late_factor (m : ℕ) : ∃ M, ∀ a ≥ M, seg a (a+m) ∈ Lg FC.Yh := by
  by_contra! H
  choose f hf bad using H
  let y : ℕ → ℤ → Bool := fun n j => k ((f n : ℤ)+j).toNat
  have win (n : ℕ) (a : ℤ) (l : ℕ) (h : 0 ≤ (f n : ℤ)+a) :
      wd (y n) a l = seg ((f n : ℤ)+a).toNat (((f n : ℤ)+a).toNat+l) := by
    rw [← ofFn_seg,wd]
    congr 1; funext i
    change k _ = k _
    congr 1; omega
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace (map y atTop)
  have near (a : ℤ) (l : ℕ) (M : ℕ) : ∃ n ≥ M, wd (y n) a l = wd x a l := by
    have nb : {z | wd z a l = wd x a l} ∈ 𝓝 x :=
      (isClosed_wd a l (· = wd x a l)).isOpen.mem_nhds rfl
    have := (mapClusterPt_iff_frequently.1 hx) _ nb
    obtain ⟨n,hn,q⟩ := (frequently_atTop.1 this) M
    exact ⟨n,hn,q⟩
  have hY : x ∈ FC.Yh := fun a l => by
    obtain ⟨n,hn,e⟩ := near a l a.natAbs
    have := hf n
    exact ⟨_,by rw [← e,win n a l (by omega)]⟩
  obtain ⟨n,-,e⟩ := near 0 m 0
  refine bad n ?_
  have w := win n 0 m (by omega)
  rw [e,add_zero,Int.toNat_natCast] at w
  rw [← w]; exact wd_mem_Lg hY 0 m

/-- If A is the only member, the cuts at which no word of length N of A starts have density 0. -/
lemma sparse (fin : Finite (Ms FC.Yh)) (h : CRK) (A : Ms FC.Yh) (one : ∀ B : Ms FC.Yh, B = A)
    (N : ℕ) : ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧ ∀ a m, seg a (a+(m+N)) ∈ Lg FC.Yh →
      (cnt (fun i => seg i (i+N) ∉ Lg A.1) a (a+m) : ℝ) ≤ C*((m+N : ℕ) : ℝ)^α := by
  classical
  obtain ⟨α,a0,a1,H⟩ := theorem_three_count fin h
  have all (u : List Bool) : ∃ C : ℝ, 0 ≤ C ∧ (u ∉ Lg A.1 → ∀ w ∈ Lg FC.Yh,
      (occ u w : ℝ) ≤ C*(w.length : ℝ)^α) := by
    by_cases q : u ∈ Lg A.1
    · exact ⟨0,le_rfl,fun r => absurd q r⟩
    · obtain ⟨C,C0,hC⟩ := H u fun Y => by rw [one Y]; exact q
      exact ⟨C,C0,fun _ => hC⟩
  choose D D0 hD using all
  have F : {u : List Bool | u.length = N ∧ u ∉ Lg A.1}.Finite :=
    (finite_words N).subset fun u hu => hu.1
  refine ⟨α,∑ u ∈ F.toFinset,D u,a0,a1,Finset.sum_nonneg fun u _ => D0 u,fun a m w => ?_⟩
  have key : cnt (fun i => seg i (i+N) ∉ Lg A.1) a (a+m) ≤
      ∑ u ∈ F.toFinset, occ u (seg a (a+(m+N))) := by
    rw [cnt,Finset.card_filter,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    refine le_trans ?_ (Finset.sum_le_sum fun u hu => sum_occ (word_ne fun Y => ?_) _ m)
    · rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases q : seg (a+i) (a+i+N) ∉ Lg A.1
      · rw [ite_eq_left q]
        have mem : seg (a+i) (a+i+N) ∈ F.toFinset :=
          F.mem_toFinset.2 ⟨by rw [length_seg,Nat.add_sub_cancel_left],q⟩
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) mem)
        have := Finset.mem_range.1 hi
        have : seg (a+i) (a+i+N) <+: (seg a (a+(m+N))).drop i := by
          rw [← seg_append (show a ≤ a+i by omega) (show a+i ≤ a+(m+N) by omega),
            drop_left' (by rw [length_seg,Nat.add_sub_cancel_left]),
            ← seg_append (show a+i ≤ a+i+N by omega) (show a+i+N ≤ a+(m+N) by omega)]
          exact prefix_append _ _
        rw [ite_eq_left this]
      · rw [ite_eq_right q]; exact Nat.zero_le _
    · rw [one Y]; exact (F.mem_toFinset.1 hu).2
  refine (Nat.cast_le.2 key).trans ?_
  rw [Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun u hu => ?_
  have := hD u (F.mem_toFinset.1 hu).2 _ w
  rwa [length_seg,Nat.add_sub_cancel_left] at this

lemma cnt_le (p : ℕ → Prop) (a b : ℕ) : cnt p a b ≤ b-a := by
  classical
  exact (Finset.card_filter_le _ _).trans (Nat.card_Ico a b).le

lemma cnt_compl (p : ℕ → Prop) (n : ℕ) : cnt p 0 n+cnt (fun i => ¬ p i) 0 n = n := by
  classical
  have := Finset.card_filter_add_card_filter_not (s := Finset.Ico 0 n) p
  rw [Nat.card_Ico,Nat.sub_zero] at this
  unfold cnt; convert this

/-- Density 1 of the cuts at which a word of the only member starts. -/
theorem density_one (fin : Finite (Ms FC.Yh)) (h : CRK) (A : Ms FC.Yh)
    (one : ∀ B : Ms FC.Yh, B = A) (N : ℕ) :
    Tendsto (fun M : ℕ => (cnt (fun i => seg i (i+N) ∈ Lg A.1) 0 M : ℝ)/M) atTop (𝓝 1) := by
  obtain ⟨α,C,a0,a1,C0,H⟩ := sparse fin h A one N
  set p : ℕ → Prop := fun i => seg i (i+N) ∈ Lg A.1
  rw [Metric.tendsto_atTop]
  intro r r0
  obtain ⟨m,m1,hm⟩ := small a0 a1 C0 (show 0 < r/4 by positivity) N
  obtain ⟨M,hM⟩ := late_factor (m+N)
  have blocks (j : ℕ) : (cnt (fun i => ¬ p i) 0 (M+j*m) : ℝ) ≤ M+j*(r/4*m) := by
    induction j with
    | zero =>
      have := cnt_le (fun i => ¬ p i) 0 (M+0*m)
      have : (cnt (fun i => ¬ p i) 0 (M+0*m) : ℝ) ≤ ((M+0*m-0 : ℕ) : ℝ) := Nat.cast_le.2 this
      simpa using this
    | succ j ih =>
      have s := cnt_split (fun i => ¬ p i) (Nat.le_add_right (M+j*m) m)
      have t := (H (M+j*m) m (hM _ (Nat.le_add_right _ _))).trans hm
      rw [show M+(j+1)*m = M+j*m+m by ring,s]
      push_cast
      change (cnt (fun i => ¬ p i) _ _ : ℝ) ≤ _ at t
      linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (((M : ℝ)+r/4*m)/(r/4))
  refine ⟨K+1,fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have up : (cnt (fun i => ¬ p i) 0 n : ℝ) ≤ M+r/4*m+r/4*n := by
    have d := Nat.lt_div_mul_add (a := n) (show 0 < m from m1)
    have e : n ≤ M+(n/m+1)*m := by rw [add_mul,one_mul]; omega
    have s := cnt_split (fun i => ¬ p i) e
    have b := blocks (n/m+1)
    have c : (cnt (fun i => ¬ p i) 0 n : ℝ) ≤ cnt (fun i => ¬ p i) 0 (M+(n/m+1)*m) :=
      Nat.cast_le.2 (by omega)
    have f : ((n/m : ℕ) : ℝ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    push_cast at b
    nlinarith
  have tot : (cnt p 0 n : ℝ)+cnt (fun i => ¬ p i) 0 n = n := by exact_mod_cast cnt_compl p n
  have big : (M : ℝ)+r/4*m < r/4*n := by
    rw [div_lt_iff₀ (by positivity)] at hK
    have : (K : ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
    nlinarith
  have pos : (0 : ℝ) ≤ cnt (fun i => ¬ p i) 0 n := Nat.cast_nonneg _
  rw [Real.dist_eq,show (cnt p 0 n : ℝ)/n-1 = -((cnt (fun i => ¬ p i) 0 n : ℝ)/n) by
    field_simp; linarith,abs_neg,abs_of_nonneg (by positivity),div_lt_iff₀ n0]
  nlinarith

/-- Under (CR_K) each member has a stay with a positive share of the prefix. -/
theorem share_crk (fin : Finite (Ms FC.Yh)) (h : CRK) (A : Ms FC.Yh) : Share fin A := by
  obtain ⟨S,hS⟩ := local_share h
  obtain ⟨L,hL⟩ := stays fin
  obtain ⟨w,hw,l⟩ := some_word A.2.2.ne (L+3)
  set u := S+2
  obtain ⟨s,hs,e⟩ := late_word (Lg_mono A.2.1 hw) (P u)
  rw [l] at e
  have H := (hL A s (s+(L+3)) (by omega) (e ▸ hw)).1
  obtain ⟨t,t1,t2,two⟩ : ∃ t, s ≤ t ∧ t < s+3 ∧ k t = true := by
    rcases no_111 s with q | q | q
    · exact ⟨s,le_rfl,by omega,q⟩
    · exact ⟨s+1,by omega,by omega,q⟩
    · exact ⟨s+2,by omega,by omega,q⟩
  have uP : u ≤ P u := le_P u
  obtain ⟨C,hC⟩ := hS (s+(L+3))
  refine ⟨s,s+(L+3),by omega,by omega,H,1/(4*C+3),by positivity,0,fun n _ => ?_⟩
  have key := hC n u (s+(L+3)) t (by omega) (by omega) (by omega) (by omega) two
  have inn := De_mono (n := n) t1 (show t+1 ≤ s+(L+3) by omega) (Nat.le_succ t)
  -- the prefix up to Pⁿ(u) is at most 3 times the next piece
  have q1 := iter_mono (show P u ≤ s+(L+3) by omega) n
  have q0 := iter_mono (show u ≤ s+(L+3) by omega) n
  have se := iter_mono (show s ≤ s+(L+3) by omega) n
  rw [← iterate_succ_apply,iterate_succ_apply'] at q1
  have g := Kol.PR.P_four (P^[n] u)
  have pos := iter_grow (show 2 ≤ s+(L+3) by omega) n
  have ug := iter_grow (show 2 ≤ u by omega) n
  have d1 : 1 ≤ De n s (s+(L+3)) := by
    have : s < s+(L+3) := by omega
    have := (P_strictMono.iterate n) this
    unfold De; omega
  have nat : P^[n] (s+(L+3)) ≤ (4*C+3)*De n s (s+(L+3)) := by
    have a : P^[n] (s+(L+3)) ≤ 4*De n u (s+(L+3))+2 := by
      unfold De; omega
    have b : De n u (s+(L+3)) ≤ C*De n s (s+(L+3)) := key.trans (Nat.mul_le_mul_left C inn)
    have : (4*C+3)*De n s (s+(L+3)) = 4*(C*De n s (s+(L+3)))+3*De n s (s+(L+3)) := by ring
    omega
  have real : (P^[n] (s+(L+3)) : ℝ) ≤ (4*C+3)*((P^[n] (s+(L+3)) : ℝ)-P^[n] s) := by
    rw [← Nat.cast_sub se]; exact_mod_cast nat
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith

/-- The closing remark of section 4: (CR_K) in place of (ii) in Theorem 2. -/
theorem no_frequency_crk (fin : Finite (Ms FC.Yh)) (h : CRK) (A B : Ms FC.Yh) (v : List Bool)
    (hA : v ∈ Lg A.1) (hB : v ∉ Lg B.1) : ¬ ∃ ψ, Freq v ψ :=
  no_frequency_share fin (share_crk fin h A) (share_crk fin h B) hA hB

/-- Theorem 3(b). N is so large that different members have no common word of length N. -/
theorem theorem_three_b (fin : Finite (Ms FC.Yh)) (h : CRK) (A : Ms FC.Yh)
    (hN : ∀ B C : Ms FC.Yh, ∀ w ∈ Lg B.1, w ∈ Lg C.1 → w.length = N → B = C) :
    ((∃ ψ : ℝ, Tendsto (fun M : ℕ => (cnt (fun i => seg i (i+N) ∈ Lg A.1) 0 M : ℝ)/M) atTop
      (𝓝 ψ)) ↔ ∀ B : Ms FC.Yh, B = A) ∧
    ((∀ B : Ms FC.Yh, B = A) →
      Tendsto (fun M : ℕ => (cnt (fun i => seg i (i+N) ∈ Lg A.1) 0 M : ℝ)/M) atTop (𝓝 1) ∧
      (PL.Morphic PL.kap ∨ ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w)) := by
  refine ⟨⟨?_,fun one => ⟨1,density_one fin h A one N⟩⟩,fun one =>
    ⟨density_one fin h A one N,single fun B C => (one B).trans (one C).symm⟩⟩
  rintro ⟨ψ,hψ⟩ B
  by_contra ne
  have mem {Y : Ms FC.Yh} {a b i : ℕ} (w : seg a b ∈ Lg Y.1) (i1 : a ≤ i) (i2 : i+N ≤ b) :
      seg i (i+N) ∈ Lg Y.1 := Lg_infix (seg_infix i1 (Nat.le_add_right i N) i2) w
  have low := (compare fin (share_crk fin h A) hψ 1 N).1 fun a b ab w => by
    have := card_le_cnt (p := fun i => seg i (i+N) ∈ Lg A.1) (a := a) (b := b)
      (Finset.Ico a (b-N)) fun i hi => by
        have hi := Finset.mem_Ico.1 hi
        exact ⟨hi.1,by omega,mem w hi.1 (by omega)⟩
    rw [Nat.card_Ico] at this
    have t : b ≤ cnt (fun i => seg i (i+N) ∈ Lg A.1) a b+a+N := by omega
    have t : (b : ℝ) ≤ cnt (fun i => seg i (i+N) ∈ Lg A.1) a b+a+N := by exact_mod_cast t
    linarith
  have high := (compare fin (share_crk fin h B) hψ 0 N).2 fun a b _ w => by
    have := cnt_le_card (p := fun i => seg i (i+N) ∈ Lg A.1) (a := a) (b := b)
      (Finset.Ico (b-N) b) fun i h1 h2 q => by
        refine Finset.mem_Ico.2 ⟨?_,h2⟩
        by_contra! t
        exact ne (hN B A _ (mem w h1 (by omega)) q
          (by rw [length_seg,Nat.add_sub_cancel_left]))
    rw [Nat.card_Ico] at this
    have t : cnt (fun i => seg i (i+N) ∈ Lg A.1) a b ≤ N := by omega
    rw [zero_mul,zero_add]; exact_mod_cast t
  linarith

/-- Such an N exists. -/
lemma common_length (fin : Finite (Ms FC.Yh)) : ∃ N₀, ∀ N ≥ N₀, ∀ B C : Ms FC.Yh,
    ∀ w ∈ Lg B.1, w ∈ Lg C.1 → w.length = N → B = C := by
  have := fin
  obtain ⟨n,hn⟩ := separate (univ : Set (Ms FC.Yh)) finite_univ
  exact ⟨n,fun N hN B C w hB hC l => hn B trivial C trivial ⟨w,hB,hC,by omega⟩⟩

end Kol.FS
#print axioms Kol.FS.no_frequency_crk
#print axioms Kol.FS.theorem_three_b
#print axioms Kol.FS.common_length
