import CxTag

/-! complexity-exponent, Proposition 4.4: the count of the tags (Step 4). -/
namespace Kol.CX
open List Kol.ReturnGaps
variable {a b g i j m n h k s r : ℕ} {z z' w : List Bool} {α β : ℝ}

/-- A gap at which the word M(z) occurs. -/
noncomputable def gp (z : List Bool) : ℕ := by
  classical exact if h : ∃ g, Frame z g then h.choose else 0

lemma gp_frame (h : z ∈ RP) (hz : z ≠ []) : Frame z (gp z) := by
  have ex : ∃ g, Frame z g := by
    obtain ⟨c,oc⟩ := occ_of_BD (show 0 < BD (Mk z) from h)
    obtain ⟨g,-,g2,g3,g4⟩ := occ_gap z c hz oc
    refine ⟨g,g2,?_⟩
    rw [← g3,← g4]; exact oc
  unfold gp; rw [dite_eq_left ex]; exact ex.choose_spec

/-- The level used for the tags of z. -/
noncomputable def lv (n : ℕ) (z : List Bool) : ℕ := by
  classical exact if h : 1000 ≤ n ∧ n ≤ z.length then (level h.1 h.2).choose else 0

lemma lv_spec (hn : 1000 ≤ n) (hz : n ≤ z.length) : lv n z ≤ n ∧
    n*Y (z.drop (lv n z)) ≤ 1000*Y z ∧ 3000*Y z ≤ 5*n*Y (z.drop (lv n z)) := by
  unfold lv; rw [dite_eq_left (show 1000 ≤ n ∧ n ≤ z.length from ⟨hn,hz⟩)]
  exact (level hn hz).choose_spec

/-- All tags of the records of depth k. -/
noncomputable def allTags (n k : ℕ) : Finset (Σ _ : List Bool, Σ _ : ℕ, ℕ) :=
  (layer RP k).sigma fun z => tags z (gp z) n (lv n z)

/-- The weight of a tag of z. -/
noncomputable def wt (d : ℝ) (n : ℕ) (z : List Bool) : ℝ :=
  (Y z : ℝ)^(-d)/((n : ℝ)*Y (z.drop (lv n z)))

lemma wt_pos (d : ℝ) (hn : 1000 ≤ n) (z : List Bool) : 0 < wt d n z :=
  div_pos (term_pos _ _) (mul_pos (Nat.cast_pos.2 (by omega)) (Y_pos _))

/-- The depth is large compared with n. -/
def Deep (n k : ℕ) : Prop := n < k ∧ ∀ z : List Bool, k ≤ z.length+n → 8*n+200 ≤ Y z

lemma deep_exists (n : ℕ) : ∃ K, ∀ k ≥ K, Deep n k := by
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (8*(n : ℝ)+200) (show (1 : ℝ) < 4/3 by norm_num)
  refine ⟨n+q+1,fun k hk => ⟨by omega,fun z hz => ?_⟩⟩
  have h1 := (Y_pow z).1
  have h2 := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4/3 by norm_num) (show q ≤ z.length by omega)
  have p : (0 : ℝ) < (4/3)^z.length := by positivity
  have : 8*(n : ℝ)+200 ≤ Y z := by linarith
  exact_mod_cast this

/-- The total weight from below. -/
lemma total_low (d : ℝ) (hn : 1000 ≤ n) (D : Deep n k) :
    Wt RP k d/2 ≤ ∑ τ ∈ allTags n k, wt d n τ.1 := by
  rw [allTags,Finset.sum_sigma,Wt,Finset.sum_div]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨l,hz⟩ := mem_layer.1 hz
  obtain ⟨s1,-,s3⟩ := lv_spec (z := z) hn (by have := D.1; omega)
  have h0 := D.1
  have F := gp_frame hz (by rintro rfl; simp at l; omega)
  have c := many_tags F (h := lv n z) (n := n) (by omega) s3
    (D.2 _ (by rw [length_drop]; omega))
  have c' : (n : ℝ)*Y (z.drop (lv n z)) ≤ 2*(tags z (gp z) n (lv n z)).card := by exact_mod_cast c
  have y := Y_pos (z.drop (lv n z))
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have t := term_pos z d
  change _ ≤ ∑ _s ∈ tags z (gp z) n (lv n z), wt d n z
  rw [Finset.sum_const,nsmul_eq_mul,wt,mul_div_assoc',div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- What a tag gives. -/
lemma tag_facts (hn : 1000 ≤ n) (D : Deep n k) {τ : Σ _ : List Bool, Σ _ : ℕ, ℕ}
    (hτ : τ ∈ allTags n k) : τ.1.length = k ∧ τ.1 ∈ RP ∧ Frame τ.1 (gp τ.1) ∧ lv n τ.1 ≤ n ∧
      lo τ.1 (gp τ.1) 0 ≤ τ.2.2 ∧ τ.2.2+n ≤ hi τ.1 (gp τ.1) 0 ∧ lv n τ.1 < HH n τ.2.2 ∧
      dn^[lv n τ.1] τ.2.2 ≤ site τ.1 (gp τ.1) n (lv n τ.1) τ.2.1+4 ∧
      site τ.1 (gp τ.1) n (lv n τ.1) τ.2.1+36 ≤ up^[lv n τ.1] (τ.2.2+n) := by
  obtain ⟨z,t,s⟩ := τ
  obtain ⟨hz,ht⟩ := Finset.mem_sigma.1 hτ
  obtain ⟨l,hz⟩ := mem_layer.1 hz
  obtain ⟨t1,t2,t3⟩ := mem_tags.1 ht
  simp only at *
  have h0 := D.1
  have F := gp_frame hz (by rintro rfl; simp at l; omega)
  have s1 := (lv_spec (z := z) hn (by omega)).1
  obtain ⟨i1,i2⟩ := tag_inside F (by omega) t1 t2 t3
  obtain ⟨d1,d2,d3⟩ := tag_deep t2 t3
  exact ⟨l,hz,F,s1,i1,i2,d1,d2,d3⟩

/-- The word of the window of a tag. -/
def wd (n : ℕ) (τ : Σ _ : List Bool, Σ _ : ℕ, ℕ) : List Bool := seg τ.2.2 (τ.2.2+n)

lemma sim_of_word {s s' : ℕ} (h : seg s (s+n) = seg s' (s'+n)) : Sim s s' n := by
  rw [← ofFn_seg,← ofFn_seg] at h
  exact fun i hi => congrFun (ofFn_injective h) ⟨i,hi⟩

lemma word_mem (hn : 1000 ≤ n) (D : Deep n k) {τ : Σ _ : List Bool, Σ _ : ℕ, ℕ}
    (hτ : τ ∈ allTags n k) : wd n τ ∈ wn LP n := by
  obtain ⟨-,hz,F,-,i1,i2,-⟩ := tag_facts hn D hτ
  refine mem_wn.2 ⟨by rw [wd,length_seg]; omega,lt_of_lt_of_le (show 0 < BD (Mk τ.1) from hz) (BD_infix (u := wd n τ) ?_)⟩
  have e := (F.drop 0).word
  rw [drop_zero] at e
  rw [← e]
  refine ⟨seg (lo τ.1 (gp τ.1) 0) τ.2.2,seg (τ.2.2+n) (hi τ.1 (gp τ.1) 0),?_⟩
  rw [wd,seg_append i1 (by omega),seg_append (by omega) i2]; rfl

/-- Step 4, the weight of the tags with a given window word, ancestor and place. -/
theorem fibre {d : ℝ} (d0 : 0 ≤ d) (hα : 1 < α) (hβ : 1 < β) (G : Grow α β) (hd : β ≤ α^(1+d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k, 1000 ≤ n → Deep n k → ∀ (T : Finset (Σ _ : List Bool, Σ _ : ℕ, ℕ))
      (h : ℕ) (w : List Bool) (q : ℕ), T ⊆ allTags n k →
      (∀ τ ∈ T, ∀ τ' ∈ T, wd n τ = wd n τ') →
      (∀ τ ∈ T, HH n τ.2.2 = h ∧ τ.1.drop h = w ∧ dn^[h] τ.2.2-lo τ.1 (gp τ.1) h = q) →
      ∑ τ ∈ T, wt d n τ.1 ≤ C*(n : ℝ)^(-(1+d))*(Y w : ℝ)^(-(1+d)) := by
  obtain ⟨C1,c10,len⟩ := window_length hβ G
  obtain ⟨c,c0,size⟩ := size_low G (by linarith)
  refine ⟨C1*1000^d*c^(-(1+d)),by positivity,fun n k hn D T h w q sub same data => ?_⟩
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨σ,hσ⟩
  · rw [Finset.sum_empty]
    have := term_pos w (1+d)
    positivity
  obtain ⟨l,-,F,s1,i1,i2,d1,d2,d3⟩ := tag_facts hn D (sub hσ)
  obtain ⟨e1,e2,e3⟩ := data σ hσ
  have hb := HH_bound n σ.2.2
  have nk := D.1
  have big (j) (hj : j < h) : 31 ≤ ln n σ.2.2 j := HH_lt (by omega)
  -- the record and the start are the same for all tags
  have one : ∀ τ ∈ T, τ.1 = σ.1 ∧ τ.2.2 = σ.2.2 := fun τ hτ => by
    obtain ⟨l',-,F',-,j1,j2,-⟩ := tag_facts hn D (sub hτ)
    obtain ⟨f1,f2,f3⟩ := data τ hτ
    have S := sim_of_word (same σ hσ τ hτ)
    have S' := sim_of_word (same τ hτ σ hσ)
    have p1 := (F.inside i1 i2 h (by omega) fun j hj => by have := big j hj; omega).1
    have p2 := (F'.inside j1 j2 h (by omega) fun j hj => by
      have := HH_lt (n := n) (s := τ.2.2) (show j < HH n τ.2.2 by omega); omega).1
    obtain ⟨u1,u2⟩ := decode_window F F' (by omega) S i1 i2
      (fun j hj => by have := big j hj; omega) (by omega) (e2.trans f2.symm) (by omega)
    refine ⟨u1.symm,?_⟩
    rw [← u1] at u2; omega
  set m := lv n σ.1
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show m ≤ h by omega)
  have cd : (T.card : ℝ) ≤ C1*β^r := by
    refine le_trans ?_ (len n σ.2.2 m r (by rw [← hr]; exact big)
      (by rw [← hr,← e1]; exact HH_le _ _))
    refine Nat.cast_le.2 ?_
    have : T ⊆ (Finset.Icc (dn^[m] σ.2.2-4) (up^[m] (σ.2.2+n)-36)).image fun u =>
        (⟨σ.1,u-(lo σ.1 (gp σ.1) m+n),σ.2.2⟩ : Σ _ : List Bool, Σ _ : ℕ, ℕ) := fun τ hτ => by
      obtain ⟨o1,o2⟩ := one τ hτ
      obtain ⟨-,-,-,-,-,-,-,b2,b3⟩ := tag_facts hn D (sub hτ)
      obtain ⟨z,t,s⟩ := τ
      simp only at o1 o2
      subst o1 o2
      change dn^[m] σ.2.2 ≤ site σ.1 (gp σ.1) n m t+4 at b2
      change site σ.1 (gp σ.1) n m t+36 ≤ up^[m] (σ.2.2+n) at b3
      refine Finset.mem_image.2 ⟨site σ.1 (gp σ.1) n m t,Finset.mem_Icc.2 ⟨by omega,by omega⟩,?_⟩
      have : site σ.1 (gp σ.1) n m t-(lo σ.1 (gp σ.1) m+n) = t := by unfold site; omega
      rw [this]
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Nat.card_Icc] at this
    have := big m (by omega)
    unfold ln at *; omega
  have pw : T.card ≤ C1*(α^r)^(1+d) := by
    refine cd.trans (mul_le_mul_of_nonneg_left ?_ c10.le)
    calc β^r ≤ (α^(1+d))^r := pow_le_pow_left₀ (by linarith) hd r
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by linarith),
          ← Real.rpow_mul (by linarith),mul_comm]
  rw [Finset.sum_congr rfl fun τ hτ => by rw [(one τ hτ).1],Finset.sum_const,nsmul_eq_mul]
  obtain ⟨-,v2,-⟩ := lv_spec (z := σ.1) hn (by omega)
  have yw : 8*n+200 ≤ Y w := D.2 w (by rw [← e2,length_drop]; omega)
  have sz := size σ.1 (gp σ.1) m r F (by omega) (by rw [← hr,e2]; omega)
  rw [← hr,e2] at sz
  exact weight_bound d0 (Nat.cast_pos.2 (by omega)) (Y_pos w)
    (by have : 0 < α := by linarith
        positivity) c0 c10 (by exact_mod_cast v2) sz pw

/-- Proposition 4.4. -/
theorem proposition_four_four (hα : 1 < α) (hβ : 1 < β) (G : Grow α β) (hd : β ≤ α^(1+dK)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^(1+dK) ≤ pp n := by
  classical
  have d0 := dK_bounds.1
  obtain ⟨C,C0,fib⟩ := fibre d0 hα hβ G hd
  obtain ⟨A,A0,good⟩ := good_depths dict_RP
  rw [show ex dict_RP = dK from dK_plus] at good
  have main : ∀ n : ℕ, 1000 ≤ n → 1/(2*C*A)*(n : ℝ)^(1+dK) ≤ pp n := by
    intro n hn
    obtain ⟨K,hK⟩ := deep_exists n
    obtain ⟨k,hk,gk⟩ := good K
    have D := hK k hk
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have U := Wt_pos dict_RP k dK
    have low := total_low dK hn D
    have each : ∀ x ∈ wn LP n, ∑ τ ∈ (allTags n k).filter (fun τ => wd n τ = x), wt dK n τ.1 ≤
        C*(n : ℝ)^(-(1+dK))*(A*Wt RP k dK) := by
      intro x _
      set S := (allTags n k).filter fun τ => wd n τ = x with hS
      have npos : 0 < (n : ℝ)^(-(1+dK)) := Real.rpow_pos_of_pos n0 _
      rcases S.eq_empty_or_nonempty with e | ⟨σ,hσ⟩
      · rw [e,Finset.sum_empty]; positivity
      have memS {τ} (hτ : τ ∈ S) : τ ∈ allTags n k ∧ wd n τ = x := Finset.mem_filter.1 hτ
      set h := HH n σ.2.2 with hh
      have hb : h ≤ n := HH_bound _ _
      have nk := D.1
      have hs : ∀ τ ∈ S, HH n τ.2.2 = h := fun τ hτ =>
        (sim_of_word ((memS hτ).2.trans (memS hσ).2.symm)).HH
      let f : (Σ _ : List Bool, Σ _ : ℕ, ℕ) → (Σ _ : List Bool, ℕ) := fun τ =>
        ⟨τ.1.drop h,dn^[h] τ.2.2-lo τ.1 (gp τ.1) h⟩
      let Q : Finset (Σ _ : List Bool, ℕ) := (layer RP (k-h)).sigma fun w => Finset.range (Y w)
      have maps : ∀ τ ∈ S, f τ ∈ Q := fun τ hτ => by
        obtain ⟨l,hz,F,-,i1,i2,-⟩ := tag_facts hn D (memS hτ).1
        have big (j) (hj : j < h) : 3 ≤ ln n τ.2.2 j := by
          have := HH_lt (n := n) (s := τ.2.2) (i := j) (by rw [hs τ hτ]; exact hj); omega
        have p := F.inside i1 i2 h (by omega) big
        have o := order big
        have le := F.length h
        refine Finset.mem_sigma.2 ⟨mem_layer.2 ⟨by simp only [f,length_drop]; omega,
          dict_RP.tail (τ.1.take h) _ (by rwa [take_append_drop])⟩,Finset.mem_range.2 ?_⟩
        simp only [f,Y]; omega
      rw [← Finset.sum_fiberwise_of_maps_to maps]
      calc ∑ p ∈ Q, ∑ τ ∈ S.filter (fun τ => f τ = p), wt dK n τ.1
          ≤ ∑ p ∈ Q, C*(n : ℝ)^(-(1+dK))*(Y p.1 : ℝ)^(-(1+dK)) := by
            refine Finset.sum_le_sum fun p _ => fib n k hn D _ h p.1 p.2
              (fun τ hτ => (memS (Finset.mem_filter.1 hτ).1).1)
              (fun τ hτ τ' hτ' => (memS (Finset.mem_filter.1 hτ).1).2.trans
                (memS (Finset.mem_filter.1 hτ').1).2.symm) fun τ hτ => ?_
            obtain ⟨t1,t2⟩ := Finset.mem_filter.1 hτ
            refine ⟨hs τ t1,?_,?_⟩ <;> rw [← t2]
        _ = C*(n : ℝ)^(-(1+dK))*Wt RP (k-h) dK := by
            rw [Finset.sum_sigma,Wt,Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            change ∑ _s ∈ Finset.range (Y w), C*(n : ℝ)^(-(1+dK))*(Y w : ℝ)^(-(1+dK)) = _
            rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
              show -(1+dK) = -dK-1 by ring,Real.rpow_sub_one (Y_pos w).ne']
            have := (Y_pos w).ne'
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (gk _ (Nat.sub_le _ _)) (by positivity)
    have tot : ∑ τ ∈ allTags n k, wt dK n τ.1 ≤
        pp n*(C*(n : ℝ)^(-(1+dK))*(A*Wt RP k dK)) := by
      rw [← Finset.sum_fiberwise_of_maps_to fun τ hτ => word_mem hn D hτ]
      refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
      rw [Finset.sum_const,nsmul_eq_mul,pp]
    have e : (n : ℝ)^(-(1+dK)) = ((n : ℝ)^(1+dK))⁻¹ := Real.rpow_neg n0.le _
    have p : 0 < (n : ℝ)^(1+dK) := Real.rpow_pos_of_pos n0 _
    have h1 := low.trans tot
    rw [e] at h1
    have h2 : (n : ℝ)^(1+dK)*(Wt RP k dK/2) ≤ pp n*C*A*Wt RP k dK := by
      have := mul_le_mul_of_nonneg_left h1 p.le
      refine this.trans (le_of_eq ?_)
      field_simp
    have h3 : (n : ℝ)^(1+dK)/2 ≤ pp n*C*A := by
      refine le_of_mul_le_mul_right ?_ U
      linarith
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith
  -- the small n
  have M0 : (0 : ℝ) < 1000^(1+dK) := by positivity
  refine ⟨min (1/(2*C*A)) (1000^(1+dK))⁻¹,lt_min (by positivity) (by positivity),fun n hn => ?_⟩
  have p : 0 ≤ (n : ℝ)^(1+dK) := by positivity
  rcases le_total 1000 n with q | q
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) p).trans (main n q)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) p).trans ?_
    have h1 : (n : ℝ)^(1+dK) ≤ 1000^(1+dK) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast q) (by linarith)
    have h2 : (1 : ℝ) ≤ pp n := by exact_mod_cast pp_pos n
    refine le_trans ?_ h2
    rw [inv_mul_le_iff₀ M0,mul_one]; exact h1
end Kol.CX
#print axioms Kol.CX.proposition_four_four
