import CxDen
import CxRight

/-! complexity-exponent, section 4.4 and Theorem 1. -/
namespace Kol.CX
open List Filter Topology Kol.ReturnGaps
variable {a b c g i j l m n h L N : ℕ} {e : Bool} {p q u v w x y : List Bool} {s : ℝ}

/-- The words of positive upper Banach density. -/
def LP : Set (List Bool) := {w | 0 < BD w}

/-- p₊(n). -/
noncomputable def pp (n : ℕ) : ℕ := (wn LP n).card

lemma LP_sub : LP ⊆ LK := fun _ h => occ_of_BD h

open Classical in
/-- Density passes to the longer words with u at offset l. -/
lemma BD_window (u : List Bool) (h : l+u.length ≤ N) :
    BD u ≤ ∑ x ∈ (finite_length_eq Bool N).toFinset.filter fun x => At x l u, BD x := by
  set F := (finite_length_eq Bool N).toFinset.filter fun x => At x l u
  have key (L : ℕ) : nu u L ≤ l+∑ x ∈ F, nu x L := by
    obtain ⟨a,ha⟩ := nu_attained u L
    rw [← ha]
    have sub : ((Finset.range L).filter fun i => Occ u (a+i)) ⊆ Finset.range l ∪
        (F.biUnion fun x => (Finset.range L).filter fun i => Occ x (a+i)).image (·+l) := by
      intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hi
      have h1 := Finset.mem_range.1 h1
      rcases lt_or_ge i l with q | q
      · exact Finset.mem_union_left _ (Finset.mem_range.2 q)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i-l,?_,by omega⟩)
        have o : Occ (seg (a+(i-l)) (a+(i-l)+N)) (a+(i-l)) := occ_seg (Nat.le_add_right _ _)
        refine Finset.mem_biUnion.2 ⟨_,Finset.mem_filter.2 ⟨by simp [length_seg],?_⟩,
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),o⟩⟩
        refine ⟨seg (a+(i-l)) (a+i),seg (a+i+u.length) (a+(i-l)+N),?_,by rw [length_seg]; omega⟩
        have h2 : seg (a+i) (a+i+u.length) = u := h2
        rw [← seg_append (show a+(i-l) ≤ a+i by omega) (show a+i ≤ a+(i-l)+N by omega),
          ← seg_append (show a+i ≤ a+i+u.length by omega)
            (show a+i+u.length ≤ a+(i-l)+N by omega),h2,append_assoc]
    have r : ct u a L ≤ (Finset.range l ∪ (F.biUnion fun x =>
        (Finset.range L).filter fun i => Occ x (a+i)).image (·+l)).card := by
      unfold ct; convert Finset.card_le_card sub
    refine r.trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range]
    refine Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)) _
    refine Finset.sum_le_sum fun x _ => ?_
    have := ct_le_nu x a L
    unfold ct at this; convert this
  have lim : Tendsto (fun L : ℕ => (l : ℝ)/L+∑ x ∈ F, (nu x L : ℝ)/L) atTop
      (𝓝 (0+∑ x ∈ F, BD x)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).add (tendsto_finsetSum _ fun x _ => BD_tendsto x)
  rw [zero_add] at lim
  refine le_of_tendsto_of_tendsto' (BD_tendsto u) lim fun L => ?_
  rw [← Finset.sum_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
  exact_mod_cast key L

/-- A word of positive density lies at a given offset in a longer one. -/
lemma window (hu : 0 < BD u) (h : l+u.length ≤ N) : ∃ x, x.length = N ∧ 0 < BD x ∧ At x l u := by
  classical
  by_contra! q
  have := BD_window u h
  rw [Finset.sum_eq_zero fun x hx => ?_] at this
  · linarith
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hx
    have h1 : x.length = N := by simpa using h1
    by_contra r
    exact q x h1 ((BD_nonneg x).lt_of_ne' r) h2

/-- p₊ does not decrease. -/
lemma pp_mono : Monotone pp := by
  classical
  refine monotone_nat_of_le_succ fun n => ?_
  have (w : List Bool) : ∃ x, w ∈ wn LP n → x.length = n+1 ∧ 0 < BD x ∧ At x 0 w := by
    by_cases h : w ∈ wn LP n
    · obtain ⟨h1,h2⟩ := mem_wn.1 h
      obtain ⟨x,hx⟩ := window (l := 0) (N := n+1) h2 (by omega)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨[],fun q => absurd q h⟩
  choose f hf using this
  have pre (w) (hw : w ∈ wn LP n) : (f w).take n = w := by
    obtain ⟨-,-,r,t,h1,h2⟩ := hf w hw
    rw [length_eq_zero_iff.1 h2,nil_append] at h1
    rw [h1,← (mem_wn.1 hw).1]; exact take_left
  refine Finset.card_le_card_of_injOn f (fun w hw => ?_) fun w hw v hv e => ?_
  · have := hf w hw; exact mem_wn.2 ⟨this.1,this.2.1⟩
  · rw [← pre w hw,← pre v hv,e]

lemma pp_pos (n : ℕ) : 1 ≤ pp n := by
  refine le_trans ?_ (pp_mono (Nat.zero_le n))
  obtain ⟨p,hp,l⟩ := RP_all 0
  obtain rfl := length_eq_zero_iff.1 l
  exact Finset.card_pos.2 ⟨[],mem_wn.2 ⟨rfl,hp⟩⟩

/-- Lemma 4.3: p₊(4n) ≥ n·#V/6. -/
theorem lemma_four_three (hn : 1 ≤ n) (hj : 1 ≤ j) (V : Finset (List Bool))
    (hV : ∀ v ∈ V, v ∈ stops RP n ∧ v.length = j) : n*V.card ≤ 6*pp (4*n) := by
  classical
  have (q : List Bool × ℕ) : ∃ x, q ∈ V ×ˢ Finset.range n →
      x.length = 4*n ∧ 0 < BD x ∧ At x q.2 (Mk q.1) := by
    by_cases h : q ∈ V ×ˢ Finset.range n
    · obtain ⟨h1,h2⟩ := Finset.mem_product.1 h
      have h2 := Finset.mem_range.1 h2
      obtain ⟨h3,h4⟩ := mem_stops.1 (hV _ h1).1
      have := h4.bounds hn
      obtain ⟨x,hx⟩ := window (l := q.2) (N := 4*n) h3 (by omega)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨[],fun r => absurd r h⟩
  choose f hf using this
  have := Finset.card_le_mul_card_image_of_maps_to (s := V ×ˢ Finset.range n) (t := wn LP (4*n))
    (f := f) (fun q hq => mem_wn.2 ⟨(hf q hq).1,(hf q hq).2.1⟩) 6 fun x hx => ?_
  · rw [Finset.card_product,Finset.card_range,mul_comm] at this; exact this
  obtain ⟨y,oy⟩ := occ_of_BD (mem_wn.1 hx).2
  have gap (q : List Bool × ℕ) : ∃ g, q ∈ (V ×ˢ Finset.range n).filter (fun q => f q = x) →
      y+q.2 = left^[j] g ∧ y+q.2+(Mk q.1).length = right^[j] g := by
    by_cases h : q ∈ (V ×ˢ Finset.range n).filter fun q => f q = x
    · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 h
      have l := (hV _ (Finset.mem_product.1 h1).1).2
      have h3 := (hf q h1).2.2
      rw [h2] at h3
      obtain ⟨g,-,-,h4,h5⟩ := occ_gap q.1 _ (by rintro r; rw [r] at l; simp at l; omega) (oy.at h3)
      rw [l] at h4 h5
      exact ⟨g,fun _ => ⟨h4,h5⟩⟩
    · exact ⟨0,fun r => absurd r h⟩
  choose G hG using gap
  have big (q) (hq : q ∈ (V ×ˢ Finset.range n).filter fun q => f q = x) :
      n ≤ (Mk q.1).length ∧ q.2 < n ∧ Occ (Mk q.1) (y+q.2) := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hq
    have h3 := (hf q h1).2.2
    rw [h2] at h3
    obtain ⟨h4,h5⟩ := Finset.mem_product.1 h1
    exact ⟨((mem_stops.1 (hV _ h4).1).2.bounds hn).1,Finset.mem_range.1 h5,oy.at h3⟩
  have apart (q) (hq : q ∈ (V ×ˢ Finset.range n).filter fun q => f q = x)
      (r) (hr : r ∈ (V ×ˢ Finset.range n).filter fun q => f q = x) (e : G q%6 = G r%6) :
      ¬ G q < G r := by
    intro t
    have a := gap_apart (show G q+6 ≤ G r by omega) j
    rw [← (hG q hq).2,← (hG r hr).1] at a
    have := big q hq
    have := big r hr
    omega
  rw [← Finset.card_range 6]
  refine Finset.card_le_card_of_injOn (fun q => G q%6)
    (fun q _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))) ?_
  intro q hq r hr e
  have e : G q%6 = G r%6 := e
  have eq : G q = G r := by
    have := apart q hq r hr e
    have := apart r hr q hq e.symm
    omega
  have a := hG q hq
  have b := hG r hr
  rw [eq] at a
  have l : q.2 = r.2 := by omega
  have o1 := (big q hq).2.2
  have o2 := (big r hr).2.2
  unfold Occ at o1 o2
  rw [show y+q.2+(Mk q.1).length = y+r.2+(Mk r.1).length by omega,l,o2] at o1
  exact Prod.ext (Mk_inj _ _ o1.symm) l

/-- The depth of a stopped record is O(log 2n). -/
lemma depth_log : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ p, Stop n p →
    1 ≤ p.length ∧ (p.length : ℝ) ≤ C*Real.log (2*n) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l4 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  refine ⟨1/Real.log 2+1/Real.log (4/3),by positivity,fun n hn p hp => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  cases p with
  | nil => have := hp.1; simp [Y,Mk] at this; omega
  | cons e p =>
    refine ⟨by simp,?_⟩
    have a := hp.2 [e] p rfl (by simp)
    have b := (Y_pow p).1
    have a : (Y p : ℝ) < n+4 := by exact_mod_cast a
    have c : (4/3 : ℝ)^p.length ≤ 2*n := by linarith
    have d := Real.log_le_log (by positivity) c
    rw [Real.log_pow] at d
    have e1 : Real.log 2 ≤ Real.log (2*n) := Real.log_le_log (by norm_num) (by linarith)
    rw [length_cons,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
    have r1 : 1 ≤ Real.log (2*n)/Real.log 2 := (one_le_div l2).2 e1
    have r2 : (p.length : ℝ) ≤ Real.log (2*n)/Real.log (4/3) := (le_div_iff₀ l4).2 d
    push_cast; linarith

/-- The lower bound for p₊ at 4n. -/
lemma lower_four : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c*(n : ℝ)^(1+dK) ≤ pp (4*n)*Real.log (2*n) := by
  classical
  obtain ⟨c,c0,hc⟩ := count_stops dict_RP
  obtain ⟨C,C0,hC⟩ := depth_log
  rw [dK_plus] at hc
  refine ⟨c/(6*C),by positivity,fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set S := stops RP n
  set T := S.image length
  have hT : (T.card : ℝ) ≤ C*Real.log (2*n) := by
    have L0 : 0 ≤ C*Real.log (2*n) := mul_nonneg C0.le (Real.log_nonneg (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith))
    have sub : T ⊆ Finset.Icc 1 ⌊C*Real.log (2*n)⌋₊ := fun k hk => by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 hk
      have := hC n hn p (mem_stops.1 hp).2
      exact Finset.mem_Icc.2 ⟨this.1,Nat.le_floor this.2⟩
    have := Finset.card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at this
    exact (Nat.cast_le.2 this).trans (Nat.floor_le L0)
  have cnt : n*S.card ≤ T.card*(6*pp (4*n)) := by
    rw [Finset.card_eq_sum_card_image length S,Finset.mul_sum,← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 hk
    exact lemma_four_three hn (hC n hn p (mem_stops.1 hp).2).1 _ fun v hv => Finset.mem_filter.1 hv
  have cnt : (n : ℝ)*S.card ≤ T.card*(6*pp (4*n)) := by exact_mod_cast cnt
  have a := hc n hn
  rw [Real.rpow_add n0,Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc _ = n*(c*(n : ℝ)^dK) := by ring
    _ ≤ n*S.card := mul_le_mul_of_nonneg_left a n0.le
    _ ≤ T.card*(6*pp (4*n)) := cnt
    _ ≤ (C*Real.log (2*n))*(6*pp (4*n)) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by ring

/-- The lower bound of Theorem 1. -/
theorem lower_plus : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c*(n : ℝ)^(1+dK)/Real.log (2*n) ≤ pp n := by
  obtain ⟨c,c0,hc⟩ := lower_four
  have a0 : 0 ≤ 1+dK := by have := dK_bounds.1; linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have s0 : (0 : ℝ) < 7^(1+dK) := by positivity
  have f0 : (0 : ℝ) < 4^(1+dK) := by positivity
  refine ⟨min (c/7^(1+dK)) (Real.log 2/4^(1+dK)),by positivity,fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have L : Real.log 2 ≤ Real.log (2*n) := Real.log_le_log (by norm_num) (by linarith)
  have L0 := l2.trans_le L
  have P0 : (0 : ℝ) < (n : ℝ)^(1+dK) := by positivity
  rw [div_le_iff₀ L0]
  rcases lt_or_ge n 4 with q | q
  · have h1 : (n : ℝ)^(1+dK) ≤ 4^(1+dK) :=
      Real.rpow_le_rpow (by linarith) (by exact_mod_cast q.le) a0
    have h2 : (1 : ℝ) ≤ pp n := by exact_mod_cast pp_pos n
    calc _ ≤ Real.log 2/4^(1+dK)*(n : ℝ)^(1+dK) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) P0.le
      _ ≤ Real.log 2/4^(1+dK)*4^(1+dK) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1*Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul h2 L l2.le (by positivity)
  · set m := n/4
    have m1 : 1 ≤ m := by omega
    have m0 : (0 : ℝ) < m := by exact_mod_cast m1
    have h1 : (n : ℝ) ≤ 7*m := by exact_mod_cast (by omega : n ≤ 7*m)
    have h2 : (n : ℝ)^(1+dK) ≤ 7^(1+dK)*(m : ℝ)^(1+dK) := by
      rw [← Real.mul_rpow (by norm_num) m0.le]; exact Real.rpow_le_rpow (by linarith) h1 a0
    have h3 : (pp (4*m) : ℝ) ≤ pp n := by exact_mod_cast pp_mono (by omega)
    have h4 : Real.log (2*m) ≤ Real.log (2*n) := Real.log_le_log (by positivity) (by
      have : (m : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 4
      linarith)
    calc _ ≤ c/7^(1+dK)*(n : ℝ)^(1+dK) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) P0.le
      _ ≤ c/7^(1+dK)*(7^(1+dK)*(m : ℝ)^(1+dK)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = c*(m : ℝ)^(1+dK) := by field_simp
      _ ≤ pp (4*m)*Real.log (2*m) := hc m m1
      _ ≤ pp (4*m)*Real.log (2*n) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 L0.le

/-- The upper bound of Theorem 1. -/
theorem upper (hs : dK < s) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (pc n : ℝ) ≤ C*(n : ℝ)^(1+s) := by
  obtain ⟨C,C0,hC⟩ := short_le dict_RK hs
  have s0 : 0 ≤ s := dK_bounds.1.trans hs.le
  set A := 4*(C*5^s)
  have A0 : 0 < A := by positivity
  have key : ∀ n : ℕ, 1 ≤ n → (pc n : ℝ) ≤ pc 1+A*(n*(n : ℝ)^s) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => have : 0 ≤ A*(((1 : ℕ) : ℝ)*((1 : ℕ) : ℝ)^s) := by positivity
              linarith
    | succ n hn ih =>
      have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (pc (n+1) : ℝ) ≤ pc n+4*(short RK n).card := by exact_mod_cast right_special hn
      have h2 := hC n
      have h3 : ((n : ℝ)+4)^s ≤ 5^s*(n : ℝ)^s := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) s0
      have h4 : (n : ℝ)^s ≤ ((n+1 : ℕ) : ℝ)^s :=
        Real.rpow_le_rpow (by linarith) (by push_cast; linarith) s0
      have h5 := mul_le_mul_of_nonneg_left h3 C0.le
      have h6 : A*(((n+1 : ℕ) : ℝ)*(n : ℝ)^s) ≤ A*(((n+1 : ℕ) : ℝ)*((n+1 : ℕ) : ℝ)^s) := by gcongr
      have h7 : A*(((n+1 : ℕ) : ℝ)*(n : ℝ)^s) = A*(n*(n : ℝ)^s)+4*(C*(5^s*(n : ℝ)^s)) := by
        simp only [A]; push_cast; ring
      linarith
  refine ⟨pc 1+A,by positivity,fun n hn => (key n hn).trans ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ)^(1+s) := Real.one_le_rpow n1 (by linarith)
  have h2 : (pc 1 : ℝ) ≤ pc 1*(n : ℝ)^(1+s) := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  rw [Real.rpow_add (by linarith),Real.rpow_one] at h2 ⊢
  linarith

/-- A count between the two bounds has the exponent. -/
lemma exponent_limit {f : ℕ → ℝ} {a c : ℝ} (c0 : 0 < c)
    (lo : ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^a/Real.log (2*n) ≤ f n)
    (up : ∀ r > a, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C*(n : ℝ)^r) :
    Tendsto (fun n : ℕ => Real.log (f n)/Real.log n) atTop (𝓝 a) := by
  have L : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have z (t : ℝ) : Tendsto (fun n : ℕ => t/Real.log n) atTop (𝓝 0) := L.const_div_atTop t
  have ll : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp L
    refine this.congr fun n => ?_
    simp
  have pos (n : ℕ) (hn : 2 ≤ n) : 0 < f n := by
    have n1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine lt_of_lt_of_le ?_ (lo n (by omega))
    have := Real.log_pos (show (1 : ℝ) < 2*n by linarith)
    positivity
  refine tendsto_order.2 ⟨fun r hr => ?_,fun r hr => ?_⟩
  · have lim : Tendsto (fun n : ℕ => Real.log c/Real.log n+a-
        (Real.log 2/Real.log n+Real.log (Real.log n)/Real.log n)) atTop (𝓝 a) := by
      simpa using ((z (Real.log c)).add_const a).sub ((z (Real.log 2)).add ll)
    filter_upwards [lim.eventually (lt_mem_nhds hr),eventually_ge_atTop 2] with n h1 hn
    refine h1.trans_le ?_
    have n1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have L0 : 0 < Real.log n := Real.log_pos (by linarith)
    have L2 : 0 < Real.log (2*n) := Real.log_pos (by linarith)
    have b := Real.log_le_log (by positivity) (lo n (by omega))
    rw [Real.log_div (by positivity) L2.ne',Real.log_mul c0.ne' (by positivity),
      Real.log_rpow (by linarith)] at b
    have d : Real.log (2*n) ≤ 2*Real.log n := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have := Real.log_le_log (by norm_num) n1
      linarith
    have d := Real.log_le_log L2 d
    rw [Real.log_mul (by norm_num) L0.ne'] at d
    rw [le_div_iff₀ L0]
    have : (Real.log c/Real.log n+a-(Real.log 2/Real.log n+Real.log (Real.log n)/Real.log n))*
        Real.log n = Real.log c+a*Real.log n-(Real.log 2+Real.log (Real.log n)) := by field_simp
    linarith
  · obtain ⟨C,C0,hC⟩ := up ((a+r)/2) (by linarith)
    have lim : Tendsto (fun n : ℕ => Real.log C/Real.log n+(a+r)/2) atTop (𝓝 ((a+r)/2)) := by
      simpa using (z (Real.log C)).add_const ((a+r)/2)
    filter_upwards [lim.eventually (gt_mem_nhds (show (a+r)/2 < r by linarith)),
      eventually_ge_atTop 2] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    have n1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have L0 : 0 < Real.log n := Real.log_pos (by linarith)
    have b := Real.log_le_log (pos n hn) (hC n (by omega))
    rw [Real.log_mul C0.ne' (by positivity),Real.log_rpow (by linarith)] at b
    rw [div_le_iff₀ L0]
    have : (Real.log C/Real.log n+(a+r)/2)*Real.log n = Real.log C+(a+r)/2*Real.log n := by
      field_simp
    linarith

lemma wn_mono {A B : Set (List Bool)} (h : A ⊆ B) (n : ℕ) : (wn A n).card ≤ (wn B n).card :=
  Finset.card_le_card fun _ hw => mem_wn.2 ⟨(mem_wn.1 hw).1,h (mem_wn.1 hw).2⟩

/-- Theorem 1, the bounds. -/
theorem theorem_one_bounds : (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c*(n : ℝ)^(1+dK)/Real.log (2*n) ≤ pp n) ∧ (∀ n, pp n ≤ pc n) ∧
    ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (pc n : ℝ) ≤ C*(n : ℝ)^(1+dK+ε) :=
  ⟨lower_plus,wn_mono LP_sub,fun ε h => by
    obtain ⟨C,C0,hC⟩ := upper (show dK < dK+ε by linarith)
    exact ⟨C,C0,fun n hn => by rw [add_assoc]; exact hC n hn⟩⟩

/-- Theorem 1 for every set of words between L₊(K) and L(K). -/
theorem theorem_one {A : Set (List Bool)} (h1 : LP ⊆ A) (h2 : A ⊆ LK) :
    Tendsto (fun n : ℕ => Real.log (wn A n).card/Real.log n) atTop (𝓝 (1+dK)) := by
  obtain ⟨c,c0,hc⟩ := lower_plus
  refine exponent_limit (f := fun n => ((wn A n).card : ℝ)) c0
    (fun n hn => (hc n hn).trans (Nat.cast_le.2 (wn_mono h1 n))) fun r hr => ?_
  obtain ⟨C,C0,hC⟩ := upper (show dK < r-1 by linarith)
  refine ⟨C,C0,fun n hn => (Nat.cast_le.2 (wn_mono h2 n)).trans ?_⟩
  have := hC n hn
  rwa [show 1+(r-1) = r by ring] at this

/-- Theorem 1: the two limits, and d_K as the unique zero of f. -/
theorem theorem_one_limits : 0 ≤ dK ∧ dK ≤ dA ∧
    Tendsto (fun n : ℕ => Real.log (pc n)/Real.log n) atTop (𝓝 (1+dK)) ∧
    Tendsto (fun n : ℕ => Real.log (pp n)/Real.log n) atTop (𝓝 (1+dK)) ∧
    ∀ s : ℝ, 0 ≤ s → (Tendsto (fun k : ℕ => Real.log (Wt RK k s)/k) atTop (𝓝 0) ↔ s = dK) := by
  refine ⟨dK_bounds.1,dK_bounds.2,theorem_one LP_sub subset_rfl,theorem_one subset_rfl LP_sub,
    fun s s0 => ⟨fun h => ?_,?_⟩⟩
  · exact (unique_zero dict_RK).unique ⟨s0,tendsto_nhds_unique (lm_limit dict_RK s0) h⟩
      (ex_spec dict_RK)
  · rintro rfl
    have := lm_limit dict_RK s0
    rwa [show lm RK dK = 0 from (ex_spec dict_RK).2] at this

/-- The words that occur infinitely often. -/
def LI : Set (List Bool) := {w | ∀ m, ∃ a ≥ m, Occ w a}

lemma LP_LI : LP ⊆ LI := by
  classical
  intro w hw m
  by_contra! q
  have bd (L : ℕ) : (nu w L : ℝ) ≤ m := by
    obtain ⟨a,ha⟩ := nu_attained w L
    rw [← ha]
    have : ((Finset.range L).filter fun i => Occ w (a+i)) ⊆ Finset.range m := fun i hi => by
      have := (Finset.mem_filter.1 hi).2
      by_contra r
      exact q (a+i) (by have : m ≤ i := not_lt.1 fun h => r (Finset.mem_range.2 h); omega) this
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    refine Nat.cast_le.2 (le_trans (le_of_eq ?_) this)
    unfold ct; congr
  have : BD w ≤ 0 := le_of_tendsto_of_tendsto' (BD_tendsto w)
    (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)) fun L =>
      div_le_div_of_nonneg_right (bd L) (Nat.cast_nonneg L)
  exact absurd hw (not_lt.2 this)

/-- Theorem 1 for the words that occur infinitely often. -/
theorem theorem_one_often :
    Tendsto (fun n : ℕ => Real.log (wn LI n).card/Real.log n) atTop (𝓝 (1+dK)) :=
  theorem_one LP_LI fun _ h => (h 0).imp fun _ h => h.2

end Kol.CX
#print axioms Kol.CX.theorem_one_bounds
#print axioms Kol.CX.theorem_one
#print axioms Kol.CX.theorem_one_limits
#print axioms Kol.CX.theorem_one_often
