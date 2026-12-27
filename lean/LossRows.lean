import LossGap
import RowCore

/-! minimal-losses, sections 2 and 3. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Filter Finset
variable {a b c x y z r q n m N t i j u v Y T : ℕ}

lemma not_far (ab : a ≤ b) (h : ¬ Strong a b) : ∃ T, ∀ t ≥ T, ¬ Far t a b := by
  rw [← far_strong ab] at h
  push Not at h
  obtain ⟨T,h⟩ := h
  exact ⟨T,fun t l g => h (g.weaken l)⟩

/-- Failure of recurrence gives a greatest supplied endpoint. -/
lemma greatest (no : ¬ TailRec) (h : Strong a (a+1)) :
    ∃ b > a, Strong a b ∧ ¬ Strong a (b+1) := by
  by_contra! g
  apply no
  apply suffix_tail (N := a)
  have all (d : ℕ) : Strong a (a+1+d) := by
    induction d with
    | zero => exact h
    | succ d ih => exact g (a+1+d) (by omega) ih
  intro b hb L
  obtain ⟨c,l,p⟩ := ((far_strong (show a ≤ a+1+b by omega)).mpr (all b) 0).sub le_rfl hb (by omega) L
  exact ⟨c,l,p.word⟩

lemma stretch (Y1 : 3 ≤ Y) (hx : left^[T] Y ≤ x) :
    ∃ t ≥ T, ∃ a ≥ Y, a < left Y ∧ left^[t] a ≤ x ∧ x < left^[t] (a+1) := by
  classical
  have ex : ∃ t, x < left^[t] Y := ⟨x+1,by have := grows Y1 (x+1); omega⟩
  let s := Nat.find ex
  have hs : x < left^[s] Y := Nat.find_spec ex
  have mono : Monotone fun t => left^[t] Y := monotone_nat_of_le_succ fun t => by
    rw [Function.iterate_succ_apply']
    have := left_grows (show 3 ≤ left^[t] Y by have := grows Y1 t; omega)
    omega
  have sT : T < s := by
    by_contra! l
    have := mono l
    simp only at this
    omega
  have low : left^[s-1] Y ≤ x := not_lt.mp (Nat.find_min ex (show s-1 < s by omega))
  have high : x < left^[s-1] (left Y) := by
    rw [← Function.iterate_succ_apply]
    rwa [show (s-1).succ = s by omega]
  have ex' : ∃ a, x < left^[s-1] a := ⟨_,high⟩
  let e := Nat.find ex'
  have he : x < left^[s-1] e := Nat.find_spec ex'
  have eY : Y < e := by
    by_contra! l
    have := lm.iterate (s-1) l
    omega
  have le : e ≤ left Y := Nat.find_min' ex' high
  exact ⟨s-1,by omega,e-1,by omega,by omega,
    not_lt.mp (Nat.find_min ex' (show e-1 < e by omega)),by
      rwa [Nat.sub_add_cancel (by omega)]⟩

lemma gap_growth (ha : 3 ≤ a) (t : ℕ) :
    ((4/3 : ℝ))^t ≤ ((right^[t] a+2-left^[t] a : ℕ) : ℝ) := by
  suffices (3*((4/3 : ℝ)^t-1)) ≤ ((right^[t] a-left^[t] a : ℕ) : ℝ) by
    have p : (1 : ℝ) ≤ (4/3)^t := one_le_pow₀ (by norm_num)
    have := pads_le (le_refl a) t
    rw [show right^[t] a+2-left^[t] a = right^[t] a-left^[t] a+2 by omega,Nat.cast_add]
    push_cast
    linarith
  induction t with
  | zero => simp
  | succ t ih =>
    have h := pads_le (le_refl a) t
    have g : right^[t] a-left^[t] a+(right^[t] a-left^[t] a)/3+2 ≤
        right^[t+1] a-left^[t+1] a := by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
      have s : ∀ d x, d+d/3 ≤ P (x+d)-P x := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro x
          by_cases s : d < 3
          · have := SQ.P_add_ge (Nat.le_add_right x d); omega
          have := ih (d-3) (by omega) (x+3)
          have := SQ.P_add3 x
          have := P_mono (show x+3 ≤ x+3+(d-3) by omega)
          rw [show x+3+(d-3) = x+d by omega] at *
          omega
      have := s d (left^[t] a)
      have := P_mono h
      have := le_P (left^[t] a)
      have := grows ha t
      show _ ≤ (P (right^[t] a)+1)-(P (left^[t] a)-1)
      rw [e] at *
      omega
    have g' : 4*(right^[t] a-left^[t] a)+3 ≤ 3*(right^[t+1] a-left^[t+1] a) := by omega
    have g'' : (4 : ℝ)*((right^[t] a-left^[t] a : ℕ) : ℝ)+3 ≤
      3*((right^[t+1] a-left^[t+1] a : ℕ) : ℝ) := by exact_mod_cast g'
    rw [pow_succ]
    linarith

/-- The recurrent endpoint is constant on each cell. -/
theorem recurrent_cell (ha : 3 ≤ a) (ab : a ≤ b) (h : Strong a b) (no : ¬ Far t a (b+1))
    (lo : left^[t] a ≤ x) (hi : x < left^[t] (a+1)) (xz : x ≤ z) :
    Far 0 x z ↔ z ≤ right^[t] b := by
  constructor
  · intro g
    by_contra! l
    apply no
    have := (interior_far ha (show a < b+1 by omega) t 0)
    rw [Nat.zero_add] at this
    apply this.mp
    unfold X Z
    rw [Nat.add_sub_cancel]
    exact g.sub (by omega) (by have := X_lt_Z ha (show a < b+1 by omega) t
                               unfold X Z at this; rw [Nat.add_sub_cancel] at this; omega) l
  · intro l
    exact ((full_far ha ab t 0).mpr (by
      rw [Nat.zero_add]; exact (far_strong ab).mpr h t)).sub lo xz l

/-- Section 2. Joint supply at late single sites gives a logarithmic upper bound. -/
theorem upper_log (h : ∃ Y, ∀ x ≥ Y, Strong x (x+1)) :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → (M n : ℝ) ≤ C*Real.log n := by
  classical
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ln {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have const {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 2 ≤ n) : C ≤ C/Real.log 2*Real.log n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ l2]
    exact mul_le_mul_of_nonneg_left (ln hn) hC
  by_cases rec : TailRec
  · refine ⟨1/Real.log 2,fun n hn => ?_⟩
    exact (show (M n : ℝ) ≤ 1 by exact_mod_cast at_most_one rec n).trans (const zero_le_one hn)
  obtain ⟨Y',hY⟩ := h
  let Y := Y'+3
  have Y3 : 3 ≤ Y := by unfold Y; omega
  have ex (a : ℕ) : ∃ b T, Y ≤ a → a < b ∧ Strong a b ∧ ∀ t ≥ T, ¬ Far t a (b+1) := by
    by_cases ha : Y ≤ a
    · obtain ⟨b,ab,s,no⟩ := greatest rec (hY a (by unfold Y at ha; omega))
      obtain ⟨T,g⟩ := not_far (by omega) no
      exact ⟨b,T,fun _ => ⟨ab,s,g⟩⟩
    · exact ⟨0,0,fun g => (ha g).elim⟩
  choose b T bT using ex
  let R := ∑ a ∈ range (left Y), T a
  have RT {a : ℕ} (l : a < left Y) : T a ≤ R :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr l)
  let A := left^[R] Y
  let W := left Y
  have q0 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have main (n : ℕ) (hn : 2 ≤ n) :
      M n ≤ A+(⌊Real.log n/Real.log (4/3)⌋₊+1)*W := by
    let K := ⌊Real.log n/Real.log (4/3)⌋₊
    let S : Finset ℕ := range A ∪
      (range (K+1) ×ˢ range W).image fun p => left^[p.1] (p.2+1)-1
    have sub : Prod.fst '' Losses n ⊆ (S : Set ℕ) := by
      rintro _ ⟨⟨x,y⟩,⟨p,len⟩,rfl⟩
      simp only at p len ⊢
      by_cases xA : x < A
      · exact mem_coe.mpr (mem_union_left _ (mem_range.mpr xA))
      obtain ⟨t,tR,a,aY,aW,lo,hi⟩ := stretch Y3 (not_lt.mp xA)
      obtain ⟨ab,s,no⟩ := bT a aY
      have a3 : 3 ≤ a := by omega
      have no := no t ((RT aW).trans tR)
      have xy := p.lt
      have e1 := (recurrent_cell a3 ab.le s no lo hi (z := y-1) (by omega)).mp p.last
      have e2 := mt (recurrent_cell a3 ab.le s no lo hi xy.le).mpr p.finite
      have last : x+1 = left^[t] (a+1) := by
        by_contra ne
        exact e2 ((recurrent_cell a3 ab.le s no (x := x+1) (by omega) (by omega) xy).mp p.first)
      have rm : right^[t] (a+1) ≤ right^[t] (b a) := by
        have rmono : Monotone right := fun _ _ l => Nat.add_le_add_right (P_mono l) 1
        exact rmono.iterate t ab
      have g := gap_growth (show 3 ≤ a+1 by omega) t
      have g' : ((4/3 : ℝ))^t ≤ n := g.trans (by exact_mod_cast (by omega))
      have tK : t ≤ K := by
        apply Nat.le_floor
        rw [le_div_iff₀ q0,← Real.log_pow]
        exact Real.log_le_log (by positivity) g'
      apply mem_coe.mpr
      apply mem_union_right
      exact mem_image.mpr ⟨(t,a),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr aW⟩,by
        show left^[t] (a+1)-1 = x
        omega⟩
    have inj : Set.InjOn Prod.fst (Losses n) := by
      rintro ⟨x,y⟩ ⟨p,_⟩ ⟨u,v⟩ ⟨q,_⟩ e
      simp only at e p q
      subst e
      rw [p.unique q]
    calc M n = (Prod.fst '' Losses n).ncard := inj.ncard_image.symm
      _ ≤ (S : Set ℕ).ncard := Set.ncard_le_ncard sub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ _ := (card_union_le _ _).trans (by
        rw [card_range]
        apply Nat.add_le_add_left
        apply card_image_le.trans
        rw [card_product,card_range,card_range])
  refine ⟨(A+W : ℕ)/Real.log 2+W/Real.log (4/3),fun n hn => ?_⟩
  have a : (M n : ℝ) ≤ A+((⌊Real.log n/Real.log (4/3)⌋₊ : ℝ)+1)*W := by
    exact_mod_cast main n hn
  have f := Nat.floor_le (div_nonneg (Real.log_natCast_nonneg n) q0.le)
  have g := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α := ℝ) W)
  have c := const (Nat.cast_nonneg (α := ℝ) (A+W)) hn
  rw [Nat.cast_add] at c
  have e : (W : ℝ)/Real.log (4/3)*Real.log n = Real.log n/Real.log (4/3)*W := by ring
  rw [add_mul,e,Nat.cast_add]
  linarith

/-- The upper bound makes the lower limit finite. -/
theorem upper_finite (h : ∃ Y, ∀ x ≥ Y, Strong x (x+1)) : lossLimit ≠ ⊤ := by
  obtain ⟨C,g⟩ := upper_log h
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
  have e : liminf (fun _ : ℕ => ENNReal.ofReal C) atTop = ENNReal.ofReal C :=
    tendsto_const_nhds.liminf_eq
  rw [← e]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))]
  exact g n hn

/-! Section 3. -/

def NoStrong (a b : ℕ) := ¬ Strong a b

/-- Failures in a row charge distinct placements at every later age. -/
theorem charges (hi : 1 ≤ i) {f g : ℕ → ℕ}
    (h : Spaced NoStrong (Kol.u i) (Kol.u (i+1)) m f g) :
    ∃ D ≥ 1, ∀ N, m*N ≤ M (D*2^N) := by
  classical
  have three (q) (hq : q < m) : 3 ≤ f q := by have := h.lo q hq; have := row_two hi; omega
  have ex (q : ℕ) : ∃ T, q < m → ∀ t ≥ T, ¬ Far t (f q) (g q) := by
    by_cases hq : q < m
    · obtain ⟨T,p⟩ := not_far (h.lt q hq).le (h.bad q hq)
      exact ⟨T,fun _ => p⟩
    · exact ⟨0,fun p => (hq p).elim⟩
  choose T hT using ex
  let R := ∑ q ∈ range m, T q
  let E := 1+∑ q ∈ range m, (g q-f q+2)
  have RT {q} (hq : q < m) : T q ≤ R :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hq)
  have ED {q} (hq : q < m) : g q-f q+2 ≤ E := by
    have := single_le_sum (f := fun q => g q-f q+2) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hq)
    unfold E; omega
  refine ⟨E*2^R,Nat.mul_pos (by unfold E; omega) (Nat.two_pow_pos R),fun N => ?_⟩
  have := disjoint_losses (n := E*2^R*2^N) (range m ×ˢ range N)
    (fun p => left^[R+p.2] (f p.1)) (fun p => right^[R+p.2] (g p.1))
    (fun p hp => by
      have hq := mem_range.mp (mem_product.mp hp).1
      have := width_ge (three _ hq) (h.lt _ hq) (R+p.2)
      unfold width at this
      omega)
    (fun p hp => by
      have hq := mem_range.mp (mem_product.mp hp).1
      rw [full_far (three _ hq) (h.lt _ hq).le,Nat.zero_add]
      exact hT _ hq _ (by have := RT hq; omega))
    (fun p hp => by
      have hq := mem_range.mp (mem_product.mp hp).1
      have hv := mem_range.mp (mem_product.mp hp).2
      have a := width_le (three _ hq) (h.lt _ hq) (R+p.2)
      have b : (g p.1-f p.1+2)*2^(R+p.2) ≤ E*2^(R+N) :=
        Nat.mul_le_mul (ED hq) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mul_assoc,← pow_add]
      unfold width at a
      omega)
    (fun p hp q hq ne => by
      have a := mem_range.mp (mem_product.mp hp).1
      have b := mem_range.mp (mem_product.mp hq).1
      exact h.disjoint a b (by
        rintro ⟨e,l⟩
        exact ne (Prod.ext e (by omega))))
  rwa [card_product,card_range,card_range] at this

/-- The row bound, in every row. -/
theorem row_strong {L : NNReal} (hL : lossLimit = L) (i : ℕ) {S : Finset (ℕ × ℕ)}
    (s : Family NoStrong (Kol.u i) (Kol.u (i+1)) S) :
    S.card ≤ ⌊12+7*(L : ℝ)*Real.log 2⌋₊ := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L0 : (0 : ℝ) ≤ L := L.2
  apply Nat.le_floor
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : (S.card : ℝ) ≤ 12 := by exact_mod_cast first_row s
    have : 0 ≤ 7*(L : ℝ)*Real.log 2 := by positivity
    linarith
  obtain ⟨m,f,g,le,sp⟩ := s.spaced
  obtain ⟨D,hD,c⟩ := charges hi sp
  have b := limit_lower (B := 2) le_rfl hD c
  rw [hL,ENNReal.ofReal_le_coe] at b
  rw [Nat.cast_ofNat,div_le_iff₀ l2] at b
  have : (S.card : ℝ) ≤ 7*m+12 := by exact_mod_cast le
  linarith

/-- Every row contains a strongly supplied block of the stated proportion. -/
theorem row_block {L : NNReal} (hL : lossLimit = L) (i : ℕ) :
    let B := ⌊12+7*(L : ℝ)*Real.log 2⌋₊
    let s := (Kol.u (i+1)-Kol.u i)/(B+1)
    0 < s → ∃ x, Kol.u i ≤ x ∧ x+s ≤ Kol.u (i+1) ∧ Strong x (x+s) := by
  classical
  intro B s pos
  by_contra! no
  let f (j : ℕ) := (Kol.u i+j*s,Kol.u i+j*s+s)
  have inj : Function.Injective f := fun a b e => by
    have := (Prod.mk.inj e).1
    exact Nat.eq_of_mul_eq_mul_right pos (by omega)
  have cap : (B+1)*s ≤ Kol.u (i+1)-Kol.u i := Nat.mul_div_le _ _
  have fit {j : ℕ} (hj : j < B+1) : Kol.u i+j*s+s ≤ Kol.u (i+1) := by
    have : (j+1)*s ≤ (B+1)*s := Nat.mul_le_mul_right s hj
    rw [Nat.succ_mul] at this
    have := row_mono (Nat.le_succ i)
    omega
  have fam : Family NoStrong (Kol.u i) (Kol.u (i+1)) ((range (B+1)).image f) := by
    constructor
    · intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      show Kol.u i+j*s < Kol.u i+j*s+s
      omega
    · intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact Nat.le_add_right _ _
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact fit (mem_range.mp hj)
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact no _ (Nat.le_add_right _ _) (fit (mem_range.mp hj))
    · intro p hp q hq ne
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      obtain ⟨l,_,rfl⟩ := mem_image.mp hq
      have mul {j l : ℕ} (h : j < l) : j*s+s ≤ l*s := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right s h
      show Kol.u i+j*s+s ≤ Kol.u i+l*s ∨ Kol.u i+l*s+s ≤ Kol.u i+j*s
      rcases Nat.lt_or_gt_of_ne (fun e : j = l => ne (by rw [e])) with h | h
      · have := mul h; omega
      · have := mul h; omega
  have := row_strong hL i fam
  rw [card_image_of_injective _ inj,card_range] at this
  exact Nat.not_succ_le_self _ this

/-- Strongly supplied blocks of every length, arbitrarily late. -/
theorem long_blocks {L : NNReal} (hL : lossLimit = L) (n N : ℕ) (hn : 0 < n) :
    ∃ x ≥ N, Strong x (x+n) := by
  let B := ⌊12+7*(L : ℝ)*Real.log 2⌋₊
  let i := 3*(n*(B+1))+N
  have a := row_length i
  have b : n ≤ (Kol.u (i+1)-Kol.u i)/(B+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    apply le_trans _ a
    rw [Nat.le_div_iff_mul_le (by omega)]
    unfold i; omega
  obtain ⟨x,lo,_,s⟩ := row_block hL i (hn.trans_le b)
  exact ⟨x,by have := u_ge i; unfold i at *; omega,
    s.sub le_rfl (by omega) (Nat.add_le_add_left b x)⟩

#print axioms upper_log
#print axioms upper_finite
#print axioms row_strong
#print axioms row_block
#print axioms long_blocks
end Kol.Pairs
