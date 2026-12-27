import ParityVanish
import KolakoskiCore.Squares

/-! parity-trimming, the trimming theorem. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Filter Finset
variable {i j m n p q x y w κ : ℕ}

/-- A long word has no period at most half its length plus the shift. -/
lemma no_period (ij : i < j) (l : 2*(j-i) ≤ m) (big : 1512 ≤ m)
    (e : seg i (i+m) = seg j (j+m)) : False := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt ij
  set D := d+1 with hD
  have s : ∀ y, i ≤ y → y < i+m → k y = k (y+D) := by
    intro y lo hi
    have := letters_eq e (i := y-i) (by omega)
    rwa [show i+(y-i) = y by omega,show i+d+1+(y-i) = y+D by omega] at this
  have many (c : ℕ) : ∀ y, i ≤ y → y+c*D < i+m+D → k y = k (y+c*D) := by
    induction c with
    | zero => intro y _ _; simp
    | succ c ih =>
      intro y lo hi
      rw [Nat.succ_mul] at hi ⊢
      rw [ih y lo (by omega),s (y+c*D) (by omega) (by omega),Nat.add_assoc]
  have sq (c : ℕ) (c0 : 28 ≤ c*D) (le : 2*(c*D) ≤ m+D) : False := by
    have h := SQ.square_length (a := i) (p := c*D) (by omega) (by
      rw [SQ.seg_eq_map,SQ.seg_eq_map]
      apply List.map_congr_left
      intro t ht
      have ht := List.mem_range.mp ht
      rw [many c (i+t) (by omega) (by omega)]
      congr 1; omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  by_cases h : 28 ≤ D
  · exact sq 1 (by omega) (by omega)
  · exact sq 28 (by omega) (by omega)

/-- One trim. Few exceptional parities of the shorter length force the actual parity. -/
theorem trim (h : Far 0 p q) (l : 3*κ ≤ q-p) (big : 1512+κ ≤ q-p)
    (e : EP (q-p-κ) ≤ κ) : Far 1 (p+κ) (q-κ) := by
  by_contra no
  unfold Far at no
  push Not at no
  obtain ⟨N,no⟩ := no
  set m := q-p-κ with hm
  let f : ℕ → List Bool := fun i => seg (p+i) (p+i+m)
  have inj : Set.InjOn f (range (κ+1) : Set ℕ) := by
    have go {i j : ℕ} (hj : j < κ+1) (ij : i < j) : f i ≠ f j := fun e =>
      no_period (show p+i < p+j by omega) (by omega) (by omega) e
    intro i hi j hj e
    have hi := mem_range.mp (mem_coe.mp hi)
    have hj := mem_range.mp (mem_coe.mp hj)
    rcases lt_trichotomy i j with g | g | g
    · exact (go hj g e).elim
    · exact g
    · exact (go hi g e.symm).elim
  have sub : (((range (κ+1)).image f : Finset (List Bool)) : Set (List Bool)) ⊆
      Exceptional m := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_coe.mp hw)
    have hi := mem_range.mp hi
    refine ⟨fun N => ?_,(p+i).bodd,⟨p+i,rfl,rfl⟩,?_⟩
    · obtain ⟨c,l,g⟩ := (h.sub (show p ≤ p+i by omega) (show p+i ≤ p+i+m by omega)
        (by omega)) N
      exact ⟨c,l,by simpa only [Nat.add_sub_cancel_left] using g.word⟩
    · apply (Set.finite_Iio N).subset
      rintro c ⟨w,b⟩
      by_contra l
      have l : N ≤ c := by simpa only [Set.mem_Iio,not_lt] using l
      have a : At 1 (p+i) (p+i+m) c :=
        ⟨by rw [Nat.add_sub_cancel_left]; exact w,phs_one.mpr b⟩
      exact no _ (by omega) (a.sub (show p+i ≤ p+κ by omega) (show p+κ ≤ q-κ by omega)
        (by omega))
  have := Set.ncard_le_ncard sub (exceptional_finite m)
  rw [Set.ncard_coe_finset,card_image_of_injOn inj,card_range] at this
  unfold EP at e
  omega

/-- The sum of each sufficiently long word lies between a and b times its length. -/
def Sums (a b : ℝ) := ∃ n₀ : ℕ, ∀ x n : ℕ, n₀ ≤ n →
  a*n ≤ (P (x+n) : ℝ)-P x ∧ (P (x+n) : ℝ)-P x ≤ b*n

lemma small {C α : ℝ} (hα : α < 1) : ∀ᶠ y : ℝ in atTop, C*y^α ≤ y/4 := by
  have h := (tendsto_rpow_neg_atTop (y := 1-α) (by linarith)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num)),
    eventually_gt_atTop 0] with y hy pos
  have e : y^α = y^(-(1-α))*y := by
    rw [← Real.rpow_add_one pos.ne']; congr 1; ring
  rw [e,← mul_assoc]
  nlinarith

lemma left_real (h : 1 ≤ x) : ((left x : ℕ) : ℝ) = P x-1 := by
  have := le_P x
  unfold ReturnGaps.left
  rw [Nat.cast_sub (by omega),Nat.cast_one]

lemma right_real : ((right x : ℕ) : ℝ) = P x+1 := by
  unfold ReturnGaps.right; push_cast; rfl

/-- State after t trims and pads around the untrimmed source pads X, Y. -/
structure Around (g ℓ : ℝ) (X Y p q : ℕ) : Prop where
  three : 3 ≤ p
  far : Far 0 p q
  lo : g ≤ (X : ℝ)-p
  hi : g ≤ (q : ℝ)-Y
  len : (q : ℝ)-p ≤ ℓ

/-- One trim followed by one pad. -/
lemma trim_pad {a b C α g ℓ : ℝ} {n₀ n₁ X Y : ℕ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hs : ∀ x n : ℕ, n₀ ≤ n → a*n ≤ (P (x+n) : ℝ)-P x ∧ (P (x+n) : ℝ)-P x ≤ b*n) (hb : 0 ≤ b)
    (hE : ∀ n ≥ n₁, (EP n : ℝ) ≤ C*(n : ℝ)^α)
    (XY : X ≤ Y) (g00 : 0 ≤ g) (s : Around g ℓ X Y p q) {κ : ℝ} (hκ : C*ℓ^α+2 ≤ κ)
    (g2 : 2*κ ≤ g) (g0 : (n₀ : ℝ) ≤ g-κ) (g1 : (n₁ : ℝ) ≤ g-κ) (gb : 1512 ≤ g-κ) :
    ∃ p' q', Around (a*(g-κ)) (b*ℓ+2) (left X) (right Y) p' q' := by
  have XY' : (X : ℝ) ≤ Y := by exact_mod_cast XY
  have pq' : (p : ℝ) ≤ q := by linarith [s.lo,s.hi]
  have pq : p ≤ q := by exact_mod_cast pq'
  let L := q-p
  have eL : (L : ℝ) = q-p := by simp only [L]; rw [Nat.cast_sub pq]
  let u := ⌈C*(L : ℝ)^α⌉₊+1
  have mono : C*(L : ℝ)^α ≤ C*ℓ^α :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by rw [eL]; exact s.len) hα) hC
  have u1 : (u : ℝ) ≤ κ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C*(L : ℝ)^α by positivity)
    simp only [u]; push_cast; linarith
  have u2 : C*(L : ℝ)^α ≤ u := by
    have := Nat.le_ceil (C*(L : ℝ)^α)
    simp only [u]; push_cast; linarith
  have l1 := s.lo
  have l2 := s.hi
  have f1 : p+u+n₀ ≤ X := by
    have : ((p+u+n₀ : ℕ) : ℝ) ≤ X := by push_cast; linarith
    exact_mod_cast this
  have f2 : Y+u+n₀ ≤ q := by
    have : ((Y+u+n₀ : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this
  have f3 : 3*u+p ≤ q := by
    have : ((3*u+p : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this
  have f4 : 1512+u+p ≤ q := by
    have : ((1512+u+p : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this
  have f5 : n₁+u+p ≤ q := by
    have : ((n₁+u+p : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this
  have few : EP (q-p-u) ≤ u := by
    have h := hE (q-p-u) (by omega)
    have : ((q-p-u : ℕ) : ℝ)^α ≤ (L : ℝ)^α :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show q-p-u ≤ L from Nat.sub_le _ _)) hα
    have : (EP (q-p-u) : ℝ) ≤ u := h.trans ((mul_le_mul_of_nonneg_left this hC).trans u2)
    exact_mod_cast this
  have t := trim s.far (by omega) (by omega) few
  have t3 := s.three
  refine ⟨left (p+u),right (q-u),?_,(far_pad (by omega) (by omega)).mpr t,?_,?_,?_⟩
  · have := left_grows (show 3 ≤ p+u by omega); omega
  · have h := (hs (p+u) (X-(p+u)) (by omega)).1
    rw [show p+u+(X-(p+u)) = X by omega,Nat.cast_sub (by omega)] at h
    rw [left_real (by omega),left_real (by omega)]
    have := mul_le_mul_of_nonneg_left (show g-κ ≤ (X : ℝ)-(p+u : ℕ) by push_cast; linarith) ha
    linarith
  · have h := (hs Y (q-u-Y) (by omega)).1
    rw [show Y+(q-u-Y) = q-u by omega,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at h
    rw [right_real,right_real]
    have := mul_le_mul_of_nonneg_left (show g-κ ≤ (q : ℝ)-u-Y by linarith) ha
    linarith
  · have h := (hs (p+u) (q-u-(p+u)) (by omega)).2
    rw [show p+u+(q-u-(p+u)) = q-u by omega,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at h
    rw [right_real,left_real (by omega)]
    have := mul_le_mul_of_nonneg_left (show (q : ℝ)-u-(p+u : ℕ) ≤ ℓ by
      have := s.len; push_cast; linarith [show (0 : ℝ) ≤ u by positivity]) hb
    linarith

lemma margin {a c J β y G q : ℝ} (hc : c*(a-β) = 2*a) (hJ : J*(a-1) = 4*a) (a0 : 0 ≤ a)
    (q0 : 0 ≤ q) : G*(y*a)+c*(q*β)+J ≤ a*(G*y+c*q+J-(q+2)) := by
  have e : a*(G*y+c*q+J-(q+2))-(G*(y*a)+c*(q*β)+J) = q*(c*(a-β)-a)+(J*(a-1)-2*a) := by ring
  rw [hc,hJ,show q*(2*a-a) = q*a by ring] at e
  have := mul_nonneg q0 a0
  linarith

set_option maxHeartbeats 800000 in
/-- Version 2 trimming theorem. The same starting cut works for all precisions. -/
theorem trimming {a b α : ℝ} (ha : 1 < a) (ab : a ≤ b) (hs : Sums a b) (hα : 0 ≤ α)
    (hlt : α < Real.log a/Real.log b)
    (hE : (fun n : ℕ => (EP n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)^α) (w : ℕ) :
    ∃ N, ∀ x ≥ N, Strong x (x+w) := by
  have hb : 1 < b := ha.trans_le ab
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have lb := Real.log_pos hb
  have α1 : α < 1 := hlt.trans_le ((div_le_one lb).mpr (Real.log_le_log a0 ab))
  obtain ⟨n₀,hs⟩ := hs
  obtain ⟨C,hC,hE⟩ := hE.exists_nonneg
  obtain ⟨n₁,hE⟩ := eventually_atTop.mp hE.bound
  have hE : ∀ n ≥ n₁, (EP n : ℝ) ≤ C*(n : ℝ)^α := fun n hn => by
    have := hE n hn
    rwa [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at this
  set β := b^α with hβ
  have β0 : 0 < β := by positivity
  have βa : β < a := by
    rw [hβ,Real.rpow_def_of_pos b0]
    calc Real.exp (Real.log b*α) < Real.exp (Real.log a) :=
          Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (lt_div_iff₀ lb).mp hlt)
      _ = a := Real.exp_log a0
  let D := 2/(b-1)
  have hD : D*(b-1) = 2 := div_mul_cancel₀ 2 (by linarith)
  have D0 : 0 < D := div_pos two_pos (by linarith)
  let J := 4*a/(a-1)
  have hJ : J*(a-1) = 4*a := div_mul_cancel₀ (4*a) (by linarith)
  have J4 : 4 ≤ J := by
    simp only [J]; rw [le_div_iff₀ (by linarith)]; linarith
  let G : ℝ := n₀+n₁+1512
  have G0 : 0 ≤ G := by positivity
  let c := 2*a/(a-β)
  have hc : c*(a-β) = 2*a := div_mul_cancel₀ (2*a) (by linarith)
  have c2 : 2 ≤ c := by
    simp only [c]; rw [le_div_iff₀ (by linarith)]; linarith
  have c0 : 0 ≤ c := by linarith
  have J0 : 0 ≤ J := by linarith
  have w0 : (0 : ℝ) ≤ w := by positivity
  obtain ⟨Y₀,hY⟩ := eventually_atTop.mp (small (C := c*C) α1)
  obtain ⟨g₀,hg⟩ := exists_nat_ge (max Y₀ (2*(((w : ℝ)+D)/4+G+J)))
  have g1 : Y₀ ≤ g₀ := (le_max_left _ _).trans hg
  have g2 : 2*(((w : ℝ)+D)/4+G+J) ≤ g₀ := (le_max_right _ _).trans hg
  have g₀0 : (0 : ℝ) ≤ g₀ := by positivity
  let B : ℝ := w+2*g₀+D
  have B0 : 0 < B := by positivity
  have hB : c*C*B^α ≤ B/4 := hY B (by simp only [B]; linarith)
  let Q := C*B^α
  have Q0 : 0 ≤ Q := by positivity
  have start : G+c*Q+J ≤ g₀ := by
    have : c*Q = c*C*B^α := by simp only [Q]; ring
    rw [this]; simp only [B] at hB ⊢; linarith
  obtain ⟨M,hM⟩ := starts (w+2*g₀)
  refine ⟨M+g₀+4,fun x hx => ?_⟩
  have x3 : 3 ≤ x := by omega
  have all (t : ℕ) : ∃ p q, Around (G*a^t+c*Q*β^t+J) (B*b^t-D)
      (left^[t] x) (right^[t] (x+w)) p q := by
    induction t with
    | zero =>
      refine ⟨x-g₀,x+w+g₀,by omega,?_,?_,?_,?_⟩
      · by_contra no
        have := hM (x-g₀) (x+w+g₀) (by omega) (by omega) no
        omega
      · rw [Nat.cast_sub (by omega)]
        simp only [pow_zero,mul_one,Function.iterate_zero,id]; linarith
      · simp only [pow_zero,mul_one,Function.iterate_zero,id]; push_cast; linarith
      · rw [Nat.cast_sub (by omega)]
        simp only [pow_zero,mul_one,B]; push_cast; linarith
    | succ t ih =>
      obtain ⟨p,q,s⟩ := ih
      have at1 : 1 ≤ a^t := one_le_pow₀ ha.le
      have βt : 0 < β^t := by positivity
      have gp : 0 ≤ G*a^t+c*Q*β^t+J := by positivity
      have pos : 0 ≤ B*b^t-D := by
        have : (left^[t] x : ℝ) ≤ right^[t] (x+w) := by
          exact_mod_cast pads_le (Nat.le_add_right x w) t
        have h1 := s.lo
        have h2 := s.hi
        have h3 := s.len
        linarith
      have pw : (B*b^t-D)^α ≤ B^α*β^t := by
        calc (B*b^t-D)^α ≤ (B*b^t)^α := Real.rpow_le_rpow pos (by linarith) hα
          _ = B^α*β^t := by
            rw [Real.mul_rpow B0.le (by positivity),hβ,← Real.rpow_natCast,← Real.rpow_mul b0.le,
              mul_comm (t : ℝ) α,Real.rpow_mul b0.le,Real.rpow_natCast]
      have hκ : C*(B*b^t-D)^α+2 ≤ Q*β^t+2 := by
        have := mul_le_mul_of_nonneg_left pw hC
        simp only [Q]; linarith
      have qq : 0 ≤ Q*β^t := by positivity
      have cq : 2*(Q*β^t) ≤ c*Q*β^t := by
        have := mul_le_mul_of_nonneg_right c2 qq
        linarith
      have ga : G ≤ G*a^t := le_mul_of_one_le_right G0 at1
      have n0 : (0 : ℝ) ≤ n₀ := by positivity
      have n1 : (0 : ℝ) ≤ n₁ := by positivity
      have hG : G = n₀+n₁+1512 := rfl
      obtain ⟨p',q',s'⟩ := trim_pad a0.le hC hα hs b0.le hE
        (pads_le (Nat.le_add_right x w) t) gp s hκ (by linarith) (by linarith) (by linarith)
        (by linarith)
      have marg : G*a^(t+1)+c*Q*β^(t+1)+J ≤ a*(G*a^t+c*Q*β^t+J-(Q*β^t+2)) := by
        calc _ = G*(a^t*a)+c*(Q*β^t*β)+J := by ring
          _ ≤ a*(G*a^t+c*(Q*β^t)+J-(Q*β^t+2)) := margin hc hJ a0.le qq
          _ = _ := by ring
      refine ⟨p',q',?_⟩
      simp only [Function.iterate_succ_apply']
      refine ⟨s'.three,s'.far,le_trans ?_ s'.lo,le_trans ?_ s'.hi,s'.len.trans ?_⟩
      · exact marg
      · exact marg
      · have e : b*(B*b^t-D)+2 = B*b^(t+1)-D-(D*(b-1)-2) := by ring
        rw [e,hD]; linarith
  apply (far_strong (Nat.le_add_right x w)).mp
  intro t
  obtain ⟨p,q,s⟩ := all t
  have pos : 0 ≤ G*a^t+c*Q*β^t+J := by positivity
  have l1 : p ≤ left^[t] x := by
    have := s.lo
    have : (p : ℝ) ≤ left^[t] x := by linarith
    exact_mod_cast this
  have l2 : right^[t] (x+w) ≤ q := by
    have := s.hi
    have : (right^[t] (x+w) : ℝ) ≤ q := by linarith
    exact_mod_cast this
  have := (full_far x3 (Nat.le_add_right x w) t 0).mp
    (s.far.sub l1 (pads_le (Nat.le_add_right x w) t) l2)
  rwa [Nat.zero_add] at this

#print axioms trim
#print axioms trimming
end Kol.Pairs
