import InteriorTest

/-! minimal-losses, section 1. Placements of minimal losses and the zero case. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Filter
variable {a b c x y z r q n m N t i j u v : ℕ}

/-- A nonempty placement whose word occurs finitely often, with both one-letter deletions
recurrent. -/
structure Loss (x y : ℕ) : Prop where
  lt : x < y
  finite : ¬ Far 0 x y
  first : Far 0 (x+1) y
  last : Far 0 x (y-1)

def Losses (n : ℕ) : Set (ℕ × ℕ) := {p | Loss p.1 p.2 ∧ p.2-p.1 ≤ n}
/-- M(n), the number of placements of minimal losses of length at most n. -/
noncomputable def M (n : ℕ) := (Losses n).ncard

lemma far_self (x : ℕ) : Far 0 x x := fun M =>
  ⟨M,le_rfl,by simp [seg_self],rfl⟩

lemma far_word (h : At 0 a b c) : Far 0 a b ↔ Far 0 c (c+(b-a)) := by
  constructor
  · intro g N
    obtain ⟨d,l,p⟩ := g N
    exact ⟨d,l,⟨by rw [show c+(b-a)-c = b-a by omega,p.word,h.word],rfl⟩⟩
  · intro g N
    obtain ⟨d,l,p⟩ := g N
    exact ⟨d,l,h.trans p⟩

lemma has_loss (xy : x < y) (h : ¬ Far 0 x y) : ∃ u v, x ≤ u ∧ v ≤ y ∧ Loss u v := by
  induction e : y-x using Nat.strong_induction_on generalizing x y with
  | ind s ih =>
    by_cases f : Far 0 (x+1) y
    · by_cases g : Far 0 x (y-1)
      · exact ⟨x,y,le_rfl,le_rfl,xy,h,f,g⟩
      have : x < y-1 := by
        by_contra! l
        exact g (by rw [show y-1 = x by omega]; exact far_self x)
      obtain ⟨u,v,a,b,p⟩ := ih (y-1-x) (by omega) this g rfl
      exact ⟨u,v,a,by omega,p⟩
    have : x+1 < y := by
      by_contra! l
      exact f (by rw [show y = x+1 by omega]; exact far_self _)
    obtain ⟨u,v,a,b,p⟩ := ih (y-(x+1)) (by omega) this f rfl
    exact ⟨u,v,by omega,b,p⟩

/-- At most one minimal loss starts at a given cut. -/
lemma Loss.unique (h : Loss x y) (g : Loss x z) : y = z := by
  have go {y z : ℕ} (h : Loss x y) (g : Loss x z) (l : y < z) : False :=
    h.finite (g.last.sub le_rfl h.lt.le (by omega))
  rcases lt_trichotomy y z with l | l | l
  · exact (go h g l).elim
  · exact l
  · exact (go g h l).elim

/-- For each length, all finite occurrences start before a common bound. -/
lemma starts (n : ℕ) : ∃ B, ∀ x y, y-x ≤ n → x ≤ y → ¬ Far 0 x y → x ≤ B := by
  classical
  let S : Set (List Bool) := {w | w.length ≤ n}
  have fin : S.Finite := List.finite_length_le Bool n
  have g (w : List Bool) : ∃ N, (∃ L, ∀ c ≥ L, seg c (c+w.length) ≠ w) →
      ∀ c, seg c (c+w.length) = w → c ≤ N := by
    by_cases h : ∃ L, ∀ c ≥ L, seg c (c+w.length) ≠ w
    · obtain ⟨L,h⟩ := h
      exact ⟨L,fun _ c e => by by_contra! l; exact h c l.le e⟩
    · exact ⟨0,fun p => (h p).elim⟩
  choose f hf using g
  obtain ⟨B,hB⟩ := (fin.image f).bddAbove
  refine ⟨B,fun x y l xy h => ?_⟩
  have len : (seg x y).length = y-x := length_seg _ _
  have := hf (seg x y) (by
    unfold Far at h
    push Not at h
    obtain ⟨L,h⟩ := h
    exact ⟨L,fun c hc e => h c hc ⟨by rwa [len] at e,rfl⟩⟩) x (by
      rw [len,Nat.add_sub_of_le xy])
  exact this.trans (hB ⟨_,by show (seg x y).length ≤ n; omega,rfl⟩)

/-- The counts are finite. -/
theorem losses_finite (n : ℕ) : (Losses n).Finite := by
  obtain ⟨B,h⟩ := starts n
  apply ((Set.finite_Iic B).prod (Set.finite_Iic (B+n))).subset
  rintro ⟨x,y⟩ ⟨p,l⟩
  have := h x y l p.lt.le p.finite
  exact ⟨this,by simp only [Set.mem_Iic] at *; omega⟩

lemma M_mono : Monotone M := fun _ _ l =>
  Set.ncard_le_ncard (fun _ p => ⟨p.1,p.2.trans l⟩) (losses_finite _)

lemma count_M (S : Finset (ℕ × ℕ)) (h : ∀ p ∈ S, Loss p.1 p.2 ∧ p.2-p.1 ≤ n) :
    S.card ≤ M n := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard h (losses_finite n)

/-- Disjoint finite intervals of bounded length give distinct minimal losses. -/
lemma disjoint_losses {ι : Type*} (S : Finset ι) (f g : ι → ℕ)
    (lt : ∀ s ∈ S, f s < g s) (bad : ∀ s ∈ S, ¬ Far 0 (f s) (g s))
    (len : ∀ s ∈ S, g s-f s ≤ n)
    (apart : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → g s ≤ f t ∨ g t ≤ f s) : S.card ≤ M n := by
  classical
  have ex (s : ι) : ∃ p : ℕ × ℕ, s ∈ S → f s ≤ p.1 ∧ p.2 ≤ g s ∧ Loss p.1 p.2 := by
    by_cases h : s ∈ S
    · obtain ⟨u,v,a,b,p⟩ := has_loss (lt s h) (bad s h)
      exact ⟨(u,v),fun _ => ⟨a,b,p⟩⟩
    · exact ⟨(0,0),fun g => (h g).elim⟩
  choose p hp using ex
  have inj : Set.InjOn p (S : Set ι) := by
    intro s hs t ht e
    by_contra ne
    have a := hp s hs
    have b := hp t ht
    have := a.2.2.lt
    rw [← e] at b
    have := apart s hs t ht ne
    omega
  rw [← Finset.card_image_of_injOn inj]
  apply count_M
  intro w hw
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
  have a := hp s hs
  have := len s hs
  exact ⟨a.2.2,by omega⟩

lemma tail_far (h : TailRec) (hx : 2 ≤ x) (xy : x ≤ y) : Far 0 x y := by
  intro N
  obtain ⟨u,v,l,uv,e⟩ := h x y hx xy N
  have len := congrArg List.length e
  rw [length_seg,length_seg] at len
  exact ⟨u,l,by rw [← e]; congr 1; omega,rfl⟩

/-- Recurrence leaves at most one minimal loss. -/
theorem at_most_one (h : TailRec) (n : ℕ) : M n ≤ 1 := by
  have none {y : ℕ} (p : Loss 0 y) : False := by
    apply p.finite
    have lt := p.lt
    by_cases s : y ≤ 2
    · have w : At 0 0 2 4 := ⟨by decide,rfl⟩
      have f : Far 0 0 2 := (far_word w).mpr (tail_far h (by omega) (by omega))
      exact f.sub le_rfl (by omega) s
    intro N
    obtain ⟨c,l,q⟩ := p.first (N+1)
    have a := q.letter (x := 1) le_rfl (by omega)
    have b := q.letter (x := 2) (by omega) (by omega)
    have d := triple_start (x := c) (by
      rw [show c+1 = c+(2-1) by omega,b]
      rw [Nat.sub_self,Nat.add_zero] at a
      rw [a]; decide) (by omega)
    rw [Nat.sub_self,Nat.add_zero] at a
    rw [a] at d
    exact ⟨c-1,by omega,q.left le_rfl (by omega) (by omega) (by rw [d]; decide)⟩
  apply (Set.ncard_le_one (losses_finite n)).mpr
  rintro ⟨x,y⟩ ⟨p,_⟩ ⟨u,v⟩ ⟨q,_⟩
  have one {x y : ℕ} (p : Loss x y) : x = 1 := by
    by_contra ne
    rcases Nat.lt_or_ge x 2 with l | l
    · have : x = 0 := by omega
      subst this
      exact none p
    · exact p.finite (tail_far h l p.lt.le)
  have a := one p
  have b := one q
  simp only at a b p q
  subst a; subst b
  rw [p.unique q]

/-- Without recurrence, the intervals [x,8x+7] are eventually nonrecurrent. -/
lemma long_losses (h : ¬ TailRec) : ∃ x₀ ≥ 3, ∀ x ≥ x₀, ¬ Far 0 x (8*x+7) := by
  rw [← tail_iff] at h
  unfold Suffix at h
  push Not at h
  obtain ⟨b,hb,L,no⟩ := h
  refine ⟨b+3,by omega,fun x hx f => ?_⟩
  obtain ⟨y,hy,p⟩ := f (L+x)
  have e := past (s := 3) (d := x-2) (y := y) le_rfl (by omega) (by
    have := p.word
    rw [show 8*x+7-x = 7*(x+1) by omega] at this
    rw [show 3+(x-2) = x+1 by omega,this]
    congr 1; omega)
  rw [show 3+(x-2) = x+1 by omega] at e
  have w : At 0 2 (8*x+7) (y-(x-2)) :=
    ⟨by rw [show y-(x-2)+(8*x+7-2) = y+7*(x+1) by omega,e]; congr 1; omega,rfl⟩
  have g := (w.sub le_rfl hb (by omega : b ≤ 8*x+7)).word
  rw [Nat.sub_self,Nat.add_zero] at g
  exact no _ (by omega) g

/-- The explicit lower count. -/
theorem growth (h : ¬ TailRec) : ∃ D ≥ 1, ∀ N, N ≤ M (D*8^N) := by
  obtain ⟨x,hx,no⟩ := long_losses h
  let f (j : ℕ) := (x+1)*8^j-1
  have pos (j : ℕ) : 1 ≤ 8^j := Nat.one_le_pow _ _ (by omega)
  have ge (j : ℕ) : x+1 ≤ (x+1)*8^j := Nat.le_mul_of_pos_right _ (pos j)
  have next (j : ℕ) : 8*f j+7 = f (j+1) := by
    have := ge j
    unfold f; rw [pow_succ,← Nat.mul_assoc]; omega
  have mono : Monotone f := monotone_nat_of_le_succ fun j => by have := next j; omega
  refine ⟨8*(x+1),by omega,fun N => ?_⟩
  have := disjoint_losses (n := 8*(x+1)*8^N) (Finset.range N) f (fun j => f (j+1))
    (fun j _ => by have := next j; omega)
    (fun j _ => by
      rw [← next]
      exact no _ (by have := ge j; unfold f; omega))
    (fun j hj => by
      have a := mono (show j+1 ≤ N by have := Finset.mem_range.mp hj; omega)
      have : f N ≤ (x+1)*8^N := Nat.sub_le _ _
      have : 8*(x+1)*8^N = 8*((x+1)*8^N) := by ring
      omega)
    (fun s _ t _ ne => by
      rcases Nat.lt_or_gt_of_ne ne with l | l
      · exact Or.inl (mono l)
      · exact Or.inr (mono l))
  rwa [Finset.card_range] at this

/-- The lower limit of M(n)/log n, using natural logarithms. -/
noncomputable def lossLimit : ENNReal :=
  liminf (fun n : ℕ => ENNReal.ofReal ((M n : ℝ)/Real.log n)) atTop

lemma log_lower {B D : ℕ} (hB : 2 ≤ B) (hD : 1 ≤ D) (h : ∀ N, m*N ≤ M (D*B^N)) :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 1 → (m : ℝ)*(Real.log n/Real.log B)-C ≤ M n := by
  have lB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have lD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  refine ⟨m*(Real.log D/Real.log B+1),fun n hn => ?_⟩
  rcases Nat.lt_or_ge n D with l | l
  · have : Real.log n ≤ Real.log D :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast l.le)
    have : Real.log n/Real.log B ≤ Real.log D/Real.log B :=
      div_le_div_of_nonneg_right this lB.le
    have : (m : ℝ)*(Real.log n/Real.log B) ≤ m*(Real.log D/Real.log B+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    have : (0 : ℝ) ≤ M n := Nat.cast_nonneg _
    linarith
  let N := Nat.log B (n/D)
  have pos : n/D ≠ 0 := (Nat.div_pos l hD).ne'
  have a : D*B^N ≤ n := (Nat.mul_le_mul_left D (Nat.pow_log_le_self B pos)).trans
    (Nat.mul_div_le n D)
  have b : n < D*B^(N+1) := by
    have := Nat.lt_pow_succ_log_self (show 1 < B by omega) (n/D)
    exact (Nat.div_lt_iff_lt_mul hD).mp this |>.trans_eq (Nat.mul_comm _ _)
  have c : Real.log n ≤ Real.log D+(N+1)*Real.log B := by
    have b' : (n : ℝ) ≤ D*(B : ℝ)^(N+1) := by exact_mod_cast b.le
    have := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) b'
    rwa [Real.log_mul (by exact_mod_cast (show D ≠ 0 by omega))
      (pow_ne_zero _ (by exact_mod_cast (show B ≠ 0 by omega))),Real.log_pow,
      Nat.cast_add,Nat.cast_one] at this
  have d : Real.log n/Real.log B ≤ Real.log D/Real.log B+1+N := by
    rw [div_le_iff₀ lB]
    have : Real.log D/Real.log B*Real.log B = Real.log D := div_mul_cancel₀ _ lB.ne'
    linarith
  have e : (m : ℝ)*N ≤ M n := by exact_mod_cast (h N).trans (M_mono a)
  have := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) m)
  linarith

/-- Geometric accumulation bounds the lower limit. -/
theorem limit_lower {B D : ℕ} (hB : 2 ≤ B) (hD : 1 ≤ D) (h : ∀ N, m*N ≤ M (D*B^N)) :
    ENNReal.ofReal (m/Real.log B) ≤ lossLimit := by
  obtain ⟨C,g⟩ := log_lower hB hD h
  have lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal (m/Real.log B-C/Real.log n)) atTop
      (nhds (ENNReal.ofReal (m/Real.log B))) := by
    apply ENNReal.tendsto_ofReal
    simpa using tendsto_const_nhds.sub (lg.const_div_atTop C)
  rw [← lim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply ENNReal.ofReal_le_ofReal
  have pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [le_div_iff₀ pos]
  have := g n (by omega)
  have e : (m/Real.log B-C/Real.log n)*Real.log n = m*(Real.log n/Real.log B)-C := by
    field_simp
  rwa [e]

/-- The logarithmic lower bound without recurrence, with its bounded error. -/
theorem loss_log (h : ¬ TailRec) :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 1 → Real.log n/Real.log 8-C ≤ M n := by
  obtain ⟨D,hD,g⟩ := growth h
  obtain ⟨C,c⟩ := log_lower (m := 1) (B := 8) (by omega) hD (fun N => by simpa using g N)
  exact ⟨C,fun n hn => by simpa using c n hn⟩

theorem zero_gap (h : ¬ TailRec) : ENNReal.ofReal (1/Real.log 8) ≤ lossLimit := by
  obtain ⟨D,hD,g⟩ := growth h
  simpa using limit_lower (m := 1) (B := 8) (by omega) hD (fun N => by simpa using g N)

lemma limit_zero {C : ℝ} (h : ∀ n, (M n : ℝ) ≤ C) : lossLimit = 0 := by
  have lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal (C/Real.log n)) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal (lg.const_div_atTop C)
  apply nonpos_iff_eq_zero.mp
  rw [← lim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards with n
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (h n) (Real.log_natCast_nonneg n))

/-- L = 0 is equivalent to recurrence from site 3. -/
theorem zero_iff : lossLimit = 0 ↔ TailRec := by
  constructor
  · intro z
    by_contra h
    have := zero_gap h
    rw [z,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at this
    have p : 0 < 1/Real.log 8 := one_div_pos.mpr (Real.log_pos (by norm_num))
    linarith
  · intro h
    exact limit_zero (C := 1) fun n => by exact_mod_cast at_most_one h n

#print axioms at_most_one
#print axioms loss_log
#print axioms zero_gap
#print axioms zero_iff
end Kol.Pairs
