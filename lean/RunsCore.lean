import RunsDefs
import HistCount

/-! column-match-runs: maximal matches along diagonals and their lifts. -/
namespace Kol.Runs
open List Function
variable {a b c d i j m n t x y M N : ℕ} {u w : List Bool} {z z' : ℕ × ℕ}

/-- Ordered pairs of cuts below M with equal t-bit histories. -/
def Et (t M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range M).filter fun z => phs t z.1 = phs t z.2
/-- Those with different next letters: the right ends of maximal matches. -/
def R (t M : ℕ) : Finset (ℕ × ℕ) := (Et t M).filter fun z => k z.1 ≠ k z.2

lemma mem_Et : z ∈ Et t M ↔ (z.1 < M ∧ z.2 < M) ∧ phs t z.1 = phs t z.2 := by
  unfold Et; rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range]
lemma mem_R : z ∈ R t M ↔ ((z.1 < M ∧ z.2 < M) ∧ phs t z.1 = phs t z.2) ∧ k z.1 ≠ k z.2 := by
  unfold R; rw [Finset.mem_filter,mem_Et]

/-- The right end of the lifted match. -/
def up (z : ℕ × ℕ) : ℕ × ℕ := (P z.1+1,P z.2+1)
lemma up_inj : Injective up := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  unfold up at h
  rw [Prod.mk.injEq] at h
  dsimp only at h
  rw [RO.P_strictMono.injective (Nat.succ_injective h.1),
    RO.P_strictMono.injective (Nat.succ_injective h.2)]

lemma up_mem (h : z ∈ R (t+1) M) : up z ∈ R t (P M+1) := by
  obtain ⟨⟨⟨l1,l2⟩,e⟩,ne⟩ := mem_R.1 h
  rw [phs_succ,phs_succ,List.cons.injEq] at e
  have p1 := RO.P_strictMono l1
  have p2 := RO.P_strictMono l2
  refine mem_R.2 ⟨⟨⟨by unfold up; dsimp only; omega,by unfold up; dsimp only; omega⟩,?_⟩,?_⟩
  · exact (Dek.phs_step_iff (by rw [k_P,k_P,e.1])).2 e.2
  · unfold up
    dsimp only
    rw [Restart.second,Restart.second,e.1]
    intro q
    exact ne (by revert q; cases z.2.bodd <;> cases k z.1 <;> cases k z.2 <;> decide)

/-- The word u stands immediately before both cuts, away from the start of K. -/
def Bk (u : List Bool) (z : ℕ × ℕ) : Prop :=
  (u.length+3 ≤ z.1 ∧ seg (z.1-u.length) z.1 = u) ∧
    u.length+3 ≤ z.2 ∧ seg (z.2-u.length) z.2 = u

lemma ex_eq (c : Bool) (w : List Bool) : ex c w = E c w++[c ^^ w.length.bodd] := by
  induction w generalizing c with
  | nil => cases c <;> rfl
  | cons b w ih =>
    have q : (!c ^^ w.length.bodd) = (c ^^ (w.length+1).bodd) := by
      rw [Nat.bodd_succ]; cases c <;> cases w.length.bodd <;> rfl
    cases b
    · change c :: ex (!c) w = (replicate 1 c++E (!c) w)++_
      rw [ih,q]; rfl
    · change c :: c :: ex (!c) w = (replicate 2 c++E (!c) w)++_
      rw [ih,q]; rfl

lemma side (h : u.length+3 ≤ a) (e : seg (a-u.length) a = u) :
    (pad (a-u.length).bodd u).length+3 ≤ P a+1 ∧
      seg (P a+1-(pad (a-u.length).bodd u).length) (P a+1) = pad (a-u.length).bodd u := by
  obtain ⟨x,rfl⟩ : ∃ x, a = x+1+u.length := ⟨a-1-u.length,by omega⟩
  rw [Nat.add_sub_cancel] at e ⊢
  have m : P (x+1) ≤ P (x+1+u.length) := P_mono (by omega)
  have g : P 3 ≤ P (x+1) := P_mono (by omega)
  have g3 : P 3 = 5 := by decide +kernel
  have q : seg (P (x+1)-1) (P (x+1+u.length)+1) = pad (x+1).bodd u := by
    rw [← seg_append (show P (x+1)-1 ≤ P (x+1) by omega) (by omega),
      ← seg_append m (Nat.le_succ _)]
    have s := seg_single (a := P (x+1)-1)
    rw [Nat.sub_add_cancel (by omega)] at s
    rw [s,seg_single,← E_seg (by omega),e,SQ.k_pred_P (by omega),k_P]
    unfold pad
    rw [ex_eq,Nat.bodd_add (x+1) u.length]
    rfl
  have l := congrArg length q
  rw [length_seg] at l
  refine ⟨by omega,?_⟩
  rw [← l,show P (x+1+u.length)+1-(P (x+1+u.length)+1-(P (x+1)-1)) = P (x+1)-1 by omega]
  exact q

lemma bk_up (h : Bk u z) (e : z.1.bodd = z.2.bodd) : ∃ c, Bk (pad c u) (up z) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := h
  have q : (z.1-u.length).bodd = (z.2-u.length).bodd := by
    have e1 : (z.1-u.length+u.length).bodd = z.1.bodd := by rw [Nat.sub_add_cancel (by omega)]
    have e2 : (z.2-u.length+u.length).bodd = z.2.bodd := by rw [Nat.sub_add_cancel (by omega)]
    rw [Nat.bodd_add] at e1 e2
    rw [← e1,← e2] at e
    revert e
    generalize (z.1-u.length).bodd = p
    generalize (z.2-u.length).bodd = q
    cases p <;> cases q <;> cases u.length.bodd <;> decide
  have s := side c d
  rw [← q] at s
  exact ⟨_,side a b,s⟩

/-- The side of the square after m lifts. -/
def sz (m M : ℕ) : ℕ := (fun M => P M+1)^[m] M
lemma sz_succ : sz (m+1) M = P (sz m M)+1 := iterate_succ_apply' _ _ _
lemma sz_succ' : sz (m+1) M = sz m (P M+1) := rfl
lemma sz_add : sz (m+n) M = sz m (sz n M) := iterate_add_apply _ _ _ _
lemma sz_ge (m M : ℕ) : M ≤ sz m M := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [sz_succ]; have := le_P (sz m M); omega

lemma low_le (m : ℕ) (c : Bool) (u : List Bool) : low (m+1) u ≤ low m (pad c u) := by
  cases c
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_right _ _

/-- After m lifts a match has at least low m [] vertices. -/
theorem aged (h : Bk u z) (hz : z ∈ R (t+m) M) :
    up^[m] z ∈ R t (sz m M) ∧ ∃ v, Bk v (up^[m] z) ∧ low m u ≤ v.length+1 := by
  induction m generalizing u z M with
  | zero => exact ⟨hz,u,h,le_rfl⟩
  | succ m ih =>
    have hb : z.1.bodd = z.2.bodd := by
      have := (mem_R.1 hz).1.2
      rw [← Nat.add_assoc,phs_succ,phs_succ,List.cons.injEq] at this
      exact this.1
    obtain ⟨c,hc⟩ := bk_up h hb
    obtain ⟨p,v,q,l⟩ := ih hc (up_mem hz)
    exact ⟨p,v,q,(low_le m c u).trans l⟩

lemma back_letter (h : Bk u z) (hi : i < u.length) : k (z.1-1-i) = k (z.2-1-i) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := h
  have e := b.trans d.symm
  have l1 : z.1 = z.1-u.length+u.length := by omega
  have l2 : z.2 = z.2-u.length+u.length := by omega
  have s1 : seg (z.1-u.length) z.1 = (List.range u.length).map fun t => k (z.1-u.length+t) := by
    conv_lhs => rw [l1]
    rw [Nat.add_sub_cancel]; exact SQ.seg_eq_map _ _
  have s2 : seg (z.2-u.length) z.2 = (List.range u.length).map fun t => k (z.2-u.length+t) := by
    conv_lhs => rw [l2]
    rw [Nat.add_sub_cancel]; exact SQ.seg_eq_map _ _
  rw [s1,s2,List.map_inj_left] at e
  have := e (u.length-1-i) (List.mem_range.2 (by omega))
  rwa [show z.1-u.length+(u.length-1-i) = z.1-1-i by omega,
    show z.2-u.length+(u.length-1-i) = z.2-1-i by omega] at this

lemma back_bits (h : Bk u z) (e : phs t z.1 = phs t z.2) (hi : i ≤ u.length) :
    phs t (z.1-i) = phs t (z.2-i) := by
  induction i with
  | zero => exact e
  | succ i ih =>
    have := (Dek.phs_step_iff (m := t) (back_letter h (by omega : i < u.length))).1
    obtain ⟨⟨a,-⟩,c,-⟩ := h
    rw [show z.1-1-i+1 = z.1-i by omega,show z.2-1-i+1 = z.2-i by omega] at this
    rw [show z.1-(i+1) = z.1-1-i by omega,show z.2-(i+1) = z.2-1-i by omega]
    exact this (ih (by omega))

/-- A vertex determines its match and its place in it. -/
lemma vertex_inj (h : Bk u z) (h' : Bk w z') (n1 : k z.1 ≠ k z.2) (n2 : k z'.1 ≠ k z'.2)
    (hi : i ≤ u.length) (hj : j ≤ w.length) (e1 : z.1-i = z'.1-j) (e2 : z.2-i = z'.2-j) :
    z = z' ∧ i = j := by
  have key : ∀ {u w : List Bool} {z z' : ℕ × ℕ} {i j : ℕ}, Bk u z → Bk w z' → k z.1 ≠ k z.2 →
      i ≤ u.length → j ≤ w.length → z.1-i = z'.1-j → z.2-i = z'.2-j → ¬ i < j := by
    intro u w z z' i j h h' n1 hi hj e1 e2 l
    have q := back_letter h' (show j-i-1 < w.length by omega)
    obtain ⟨⟨a,-⟩,c,-⟩ := h
    obtain ⟨⟨a',-⟩,c',-⟩ := h'
    rw [show z'.1-1-(j-i-1) = z.1 by omega,show z'.2-1-(j-i-1) = z.2 by omega] at q
    exact n1 q
  have a := key h h' n1 hi hj e1 e2
  have b := key h' h n2 hj hi e1.symm e2.symm
  obtain ⟨⟨c,-⟩,d,-⟩ := h
  obtain ⟨⟨c',-⟩,d',-⟩ := h'
  exact ⟨Prod.ext (by omega) (by omega),by omega⟩

/-- Right ends away from the start. -/
def R' (t M : ℕ) : Finset (ℕ × ℕ) := (R t M).filter fun z => 3 ≤ z.1 ∧ 3 ≤ z.2
lemma card_R' (t M : ℕ) : (R t M).card ≤ (R' t M).card+6*M := by
  have s : R t M ⊆ R' t M ∪ (Finset.range 3 ×ˢ Finset.range M ∪
      Finset.range M ×ˢ Finset.range 3) := by
    intro z hz
    have l := (mem_R.1 hz).1.1
    rw [Finset.mem_union,Finset.mem_union,Finset.mem_product,Finset.mem_product,
      Finset.mem_range,Finset.mem_range,Finset.mem_range,Finset.mem_range,R',Finset.mem_filter]
    by_cases c : 3 ≤ z.1 ∧ 3 ≤ z.2
    · exact Or.inl ⟨hz,c⟩
    · exact Or.inr (by omega)
  have a := (Finset.card_le_card s).trans (Finset.card_union_le _ _)
  have b := Finset.card_union_le (Finset.range 3 ×ˢ Finset.range M) (Finset.range M ×ˢ Finset.range 3)
  rw [Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_range] at b
  omega

/-- Vertex counts, and the count one lift earlier. -/
def v (m : ℕ) : ℕ := table.getD m 0
def lo : ℕ → ℕ
  | 0 => 0
  | m+1 => v m
def wt (m : ℕ) : ℕ := v m-lo m

lemma v_mono : ∀ m < 17, ∀ n < 17, m < n → v m ≤ lo n := by decide +kernel
lemma lo_v : ∀ m < 17, lo m ≤ v m := by decide +kernel
lemma sum_wt : ∑ m ∈ Finset.range 17, wt m = 2291 := by decide +kernel

/-- Counting by age (Section 3): each lift contributes its new vertices. -/
theorem ages (T : ∀ m < 17, low m [] = v m) (t i N : ℕ) :
    ∑ m ∈ (Finset.range 17).filter (· ≤ i), wt m*(R (t+m) (sz (i-m) N)).card ≤
      (Et t (sz i N)).card+13746*sz i N := by
  let I := (Finset.range 17).filter (· ≤ i)
  let A : Finset (Σ _ : ℕ, (ℕ × ℕ) × ℕ) :=
    I.sigma fun m => R' (t+m) (sz (i-m) N) ×ˢ Finset.Ico (lo m) (v m)
  have mI {m : ℕ} (h : m ∈ I) : m < 17 ∧ m ≤ i := by
    have := Finset.mem_filter.1 h; exact ⟨Finset.mem_range.1 this.1,this.2⟩
  have good : ∀ q ∈ A, up^[q.1] q.2.1 ∈ R t (sz i N) ∧ ∃ u, Bk u (up^[q.1] q.2.1) ∧
      q.2.2 ≤ u.length := by
    rintro ⟨m,z,s⟩ h
    obtain ⟨hm,hz⟩ := Finset.mem_sigma.1 h
    obtain ⟨hz,hs⟩ := Finset.mem_product.1 hz
    obtain ⟨m1,m2⟩ := mI hm
    obtain ⟨zR,z1,z2⟩ := Finset.mem_filter.1 hz
    have b : Bk [] z := by
      refine ⟨⟨z1,?_⟩,z2,?_⟩
      · exact seg_self _
      · exact seg_self _
    obtain ⟨p,u,hu,l⟩ := aged b zR
    rw [T m m1] at l
    have := (Finset.mem_Ico.1 hs).2
    dsimp only at this ⊢
    refine ⟨?_,u,hu,by omega⟩
    rwa [← sz_add,Nat.add_sub_cancel' m2] at p
  have inj : A.card ≤ (Et t (sz i N)).card := by
    refine Finset.card_le_card_of_injOn
      (fun q => ((up^[q.1] q.2.1).1-q.2.2,(up^[q.1] q.2.1).2-q.2.2)) ?_ ?_
    · intro q hq
      obtain ⟨p,u,hu,l⟩ := good q hq
      obtain ⟨⟨p1,p2⟩,-⟩ := mem_R.1 p
      refine Finset.mem_coe.2 (mem_Et.2 ⟨⟨?_,?_⟩,back_bits hu p2 l⟩)
      · exact (Nat.sub_le _ _).trans_lt p1.1
      · exact (Nat.sub_le _ _).trans_lt p1.2
    · intro q hq q' hq' e
      obtain ⟨p,u,hu,l⟩ := good q hq
      obtain ⟨p',u',hu',l'⟩ := good q' hq'
      dsimp only at e
      rw [Prod.mk.injEq] at e
      obtain ⟨e1,e2⟩ := vertex_inj hu hu' (mem_R.1 p).2 (mem_R.1 p').2 l l' e.1 e.2
      obtain ⟨m,z,s⟩ := q
      obtain ⟨m',z',s'⟩ := q'
      obtain ⟨hm,hz⟩ := Finset.mem_sigma.1 hq
      obtain ⟨hm',hz'⟩ := Finset.mem_sigma.1 hq'
      have hs := Finset.mem_Ico.1 (Finset.mem_product.1 hz).2
      have hs' := Finset.mem_Ico.1 (Finset.mem_product.1 hz').2
      dsimp only at e1 e2 hs hs' hm hm'
      have mm : m = m' := by
        rcases lt_trichotomy m m' with g|g|g
        · have := v_mono m (mI hm).1 m' (mI hm').1 g; omega
        · exact g
        · have := v_mono m' (mI hm').1 m (mI hm).1 g; omega
      subst mm e2
      rw [up_inj.iterate m e1]
  have card : A.card = ∑ m ∈ I, (R' (t+m) (sz (i-m) N)).card*wt m := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.card_product,Nat.card_Ico]; rfl
  have loss : ∑ m ∈ I, wt m*(6*sz i N) ≤ 13746*sz i N := by
    have := Finset.sum_le_sum_of_subset (f := wt) (Finset.filter_subset (· ≤ i) (Finset.range 17))
    rw [sum_wt] at this
    rw [← Finset.sum_mul]
    calc _ ≤ 2291*(6*sz i N) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have each : ∑ m ∈ I, wt m*(R (t+m) (sz (i-m) N)).card ≤
      ∑ m ∈ I, ((R' (t+m) (sz (i-m) N)).card*wt m+wt m*(6*sz i N)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have a := card_R' (t+m) (sz (i-m) N)
    have b : sz (i-m) N ≤ sz i N := by
      have := sz_ge m (sz (i-m) N)
      rwa [← sz_add,Nat.add_sub_cancel' (mI hm).2] at this
    calc _ ≤ wt m*((R' (t+m) (sz (i-m) N)).card+6*sz i N) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  rw [Finset.sum_add_distrib] at each
  exact each.trans (by omega)

/-- The imbalance. -/
def Qt (t N : ℕ) : ℤ := (Et t N).card-2*(R t N).card

/-- The imbalance is a sum of squares: over the t-bit strings, cuts before a 2 minus cuts before
a 1. -/
theorem imbalance (t N : ℕ) : Qt t N = ∑ u ∈ (Finset.range N).image (phs t),
    ((((Finset.range N).filter fun x => phs t x = u ∧ k x = true).card : ℤ)-
      ((Finset.range N).filter fun x => phs t x = u ∧ k x = false).card)^2 := by
  let s : ℕ → ℤ := fun x => if k x then 1 else -1
  have diff (u : List Bool) : ((((Finset.range N).filter fun x => phs t x = u ∧ k x = true).card : ℤ)-
      ((Finset.range N).filter fun x => phs t x = u ∧ k x = false).card) =
      ∑ x ∈ (Finset.range N).filter fun x => phs t x = u, s x := by
    rw [Finset.card_filter,Finset.card_filter,Finset.sum_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : phs t x = u <;> cases b : k x <;> simp [a,b,s]
  have left : Qt t N = ∑ z ∈ Et t N, s z.1*s z.2 := by
    unfold Qt R
    rw [Finset.card_filter,Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases a : k z.1 <;> cases b : k z.2 <;> simp [a,b,s]
  rw [left]
  simp_rw [diff,sq,Finset.sum_mul_sum]
  unfold Et
  rw [Finset.sum_filter,Finset.sum_product]
  rw [← Finset.sum_fiberwise_of_maps_to (g := phs t) (t := (Finset.range N).image (phs t))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(Finset.mem_filter.1 hx).2]
  exact if_congr eq_comm rfl rfl

end Kol.Runs
#print axioms Kol.Runs.ages
#print axioms Kol.Runs.imbalance
