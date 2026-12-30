import OpPath
import EfBias

/-! structure/one-path, Section 5: the expansion tree at cut 1 as a tree of Theorem 2, and one piece that
follows a vertex at all heights (Lemma 7, Proposition 8). -/
namespace Kol.Op
open Finset Kol.Tr
variable {a h i j l n r w H : ℕ} {u v c : ℕ × ℕ} {x : ℕ → ℝ} {a' : ℝ}

/-- The part of the tree of pieces w levels below u, without the vertices with one child. An inner node is
a pair (vertex, label). -/
def bt5 : ℕ → ℕ × ℕ → BT ((ℕ × ℕ) × ℕ) (ℕ × ℕ)
  | 0, u => .leaf u
  | r+1, u => if Sp u then .node (u,r) (bt5 r (lc u)) (bt5 r (rc u)) else bt5 r (P u.1,P u.2)

/-- g_h at a node with label r. -/
noncomputable def gg5 (a : (ℕ × ℕ) × ℕ) (h : ℕ) : ℝ := F (a.2+h) (lc a.1)-F (a.2+h) (rc a.1)
/-- p = π₀. -/
noncomputable def pp5 (a : (ℕ × ℕ) × ℕ) : ℝ := shr a.1 a.2

lemma kid_l (s : Sp u) : lc u ∈ kids u := mem_kids.2 (Or.inl ⟨s,Or.inl rfl⟩)
lemma kid_r (s : Sp u) : rc u ∈ kids u := mem_kids.2 (Or.inl ⟨s,Or.inr rfl⟩)
lemma kid_o (s : ¬ Sp u) : (P u.1,P u.2) ∈ kids u := mem_kids.2 (Or.inr ⟨s,rfl⟩)
lemma row_kid (hu : u ∈ Tr.row l) (hc : c ∈ kids u) : c ∈ Tr.row (l+1) := mem_biUnion.2 ⟨u,hu,hc⟩

lemma shr_pos (hv : Pc v) (s : Sp v) (a : ℕ) : 0 < shr v a ∧ shr v a < 1 := by
  obtain ⟨l,r⟩ := sp_pc hv s
  have l1 := L_pos l a
  have r1 := L_pos r a
  rw [shr,ite_eq_left s]
  exact ⟨by positivity,(div_lt_one (by linarith)).2 (by linarith)⟩

/-- The bias of the whole is the mean of the biases of the parts. -/
lemma F_mean (hv : Pc v) (s : Sp v) (a : ℕ) :
    F (a+1) v = shr v a*F a (lc v)+(1-shr v a)*F a (rc v) := by
  obtain ⟨l,r⟩ := sp_pc hv s
  have la := L_kids hv a
  have da := D_kids hv a
  rw [kids_sp hv s] at la da
  have xa := L_pos l a
  have ya := L_pos r a
  rw [F,← da,← la,← FL l,← FL r,shr,ite_eq_left s]
  have : L a (lc v)+L a (rc v) ≠ 0 := by linarith
  field_simp; ring

lemma F_one (hv : Pc v) (s : ¬ Sp v) (a : ℕ) : F a (P v.1,P v.2) = F (a+1) v := by
  have la := L_kids hv a
  have da := D_kids hv a
  rw [kids_ns s] at la da
  rw [F,F,la,da]

lemma bt5_ok (r : ℕ) (hu : u ∈ Tr.row l) :
    (bt5 r u).Ok (fun a => 0 < pp5 a ∧ pp5 a < 1 ∧ ∀ h, 1 ≤ h → h ≤ a.2 → |gg5 a h| ≤ xs (a.2+h)) Prod.snd r := by
  induction r generalizing u l with
  | zero => trivial
  | succ r ih =>
    unfold bt5
    split_ifs with s
    · refine ⟨⟨(shr_pos (row_pc hu) s r).1,(shr_pos (row_pc hu) s r).2,fun h _ _ => ?_⟩,Nat.lt_succ_self r,
        ih (row_kid hu (kid_l s)),ih (row_kid hu (kid_r s))⟩
      have := gp_xs hu (r+h)
      rwa [gp,ite_eq_left s] at this
    · exact (ih (row_kid hu (kid_o s))).mono (Nat.le_succ r)

/-- What one level costs at height h: the change of the share for labels r ≥ h, everything for r < h. -/
noncomputable def er (x : ℕ → ℝ) (h r : ℕ) : ℝ :=
  if h ≤ r then x (r+h)*((∑ i ∈ Ico r (r+h), x i)/8) else x (r+h)

lemma er_nonneg (x0 : ∀ t, 0 ≤ x t) (h r : ℕ) : 0 ≤ er x h r := by
  unfold er
  have := sum_nonneg fun i (_ : i ∈ Ico r (r+h)) => x0 i
  split_ifs
  · exact mul_nonneg (x0 _) (by linarith)
  · exact x0 _

/-- (5.4), and the first claim of Lemma 7: one turn. -/
lemma turn_cost (hu : u ∈ Tr.row l) (s : Sp u) (h r : ℕ) (b : Bool) :
    |F (r+h) (if b then lc u else rc u)-F (r+h+1) u-
      (if h ≤ r then turn pp5 ((u,r),b)*gg5 (u,r) h else 0)| ≤ er xs h r := by
  have pc := row_pc hu
  have g := gp_xs hu (r+h)
  rw [gp,ite_eq_left s] at g
  have f := F_mean pc s (r+h)
  obtain ⟨p0,p1⟩ := shr_pos pc s (r+h)
  unfold er
  by_cases c : h ≤ r
  · rw [ite_eq_left c,ite_eq_left c]
    have sh := shr_far pc (le_refl r) (Nat.le_add_right r h) (Nat.le_add_right r h) (le_refl (r+h))
    have sm : ∑ i ∈ Ico r (r+h), gp u i ≤ ∑ i ∈ Ico r (r+h), xs i := sum_le_sum fun i _ => gp_xs hu i
    have e : F (r+h) (if b then lc u else rc u)-F (r+h+1) u-turn pp5 ((u,r),b)*gg5 (u,r) h =
        -((F (r+h) (lc u)-F (r+h) (rc u))*(shr u (r+h)-shr u r)) := by
      rw [f]; unfold turn pp5 gg5
      cases b <;> simp <;> ring
    rw [e,abs_neg,abs_mul]
    exact mul_le_mul g (sh.trans (by linarith)) (abs_nonneg _) (xs_nonneg _)
  · rw [ite_eq_right c,ite_eq_right c,sub_zero,f]
    cases b
    · have e : F (r+h) (rc u)-(shr u (r+h)*F (r+h) (lc u)+(1-shr u (r+h))*F (r+h) (rc u)) =
          -(shr u (r+h)*(F (r+h) (lc u)-F (r+h) (rc u))) := by ring
      simp only [Bool.false_eq_true,ite_false]
      rw [e,abs_neg,abs_mul,abs_of_pos p0]
      nlinarith [abs_nonneg (F (r+h) (lc u)-F (r+h) (rc u))]
    · have e : F (r+h) (lc u)-(shr u (r+h)*F (r+h) (lc u)+(1-shr u (r+h))*F (r+h) (rc u)) =
          (1-shr u (r+h))*(F (r+h) (lc u)-F (r+h) (rc u)) := by ring
      simp only [ite_true]
      rw [e,abs_mul,abs_of_pos (by linarith)]
      nlinarith [abs_nonneg (F (r+h) (lc u)-F (r+h) (rc u))]

lemma desc_kid (hc : c ∈ kids u) (hw : v ∈ desc r c) : v ∈ desc (r+1) u := by
  rw [Nat.add_comm,desc_add]
  refine mem_biUnion.2 ⟨c,?_,hw⟩
  simpa [desc] using hc

/-- The end of a path, and the sum along the path. -/
lemma path_sum (r : ℕ) (hu : u ∈ Tr.row l) {q : List (((ℕ × ℕ) × ℕ) × Bool)} (hq : (bt5 r u).Path q c) :
    c ∈ desc r u ∧ ∀ h, |F h c-F (r+h) u-
      (q.map fun v => if h ≤ v.1.2 then turn pp5 v*gg5 v.1 h else 0).sum| ≤ ∑ s ∈ range r, er xs h s := by
  induction r generalizing u l q with
  | zero =>
    obtain ⟨rfl,rfl⟩ := hq
    exact ⟨mem_singleton_self _,fun h => by simp⟩
  | succ r ih =>
    unfold bt5 at hq
    split_ifs at hq with s
    · have key (b : Bool) (q' : List (((ℕ × ℕ) × ℕ) × Bool))
          (hq' : (bt5 r (if b then lc u else rc u)).Path q' c) : c ∈ desc (r+1) u ∧ ∀ h, |F h c-F (r+1+h) u-
          ((((u,r),b) :: q').map fun v => if h ≤ v.1.2 then turn pp5 v*gg5 v.1 h else 0).sum| ≤
            ∑ s ∈ range (r+1), er xs h s := by
        have kb : (if b then lc u else rc u) ∈ kids u := by
          cases b
          · exact kid_r s
          · exact kid_l s
        obtain ⟨m,f⟩ := ih (row_kid hu kb) hq'
        refine ⟨desc_kid kb m,fun h => ?_⟩
        rw [List.map_cons,List.sum_cons,sum_range_succ,show r+1+h = r+h+1 by omega]
        have t := turn_cost hu s h r b
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (f h) t))
        congr 1; dsimp only; ring
      rcases hq with ⟨q',rfl,hq'⟩ | ⟨q',rfl,hq'⟩
      · exact key true q' hq'
      · exact key false q' hq'
    · obtain ⟨m,f⟩ := ih (row_kid hu (kid_o s)) hq
      refine ⟨desc_kid (kid_o s) m,fun h => ?_⟩
      have := f h
      rw [F_one (row_pc hu) s,show r+h+1 = r+1+h by omega] at this
      rw [sum_range_succ]
      linarith [er_nonneg xs_nonneg h r]

/-- Lemma 7, second claim: the labels r ≥ h cost at most A/4. -/
lemma late_cost (x0 : ∀ t, 0 ≤ x t) (B : Bd h x a') (n : ℕ) :
    ∑ r ∈ Ico h ((n+1)*h), er x h r ≤ a'/4 := by
  have z0 (b : ℕ) : 0 ≤ zb h x b := sum_nonneg fun _ _ => x0 _
  have e := blocks (er x h) h 1 n
  rw [one_mul,Nat.add_comm 1 n] at e
  rw [e]
  have s (b : ℕ) : ∑ i ∈ range h, er x h ((1+b)*h+i) ≤ zb h x (b+2)*((zb h x (b+1)+zb h x (b+2))/8) := by
    have t (i : ℕ) (hi : i ∈ range h) :
        er x h ((1+b)*h+i) ≤ x ((b+2)*h+i)*((zb h x (b+1)+zb h x (b+2))/8) := by
      have hi := mem_range.1 hi
      have l : h ≤ (1+b)*h+i := by nlinarith
      rw [er,ite_eq_left l,show (1+b)*h+i+h = (b+2)*h+i by ring]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) (x0 _)
      have e := blocks x h (b+1) 2
      rw [sum_range_succ,sum_range_one] at e
      change _ = zb h x (b+1+0)+zb h x (b+1+1) at e
      rw [Nat.add_zero] at e
      rw [show b+2 = b+1+1 by rfl,← e]
      refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ?_ ?_) fun i _ _ => x0 i <;> nlinarith
    refine (sum_le_sum t).trans (le_of_eq ?_)
    rw [← sum_mul]; rfl
  refine (sum_le_sum fun b _ => s b).trans ?_
  have t : ∑ b ∈ range n, zb h x (b+2)*((zb h x (b+1)+zb h x (b+2))/8) ≤
      ∑ b ∈ range n, (3/16*zb h x (b+2)^2+1/16*zb h x (b+1)^2) := sum_le_sum fun b _ => by
    nlinarith [sq_nonneg (zb h x (b+2)-zb h x (b+1))]
  refine t.trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have b1 := B n
  have b2 := B (n+1)
  rw [sum_range_succ'] at b2
  have := sq_nonneg (zb h x (0+1))
  linarith

lemma all_cost (x0 : ∀ t, 0 ≤ x t) (h1 : 1 ≤ h) (B : Bd h x a') (n : ℕ) :
    ∑ r ∈ range n, er x h r ≤ √a'+a'/4 := by
  have m : ∑ r ∈ range n, er x h r ≤ ∑ r ∈ range ((n+1)*h), er x h r :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by nlinarith)) fun r _ _ => er_nonneg x0 h r
  refine m.trans ?_
  rw [range_eq_Ico,← sum_Ico_consecutive _ (Nat.zero_le h) (show h ≤ (n+1)*h by nlinarith)]
  refine add_le_add ?_ (late_cost x0 B n)
  refine le_trans (le_of_eq ?_) (first_block B)
  rw [two_mul,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,Nat.add_sub_cancel,Nat.sub_zero]
  refine sum_congr rfl fun r hr => ?_
  rw [Nat.zero_add,er,ite_eq_right (by have := mem_range.1 hr; omega),Nat.add_comm]

/-- δ_h = √A·(2622+110·log(1/A)). -/
noncomputable def del (h : ℕ) : ℝ := √(aa xs h)*(2622+110*Real.log (1/aa xs h))

/-- **Proposition 8.** One vertex w levels below u follows u at all heights h ≥ H. -/
theorem prop_eight (H0 : 1 ≤ H) (hA : ∀ h, H ≤ h → AA h xs ≤ 1) (hu : u ∈ Tr.row l) (w : ℕ) :
    ∃ c ∈ desc w u, ∀ h, H ≤ h → |F h c-F (h+w) u| ≤ del h := by
  obtain ⟨q,c,hq,hs⟩ := theorem_two xs_nonneg H0 hA (bt5 w u) (bt5_ok w hu)
  obtain ⟨m,f⟩ := path_sum w hu hq
  refine ⟨c,m,fun h hh => ?_⟩
  have a := f h
  have b := hs h hh
  have B := bd_self (ne_top_of_le_ne_top ENNReal.one_ne_top (hA h hh))
  have d := all_cost xs_nonneg (H0.trans hh) B w
  change _ ≤ √(aa xs h)+aa xs h/4 at d
  have a1 := aa_le (hA h hh)
  have a0 := aa_nonneg xs h
  have s : aa xs h ≤ √(aa xs h) := by
    have := Real.sq_sqrt a0
    nlinarith [Real.sqrt_le_one.2 a1,Real.sqrt_nonneg (aa xs h)]
  have t := abs_add_le (F h c-F (w+h) u-(q.map fun v => if h ≤ v.1.2 then turn pp5 v*gg5 v.1 h else 0).sum)
    (q.map fun v => if h ≤ v.1.2 then turn pp5 v*gg5 v.1 h else 0).sum
  rw [sub_add_cancel,Nat.add_comm w h] at t
  rw [Nat.add_comm w h] at a
  unfold eps at b
  unfold del
  have := Real.sqrt_nonneg (aa xs h)
  linarith
end Kol.Op
