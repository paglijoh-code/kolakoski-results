import WeightTree

/-! weighted-starts: W_A(S) is finite if and only if W_A(T) is; the endpoint formula. -/
namespace Kol.Weight
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages Kol.EndsTest Kol.Pairs Filter
variable {h i j m n r t u v w x y z M X : ℕ} {E D : Set ℕ} {a A B : ℝ}

/-- The translates by 6, 7, 8 of the lost roots. -/
def Near : Set ℕ := (· + 6) '' Lost Slip ∪ (· + 7) '' Lost Slip ∪ (· + 8) '' Lost Slip

lemma near_light (ha : Mean a) (hA : 1 < A) (Aa : A < a) (h : Light A Slip) : Light A Near :=
  have l := lost_light ha hA Aa h
  ((l.shift hA 6).union hA (l.shift hA 7)).union hA (l.shift hA 8)

/-- Outside `Near` a path avoiding `S` starts six, seven or eight cuts earlier. -/
lemma root (hx : 9 ≤ x) (no : x ∉ Near) :
    ∃ p : ℕ → ℕ, Path Slip p ∧ 1 ≤ p 0 ∧ p 0+6 ≤ x ∧ x ≤ p 0+8 := by
  have key (d : ℕ) (h6 : 6 ≤ d) (h8 : d ≤ 8) (hk : k (x-d) = true) : x-d ∉ Lost Slip →
      ∃ p : ℕ → ℕ, Path Slip p ∧ 1 ≤ p 0 ∧ p 0+6 ≤ x ∧ x ≤ p 0+8 := by
    intro nl
    have all : ∀ n, Av Slip n (x-d) := by
      by_contra! c
      exact nl ⟨hk,c⟩
    obtain ⟨p,e,hp⟩ := path_of all
    exact ⟨p,hp,by omega,by omega,by omega⟩
  unfold Near at no
  simp only [Set.mem_union,not_or] at no
  obtain ⟨⟨n6,n7⟩,n8⟩ := no
  have back (d : ℕ) (hd : d ≤ 8) (h : x-d ∈ Lost Slip) : x ∈ (· + d) '' Lost Slip :=
    ⟨x-d,h,by simp only; omega⟩
  have t := no_111 (x-8)
  rw [show x-8+1 = x-7 by omega,show x-8+2 = x-6 by omega] at t
  rcases t with t | t | t
  · exact key 8 (by omega) le_rfl t fun h => n8 (back 8 le_rfl h)
  · exact key 7 (by omega) (by omega) t fun h => n7 (back 7 (by omega) h)
  · exact key 6 le_rfl (by omega) t fun h => n6 (back 6 (by omega) h)

lemma rows_light (hA : 1 < A) : Light A (Set.range Kol.u) := by
  unfold Light
  rw [← u_mono.injective.summable_iff (fun x hx => Set.indicator_of_notMem hx _)]
  refine (summable_geometric_of_lt_one (r := A⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hA)).congr
    fun i => ?_
  have e : row (Kol.u i) = i := row_eq le_rfl (u_mono (Nat.lt_succ_self i))
  have := u_big i
  rw [Function.comp_apply,Set.indicator_of_mem (show Kol.u i ∈ Set.range Kol.u from ⟨i,rfl⟩),wt,ite_eq_left (by omega),e]

/-- Padding moves every cut but the first of a row to the next row. -/
lemma wt_left (hA : 1 < A) (hu : 3 ≤ u) :
    wt A (left u) ≤ A⁻¹*wt A u+(Set.range Kol.u).indicator (wt A) u := by
  have g := PR.P_gt (show 2 ≤ u by omega)
  have w0 := wt_nonneg hA u
  have i0 : 0 < A⁻¹ := by positivity
  by_cases c : u ∈ Set.range Kol.u
  · rw [Set.indicator_of_mem c]
    have := wt_anti hA (show 2 ≤ u by omega) (show u ≤ left u by unfold left; omega)
    have := mul_nonneg i0.le w0
    linarith
  · obtain ⟨h1,h2⟩ := row_spec (show 2 ≤ u by omega)
    have ne : Kol.u (row u) ≠ u := fun e => c ⟨_,e⟩
    have e : row (left u) = row u+1 := by
      apply row_eq
      · rw [u_next]
        have := RO.P_lt_iff.mpr (show Kol.u (row u) < u by omega)
        unfold left; omega
      · rw [u_next]
        have := RO.P_lt_iff.mpr h2
        unfold left; omega
    rw [Set.indicator_of_notMem c,wt,wt,ite_eq_left (show 2 ≤ left u by unfold left; omega),
      ite_eq_left (by omega),e,pow_succ]
    linarith

/-- The jumps have finite weight when `S` does. -/
theorem jump_light (hA : 1 < A) (h : Light A Slip) : Light A Jump := by
  classical
  obtain ⟨M₀,hM⟩ := jump_parent
  let M := M₀+5
  let Z := (· + 1) '' Slip ∪ Set.range Kol.u
  have hZ : Light A Z := (h.shift hA 1).union hA (rows_light hA)
  let φ (u : ℕ) : ℝ := A⁻¹*Jump.indicator (wt A) u+2*Z.indicator (wt A) u
  have i0 : 0 < A⁻¹ := by positivity
  have i1 : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA
  have φ0 (u : ℕ) : 0 ≤ φ u :=
    add_nonneg (mul_nonneg i0.le (ind_nonneg hA _ _)) (mul_nonneg (by norm_num) (ind_nonneg hA _ _))
  choose g hg using fun x => show ∃ u, M ≤ x → x ∈ Jump →
      2 ≤ u ∧ x = left u ∧ (u ∈ Jump ∨ u-1 ∈ Slip) by
    by_cases c : M ≤ x ∧ x ∈ Jump
    · obtain ⟨u,hu⟩ := hM x (by have := c.1; omega) c.2
      exact ⟨u,fun _ _ => hu⟩
    · exact ⟨0,fun p q => (c ⟨p,q⟩).elim⟩
  have small (x : ℕ) (hx : M ≤ x) (hJ : x ∈ Jump) : 3 ≤ g x ∧ g x < x+1 ∧ wt A x ≤ φ (g x) := by
    obtain ⟨u2,e,s⟩ := hg x hx hJ
    set u := g x
    have u3 : 3 ≤ u := by
      by_contra! c
      have c2 : u = 2 := by omega
      have : left 2 = 2 := by decide
      rw [c2] at e
      omega
    have := PR.P_gt u2
    refine ⟨u3,by unfold left at e; omega,?_⟩
    have l := wt_left hA u3
    rw [← e] at l
    have r1 : (Set.range Kol.u).indicator (wt A) u ≤ Z.indicator (wt A) u :=
      Set.indicator_le_indicator_of_subset Set.subset_union_right (fun y => wt_nonneg hA y) u
    have z0 := ind_nonneg hA Z u
    rcases s with s | s
    · simp only [φ]
      rw [Set.indicator_of_mem s]
      linarith
    · have uZ : u ∈ Z := .inl ⟨u-1,s,by simp only; omega⟩
      have j0 := mul_nonneg i0.le (ind_nonneg hA Jump u)
      have w := wt_nonneg hA u
      have : A⁻¹*wt A u ≤ wt A u := mul_le_of_le_one_left w i1.le
      simp only [φ]
      rw [Set.indicator_of_mem uZ] at r1 ⊢
      linarith
  let C := ∑ x ∈ Finset.range M, Jump.indicator (wt A) x
  let W := ∑' y, Z.indicator (wt A) y
  refine summable_of_sum_range_le (ind_nonneg hA Jump) (c := (C+2*W)/(1-A⁻¹)) fun X => ?_
  rw [le_div_iff₀ (by linarith)]
  set F := ∑ x ∈ Finset.range X, Jump.indicator (wt A) x with hF
  let G := (Finset.range X).filter fun x => M ≤ x ∧ x ∈ Jump
  have s1 : F ≤ C+∑ x ∈ G, wt A x := by
    rw [hF,← Finset.sum_filter_add_sum_filter_not (Finset.range X) (· < M)]
    refine add_le_add ?_ (le_of_eq ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp at hx ⊢; omega)
        fun x _ _ => ind_nonneg hA _ x
    · simp only [G,Finset.sum_filter,Set.indicator]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases a1 : x < M <;> by_cases a2 : x ∈ Jump <;> simp [a1,a2,not_le]
  have inj : Set.InjOn g G := by
    intro x hx y hy e
    simp only [G,Finset.coe_filter,Set.mem_ofPred_eq] at hx hy
    rw [(hg x hx.2.1 hx.2.2).2.1,(hg y hy.2.1 hy.2.2).2.1,e]
  have s2 : ∑ x ∈ G, wt A x ≤ ∑ u ∈ Finset.range X, φ u := by
    refine (Finset.sum_le_sum fun x hx => ?_).trans ((Finset.sum_image inj).symm.le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => φ0 u))
    · simp only [G,Finset.mem_filter] at hx
      exact (small x hx.2.1 hx.2.2).2.2
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      simp only [G,Finset.mem_filter,Finset.mem_range] at hx
      have := (small x hx.2.1 hx.2.2).2.1
      rw [Finset.mem_range]; omega
  have s3 : ∑ u ∈ Finset.range X, φ u ≤ A⁻¹*F+2*W := by
    simp only [φ]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have := hZ.partial hA (Finset.range X)
    linarith
  linarith

lemma light_iUnion (hA : 1 < A) (f : ℕ → Set ℕ) (h : ∀ d, Light A (f d)) (n : ℕ) :
    Light A {x | ∃ d < n, x ∈ f d} := by
  induction n with
  | zero => exact light_finite A (by simp)
  | succ n ih =>
    refine (ih.union hA (h n)).mono hA ?_
    rintro x ⟨d,hd,hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with c | rfl
    · exact .inl ⟨d,c,hx⟩
    · exact .inr hx

/-- A failing start lies near a lost root or soon after a jump. -/
lemma fault_cover : Fault ⊆ (Set.Iio 9 ∪ Near) ∪ {x | ∃ d < 8, x ∈ (· + d) '' Jump} := by
  rintro x ⟨z,xz,f,no⟩
  by_contra c
  simp only [Set.mem_union,not_or,Set.mem_Iio,not_lt] at c
  obtain ⟨⟨c1,c2⟩,c3⟩ := c
  obtain ⟨p,hp,p1,p6,p8⟩ := root c1 c2
  apply no
  refine carry hp p1 p6 xz (level (n := x-p 0) (fun i a b hi => c3 ⟨x-i,by omega,i,hi,?_⟩)
    (by omega) ?_)
  · simp only; omega
  · rwa [show p 0+(x-p 0) = x by omega]

/-- **Theorem, part 1**: the weight of `S` is finite if and only if that of `T` is. -/
theorem slip_iff_fault (ha : Mean a) (hA : 1 < A) (Aa : A < a) : Light A Slip ↔ Light A Fault := by
  refine ⟨fun h => ?_,fun h => h.mono hA slip_fault⟩
  refine Light.mono hA ?_ fault_cover
  exact ((light_finite A (Set.finite_Iio 9)).union hA (near_light ha hA Aa h)).union hA
    (light_iUnion hA _ (fun d => (jump_light hA h).shift hA d) 8)

lemma empty_one (u : ℕ) : Far 1 u u := by
  intro M
  refine ⟨u+2*M,by omega,by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],by simp [phs]⟩

/-- The endpoint formula: for `λ(u) ≤ x < λ(u+1)` the words at `x` that recur are those
inside the pads of the words at `u` that recur at the actual parity. -/
theorem endpoint (hu : 2 ≤ u) (l : left u ≤ x) (r : x < left (u+1)) (xz : x ≤ z) :
    Far 0 x z ↔ ∃ v ≥ u, Far 1 u v ∧ z ≤ right v := by
  have gu := PR.P_gt hu
  have up (t : ℕ) : P t < P (t+1) := RO.P_lt_iff.mpr (Nat.lt_succ_self t)
  have su := up u
  have bu : P (u+1) ≤ P u+2 := by rw [P_succ]; unfold val; split_ifs <;> omega
  constructor
  · intro f
    rcases Nat.lt_or_ge z (x+2) with c | c
    · exact ⟨u,le_rfl,empty_one u,by unfold left at *; unfold right; omega⟩
    obtain ⟨u',v,u2,uv,_,hx,hz,h⟩ := parent_loss (by unfold left at l; omega) c
    have f1 := (h 0).mp f
    have zr : z ≤ right v := by rcases hz with rfl | rfl <;> unfold right <;> omega
    have low : u' ≤ u := by
      by_contra! q
      have := P_mono (show u+1 ≤ u' by omega)
      rcases hx with rfl | rfl <;> unfold left at * <;> omega
    have high : u ≤ u'+1 := by
      by_contra! q
      have := P_mono (show u'+1+1 ≤ u by omega)
      have := up (u'+1)
      have := up u'
      rcases hx with rfl | rfl <;> unfold left at * <;> omega
    rcases (show u = u' ∨ u = u'+1 by omega) with rfl | rfl
    · exact ⟨v,uv,f1,zr⟩
    · have : u'+1 ≤ v := by
        by_contra! q
        obtain rfl : v = u' := by omega
        have := up v
        rcases hx with rfl | rfl <;> unfold left right at * <;> omega
      exact ⟨v,this,f1.sub (by omega) this le_rfl,zr⟩
  · rintro ⟨v,uv,f,zr⟩
    exact ((far_pad (by omega) uv).mpr f).sub l xz zr

#print axioms jump_light
#print axioms slip_iff_fault
#print axioms endpoint
end Kol.Weight
