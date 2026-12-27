import KolakoskiCore.DZCycle
import KolakoskiCore.DZRate

/-! limit-laws, Section 4.2: some power of the window matrix of a cycle with a free step is positive. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ Kol.DZ.Ray
open Kol.OM (MinSub)

variable {x z : ℤ → Bool} {Y Y' : Sh BX} {c : Hi BX} {R p : ℕ}

/-- The sites of an n-tile have the same n-th derivative. -/
lemma tile_const (n : ℕ) (hx : x ∈ Xs) {j : ℤ} (hj : TZ.tl n x ≤ j ∧ j < th n x) :
    DD^[n] (zsh j x) = DD^[n] x := by
  induction n generalizing x j with
  | zero =>
    have : j = 0 := by simp only [TZ.tl,th] at hj; omega
    subst this; rw [zsh_zero]
  | succ n ih =>
    have hN := noTri_of_mem_Xs hx
    obtain ⟨k,hk⟩ := exists_inRun hN j
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hk.DD_eq hN,
      ih (DD_mem_Xs hx) (idx_mem hx hk hj)]

lemma tile_long (n : ℕ) (hx : x ∈ Xs) (h : DD^[n] x 0 = true) :
    (Ray.lm n : ℤ) ≤ th n x-TZ.tl n x := by
  have e := ln_eq n hx
  rw [TZ.ln] at e
  have e : th n x-TZ.tl n x = (Lty (kz n x) : ℤ) := by exact_mod_cast e
  rw [e,kz,h]
  have := Ray.lm_le (ps n x)
  rw [length_ps] at this
  exact_mod_cast this

lemma lm_unbounded (N : ℕ) : ∃ M, ∀ n ≥ M, N ≤ Ray.lm n := by
  have h : ∀ᶠ n : ℕ in atTop, (6/5 : ℝ) < (Ray.lm n : ℝ)^((n : ℝ)⁻¹) :=
    Ray.tendsto_lm.eventually (lt_mem_nhds (by linarith [Ray.rate_bounds.1]))
  have h' : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ (6/5 : ℝ)^n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually_ge_atTop _
  obtain ⟨M,hM⟩ := (h.and (h'.and (eventually_ge_atTop 1))).exists_forall_of_atTop
  refine ⟨M,fun n hn => ?_⟩
  obtain ⟨a,b,n1⟩ := hM n hn
  have q := pow_le_pow_left₀ (by norm_num) a.le n
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at q
  exact_mod_cast b.trans q

/-- In a minimal subsystem every window occurs in every long enough stretch. -/
lemma syndetic {A : Set (ℤ → Bool)} (hA : MinSub A) (R : ℕ) :
    ∃ N : ℕ, ∀ y ∈ A, ∀ x ∈ A, ∃ a : ℤ, -N ≤ a ∧ a ≤ N ∧ win R (zsh a x) = win R y := by
  classical
  have one (w : Wd R) : ∃ N : ℕ, (∃ y ∈ A, win R y = w) →
      ∀ x ∈ A, ∃ a : ℤ, -N ≤ a ∧ a ≤ N ∧ win R (zsh a x) = w := by
    by_cases h : ∃ y ∈ A, win R y = w
    · obtain ⟨y,hy,rfl⟩ := h
      obtain ⟨t,ht⟩ := hA.closed.isCompact.elim_finite_subcover
        (fun a : ℤ => zsh a ⁻¹' (win R ⁻¹' {win R y}))
        (fun a => (isClopen_win _).isOpen.preimage (OM.continuous_zsh a)) (fun x hx => by
          obtain ⟨a,ha⟩ := hA.occurs (OM.wd_mem_Lg hy (-R) (2*R+1)) hx
          rw [length_wd] at ha
          refine mem_iUnion.2 ⟨a+R,win_eq.2 ?_⟩
          rw [Bl,Bl,wd_zsh,← ha]
          congr 1; ring)
      refine ⟨t.sup Int.natAbs,fun _ x hx => ?_⟩
      obtain ⟨a,ha,h⟩ := mem_iUnion₂.1 (ht hx)
      have := Finset.le_sup (f := Int.natAbs) ha
      exact ⟨a,by omega,by omega,h⟩
    · exact ⟨0,fun k => absurd k h⟩
  choose N hN using one
  refine ⟨Finset.univ.sup N,fun y hy x hx => ?_⟩
  obtain ⟨a,h1,h2,h3⟩ := hN (win R y) ⟨y,hy,rfl⟩ x hx
  have := Finset.le_sup (f := N) (Finset.mem_univ (win R y))
  exact ⟨a,by omega,by omega,h3⟩

/-- The window of a point is counted in the row of its derivative. -/
lemma Mt_one (h : T Y' = Y) (hR : Det Y Y' R) (hx : x ∈ Y'.1) :
    1 ≤ Mt Y Y' R (win R (DD x)) (win R x) := by
  classical
  have X := Y'.2.sub hx
  have hN := noTri_of_mem_Xs X
  have hz : DD x ∈ Y.1 := by rw [← h]; exact ⟨x,hx,rfl⟩
  rw [Mt_win hR hz]
  have q : hd x ∈ Q (hd x 0) := ⟨zsh_mem_Xs X _,isRS_hd hN,rfl⟩
  have l : lf (hd x 0) (DD x) = hd x := lf_Dz q
  have al : DD x ∈ Al Y' (hd x 0) := by
    change lf _ _ ∈ Y'.1
    rw [l]; exact (OM.inv_all Y'.2.inv _ _).2 hx
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (hd x 0)))
  rw [l]
  rcases st_cases x with ⟨s,e⟩ | ⟨s,_⟩
  · refine le_trans ?_ (Nat.le_add_left _ _)
    have k : zsh 1 (hd x) = x := by rw [hd,zsh_zsh,s]; exact zsh_zero x
    have tw : DD x ∈ TwA := by
      change decide (hd x (rs (hd x) 0) = hd x (rs (hd x) 0+1)) = true
      rw [rs_zero,decide_eq_true_eq,hd,zsh_apply,zsh_apply,s]
      exact e
    rw [ite_eq_left ⟨⟨al,tw⟩,by rw [k]⟩]
  · refine le_trans ?_ (Nat.le_add_right _ _)
    have k : hd x = x := by rw [hd,s]; exact zsh_zero x
    rw [ite_eq_left ⟨al,by rw [k]⟩]

lemma DD_mem (c : Hi BX) (i : ℕ) (hx : x ∈ (c.1 (i+1)).1) : DD x ∈ (c.1 i).1 := by
  rw [← c.2 i]; exact ⟨x,hx,rfl⟩

lemma Pm_one (n : ℕ) (hR : ∀ i, Det (c.1 i) (c.1 (i+1)) R) (hx : x ∈ (c.1 n).1) :
    1 ≤ Pm c R n (win R (DD^[n] x)) (win R x) := by
  induction n generalizing x with
  | zero => simp [Pm]
  | succ n ih =>
    have e : Pm c R (n+1) = Pm c R n*Mt (c.1 n) (c.1 (n+1)) R := by simp [Pm,List.range_succ]
    rw [e,Matrix.mul_apply,Function.iterate_succ_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (win R (DD x))))
    exact Nat.mul_le_mul (ih (DD_mem c n hx)) (Mt_one (c.2 n) (hR n) hx)

lemma onto (c : Hi BX) (i n : ℕ) (hz : z ∈ (c.1 i).1) : ∃ x ∈ (c.1 (i+n)).1, DD^[n] x = z := by
  induction n generalizing z with
  | zero => exact ⟨z,hz,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,e⟩ := ih hz
    have hy : y ∈ (T (c.1 (i+n+1))).1 := by rw [c.2]; exact hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,hx,e⟩

/-- **Some power of T is positive**: after enough steps every window descends to every window. -/
theorem positive (hm : ∀ i, MinSub (c.1 i).1) (hR : ∀ i, Det (c.1 i) (c.1 (i+1)) R) {q : ℕ}
    (hs : DZ.Sym (c.1 (q+1)).1) : ∃ M, ∀ n ≥ M, c.1 n = c.1 0 →
      ∀ z ∈ (c.1 0).1, ∀ y ∈ (c.1 0).1, 1 ≤ Pm c R n (win R z) (win R y) := by
  obtain ⟨N,hN⟩ := syndetic (hm 0) R
  obtain ⟨M,hM⟩ := lm_unbounded (2*N+1)
  refine ⟨q+1+M,fun n hn e z hz y hy => ?_⟩
  obtain ⟨z',h',e'⟩ := onto c 0 q hz
  rw [zero_add] at h'
  have X' := (c.1 q).2.sub h'
  have h1 : lf true z' ∈ (c.1 (q+1)).1 := lift_both hs (by rw [c.2]; exact h') true
  have Q1 := lf_mem X' true
  obtain ⟨x,hx,ex⟩ := onto c (q+1) (n-(q+1)) h1
  rw [show q+1+(n-(q+1)) = n by omega] at hx
  have X := (c.1 n).2.sub hx
  have L := tile_long (n-(q+1)) X (by rw [ex]; exact Q1.2.2)
  have L' := hM (n-(q+1)) (by omega)
  set l := TZ.tl (n-(q+1)) x
  have hx0 : zsh (l+N) x ∈ (c.1 0).1 := by
    rw [← e]; exact (OM.inv_all (c.1 n).2.inv _ _).2 hx
  obtain ⟨a,a1,a2,a3⟩ := hN y hy _ hx0
  rw [zsh_zsh] at a3
  have t := tile_const (n-(q+1)) X (j := l+N+a) ⟨by omega,by omega⟩
  have d : DD^[n] (zsh (l+N+a) x) = z := by
    have s : DD^[n] (zsh (l+N+a) x) = DD^[q+1] (DD^[n-(q+1)] (zsh (l+N+a) x)) := by
      rw [← Function.iterate_add_apply,show q+1+(n-(q+1)) = n by omega]
    rw [s,t,ex,Function.iterate_succ_apply,
      DD_of_isRS Q1.2.1,Dz_lf X',e']
  have k := Pm_one n hR (x := zsh (l+N+a) x) ((OM.inv_all (c.1 n).2.inv _ _).2 hx)
  rw [d] at k
  have a3' : win R (zsh (l+N+a) x) = win R y := by
    rw [← a3,add_comm a]
  rwa [a3'] at k

end Kol.Ll
#print axioms Kol.Ll.positive
