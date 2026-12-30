import BcMain
import SeedTransport

/-!
# structure/balanced-columns: Corollary 2

Public note `results/structure/balanced-columns/NOTE.md`, Section 1.3. Few forks force long walks
over every exchange pair. `row A i` is the set of the sequences Δ^i x, x ∈ A (up to a shift), so
`row A 1` is the set Y of the note and `row A (i+1)` belongs to Δ^i y, y ∈ Y. The range of a walk is
the greatest |D(w)| over the blocks w.
-/

namespace Kol.Bc
open Finset Filter Topology Oa
open Kol.Strips Kol.OM Kol.DZ Kol.TZ
open Kol.FS (Ms flip)

/-- The derivative of a minimal subsystem of X_K. -/
def dK (A : Ms FC.Yh) : Ms FC.Yh := FS.der (W := FC.Yh) (FS.dc_base BY) A

/-- The i-th derivative. -/
def row (A : Ms FC.Yh) (i : ℕ) : Ms FC.Yh := dK^[i] A

lemma row_up (A : Ms FC.Yh) (i : ℕ) : (row A (i+1)).1 = DD '' (row A i).1 := by
  rw [row,Function.iterate_succ_apply']; rfl

/-- One row up. -/
lemma up_word {A : Ms FC.Yh} {i a b : ℕ} (a1 : 1 ≤ a) (ab : a ≤ b)
    (h : seg (P a-1) (P b+1) ∈ Lg (row A i).1) : seg a b ∈ Lg (row A (i+1)).1 := by
  rw [row_up]
  refine (Lg_DD (fun x hx => FS.DC.noTri (FS.dc_base BY) x ((row A i).2.1 hx))
    (row A i).2.2.inv).2 ⟨a.bodd,?_⟩
  have e : Fr a.bodd (seg a b) = seg (P a-1) (P b+1) := by
    have g := Seeds.padded_word a1 ab
    change seg (P a-1) (P b+1) = _ at g
    rw [g]
    have : (a.bodd ^^ (seg a b).length.bodd) = b.bodd := by
      rw [length_seg,← Nat.bodd_add,Nat.add_sub_cancel' ab]
    simp [Fr,Fx,this]
  rw [e]; exact h

lemma iter_add (n a t : ℕ) : P^[n] a+t ≤ P^[n] (a+t) := by
  have := (RO.P_strictMono.iterate n).add_le_nat t a
  rwa [Nat.add_comm t,Nat.add_comm t] at this

/-- All rows over a window that stands over Y, but for i letters on each side. -/
lemma rows_word {A : Ms FC.Yh} {k a b : ℕ} (ab : a+2*k ≤ b)
    (h : seg (P^[k] a) (P^[k] b) ∈ Lg (row A 1).1) : ∀ i ≤ k,
    seg (P^[k-i] a+i) (P^[k-i] b-i) ∈ Lg (row A (i+1)).1 := by
  intro i
  induction i with
  | zero => intro _; exact h
  | succ i ih =>
    intro hi
    have q := ih (by omega)
    obtain ⟨n,rfl⟩ : ∃ n, k = n+(i+1) := ⟨k-(i+1),by omega⟩
    rw [show n+(i+1)-i = n+1 by omega,Function.iterate_succ_apply',
      Function.iterate_succ_apply'] at q
    rw [show n+(i+1)-(i+1) = n by omega]
    have e1 := (iter_add n a (2*(n+(i+1)))).trans (P_iter_mono n ab)
    have e2 : P (P^[n] a)+(i+1) ≤ P (P^[n] a+(i+1)) := iter_add 1 _ _
    have e3 : P (P^[n] b-(i+1))+(i+1) ≤ P (P^[n] b-(i+1)+(i+1)) := iter_add 1 _ _
    rw [Nat.sub_add_cancel (by omega)] at e3
    have e4 : P (P^[n] a+(i+1)) ≤ P (P^[n] b-(i+1)) := P_mono (by omega)
    refine up_word (by omega) (by omega) (Lg_infix ?_ q)
    exact ⟨seg (P (P^[n] a)+i) (P (P^[n] a+(i+1))-1),seg (P (P^[n] b-(i+1))+1) (P (P^[n] b)-i),by
      rw [seg_append (by omega) (by omega),seg_append (by omega) (by omega)]⟩

lemma len_step {a b : ℕ} (ab : a ≤ b) :
    ((P b-P a : ℕ) : ℝ) = 3/2*((b-a : ℕ) : ℝ)+(d (seg a b) : ℝ)/2 := by
  have e := P_eq_add ab
  have f := valsum_eq (seg a b)
  have g := BD.d_eq (seg a b)
  rw [length_seg] at f g
  have h : P b-P a = b-a+(seg a b).count true := by omega
  have g' : (d (seg a b) : ℝ) = 2*((seg a b).count true : ℝ)-((b-a : ℕ) : ℝ) := by exact_mod_cast g
  rw [h,g']; push_cast; ring

/-- With bounded walks the mean lengths are powers of 3/2. -/
lemma mean_bdd {k : ℕ} {R : ℝ} (u : ℕ → ℕ)
    (h : ∀ n, ∀ j < k, |(d (seg (P^[j] (u n)) (P^[j] (u n+n))) : ℝ)| ≤ R) : ∀ j ≤ k,
    Tendsto (fun n : ℕ => ((P^[j] (u n+n)-P^[j] (u n) : ℕ) : ℝ)/n) atTop (𝓝 ((3/2)^j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Function.iterate_zero,id_eq,Nat.add_sub_cancel_left,pow_zero]
    rw [div_self this]
  | succ j ih =>
    intro hj
    have z : Tendsto (fun n : ℕ => (d (seg (P^[j] (u n)) (P^[j] (u n+n))) : ℝ)/2/n) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat R)
      rw [Real.norm_eq_abs,abs_div,abs_div,Nat.abs_cast,abs_two]
      have := h n j (by omega)
      have := abs_nonneg (d (seg (P^[j] (u n)) (P^[j] (u n+n))) : ℝ)
      gcongr
      linarith
    have t := ((ih (by omega)).const_mul (3/2)).add z
    rw [add_zero,← pow_succ'] at t
    refine t.congr fun n => ?_
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      len_step (P_iter_mono j (Nat.le_add_right _ _))]
    ring

/-- **Corollary 2.** {A, CA} is an exchange pair; R bounds the ranges of the walks of Δ^i y for y ∈ Y
and 1 ≤ i ≤ k. -/
theorem corollary_two (A : Ms FC.Yh) (hC : flip A.1 ⊆ FC.Yh) {k : ℕ} {R : ℝ} (R0 : 0 ≤ R)
    (hR : ∀ i, 1 ≤ i → i ≤ k → ∀ w ∈ Lg (row A (i+1)).1, |(d w : ℝ)| ≤ R) :
    (k : ℝ) ≤ (branches k).card*Real.logb 2 (6*(branches k).card^2*(1+R)) := by
  classical
  have win : ∀ M, ∃ u, (∀ t < M, phs k (u+t) ∈ branches k) ∧ ∀ j < k, ∀ x y, u ≤ x → x ≤ y →
      y ≤ u+M → |(d (seg (P^[j] x) (P^[j] y)) : ℝ)| ≤ R := by
    intro M
    obtain ⟨N,hN⟩ := forks_in k (M+2*k)
    obtain ⟨v,hv,l⟩ := FS.some_word (A := (row A 1).1) (row A 1).2.2.ne N
    obtain ⟨i,j,p,ei,ej⟩ := both_parities A.2.1 hC A.2.2.inv (v := v) ((row_up A 0) ▸ hv)
    obtain ⟨a,h1,h2⟩ := hN i j v.length l.ge (ei.trans ej.symm) p
    have g : P^[k] a ≤ P^[k] (a+(M+2*k)) := P_iter_mono k (by omega)
    have w : seg (P^[k] a) (P^[k] (a+(M+2*k))) ∈ Lg (row A 1).1 := by
      rcases h2 with ⟨l1,l2⟩ | ⟨l1,l2⟩
      · exact Lg_infix (ei ▸ seg_inner l1 g l2) hv
      · exact Lg_infix (ej ▸ seg_inner l1 g l2) hv
    refine ⟨a+k,fun t ht => ?_,fun j hj x y ux xy yu => ?_⟩
    · rw [Nat.add_assoc]; exact h1 _ (by omega)
    have q := rows_word (by omega) w (k-j) (by omega)
    rw [show k-(k-j) = j by omega] at q
    refine hR (k-j) (by omega) (by omega) _ (Lg_infix ?_ q)
    have e1 : P^[j] a+(k-j) ≤ P^[j] x := (iter_add j a (k-j)).trans (P_iter_mono j (by omega))
    have e2 : P^[j] y+(k-j) ≤ P^[j] (a+(M+2*k)) :=
      (iter_add j y (k-j)).trans (P_iter_mono j (by omega))
    have e3 : P^[j] x ≤ P^[j] y := P_iter_mono j xy
    exact ⟨seg (P^[j] a+(k-j)) (P^[j] x),seg (P^[j] y) (P^[j] (a+(M+2*k))-(k-j)),by
      rw [seg_append e1 e3,seg_append (e1.trans e3) (by omega)]⟩
  choose u h1 h2 using win
  let E : Finset (Ed k) := univ.filter fun e => e.1.1 ∈ branches k ∧ ∃ x, e = (fz k x,Kol.k x) ∧
    ∀ j < k, |(d (seg (P^[j] x) (P^[j] (x+1))) : ℝ)| ≤ R
  obtain ⟨x,hx,p,hl⟩ := circ_win (a := 1) (b := 2) (E := E) (β := 3/2)
    (fun n i => Kol.k (u n+i)) (fun n => fz k (u n)) (M := id) tendsto_id
    (fun n i hi => by
      rw [ph_K]
      exact mem_filter.mpr ⟨mem_univ _,h1 n i hi,u n+i,rfl,fun j hj =>
        h2 n j hj _ _ (by omega) (by omega) (by simp only [id_eq] at hi; omega)⟩)
    fun j hj => by
      refine (mean_bdd u (fun n j hj => h2 n j hj _ _ le_rfl (by omega) le_rfl) j hj).congr
        fun n => ?_
      rw [id_eq,wn_K,Ex_seg hj,length_seg]
  have := prop_four (a := 1) (b := 2) le_rfl (by norm_num) (by decide)
    (E := E) (V := Vt k (branches k))
    (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩)
    hx p (by norm_num at hl ⊢; exact hl) R0 fun e he j hj => ?_
  · rw [Vt_card fun _ => branches_length] at this; norm_num at this ⊢; exact this
  · obtain ⟨-,-,y,rfl,g⟩ := mem_filter.mp he
    rw [Ex_edge hj.le,sc_K]
    exact g j hj

end Kol.Bc
#print axioms Kol.Bc.corollary_two
