import EfBase
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! early-forks, Theorem 3: the first fork at t and the runs of cuts with new strings. -/
namespace Kol.Ef
open List Function Filter Kol.Hist Kol.Fr
variable {i j m n t p q x y : ℕ}

/-- A marked cut: 1 ≤ p < f_t, and the string c_t(p) is new. -/
def Mk (t p : ℕ) : Prop := 1 ≤ p ∧ (p:ℕ∞) < ft t ∧ ∀ q, 1 ≤ q → q < p → phs t q ≠ phs t p

/-- The first cuts of the runs of marked cuts. -/
def St (t p : ℕ) : Prop := Mk t p ∧ ¬ Mk t (p-1)

/-- r_t: the number of maximal sets of successive marked cuts (each is counted at its first cut). -/
noncomputable def rt (t : ℕ) : ℕ := {p | St t p}.ncard

/-- L_t: the least j with D_j ≥ 2^t. -/
noncomputable def Lt (t : ℕ) : ℕ := sInf {j | 2^t ≤ Ds j}

lemma Lt_spec (t : ℕ) : 2^t ≤ Ds (Lt t) := by
  have ne : {j | 2^t ≤ Ds j}.Nonempty := ⟨2^t,by
    have := F_iter_big 1 (2^t); change 2^t ≤ Fr.F^[2^t] 1; omega⟩
  exact Nat.sInf_mem ne

/-- The bound for L_t in (4). -/
theorem Lt_le (t : ℕ) : Lt t ≤ ⌈t*Real.log 2/Real.log (4/3)⌉₊ := by
  refine Nat.sInf_le ?_
  change 2^t ≤ Ds _
  have l0 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have h := Nat.le_ceil (t*Real.log 2/Real.log (4/3))
  generalize ⌈t*Real.log 2/Real.log (4/3)⌉₊ = j at h ⊢
  rw [div_le_iff₀ l0,← Real.log_pow,← Real.log_pow] at h
  have := (Real.log_le_log_iff (by positivity) (by positivity)).1 h
  exact_mod_cast this.trans (Ds_bounds j).1

lemma Mk_inj : Set.InjOn (phs t) {p | Mk t p} := by
  intro x hx y hy e
  rcases lt_trichotomy x y with l | l | l
  · exact absurd e (hy.2.2 x hx.1 l)
  · exact l
  · exact absurd e.symm (hx.2.2 y hy.1 l)

lemma Mk_finite (t : ℕ) : {p | Mk t p}.Finite :=
  Set.Finite.of_finite_image ((words_finite t).subset fun u hu => by
    obtain ⟨x,-,rfl⟩ := hu; exact length_phs t x) Mk_inj

lemma Mk_card (t : ℕ) : {p | Mk t p}.ncard ≤ 2^t := by
  rw [← Mk_inj.ncard_image]; exact phs_ncard t _

lemma Mk_one (ht : 1 ≤ t) : Mk t 1 := ⟨le_rfl,two_le_ft ht,fun q h1 h2 => by omega⟩

/-- r_t ≤ B_t+1. -/
theorem rt_le (t : ℕ) : rt t ≤ (Bt t).ncard+1 := by
  have fin : {p | St t p}.Finite := (Mk_finite t).subset fun _ h => h.1
  have a : ({p | St t p} \ {1}).ncard ≤ (Bt t).ncard := by
    -- before a later run starts, the string at p-1 has been followed by another letter
    have key : ∀ p, St t p → p ≠ 1 → ∃ q, 1 ≤ q ∧ q < p-1 ∧ phs t q = phs t (p-1) ∧ k q ≠ k (p-1) := by
      intro p h ne
      obtain ⟨⟨p1,p2,p3⟩,h'⟩ := h
      have lt : ((p-1:ℕ):ℕ∞) < ft t := (Nat.cast_le.2 (Nat.sub_le p 1)).trans_lt p2
      by_contra! no
      refine h' ⟨by omega,lt,fun q q1 q2 e => ?_⟩
      have := (step (t := t) (no q q1 q2 e)).2 e
      rw [show p-1+1 = p by omega] at this
      exact p3 (q+1) (by omega) (by omega) this
    refine Set.ncard_le_ncard_of_injOn (fun p => phs t (p-1)) ?_ ?_ (Bt_finite t)
    · rintro p ⟨h,ne⟩
      obtain ⟨q,q1,q2,e,l⟩ := key p h ne
      have p2 := h.1.2.1
      exact ⟨q,p-1,q1,by omega,(Nat.cast_lt.2 (by omega : q < p)).trans p2,
        (Nat.cast_le.2 (Nat.sub_le p 1)).trans_lt p2,e,rfl,l⟩
    · have no : ∀ p p', St t p → p ≠ 1 → St t p' → p < p' → phs t (p-1) ≠ phs t (p'-1) := by
        intro p p' h ne h' l e
        obtain ⟨q,q1,q2,e1,l1⟩ := key p h ne
        have n3 := h'.1.2.2
        have p1 := h.1.1
        have : k q = k (p'-1) ∨ k (p-1) = k (p'-1) := by
          revert l1; cases k q <;> cases k (p-1) <;> cases k (p'-1) <;> simp
        rcases this with c | c
        · have := (step (t := t) c).2 (e1.trans e)
          rw [show p'-1+1 = p' by omega] at this
          exact n3 (q+1) (by omega) (by omega) this
        · have := (step (t := t) c).2 e
          rw [show p'-1+1 = p' by omega,show p-1+1 = p by omega] at this
          exact n3 p p1 l this
      rintro x ⟨hx,x1⟩ y ⟨hy,y1⟩ e
      rcases lt_trichotomy x y with l | l | l
      · exact absurd e (no x y hx x1 hy l)
      · exact l
      · exact absurd e.symm (no y x hy y1 hx l)
  have b := Set.ncard_le_ncard_sdiff_add_ncard {p | St t p} {1}
  rw [Set.ncard_singleton] at b
  unfold rt; omega

/-- Short gaps: a marked cut in (m, F(m)], if F(m) < f_t. -/
lemma gap (ht : 1 ≤ t) (hf : ∃ x y, Fork t x y) (hm : 1 ≤ m) (h : (Fr.F m:ℕ∞) < ft t) :
    ∃ p, m < p ∧ p ≤ Fr.F m ∧ Mk t p := by
  by_contra! no
  obtain ⟨x,y,f⟩ := hf
  refine f.2 (col_iff.1 (closure ht hm (fun x y hx hy =>
    no_fork ((Nat.cast_le.2 hx).trans_lt h) ((Nat.cast_le.2 hy).trans_lt h)) ?_ x y f.1) _)
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro p1 p2
    by_cases c : p ≤ m
    · exact ⟨p,p1,c,rfl⟩
    have := no p (by omega) p2
    unfold Mk at this
    push Not at this
    obtain ⟨q,q1,q2,e⟩ := this p1 ((Nat.cast_le.2 p2).trans_lt h)
    obtain ⟨r,r1,r2,e'⟩ := ih q q2 q1 (by omega)
    exact ⟨r,r1,r2,e.symm.trans e'⟩

/-- F(x+d) ≥ F(x)+d, iterated. -/
lemma F_iter_add (j x d : ℕ) : Fr.F^[j] x+d ≤ Fr.F^[j] (x+d) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have := F_iter_lt (show x+d < x+d+1 by omega) j
    rw [← Nat.add_assoc,← Nat.add_assoc]
    omega

/-- The first fork is at or below F^r(V), V the number of marked cuts. -/
theorem fork_le (ht : 1 ≤ t) (hf : ∃ x y, Fork t x y) :
    ft t ≤ (Fr.F^[rt t] {p | Mk t p}.ncard:ℕ) := by
  classical
  have top : ft t ≠ ⊤ := by
    obtain ⟨x,y,f⟩ := hf
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ft_le f (le_max_left x y) (le_max_right x y))
  obtain ⟨f,hfe⟩ := ENat.ne_top_iff_exists.1 top
  have f2 : 1 < f := by have := two_le_ft ht; rw [← hfe] at this; exact_mod_cast this
  have lt : ∀ {x : ℕ}, x < f → (x:ℕ∞) < ft t := fun h => by rw [← hfe]; exact Nat.cast_lt.2 h
  have mono : ∀ j {x y}, x ≤ y → Fr.F^[j] x ≤ Fr.F^[j] y := fun j x y h => by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have := F_iter_add j x d; omega
  have inv : ∀ x, 1 ≤ x → x < f → ∃ e c, Mk t e ∧ e ≤ x ∧ (∀ p, e < p → p ≤ x → ¬ Mk t p) ∧
      x ≤ Fr.F e ∧ Nat.count (St t) (x+1) = c+1 ∧ e ≤ Fr.F^[c] (Nat.count (Mk t) (x+1)) := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base =>
      intro _
      have m1 := Mk_one ht
      have m0 : ¬ Mk t 0 := fun h => by have := h.1; omega
      have s1 : St t 1 := ⟨m1,m0⟩
      have s0 : ¬ St t 0 := fun h => m0 h.1
      refine ⟨1,0,m1,le_rfl,fun p a b => by omega,(F_big 1).le,?_,?_⟩
      · simp [Nat.count_succ,s1,s0]
      · simp [Nat.count_succ,m1,m0]
    | succ x hx ih =>
      intro hxf
      obtain ⟨e,c,me,ex,no,xe,hc,he⟩ := ih (by omega)
      by_cases mx : Mk t (x+1)
      · have V := Nat.count_succ (Mk t) (x+1)
        rw [ite_eq_left mx] at V
        have C := Nat.count_succ (St t) (x+1)
        by_cases m' : Mk t x
        · have s : ¬ St t (x+1) := fun h => h.2 m'
          rw [ite_eq_right s] at C
          have : e = x := by
            by_contra ne; exact no x (by omega) le_rfl m'
          subst this
          refine ⟨e+1,c,mx,le_rfl,fun p a b => by omega,(F_big _).le,by rw [C,hc],?_⟩
          rw [V]
          have := F_iter_add c (Nat.count (Mk t) (e+1)) 1
          omega
        · have s : St t (x+1) := ⟨mx,m'⟩
          rw [ite_eq_left s] at C
          have near : x+1 ≤ Fr.F e := by
            by_contra! l
            obtain ⟨p,p1,p2,mp⟩ := gap ht hf me.1 (lt (by omega : Fr.F e < f))
            exact no p p1 (by omega) mp
          refine ⟨x+1,c+1,mx,le_rfl,fun p a b => by omega,(F_big _).le,by rw [C,hc],?_⟩
          rw [V,iterate_succ_apply']
          refine near.trans (mono 1 (he.trans (mono c (Nat.le_succ _))))
      · have V := Nat.count_succ (Mk t) (x+1)
        rw [ite_eq_right mx] at V
        have C := Nat.count_succ (St t) (x+1)
        rw [ite_eq_right (fun h : St t (x+1) => mx h.1)] at C
        have no' : ∀ p, e < p → p ≤ x+1 → ¬ Mk t p := fun p a b => by
          rcases b.lt_or_eq with l | rfl
          · exact no p a (by omega)
          · exact mx
        refine ⟨e,c,me,by omega,no',?_,by rw [C]; exact hc,by rw [V]; exact he⟩
        by_contra! l
        obtain ⟨p,p1,p2,mp⟩ := gap ht hf me.1 (lt (by omega : Fr.F e < f))
        exact no' p p1 (by omega) mp
  obtain ⟨e,c,me,ex,no,xe,hc,he⟩ := inv (f-1) (by omega) (by omega)
  rw [show f-1+1 = f by omega] at hc he
  have card : ∀ (Q : ℕ → Prop), (∀ p, Q p → Mk t p) → Nat.count Q f = {p | Q p}.ncard := by
    intro Q hQ
    rw [Nat.count_eq_card_filter_range,← Set.ncard_coe_finset]
    congr 1
    ext p
    rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    have := (hQ p h).2.1
    rw [← hfe] at this
    exact Nat.cast_lt.1 this
  rw [card _ fun _ h => h.1] at hc
  rw [card _ fun _ h => h] at he
  have last : f ≤ Fr.F e := by
    by_contra! l
    obtain ⟨p,p1,p2,mp⟩ := gap ht hf me.1 (lt l)
    exact no p p1 (by omega) mp
  have rc : rt t = c+1 := hc
  rw [← hfe,rc,iterate_succ_apply']
  exact Nat.cast_le.2 (last.trans (mono 1 he))

/-- Theorem 3. -/
theorem theorem_three (ht : 1 ≤ t) (hf : ∃ x y, Fork t x y) :
    J t ≤ (rt t+Lt t:ℕ) ∧ rt t ≤ (Bt t).ncard+1 ∧ Lt t ≤ ⌈t*Real.log 2/Real.log (4/3)⌉₊ := by
  refine ⟨J_iff.2 (ft_iff.1 ((fork_le ht hf).trans (Nat.cast_le.2 ?_))),rt_le t,Lt_le t⟩
  have a : Ds (rt t+Lt t) = Fr.F^[rt t] (Ds (Lt t)) := iterate_add_apply _ _ _ _
  rw [a]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ((Mk_card t).trans (Lt_spec t))
  rw [hd]
  have := F_iter_add (rt t) {p | Mk t p}.ncard d
  omega
end Kol.Ef
