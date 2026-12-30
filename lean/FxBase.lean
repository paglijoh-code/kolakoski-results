import CtFair
import CaSix
import SrWord

/-!
# structure/fixed-columns, §1 and Lemmas 1, 2: crossing maps, shares, the survival tree

A column is a ray `R = ℕ → Bool`; `false` is the letter 1, `true` the letter 2, and `fm` is the
law with fair independent digits (the note's μ).

* `gw V`: the crossing map g_V as a permutation of the columns; `gw_cons` is (3).
* `Wr V s m`: the word W_m, `Le V s m`: its length L_m. `fixes_iff`: V fixes s iff all L_m are even.
* `fixn n V`: the share fix_n(V); `ff V`: the share f(V) = μ(Fix g_V). `EE`: the statement (E).
* `Zm V m`: the number Z_m of the survival tree.
-/

namespace Kol.Fx
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl cp Agr Cy fm cons)
open scoped Kol.Ca
open Kol.Ca (eg cy)

/-! ### Crossing maps -/

/-- The crossing map of a word: g_V = g_{v_r}⋯g_{v₁}. -/
def gw : List Bool → Equiv.Perm R
  | [] => 1
  | c::V => gw V*eg c

lemma gw_nil : gw [] = 1 := rfl
lemma gw_cons' (c : Bool) (V : List Bool) : gw (c::V) = gw V*eg c := rfl
lemma gw_one (c : Bool) : gw [c] = eg c := one_mul _
lemma gw_app (U V : List Bool) : gw (U++V) = gw V*gw U := by
  induction U with
  | nil => exact (mul_one _).symm
  | cons c U ih => rw [cons_append,gw_cons',ih,gw_cons',mul_assoc]

lemma pre_gw (n : ℕ) (V : List Bool) (s : R) : ρ n (gw V s) = Bf V (ρ n s) := by
  induction V generalizing s with
  | nil => exact (Bf_nil_left _).symm
  | cons c V ih =>
    show ρ n (gw V (DZ.Ray.g c s)) = _
    rw [ih,DZ.Ray.pre_g,← singleton_append (l := V),Bf_append]

lemma ext_pre {x y : R} (h : ∀ n, ρ n x = ρ n y) : x = y :=
  DZ.Ray.eq_of_agr fun n => Ca.pre_agr.1 (h n)

lemma pre_cons' (n : ℕ) (a : Bool) (u : R) : ρ (n+1) (cons a u) = a::ρ n u := by
  rw [DZ.Ray.pre_cons]; rfl

/-- **(3)**: g_V(au) = a′·g_{I_a(V)}(u). -/
theorem gw_cons (V : List Bool) (a : Bool) (u : R) :
    gw V (cons a u) = cons (a ^^ V.length.bodd) (gw (E a V) u) := by
  refine ext_pre fun n => ?_
  cases n with
  | zero => rfl
  | succ n => rw [pre_gw,pre_cons',pre_cons',pre_gw]; rfl

/-- **(2)**. -/
theorem eg_cons (c a : Bool) (u : R) : eg c (cons a u) = cons (!a) (((eg a)^(val c) : Equiv.Perm R) u) := by
  rw [← gw_one c,gw_cons]
  cases c <;> cases a <;> rfl

lemma len_E (a : Bool) (V : List Bool) : (E a V).length = valsum V := by
  induction V generalizing a with
  | nil => rfl
  | cons c V ih => rw [E,length_append,length_replicate,ih,valsum_cons]

lemma Wf_ap (w s t : List Bool) : Wf w (s++t) = Wf (Wf w s) t := by
  induction s generalizing w with
  | nil => rfl
  | cons a s ih => exact ih _

/-- The word W_m of the column s. -/
def Wr (V : List Bool) (s : R) (m : ℕ) : List Bool := Wf V (ρ m s)
/-- Its length L_m. -/
def Le (V : List Bool) (s : R) (m : ℕ) : ℕ := (Wr V s m).length

lemma Wr_zero (V : List Bool) (s : R) : Wr V s 0 = V := rfl
lemma Wr_succ (V : List Bool) (s : R) (m : ℕ) : Wr V s (m+1) = E (s m) (Wr V s m) := by
  rw [Wr,DZ.Ray.pre_succ,Wf_ap]; rfl
lemma Wr_cons (V : List Bool) (a : Bool) (u : R) (m : ℕ) :
    Wr V (cons a u) (m+1) = Wr (E a V) u m := by rw [Wr,pre_cons']; rfl
lemma Le_zero (V : List Bool) (s : R) : Le V s 0 = V.length := rfl
/-- L_{m+1} = χ(W_m). -/
lemma Le_succ (V : List Bool) (s : R) (m : ℕ) : Le V s (m+1) = valsum (Wr V s m) := by
  rw [Le,Wr_succ,len_E]

/-- Crossing V changes the digit number m (from 0) if and only if L_m is odd. -/
theorem gw_digit (V : List Bool) (s : R) (m : ℕ) : gw V s m = (s m ^^ (Le V s m).bodd) := by
  induction m generalizing V s with
  | zero =>
    conv_lhs => rw [← DZ.Ray.cons_tl s,gw_cons]
    rfl
  | succ m ih =>
    conv_lhs => rw [← DZ.Ray.cons_tl s,gw_cons]
    conv_rhs => rw [← DZ.Ray.cons_tl s,Le,Wr_cons]
    exact ih _ _

lemma bodd_even {n : ℕ} : n.bodd = false ↔ Even n := by
  rw [Nat.even_iff,Nat.mod_two_of_bodd]; cases n.bodd <;> simp

/-- **V fixes s if and only if all lengths L₀, L₁, … are even.** -/
theorem fixes_iff (V : List Bool) (s : R) : gw V s = s ↔ ∀ m, Even (Le V s m) := by
  rw [funext_iff]
  refine forall_congr' fun m => ?_
  rw [gw_digit,← bodd_even]
  cases s m <;> cases (Le V s m).bodd <;> simp

lemma fixes_cons (V : List Bool) (a : Bool) (u : R) :
    gw V (cons a u) = cons a u ↔ Even V.length ∧ gw (E a V) u = u := by
  rw [gw_cons,← bodd_even]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have := congrFun h 0
      revert this; show (a ^^ _) = a → _
      cases a <;> cases V.length.bodd <;> simp
    · have := congrArg tl h
      exact this
  · rintro ⟨h,k⟩; rw [h,k,Bool.xor_false]

/-- **Below a prefix that it fixes, g_V acts as g_{W_m}.** -/
theorem below (V : List Bool) (m : ℕ) (s : R) (h : ∀ i < m, Even (Le V s i)) :
    ∀ n, gw V s (m+n) = gw (Wr V s m) (fun k => s (m+k)) n := by
  induction m generalizing V s with
  | zero => intro n; simp only [Nat.zero_add]; rfl
  | succ m ih =>
    intro n
    have e := DZ.Ray.cons_tl s
    have h' : ∀ i < m, Even (Le (E (s 0) V) (tl s) i) := fun i hi => by
      have := h (i+1) (by omega)
      rw [← e] at this; rwa [Le,Wr_cons] at this
    have := ih (E (s 0) V) (tl s) h' n
    conv_lhs => rw [← e,gw_cons]
    conv_rhs => rw [← e,Wr_cons]
    rw [show m+1+n = (m+n)+1 by omega]
    refine this.trans ?_
    refine congrArg (fun z => gw (Wr (E (s 0) V) (tl s) m) z n) (funext fun k => ?_)
    show s (m+k+1) = _
    rw [show m+1+k = (m+k)+1 by omega]; rfl

/-- **Words of odd length fix no column.** -/
theorem odd_none {V : List Bool} (h : Odd V.length) (s : R) : gw V s ≠ s := fun e =>
  (Nat.not_even_iff_odd.2 h) ((fixes_iff V s).1 e 0)

/-! ### Maps that preserve the law -/

/-- The permutations that keep the length of the common prefix. -/
def Au : Subgroup (Equiv.Perm R) where
  carrier := {e | ∀ n x y, Agr n (e x) (e y) ↔ Agr n x y}
  mul_mem' := fun ha hb n x y => (ha n _ _).trans (hb n x y)
  one_mem' := fun _ _ _ => Iff.rfl
  inv_mem' := fun {a} ha n x y => by
    rw [← ha n]; simp

lemma eg_Au (c : Bool) : eg c ∈ Au := fun n x y =>
  ⟨fun h => by have := DZ.Ray.gi_congr (c := c) h; rwa [show eg c x = DZ.Ray.g c x from rfl,
    show eg c y = DZ.Ray.g c y from rfl,DZ.Ray.gi_g,DZ.Ray.gi_g] at this,DZ.Ray.g_congr⟩

/-- The group G generated by g₁ and g₂. -/
def GG : Subgroup (Equiv.Perm R) := Subgroup.closure (range eg)
lemma eg_GG (c : Bool) : eg c ∈ GG := Subgroup.subset_closure ⟨c,rfl⟩
lemma GG_le : GG ≤ Au := (Subgroup.closure_le _).2 (by rintro _ ⟨c,rfl⟩; exact eg_Au c)
lemma gw_GG (V : List Bool) : gw V ∈ GG := by
  induction V with
  | nil => exact one_mem _
  | cons c V ih => exact mul_mem ih (eg_GG c)

/-- J: exchange the letters 1 and 2 in all digits. -/
def JJ : Equiv.Perm R := Ca.ec
lemma JJ_app (x : R) (n : ℕ) : JJ x n = !x n := rfl
lemma JJ_Au : JJ ∈ Au := fun n x y => by
  refine forall₂_congr fun k _ => ?_
  rw [JJ_app,JJ_app]; simp

lemma Au_meas {e : Equiv.Perm R} (h : e ∈ Au) : Measurable e :=
  (DZ.Ray.continuous_of_agr fun n => ⟨n,fun x y => (h n x y).2⟩).measurable
lemma Au_cont {e : Equiv.Perm R} (h : e ∈ Au) : Continuous e :=
  DZ.Ray.continuous_of_agr fun n => ⟨n,fun x y => (h n x y).2⟩

lemma Au_mp {e : Equiv.Perm R} (h : e ∈ Au) : MeasurePreserving e fm fm := by
  refine ⟨Au_meas h,DZ.Ray.ext_Cy fun n v => ?_⟩
  rw [Measure.map_apply (Au_meas h) (DZ.Ray.measurableSet_Cy _ _)]
  have : e ⁻¹' Cy n v = Cy n (e⁻¹ v) := by
    ext u
    rw [mem_preimage,DZ.Ray.mem_Cy,DZ.Ray.mem_Cy,← h n u]; simp
  rw [this,DZ.Ray.fm_Cy,DZ.Ray.fm_Cy]

/-- The columns that a map fixes. -/
def Fz (e : Equiv.Perm R) : Set R := {u | e u = u}
lemma mem_Fz {e : Equiv.Perm R} {u : R} : u ∈ Fz e ↔ e u = u := Iff.rfl
lemma Fz_closed {e : Equiv.Perm R} (h : e ∈ Au) : IsClosed (Fz e) :=
  isClosed_eq (Au_cont h) continuous_id
lemma Fz_meas {e : Equiv.Perm R} (h : e ∈ Au) : MeasurableSet (Fz e) := (Fz_closed h).measurableSet

/-- **f(V)** = μ(Fix g_V). -/
noncomputable def ff (V : List Bool) : ℝ := fm.real (Fz (gw V))
/-- **(E)**: f(V) = 0 for every word V (words are nonempty). -/
def EE : Prop := ∀ V : List Bool, V ≠ [] → ff V = 0

lemma ff_nonneg (V : List Bool) : 0 ≤ ff V := measureReal_nonneg
lemma ff_le_one (V : List Bool) : ff V ≤ 1 := measureReal_le_one
lemma gw_Au (V : List Bool) : gw V ∈ Au := GG_le (gw_GG V)

/-- The first digit is fair and independent of the others. -/
lemma fm_real_half {S : Set R} (h : MeasurableSet S) :
    fm.real S = (fm.real (cons false ⁻¹' S)+fm.real (cons true ⁻¹' S))/2 := by
  have e : fm S = 2⁻¹*(fm (cons false ⁻¹' S)+fm (cons true ⁻¹' S)) := by
    conv_lhs => rw [Ct.fm_half]
    rw [smul_apply,add_apply,Measure.map_apply (Ct.measurable_cons _) h,
      Measure.map_apply (Ct.measurable_cons _) h,smul_eq_mul]
  rw [measureReal_def,e,ENNReal.toReal_mul,ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _),ENNReal.toReal_inv]
  simp only [measureReal_def,ENNReal.toReal_ofNat]; ring

/-- By (3), f(V) is the mean of f(I₁(V)) and f(I₂(V)) for |V| even. -/
theorem ff_mean {V : List Bool} (h : Even V.length) :
    ff V = (ff (E false V)+ff (E true V))/2 := by
  rw [ff,fm_real_half (Fz_meas (gw_Au V))]
  have : ∀ a, cons a ⁻¹' Fz (gw V) = Fz (gw (E a V)) := fun a => by
    ext u; rw [mem_preimage,mem_Fz,mem_Fz,fixes_cons]; simp [h]
  rw [this,this]; rfl
theorem ff_odd {V : List Bool} (h : Odd V.length) : ff V = 0 := by
  have : Fz (gw V) = ∅ := eq_empty_of_forall_notMem fun s hs => odd_none h s hs
  rw [ff,this,measureReal_empty]

/-! ### fix_n -/

/-- **fix_n(V)**: the share of the strings of n digits that V fixes. -/
noncomputable def fixn (n : ℕ) (V : List Bool) : ℝ := Sr.pr n fun s => Bf V s = s

lemma meas_pre (n : ℕ) (E : List Bool → Prop) : MeasurableSet {x : R | E (ρ n x)} := by
  refine IsClosed.measurableSet (isClosed_of_closure_subset fun x hx => ?_)
  obtain ⟨y,hy,h⟩ := mem_closure_iff.1 hx (Cy n x)
    (by
      have : Cy n x = ⋂ k ∈ Finset.range n, {y : R | y k = x k} := by
        ext y; simp [DZ.Ray.mem_Cy,DZ.Ray.Agr]
      rw [this]
      refine isOpen_biInter_finset fun k _ => ?_
      have c : Continuous fun y : R => y k := continuous_apply k
      exact c.isOpen_preimage {x k} (isOpen_discrete _))
    (DZ.Ray.mem_Cy.2 DZ.Ray.Agr.rfl')
  show E (ρ n x)
  rw [← Ca.pre_agr.2 (DZ.Ray.mem_Cy.1 hy)]; exact h

/-- Counting strings and measuring columns agree. -/
lemma pr_fm (n : ℕ) (E : List Bool → Prop) : Sr.pr n E = fm.real {x : R | E (ρ n x)} := by
  classical
  induction n generalizing E with
  | zero =>
    rw [Sr.pr_zero]
    by_cases h : E []
    · rw [ite_eq_left h,show {x : R | E (ρ 0 x)} = univ from eq_univ_of_forall fun _ => h,
        probReal_univ]
    · rw [ite_eq_right h,show {x : R | E (ρ 0 x)} = ∅ from
        eq_empty_of_forall_notMem fun _ => h,measureReal_empty]
  | succ n ih =>
    rw [Sr.pr_succ,ih,ih,fm_real_half (meas_pre _ _)]
    simp only [← pre_cons']; rfl

/-- V fixes the first n digits of s. -/
lemma fixn_fm (n : ℕ) (V : List Bool) :
    fixn n V = fm.real {s : R | ρ n (gw V s) = ρ n s} := by
  rw [fixn,pr_fm]; simp only [pre_gw]

/-- fix_n(V) does not increase in n. -/
theorem fixn_anti (V : List Bool) : Antitone fun n => fixn n V := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [fixn_fm,fixn_fm]
  refine measureReal_mono (h := ?_) (measure_ne_top _ _)
  intro s h
  exact Ca.pre_agr.2 ((Ca.pre_agr.1 h).mono (by omega))

/-- **f(V) = lim fix_n(V).** -/
theorem fixn_tendsto (V : List Bool) : Tendsto (fun n => fixn n V) atTop (𝓝 (ff V)) := by
  have e : Fz (gw V) = ⋂ n, {s : R | ρ n (gw V s) = ρ n s} := by
    ext s
    rw [mem_iInter]
    exact ⟨fun h n => congrArg _ h,fun h => ext_pre h⟩
  have := tendsto_measure_iInter_atTop (μ := fm)
    (s := fun n => {s : R | ρ n (gw V s) = ρ n s})
    (fun n => by
      have := meas_pre n fun s => Bf V s = s
      simp only [← pre_gw] at this; exact this.nullMeasurableSet)
    (antitone_nat_of_succ_le fun n s h => Ca.pre_agr.2 ((Ca.pre_agr.1 h).mono (by omega)))
    ⟨0,measure_ne_top _ _⟩
  rw [← e] at this
  simp only [fixn_fm]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this

lemma ff_le_fixn (n : ℕ) (V : List Bool) : ff V ≤ fixn n V :=
  (fixn_anti V).le_of_tendsto (fixn_tendsto V) n
end Kol.Fx
#print axioms Kol.Fx.fixn_tendsto
