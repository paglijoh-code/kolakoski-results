import KolakoskiCore.DZNear
import KolakoskiCore.DZDens

/-!
# The contact set: types, lengths and packings

Public note: `results/returns/contact-set`, Section 1. A type is a letter `s` (`true` is 2) and a
ray `v`. `Ln n s v` is `L_n(s, v)`, `lh c h` is the packing value of depth at most `h` when a vertex
at depth `d` has weight `c^d`, and `ll c` is its supremum. The note's `l` is `ll qa`, where
`qa = 2/3`; its `l^β` is `ll β⁻¹`.
-/

namespace Kol
namespace Ct
open List DZ DZ.Ray Filter Topology
open scoped ENNReal NNReal

/-- `L_n(s, v)`. -/
def Ln (n : ℕ) (s : Bool) (v : R) : ℕ := (W s (Ray.pre n v)).length

/-- The row at depth `n+1` is the rows at depth `n` below the children. -/
lemma W_succ (n : ℕ) (s : Bool) (v : R) : W s (Ray.pre (n+1) v) =
    W (v 0) (Ray.pre n (tl v)) ++ if s then W (v 0) (Ray.pre n (Ray.g (v 0) (tl v))) else [] := by
  rw [pre_cons, pre_g]
  cases s
  · simp only [Bool.false_eq_true, ite_false, List.append_nil]; rfl
  · simp only [ite_true]; exact Wf_append [v 0] [v 0] _

lemma Ln_zero (s : Bool) (v : R) : Ln 0 s v = 1 := rfl

lemma Ln_succ (n : ℕ) (s : Bool) (v : R) : Ln (n+1) s v =
    Ln n (v 0) (tl v) + if s then Ln n (v 0) (Ray.g (v 0) (tl v)) else 0 := by
  rw [Ln, W_succ, List.length_append]; cases s <;> rfl

lemma Ln_LL (n : ℕ) (v : R) : Ln n true v = LL n v := by rw [LL, Wt_eq_W]; rfl

lemma Ln_congr {n : ℕ} {s : Bool} {v w : R} (h : Agr n v w) : Ln n s v = Ln n s w := by
  rw [Ln, Ln, pre_agr h]

lemma Ln_pos (n : ℕ) : ∀ (s : Bool) (v : R), 0 < Ln n s v := by
  induction n with
  | zero => intro s v; exact Nat.one_pos
  | succ n ih => intro s v; rw [Ln_succ]; exact Nat.add_pos_left (ih _ _) _

/-- **Lemma 1.1(a).** Crossing a letter flips the letter `j` exactly when `L_j` is odd. -/
theorem one_a (j : ℕ) : ∀ (t : Bool) (x : R), Ray.g t x j = (x j ^^ (Ln j t x).bodd) := by
  induction j with
  | zero => intro t x; rw [g_zero, Ln_zero]; cases x 0 <;> rfl
  | succ j ih =>
    intro t x
    change tl (Ray.g t x) j = (tl x j ^^ _)
    rw [tl_g, Ln_succ]
    cases t
    · simp only [Bool.false_eq_true, ite_false, add_zero]; exact ih _ _
    · simp only [ite_true, Nat.bodd_add]; rw [ih, ih, Bool.xor_assoc]

/-- The types of the letters of the word `w`, when the first one has the ray `x`. -/
def tys : List Bool → R → List (Bool × R)
  | [], _ => []
  | s :: w, x => (s, x) :: tys w (Ray.g s x)

/-- The children of a type. -/
def kids (t : Bool × R) : List (Bool × R) :=
  (t.2 0, tl t.2) :: if t.1 then [(t.2 0, Ray.g (t.2 0) (tl t.2))] else []

lemma kids_tys (w : List Bool) : ∀ x : R, (tys w x).flatMap kids = tys (E (x 0) w) (tl x) := by
  induction w with
  | nil => intro x; rfl
  | cons s w ih =>
    intro x
    rw [tys, List.flatMap_cons, ih, g_zero, tl_g]
    cases s
    · simp only [Bool.false_eq_true, ite_false]; rfl
    · simp only [ite_true]; rfl

/-- The types in row `n` below a type. -/
def row (n : ℕ) (t : Bool × R) : List (Bool × R) := (fun L => L.flatMap kids)^[n] [t]

lemma iter_tys (n : ℕ) : ∀ (w : List Bool) (x : R),
    (fun L : List (Bool × R) => L.flatMap kids)^[n] (tys w x) =
      tys (Wf w (Ray.pre n x)) (tl^[n] x) := by
  induction n with
  | zero => intro w x; rfl
  | succ n ih =>
    intro w x
    rw [Function.iterate_succ_apply, kids_tys, ih, pre_cons, Function.iterate_succ_apply]; rfl

/-- **Lemma 1.1(b)** and the statement about rays in Lemma 3.1: the letters of row `n` are the
letters of `W_n`, the first has the ray `σ^n v`, and each later one has the ray of its predecessor
crossed by the predecessor's letter. -/
theorem one_b (n : ℕ) (s : Bool) (v : R) : row n (s, v) = tys (W s (Ray.pre n v)) (tl^[n] v) :=
  iter_tys n [s] v

lemma tys_fst (w : List Bool) : ∀ x : R, (tys w x).map Prod.fst = w := by
  induction w with
  | nil => intro x; rfl
  | cons s w ih => intro x; rw [tys, List.map_cons, ih]

lemma row_length (n : ℕ) (s : Bool) (v : R) : (row n (s, v)).length = Ln n s v := by
  rw [one_b, ← List.length_map Prod.fst, tys_fst]; rfl

/-! ### The reflection -/

/-- **Lemma 1.1(c)**, first half: `ρ = C ∘ g`. -/
theorem rho_eq (v : R) : rho v = cp (Ray.g true v) := by
  rw [← cons_tl (cp (Ray.g true v)), tl_cp, tl_g, rho]
  simp

/-- **Lemma 1.1(c)**: reflection reverses every row. -/
theorem W_rho (n : ℕ) (v : R) : W true (Ray.pre n (rho v)) = (W true (Ray.pre n v)).reverse := by
  rw [rho_eq, pre_cp, pre_g]; exact Wf_reverse [true] _

lemma pre_eq_agr {n : ℕ} {v w : R} : Ray.pre n v = Ray.pre n w ↔ Agr n v w := ⟨pre_inj, pre_agr⟩

/-- The cylinder of the rays that begin with the word `p`. -/
def Cw (p : List Bool) : Set R := {v | Ray.pre p.length v = p}

/-- **Lemma 1.1(c)**: reflection exchanges `[1121]` and `[1211]`. -/
theorem rho_swap (v : R) :
    rho v ∈ Cw [false, true, false, false] ↔ v ∈ Cw [false, false, true, false] := by
  have h : ∀ p : List Bool, p.length = 4 → (rhoL p = [false, true, false, false] ↔
      p = [false, false, true, false]) := by
    intro p hp
    match p, hp with
    | [a, b, c, d], _ => revert a b c d; decide
  exact (by rw [Cw, Set.mem_ofPred_eq, pre_rho]; exact h _ (Ray.length_pre _ _))

/-! ### Packing values -/

/-- `2/3`. -/
noncomputable def qa : ℝ≥0∞ := ((2 / 3 : ℝ≥0) : ℝ≥0∞)

/-- The indicator of the doubles. -/
noncomputable def Ib (s : Bool) (_ : R) : ℝ≥0∞ := if s then 1 else 0

/-- `c` times the sum over the children. -/
noncomputable def Tc (c : ℝ≥0∞) (f : Bool → R → ℝ≥0∞) (s : Bool) (v : R) : ℝ≥0∞ :=
  c * (f (v 0) (tl v) + if s then f (v 0) (Ray.g (v 0) (tl v)) else 0)

/-- `l_h`. -/
noncomputable def lh (c : ℝ≥0∞) : ℕ → Bool → R → ℝ≥0∞
  | 0 => Ib
  | h + 1 => fun s v => max (Ib s v) (Tc c (lh c h) s v)

/-- `l = sup_h l_h`. -/
noncomputable def ll (c : ℝ≥0∞) (s : Bool) (v : R) : ℝ≥0∞ := ⨆ h, lh c h s v

/-- The contact set. -/
def Con : Set R := {v | ll qa true v = 1}

variable {c c' : ℝ≥0∞} {f f' : Bool → R → ℝ≥0∞}

lemma Tc_mono (hc : c ≤ c') (hf : ∀ s v, f s v ≤ f' s v) (s : Bool) (v : R) :
    Tc c f s v ≤ Tc c' f' s v := by
  refine mul_le_mul' hc (add_le_add (hf _ _) ?_)
  split_ifs
  · exact hf _ _
  · exact le_rfl

lemma lh_step (c : ℝ≥0∞) (h : ℕ) : ∀ s v, lh c h s v ≤ lh c (h+1) s v := by
  induction h with
  | zero => intro s v; exact le_max_left _ _
  | succ h ih => intro s v; exact max_le_max le_rfl (Tc_mono le_rfl ih s v)

lemma lh_mono (c : ℝ≥0∞) (s : Bool) (v : R) : Monotone fun h => lh c h s v :=
  monotone_nat_of_le_succ fun h => lh_step c h s v

lemma lh_c_mono (hc : c ≤ c') (h : ℕ) : ∀ s v, lh c h s v ≤ lh c' h s v := by
  induction h with
  | zero => intro s v; exact le_rfl
  | succ h ih => intro s v; exact max_le_max le_rfl (Tc_mono hc ih s v)

lemma ll_c_mono (hc : c ≤ c') (s : Bool) (v : R) : ll c s v ≤ ll c' s v :=
  iSup_mono fun h => lh_c_mono hc h s v

lemma lh_le_ll (c : ℝ≥0∞) (h : ℕ) (s : Bool) (v : R) : lh c h s v ≤ ll c s v :=
  le_iSup (fun h => lh c h s v) h

lemma one_le_lh (c : ℝ≥0∞) (h : ℕ) (v : R) : 1 ≤ lh c h true v :=
  (lh_mono c true v (Nat.zero_le h) : lh c 0 true v ≤ _)

lemma one_le_ll (c : ℝ≥0∞) (v : R) : 1 ≤ ll c true v := (one_le_lh c 0 v).trans (lh_le_ll c 0 _ _)

/-- `l = max(I, T l)`. -/
theorem ll_eq (c : ℝ≥0∞) (s : Bool) (v : R) : ll c s v = max (Ib s v) (Tc c (ll c) s v) := by
  have h1 : ll c s v = ⨆ h, lh c (h+1) s v :=
    ((lh_mono c s v).iSup_nat_add 1).symm
  have h2 : Tc c (ll c) s v = ⨆ h, Tc c (lh c h) s v := by
    unfold Tc
    rw [← ENNReal.mul_iSup]
    congr 1
    cases s
    · simp only [Bool.false_eq_true, ite_false, add_zero]; rfl
    · simp only [ite_true]
      exact ENNReal.iSup_add_iSup_of_monotone (lh_mono c _ _) (lh_mono c _ _)
  rw [h1, h2, sup_iSup]; rfl

lemma Tc_ll_le (c : ℝ≥0∞) (s : Bool) (v : R) : Tc c (ll c) s v ≤ ll c s v := by
  conv_rhs => rw [ll_eq]
  exact le_max_right _ _

lemma iter_le (h : ∀ s v, Tc c f s v ≤ f s v) (n : ℕ) : ∀ s v, (Tc c)^[n] f s v ≤ f s v := by
  induction n with
  | zero => intro s v; exact le_rfl
  | succ n ih =>
    intro s v
    rw [Function.iterate_succ_apply']
    exact (Tc_mono le_rfl ih s v).trans (h s v)

/-- **Lemma 1.2(c)**: `T^n l ≤ l`. -/
theorem iter_ll_le (c : ℝ≥0∞) (n : ℕ) (s : Bool) (v : R) : (Tc c)^[n] (ll c) s v ≤ ll c s v :=
  iter_le (Tc_ll_le c) n s v

/-- `T^n f` is `c^n` times the sum of `f` over row `n`. -/
theorem iter_row (c : ℝ≥0∞) (f : Bool → R → ℝ≥0∞) (n : ℕ) : ∀ (s : Bool) (v : R),
    (Tc c)^[n] f s v = c^n * ((row n (s, v)).map fun t => f t.1 t.2).sum := by
  have key : ∀ (n : ℕ) (L : List (Bool × R)),
      (((fun L => L.flatMap kids)^[n] L).map fun t => f t.1 t.2).sum * c^n =
        (L.map fun t => (Tc c)^[n] f t.1 t.2).sum := by
    intro n
    induction n with
    | zero => intro L; simp
    | succ n ih =>
      intro L
      rw [Function.iterate_succ_apply, pow_succ, ← mul_assoc, ih]
      induction L with
      | nil => simp
      | cons t L ihL =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, add_mul, ihL, List.map_cons,
          List.sum_cons]
        congr 1
        rw [Function.iterate_succ_apply', Tc, mul_comm]
        obtain ⟨s, v⟩ := t
        cases s <;> simp [kids]
  intro s v
  rw [mul_comm, row, key]; simp

/-- `Z_n = T^n 1`. -/
theorem iter_one (c : ℝ≥0∞) (n : ℕ) (s : Bool) (v : R) :
    (Tc c)^[n] (fun _ _ => 1) s v = c^n * (Ln n s v : ℝ≥0∞) := by
  rw [iter_row, ← row_length]; simp

lemma g_agr {n : ℕ} {a : Bool} {v w : R} (h : Agr n v w) : Agr n (Ray.g a v) (Ray.g a w) :=
  g_congr h

/-- **Lemma 1.2(c)**: `l_h` depends on the first `h` letters of the ray only. -/
theorem lh_congr (c : ℝ≥0∞) (h : ℕ) : ∀ {s : Bool} {v w : R}, Agr h v w →
    lh c h s v = lh c h s w := by
  induction h with
  | zero => intro s v w _; rfl
  | succ h ih =>
    intro s v w e
    have e1 := e.tl
    change max _ (c * _) = max _ (c * _)
    rw [e 0 (by omega), ih e1, ih (g_congr e1)]; rfl

/-! ### The mirror image of a type -/

lemma g_mir (a : Bool) (u : R) : Ray.g a (cp (Ray.g a u)) = cp u := by
  have h := cp_g_cp a (Ray.g a u)
  rw [gi_g] at h
  rw [← cp_cp (Ray.g a (cp (Ray.g a u))), h]

lemma lh_mir (c : ℝ≥0∞) (h : ℕ) : ∀ (s : Bool) (x : R),
    lh c h s (cp (Ray.g s x)) = lh c h s x := by
  induction h with
  | zero => intro s x; rfl
  | succ h ih =>
    intro s x
    change max _ (c * _) = max _ (c * _)
    have e0 : cp (Ray.g s x) 0 = x 0 := by simp
    rw [e0, tl_cp, tl_g]
    cases s
    · simp only [Bool.false_eq_true, ite_false]; rw [ih]; rfl
    · simp only [ite_true]
      rw [ih, g_mir, ih, add_comm]; rfl

/-- **Lemma 1.2(f)** for the packing values. -/
theorem lh_rho (c : ℝ≥0∞) (h : ℕ) (v : R) : lh c h true (rho v) = lh c h true v := by
  rw [rho_eq, lh_mir]

theorem ll_rho (c : ℝ≥0∞) (v : R) : ll c true (rho v) = ll c true v :=
  iSup_congr fun h => lh_rho c h v

theorem rho_contact {v : R} : rho v ∈ Con ↔ v ∈ Con := by
  rw [Con, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ll_rho]

end Ct
end Kol
#print axioms Kol.Ct.lh_rho
#print axioms Kol.Ct.iter_one
