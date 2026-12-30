import AerFive
import CtFair

/-! The limit sequence `Φ(β)` of fair colours and the flips
(`results/measures/almost-every-row`, Section 1), and the zero–one law for the shift of the colours.

The colours are read from below: `β 0` is the letter `β₁` of the note, the last expansion. -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory
open Kol.Ct (fm_half lint_half measurable_cons)
open scoped ENNReal

variable {β γ : R} {n m : ℕ} {c : Bool} {u v w : List Bool}

/-- `n` expansions of the word `u`; the last one has first letter `β 0`. -/
def Ew (u : List Bool) : ℕ → R → List Bool
  | 0, _ => u
  | n + 1, β => E (β 0) (Ew u n (tl β))

/-- `W_n(1; β_n … β₁)`. -/
abbrev Uw (n : ℕ) (β : R) : List Bool := Ew [false] n β

lemma W_snoc' (u ts : List Bool) (b : Bool) : Wf u (ts ++ [b]) = E b (Wf u ts) := by
  induction ts generalizing u with
  | nil => rfl
  | cons t ts ih => exact ih _

lemma Ew_eq (u : List Bool) (n : ℕ) : ∀ β, Ew u n β = Wf u (pr n β).reverse := by
  induction n with
  | zero => intro β; rfl
  | succ n ih =>
    intro β
    have : pr (n + 1) β = β 0 :: pr n (tl β) := by
      simp [pr, DZ.Ray.pre, tl]
    rw [Ew, ih, this, reverse_cons]
    exact (W_snoc' _ _ _).symm

/-- The list form of `W_n(1; β_n … β₁)`. -/
lemma Uw_eq (n : ℕ) (β : R) : Uw n β = W false (pr n β).reverse := Ew_eq _ _ _

/-- The flips `τ^{(n)}`: `ta n β i` is the parity of the number of runs passed. -/
def ta : ℕ → R → R
  | 0, _ => fun _ => false
  | n + 1, β => Ray.cons (Uw n (tl β)).length.bodd (ta n (tl β))

/-- `β + τ`. -/
def xo (β τ : R) : R := fun i => β i ^^ τ i

/-- `β + τ^{(n)}`. -/
def fl (n : ℕ) (β : R) : R := xo β (ta n β)

/-- The formula of the note for the flips. -/
lemma ta_eq (n : ℕ) : ∀ β i, ta n β i = if i < n then (Uw (n - 1 - i) (tl^[i + 1] β)).length.bodd else false := by
  induction n with
  | zero => intro β i; rfl
  | succ n ih =>
    intro β i
    cases i with
    | zero => simp [ta, Ray.cons]
    | succ i =>
      rw [ta, Ray.cons, ih, Function.iterate_succ_apply]
      simp only [Nat.add_lt_add_iff_right, show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
      rfl

/-- Crossing: `W_n(11; v) = W_n(1; v) W_n(1; Av)`. -/
lemma cross (u : List Bool) (n : ℕ) : ∀ β, Ew (false :: u) n β = Uw n β ++ Ew u n (fl n β) := by
  induction n with
  | zero => intro β; rfl
  | succ n ih =>
    intro β
    rw [Ew, ih, E_append]; rfl

lemma Ew_prefix (h : u <+: v) (n : ℕ) : ∀ β, Ew u n β <+: Ew v n β := by
  induction n with
  | zero => intro _; exact h
  | succ n ih => intro β; exact E_prefix (ih _) _

lemma Ew_ne (h : u ≠ []) (n : ℕ) : ∀ β, Ew u n β ≠ [] := by
  induction n with
  | zero => intro _; exact h
  | succ n ih =>
    intro β hh
    have := le_length_E (β 0) (Ew u n (tl β))
    rw [show E (β 0) (Ew u n (tl β)) = [] from hh, length_nil, Nat.le_zero, length_eq_zero_iff] at this
    exact ih _ this

/-- From row 1 on, the words over the letters 1 and 2 begin alike. -/
lemma Ew_letter (c : Bool) (n : ℕ) : ∀ β, Uw (n + 1) β <+: Ew [c] (n + 1) β := by
  induction n with
  | zero => intro β; cases c
            · exact prefix_rfl
            · exact ⟨[β 0], rfl⟩
  | succ n ih => intro β; exact E_prefix (ih _) _

/-- The expansion at the top. -/
lemma Ew_top (u : List Bool) (n : ℕ) : ∀ β, Ew u (n + 1) β = Ew (E (β n) u) n β := by
  induction n with
  | zero => intro β; rfl
  | succ n ih => intro β; rw [Ew, ih, Ew]; rfl

lemma Uw_succ_prefix (h : 1 ≤ n) (β : R) : Uw n β <+: Uw (n + 1) β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Uw, Uw, Ew_top [false] (m + 1)]
  exact Ew_letter _ _ _

lemma Uw_mono (h : 1 ≤ n) (h' : n ≤ m) (β : R) : Uw n β <+: Uw m β := by
  induction m, h' using Nat.le_induction with
  | base => exact prefix_rfl
  | succ m hm ih => exact ih.trans (Uw_succ_prefix (h.trans hm) β)

lemma Ew_congr (u : List Bool) (n : ℕ) : ∀ {β γ}, Agr n β γ → Ew u n β = Ew u n γ := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro β γ h
    have h' : Agr n (tl β) (tl γ) := fun k hk => h (k + 1) (by omega)
    rw [Ew, Ew, h 0 n.succ_pos, ih h']

lemma ta_congr (n : ℕ) : ∀ {β γ}, Agr n β γ → ta n β = ta n γ := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro β γ h
    have h' : Agr n (tl β) (tl γ) := fun k hk => h (k + 1) (by omega)
    rw [ta, ta, ih h', Uw, Ew_congr _ _ h']

lemma fl_congr (h : Agr n β γ) : Agr n (fl n β) (fl n γ) := fun k hk => by
  rw [fl, fl, xo, xo, ta_congr n h, h k hk]

/-! ### The limit sequence -/

/-- Infinitely many letters 2 (almost sure). -/
def Gd (β : R) : Prop := ∀ N, ∃ n ≥ N, β n = true

lemma Gd.tl (h : Gd β) : Gd (tl β) := fun N => by
  obtain ⟨n, hn, e⟩ := h (N + 1)
  exact ⟨n - 1, by omega, by rw [DZ.Ray.tl, Nat.sub_add_cancel (by omega), e]⟩

lemma Gd.iter (h : Gd β) (m : ℕ) : Gd (DZ.Ray.tl^[m] β) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.tl

lemma cross' (a : Bool) (u : List Bool) (n : ℕ) : ∀ β, ∃ γ, Ew (a :: u) n β = Ew [a] n β ++ Ew u n γ := by
  induction n with
  | zero => intro β; exact ⟨β, rfl⟩
  | succ n ih =>
    intro β
    obtain ⟨γ, h⟩ := ih (tl β)
    refine ⟨Ray.cons (β 0 ^^ (Ew [a] n (tl β)).length.bodd) γ, ?_⟩
    rw [Ew, h, E_append]; rfl

lemma Uw_long (h : Gd β) (N : ℕ) : ∃ n ≥ 1, N ≤ (Uw n β).length := by
  induction N with
  | zero => exact ⟨1, le_rfl, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨n, hn, e⟩ := ih
    obtain ⟨m, hm, t⟩ := h n
    refine ⟨m + 1, by omega, ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (hn.trans hm)
    have b : Uw (r + 1 + 1) β = Ew [β r, β r] r β := by rw [Uw, Ew_top, t, Ew_top]; rfl
    have b' : Uw (r + 1) β = Ew [β r] r β := by rw [Uw, Ew_top]; rfl
    obtain ⟨γ, g⟩ := cross' (β r) [β r] r β
    have := (Uw_mono hn hm β).length_le
    have p := length_pos_of_ne_nil (Ew_ne (u := [β r]) (by simp) r γ)
    rw [b, g, length_append, ← b']; omega

open Classical in
/-- `Φ(β)`: the common continuation of the words `W_n(1; β_n … β₁)`. -/
noncomputable def Phi (β : R) : ℕ → Bool := fun k => decide (∃ n ≥ 1, (Uw n β)[k]? = some true)

lemma Phi_get (h : 1 ≤ n) {k : ℕ} (hk : k < (Uw n β).length) : (Uw n β)[k] = Phi β k := by
  have key : ∀ m ≥ 1, ∀ b, (Uw m β)[k]? = some b → b = (Uw n β)[k] := by
    intro m hm b hb
    obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.1 hb
    rcases le_total m n with t | t
    · rw [← e, (Uw_mono hm t β).getElem hk']
    · rw [← e, (Uw_mono h t β).getElem hk]
  classical
  rw [Phi]
  cases e : (Uw n β)[k]
  · symm; rw [decide_eq_false_iff_not]
    rintro ⟨m, hm, t⟩
    have := key m hm _ t
    rw [e] at this; exact absurd this (by simp)
  · symm; rw [decide_eq_true_iff]
    exact ⟨n, h, by rw [getElem?_eq_getElem hk, e]⟩

/-- `Φ(β)` begins with every `W_n(1; β_n … β₁)`. -/
lemma pr_Phi (h : 1 ≤ n) (β : R) : pr (Uw n β).length (Phi β) = Uw n β :=
  pr_of_prefix (fun _ hk => Phi_get h hk) rfl

lemma oy_Phi (h : Gd β) : Oy (Phi β) w ↔ ∃ n ≥ 1, w <:+: Uw n β := by
  rw [oy_iff]
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨n, hn, e⟩ := Uw_long h N
    refine ⟨n, hn, hN.trans ?_⟩
    rw [← pr_Phi hn]; exact (pr_prefix _ e).isInfix
  · rintro ⟨n, hn, e⟩; exact ⟨_, by rw [pr_Phi hn]; exact e⟩

lemma eq_of_pr {x y : ℕ → Bool} (h : ∀ N, ∃ n ≥ N, pr n x = pr n y) : x = y := by
  funext k
  obtain ⟨n, hn, e⟩ := h (k + 1)
  have a : k < (pr n x).length := by rw [len_pr]; omega
  have b : k < (pr n y).length := by rw [len_pr]; omega
  rw [← get_pr a, ← get_pr b]; simp only [e]

/-- `Φ(β) = E_{β₁}(Φ(σβ))`. -/
lemma Phi_Ex (h : Gd β) : Phi β = Ex (β 0) (Phi (tl β)) := by
  refine eq_of_pr fun N => ?_
  obtain ⟨n, hn, e⟩ := Uw_long h.tl N
  refine ⟨(Uw (n + 1) β).length, e.trans (le_length_E _ _), ?_⟩
  rw [pr_Phi (by omega)]
  have := pr_Ex (β 0) (Phi (tl β)) (Uw n (tl β)).length
  rw [pr_Phi hn] at this
  exact this.symm

/-- `Φ(β)` begins with the `n` expansions of each beginning of `Φ(σⁿβ)`. -/
lemma Phi_up (j n : ℕ) : ∀ {β}, Gd β →
    pr (Ew (pr j (Phi (tl^[n] β))) n β).length (Phi β) = Ew (pr j (Phi (tl^[n] β))) n β := by
  induction n with
  | zero => intro β _; rw [Function.iterate_zero, id, Ew, len_pr]
  | succ n ih =>
    intro β h
    rw [Function.iterate_succ_apply]
    have := pr_Ex (β 0) (Phi (tl β)) (Ew (pr j (Phi (tl^[n] (tl β)))) n (tl β)).length
    rw [ih h.tl, ← Phi_Ex h] at this
    exact this

lemma Phi_zero (β : R) : Phi β 0 = β 0 := (Phi_get (n := 1) le_rfl (k := 0) Nat.one_pos).symm

lemma smy_Phi (h : Gd β) : Smy (Phi β) := fun N => by
  obtain ⟨n, hn, e⟩ := (oy_Phi h).1 (oy_pr N (Phi β))
  refine DB.smooth_infix e ?_
  rw [Uw_eq]; exact smooth_W _ _

/-- Exchanging `β₁` gives the complement. -/
lemma Ex_not (c : Bool) (y : ℕ → Bool) : Ex (!c) y = co (Ex c y) := by
  refine eq_of_pr fun N => ⟨(E c (pr N y)).length, ?_, ?_⟩
  · have := le_length_E c (pr N y); rwa [len_pr] at this
  · have a : E (!c) (pr N y) = (E c (pr N y)).map (!·) := E_not _ _
    have b := pr_Ex (!c) y N
    rw [a, length_map] at b
    rw [pr_co, pr_Ex, b]

/-! ### The fair law -/

lemma isClopen_of_agr (n : ℕ) {S : Set R} (h : ∀ {β γ}, Agr n β γ → (β ∈ S ↔ γ ∈ S)) : IsClopen S := by
  let r : R → (Fin n → Bool) := fun β i => β i
  have hr : Continuous r := continuous_pi fun i => continuous_apply _
  have : S = r ⁻¹' (r '' S) := by
    ext β
    refine ⟨fun hb => ⟨β, hb, rfl⟩, ?_⟩
    rintro ⟨γ, hc, e⟩
    exact (h fun k hk => congrFun e ⟨k, hk⟩).1 hc
  rw [this]; exact (isClopen_discrete _).preimage hr

lemma cont_shift {f : R → R} (hf : Measurable f) : Measurable fun β => f (tl β) :=
  hf.comp Ct.measurable_tl'

/-- Averages split over the letter `β₁`. -/
lemma fm_split_two {S : Set R} (hS : MeasurableSet S) :
    fm S = 2⁻¹ * (fm (Ray.cons false ⁻¹' S) + fm (Ray.cons true ⁻¹' S)) := by
  conv_lhs => rw [fm_half]
  rw [smul_apply, add_apply, Measure.map_apply (measurable_cons _) hS,
    Measure.map_apply (measurable_cons _) hS, smul_eq_mul]

/-- Changing `β₁` by a function of the other letters preserves the fair law. -/
lemma fm_twist {s : R → Bool} (hs : Measurable s) {S : Set R} (hS : MeasurableSet S) :
    fm {β | Ray.cons (β 0 ^^ s (tl β)) (tl β) ∈ S} = fm S := by
  have m (i : Bool) : MeasurableSet (Ray.cons i ⁻¹' S) := measurable_cons i hS
  have t : MeasurableSet {β | s β = true} := hs (measurableSet_singleton true)
  have mm : Measurable fun β : R => Ray.cons (β 0 ^^ s (tl β)) (tl β) := by
    refine Measurable.of_eval fun k => ?_
    cases k with
    | zero =>
      exact (measurable_of_countable (fun p : Bool × Bool => p.1 ^^ p.2)).comp
        ((measurable_pi_apply 0).prodMk (hs.comp Ct.measurable_tl'))
    | succ k => exact measurable_pi_apply (k + 1)
  refine (fm_split_two (mm hS)).trans ?_
  rw [fm_split_two hS]
  congr 1
  have e (i : Bool) : Ray.cons i ⁻¹' {β | Ray.cons (β 0 ^^ s (tl β)) (tl β) ∈ S} =
      {β | Ray.cons (i ^^ s β) β ∈ S} := rfl
  change fm (Ray.cons false ⁻¹' {β | Ray.cons (β 0 ^^ s (tl β)) (tl β) ∈ S}) +
    fm (Ray.cons true ⁻¹' {β | Ray.cons (β 0 ^^ s (tl β)) (tl β) ∈ S}) = _
  rw [e, e]
  have p (i : Bool) : fm {β | Ray.cons (i ^^ s β) β ∈ S} =
      fm (Ray.cons (!i) ⁻¹' S ∩ {β | s β = true}) + fm (Ray.cons i ⁻¹' S \ {β | s β = true}) := by
    rw [← measure_inter_add_sdiff _ t]
    congr 2 <;> ext β <;> cases h : s β <;> simp [h]
  rw [p, p, ← measure_inter_add_sdiff (Ray.cons false ⁻¹' S) t,
    ← measure_inter_add_sdiff (Ray.cons true ⁻¹' S) t]
  simp only [Bool.not_false, Bool.not_true]
  ring

end Kol.Aer
