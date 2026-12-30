import CcBase
import KolakoskiCore.Squares
import KolakoskiCore.FitErrorConflict
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# How often one column can come back

In a word without cubes the commonest column stands at most `3 (e + 1)` times, where `e` counts the letters that are
not the usual ones for their column. The Kolakoski word has no cubes, so this holds for all its stretches.
-/

namespace Kol.Cc

open List

/-- No cube of a nonempty word. -/
def NoCube (W : List Bool) : Prop := ∀ u : List Bool, u ≠ [] → ¬ u ++ u ++ u <:+: W

/-- The number of visits of the column `x`. -/
def visits (W c x : List Bool) : ℕ := ((sites W c).map Prod.fst).count x

/-- The number of sites where the rule `f` guesses wrongly. -/
def wrong (f : List Bool → Bool) (W c : List Bool) : ℕ := (sites W c).countP fun s => s.2 != f s.1

/-- The map that follows the rule. -/
def step (f : List Bool → Bool) (c : List Bool) : List Bool := g (f c) c

lemma Bf_cons_word' (a : Bool) (W c : List Bool) : Bf (a :: W) c = Bf W (g a c) := by
  rw [← singleton_append, Bf_append]; rfl

/-- A stretch without wrong letters follows the map. -/
lemma right_eq (f : List Bool → Bool) (U : List Bool) : ∀ c, wrong f U c = 0 →
    U = (range U.length).map (fun i => f ((step f)^[i] c)) ∧
    (sites U c).map Prod.fst = (range U.length).map (fun i => (step f)^[i] c) ∧ Bf U c = (step f)^[U.length] c := by
  induction U with
  | nil => intro c _; exact ⟨rfl, rfl, Bf_nil_left c⟩
  | cons a U ih =>
    intro c h
    rw [wrong, sites, countP_cons] at h
    have ha : a = f c := by
      by_contra q
      have : ((a != f c) = true) := by simpa using q
      simp [this] at h
    have hs : g a c = step f c := by rw [ha]; rfl
    obtain ⟨h1, h2, h3⟩ := ih (g a c) (by unfold wrong; omega)
    rw [hs] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [length_cons, range_succ_eq_map, map_cons, map_map]
      change a :: U = f c :: _
      rw [← ha]
      exact congrArg (a :: ·) h1
    · rw [sites, map_cons, hs, h2, length_cons, range_succ_eq_map, map_cons, map_map]; rfl
    · rw [Bf_cons_word', hs, h3, length_cons, Function.iterate_succ_apply]

/-- Counting in a list of values. -/
lemma count_range (q : ℕ → List Bool) (x : List Bool) (n : ℕ) :
    ((range n).map q).count x = ((Finset.range n).filter fun i => q i = x).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range_succ, map_append, count_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : q n = x
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [ite_eq_right h]
      simp [h]

/-- In a stretch without wrong letters, followed by one letter, no column stands four times. -/
lemma stretch {f : List Bool → Bool} {U c : List Bool} (h0 : wrong f U c = 0) (hc : NoCube U) (a : Bool)
    (x : List Bool) : visits (U ++ [a]) c x ≤ 3 := by
  obtain ⟨h1, h2, h3⟩ := right_eq f U c h0
  have e : (sites (U ++ [a]) c).map Prod.fst = (range (U.length + 1)).map fun i => (step f)^[i] c := by
    rw [sites_append, map_append, h2, h3, range_succ, map_append]; rfl
  rw [visits, e, count_range]
  by_contra hh
  push Not at hh
  set T := (Finset.range (U.length + 1)).filter fun i => (step f)^[i] c = x with hT
  have ne : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j, hj⟩ : ∃ j, j = T.min' ne := ⟨_, rfl⟩
  have jm : j ∈ T := hj ▸ T.min'_mem ne
  have jx : (step f)^[j] c = x := (Finset.mem_filter.1 jm).2
  obtain ⟨p, hp⟩ : ∃ p, p = Function.minimalPeriod (step f) x := ⟨_, rfl⟩
  have dv : ∀ i ∈ T, ∃ t, i = j + p * t := by
    intro i hi
    have l : j ≤ i := hj ▸ T.min'_le i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    have q := (Finset.mem_filter.1 hi).2
    rw [add_comm, Function.iterate_add_apply, jx] at q
    obtain ⟨t, ht⟩ := Function.IsPeriodicPt.minimalPeriod_dvd (f := step f) (x := x) (n := d) q
    exact ⟨t, by rw [ht, hp]⟩
  have big : ∃ i ∈ T, j + 3 * p ≤ i ∧ 0 < p := by
    by_contra q
    push Not at q
    have sub : T ⊆ (Finset.range 3).image fun t => j + p * t := by
      intro i hi
      obtain ⟨t, rfl⟩ := dv i hi
      rw [Finset.mem_image]
      rcases Nat.eq_zero_or_pos p with p0 | p0
      · exact ⟨0, by simp, by rw [p0]; ring⟩
      · refine ⟨t, Finset.mem_range.2 ?_, rfl⟩
        by_contra t3
        have : p * 3 ≤ p * t := Nat.mul_le_mul_left p (by omega)
        have := q _ hi (by omega)
        omega
    have := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  obtain ⟨i, hi, l, p0⟩ := big
  have iU := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  obtain ⟨r, hr⟩ : ∃ r, U.length = j + (p + p + p + r) := ⟨U.length - (j + 3 * p), by omega⟩
  have per : (step f)^[p] x = x := by rw [hp]; exact Function.iterate_minimalPeriod
  set u := (range p).map fun t => f ((step f)^[t] x) with hu
  have s1 : ∀ t, f ((step f)^[j + t] c) = f ((step f)^[t] x) := fun t => by
    rw [add_comm, Function.iterate_add_apply, jx]
  have s2 : ∀ t, f ((step f)^[p + t] x) = f ((step f)^[t] x) := fun t => by
    rw [add_comm, Function.iterate_add_apply, per]
  have s3 : ∀ t, f ((step f)^[p + p + t] x) = f ((step f)^[t] x) := fun t => by
    rw [add_assoc, s2, s2]
  refine hc u (by intro q; have := congrArg length q; simp [hu] at this; omega) ?_
  refine ⟨(range j).map fun i => f ((step f)^[i] c),
    (range r).map fun t => f ((step f)^[j + (p + p + p + t)] c), ?_⟩
  conv_rhs => rw [h1, hr]
  simp only [range_add, map_append, map_map, Function.comp_def, s1, s2, s3, ← hu, append_assoc]

lemma NoCube.sub {U V : List Bool} (h : NoCube V) (s : U <:+: V) : NoCube U := fun u hu q => h u hu (q.trans s)

/-- The first wrong letter. -/
lemma split (f : List Bool → Bool) (W : List Bool) : ∀ c, wrong f W c = 0 ∨
    ∃ U a V, W = U ++ [a] ++ V ∧ wrong f U c = 0 ∧ wrong f W c = 1 + wrong f V (Bf (U ++ [a]) c) := by
  induction W with
  | nil => intro c; exact Or.inl rfl
  | cons a W ih =>
    intro c
    by_cases h : (a != f c) = true
    · refine Or.inr ⟨[], a, W, rfl, rfl, ?_⟩
      simp only [wrong, sites, countP_cons, nil_append, h, ite_true]
      rw [show Bf [a] c = g a c from rfl]; ring
    · have e : ∀ X, wrong f (a :: X) c = wrong f X (g a c) := fun X => by
        simp only [wrong, sites, countP_cons]
        rw [ite_eq_right h]; rfl
      rcases ih (g a c) with q | ⟨U, b, V, rfl, h1, h2⟩
      · exact Or.inl (by rw [e, q])
      · refine Or.inr ⟨a :: U, b, V, rfl, by rw [e, h1], ?_⟩
        rw [e, h2, cons_append, Bf_cons_word']

/-- **Theorem 4**, for every rule: a column stands at most `3 (e + 1)` times, where `e` counts the wrong guesses. -/
theorem visits_le (f : List Bool → Bool) {W : List Bool} (hW : NoCube W) (c x : List Bool) :
    visits W c x ≤ 3 * (wrong f W c + 1) := by
  induction hn : W.length using Nat.strong_induction_on generalizing W c with
  | _ n ih =>
    rcases split f W c with h | ⟨U, a, V, rfl, h1, h2⟩
    · have := stretch h hW false x
      rw [visits, sites_append, map_append, count_append] at this
      unfold visits; omega
    · have s := stretch h1 (hW.sub ⟨[], [a] ++ V, by simp⟩) a x
      have t := ih V.length (by rw [← hn]; simp; omega) (hW.sub ⟨U ++ [a], [], by simp⟩) (Bf (U ++ [a]) c) rfl
      have e : visits (U ++ [a] ++ V) c x = visits (U ++ [a]) c x + visits V (Bf (U ++ [a]) c) x := by
        unfold visits; rw [sites_append, map_append, count_append]
      rw [e, h2]; omega

/-- The usual letter of a column. -/
def usual (W c x : List Bool) : Bool := decide ((sites W c).count (x, false) < (sites W c).count (x, true))

/-- The number of letters that are not the usual ones for their columns. -/
def minority (W c : List Bool) : ℕ :=
  ∑ x : List.Vector Bool c.length, min ((sites W c).count (x.1, false)) ((sites W c).count (x.1, true))

/-- The wrong guesses, column by column. -/
lemma wrong_eq (f : List Bool → Bool) (W c : List Bool) :
    wrong f W c = ∑ x : List.Vector Bool c.length, (sites W c).count (x.1, !f x.1) := by
  classical
  have gen : ∀ L : List (List Bool × Bool), (∀ s ∈ L, s.1.length = c.length) →
      L.countP (fun s => s.2 != f s.1) = ∑ x : List.Vector Bool c.length, L.count (x.1, !f x.1) := by
    intro L hL
    induction L with
    | nil => simp
    | cons s L ih =>
      obtain ⟨y, a⟩ := s
      obtain ⟨v, rfl⟩ : ∃ v : List.Vector Bool c.length, v.1 = y := ⟨⟨y, hL _ mem_cons_self⟩, rfl⟩
      have e : ∀ x : List.Vector Bool c.length, ((v.1, a) :: L).count (x.1, !f x.1) =
          L.count (x.1, !f x.1) + if x = v then (if (a != f v.1) = true then 1 else 0) else 0 := by
        intro x
        rw [count_cons]
        congr 1
        by_cases h : x = v
        · subst h
          cases a <;> cases f x.1 <;> simp
        · have h' : v.1 ≠ x.1 := fun q => h (Subtype.ext q.symm)
          simp [h, h']
      rw [countP_cons, ih fun s hs => hL s (mem_cons_of_mem _ hs), Finset.sum_congr rfl fun x _ => e x,
        Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  exact gen _ (sites_fst W c)

/-- The rule of the usual letter makes the fewest mistakes. -/
lemma wrong_usual (W c : List Bool) : wrong (usual W c) W c = minority W c := by
  rw [wrong_eq, minority]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold usual
  by_cases h : (sites W c).count (x.1, false) < (sites W c).count (x.1, true)
  · rw [decide_eq_true h, Bool.not_true, min_eq_left h.le]
  · rw [decide_eq_false h, Bool.not_false, min_eq_right (not_lt.1 h)]

/-- **Theorem 4.** In a word without cubes every column stands at most `3 (e + 1)` times. -/
theorem theorem_4 {W : List Bool} (hW : NoCube W) (c x : List Bool) :
    (sites W c).count (x, false) + (sites W c).count (x, true) ≤ 3 * (minority W c + 1) := by
  have h := visits_le (usual W c) hW c x
  rw [wrong_usual] at h
  have := front_eq (sites W c) x
  unfold front tab at this
  unfold visits at h
  omega

/-- **Corollary 5.** Every rule makes at least `N / (3 * 2^k) - 1` mistakes. -/
theorem corollary_5 (f : List Bool → Bool) {W : List Bool} (hW : NoCube W) (c : List Bool) :
    W.length ≤ 2 ^ c.length * (3 * (wrong f W c + 1)) := by
  have h := length_eq_sum (sites W c) (sites_fst W c)
  have e : ∀ y : List.Vector Bool c.length, tab (sites W c) false y.1 + tab (sites W c) true y.1 ≤
      ((3 * (wrong f W c + 1) : ℕ) : ℤ) := fun y => by
    rw [← front_eq]; exact Int.ofNat_le.2 (visits_le f hW c y.1)
  have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => e y
  rw [← h, length_sites, Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_bool, nsmul_eq_mul] at this
  exact_mod_cast this

/-- The same as a quotient. -/
theorem corollary_5_div (f : List Bool → Bool) {W : List Bool} (hW : NoCube W) (c : List Bool) :
    (W.length : ℚ) / (3 * 2 ^ c.length) - 1 ≤ wrong f W c := by
  have h : (W.length : ℚ) ≤ 2 ^ c.length * (3 * (wrong f W c + 1)) := by exact_mod_cast corollary_5 f hW c
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

/-! ### The Kolakoski word has no cubes -/

theorem small_cubes : ([1, 2, 3].all fun p => (MR.cand (3 * p)).all fun w =>
    !(w.take (2 * p) == w.drop p)) = true := by decide +kernel

/-- The Kolakoski word contains no cube. -/
theorem no_rep {p a : ℕ} (hp : 0 < p) : ¬ SQ.Rep p a (a + 3 * p) := by
  intro h
  have sq : ∀ {q b : ℕ}, 0 < q → SQ.Rep q b (b + 2 * q) → q ∈ [1, 2, 3, 9, 27] := by
    intro q b hq hR
    refine SQ.square_length (a := b) hq ?_
    rw [SQ.seg_eq_map, SQ.seg_eq_map]
    refine map_congr_left fun t ht => ?_
    have := mem_range.1 ht
    rw [hR (b + t) (by omega) (by omega)]
    congr 1; omega
  have p3 : p ≤ 3 := by
    by_contra q
    have m := sq hp fun y h1 h2 => h y h1 (by omega)
    simp only [mem_cons, not_mem_nil, or_false] at m
    obtain ⟨r, a', b', h1, h2, h3, h4, h5, h6, h7, h8⟩ := SQ.down h hp (by omega)
    have e := h6 a' le_rfl h4
    have l : a' + 2 * r ≤ b' := by
      by_contra q
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h4
      have e2 := h6 (a' + s) (by omega) (by omega)
      have e3 := (strictMono_nat_of_lt_succ P_lt_succ : StrictMono P) (show a' + s < a' + r by omega)
      rw [show a' + s + r = a' + r + s by ring] at e2
      omega
    have m2 := sq h2 fun y h1 h2 => h5 y h1 (by omega)
    simp only [mem_cons, not_mem_nil, or_false] at m2
    have r2 : r = 2 := by omega
    subst r2
    have s0 := SQ.P_step a'
    have s1 := SQ.P_step (a' + 1)
    rw [show a' + 1 + 1 = a' + 2 from rfl] at s1
    omega
  have S := small_cubes
  simp only [all_eq_true] at S
  have := S p (by simp only [mem_cons, not_mem_nil, or_false]; omega) _ (MR.mem_cand (3 * p) (by omega) a)
  have t : (seg a (a + 3 * p)).take (2 * p) = (seg a (a + 3 * p)).drop p := by
    rw [SQ.seg_eq_map]
    refine ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [length_take, length_map, length_range, length_drop] at h1 h2
    simp only [getElem_take, getElem_drop, getElem_map, getElem_range]
    rw [h (a + i) (by omega) (by omega)]
    congr 1; omega
  rw [t] at this
  simp at this

/-- No stretch of the Kolakoski word contains a cube. -/
theorem noCube_seg (a b : ℕ) : NoCube (seg a b) := by
  rintro u hu ⟨s, t, h⟩
  have hp := length_pos_iff.2 hu
  have hl := congrArg length h
  simp only [length_append, length_seg] at hl
  refine no_rep (a := a + s.length) hp fun y h1 h2 => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  have val : ∀ j, j < b - a → (s ++ (u ++ u ++ u) ++ t)[j]? = some (k (a + j)) := fun j hj => by
    rw [← append_assoc] at h
    rw [show s ++ (u ++ u ++ u) ++ t = seg a b by rw [← h]; simp]
    rw [show b = a + (b - a) by omega, SQ.seg_eq_map]
    simp [hj]
  have v1 := val (s.length + i) (by omega)
  have v2 := val (s.length + i + u.length) (by omega)
  have key : (s ++ (u ++ u ++ u) ++ t)[s.length + i]? = (s ++ (u ++ u ++ u) ++ t)[s.length + i + u.length]? := by
    have e1 : s ++ (u ++ u ++ u) ++ t = s ++ ((u ++ u) ++ (u ++ t)) := by simp
    have e2 : s ++ (u ++ u ++ u) ++ t = (s ++ u) ++ ((u ++ u) ++ t) := by simp
    have l2 : (s ++ u).length = s.length + u.length := length_append
    have l3 : (u ++ u).length = u.length + u.length := length_append
    conv_lhs => rw [e1, getElem?_append_right (by omega), getElem?_append_left (by omega)]
    conv_rhs => rw [e2, getElem?_append_right (by omega), getElem?_append_left (by omega)]
    congr 1; omega
  rw [v1, v2, Option.some_inj] at key
  rw [show a + s.length + i = a + (s.length + i) by ring, key]
  congr 1; ring

/-- The hypothesis used in earlier files holds. -/
theorem cubeFree : FER.CubeFree := by
  intro a d hd h
  refine noCube_seg a (a + 3 * d) (seg a (a + d)) (fun q => ?_) (h ▸ infix_rfl)
  have := congrArg length q
  rw [length_seg, length_nil] at this
  omega

/-- **Theorem 4 for the Kolakoski word**, with the true columns. -/
theorem theorem_4_K (h s t : ℕ) (x : List Bool) : (sites (seg s t) (phs h s)).count (x, false) +
    (sites (seg s t) (phs h s)).count (x, true) ≤ 3 * (minority (seg s t) (phs h s) + 1) :=
  theorem_4 (noCube_seg s t) _ x

/-- **Corollary 5 for the Kolakoski word.** -/
theorem corollary_5_K (f : List Bool → Bool) (h s t : ℕ) :
    ((t - s : ℕ) : ℚ) / (3 * 2 ^ h) - 1 ≤ wrong f (seg s t) (phs h s) := by
  have := corollary_5_div f (noCube_seg s t) (phs h s)
  rwa [length_seg, length_phs] at this

end Kol.Cc

#print axioms Kol.Cc.theorem_4
#print axioms Kol.Cc.corollary_5_div
#print axioms Kol.Cc.cubeFree
#print axioms Kol.Cc.theorem_4_K
#print axioms Kol.Cc.corollary_5_K
