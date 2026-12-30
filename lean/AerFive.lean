import AerRow

/-! Lemma 5 of `results/measures/almost-every-row`: a row `y` with an `α`-lock and no `λ`-lock,
an expansion `x` of `y` without an `α`-lock, and an expansion `x'` of the complement of `y`. Then an
expansion of `x` or one of `x'` has no `α`-lock. -/
namespace Kol.Aer
open Kol.DZ List
open Kol.OM (dv)

variable {y : ℕ → Bool} {c e c' e' : Bool}

lemma E_cons' (c b : Bool) (p : List Bool) : E c (b :: p) = replicate (val b) c ++ E (!c) p := rfl

lemma Np_eq (p : List Bool) : al (dv p) = Np p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change ((b :: p).count false).bodd = _
    change (p.count false).bodd = _ at ih
    rw [count_cons, Nat.bodd_add, ih, Np]; cases b <;> simp

lemma Lp_eq (p : List Bool) : la (dv p) = Lp p := by
  rw [la_dv]
  induction p with
  | nil => rfl
  | cons b p ih => rw [length_cons, Nat.bodd_succ, ih, Lp]

lemma al_app (p q : List Bool) : al (dv (p ++ q)) = (al (dv p) ^^ al (dv q)) := by
  rw [dv_app, Lin.add (.inl rfl)]

lemma Ap_eq (p : List Bool) : ∀ c, al (dv (E c p)) = Ap c p := by
  induction p with
  | nil => intro c; cases c <;> rfl
  | cons b p ih =>
    intro c
    rw [E_cons', al_app, ih, Ap]
    cases b <;> cases c <;> rfl

lemma Bp_eq (p : List Bool) : ∀ c e, al (dv (E e (E c p))) = Bp c e p := by
  induction p with
  | nil => intro c e; cases c <;> cases e <;> rfl
  | cons b p ih =>
    intro c e
    rw [E_cons', E_append, al_app, ih]
    cases b
    · rw [Bp, show (e ^^ (replicate (val false) c).length.bodd) = !e by cases e <;> cases c <;> rfl]
      cases c <;> cases e <;> rfl
    · rw [Bp, show (e ^^ (replicate (val true) c).length.bodd) = e by cases e <;> cases c <;> rfl]
      cases c <;> cases e <;> rfl

lemma Bq_eq (p : List Bool) : ∀ c e, al (dv (E e (E c (p.map (!·))))) = Bq c e p := by
  induction p with
  | nil => intro c e; cases c <;> cases e <;> rfl
  | cons b p ih =>
    intro c e
    rw [map_cons, E_cons', E_append, al_app, ih]
    cases b
    · rw [Bq, show (e ^^ (replicate (val (!false)) c).length.bodd) = e by cases e <;> cases c <;> rfl]
      cases c <;> cases e <;> rfl
    · rw [Bq, show (e ^^ (replicate (val (!true)) c).length.bodd) = !e by cases e <;> cases c <;> rfl]
      cases c <;> cases e <;> rfl

/-- The length of an expansion is odd exactly when the number of 1s is. -/
lemma len_E_odd (p : List Bool) : ∀ c, (E c p).length.bodd = Np p := by
  induction p with
  | nil => intro c; cases c <;> rfl
  | cons b p ih =>
    intro c
    rw [E_cons', length_append, Nat.bodd_add, ih, Np]; cases b <;> cases c <;> rfl

/-- The complement of a one-sided sequence. -/
def co (y : ℕ → Bool) (n : ℕ) : Bool := !y n

lemma pr_co (n : ℕ) (y : ℕ → Bool) : pr n (co y) = (pr n y).map (!·) := by
  simp [pr, DZ.Ray.pre, List.map_ofFn, Function.comp_def, co]

lemma Rt_co {K i : ℕ} : Rt K (co y) i ↔ Rt K y i := by simp [Rt, co]

lemma Np_co (p : List Bool) : Np (p.map (!·)) = (Lp p ^^ Np p) := by
  induction p with
  | nil => rfl
  | cons b p ih => rw [map_cons, Np, ih, Lp, Np]; cases b <;> cases Lp p <;> cases Np p <;> rfl

/-- The site at which the `i`-th run of the expansion begins. -/
def Le (c : Bool) (y : ℕ → Bool) (i : ℕ) : ℕ := (E c (pr i y)).length

lemma pr_succ (i : ℕ) (y : ℕ → Bool) : pr (i + 1) y = pr i y ++ [y i] := by
  rw [pr_add]; simp [sg, pr, DZ.Ray.pre]

lemma Le_succ (c : Bool) (y : ℕ → Bool) (i : ℕ) : Le c y (i + 1) = Le c y i + val (y i) := by
  rw [Le, pr_succ, E_append, length_append, Le]; congr 1; cases y i <;> rfl

lemma Le_mono (c : Bool) (y : ℕ → Bool) : Monotone (Le c y) :=
  monotone_nat_of_le_succ fun i => by rw [Le_succ]; exact Nat.le_add_right _ _

lemma le_Le (c : Bool) (y : ℕ → Bool) (i : ℕ) : i ≤ Le c y i := by
  have := le_length_E c (pr i y); rwa [len_pr] at this

lemma Ex_run (c : Bool) (y : ℕ → Bool) (i k : ℕ) (h : k < val (y i)) :
    Ex c y (Le c y i + k) = (c ^^ i.bodd) := by
  have a := pr_Ex c y (i + 1)
  have hk : Le c y i + k < (pr (E c (pr (i + 1) y)).length (Ex c y)).length := by
    rw [len_pr]; change _ < Le c y (i + 1); rw [Le_succ]; omega
  rw [← get_pr hk]
  have b : E c (pr (i + 1) y) = E c (pr i y) ++ replicate (val (y i)) (c ^^ i.bodd) := by
    rw [pr_succ, E_append, len_pr]; congr 1; simp [E]
  have t := congrArg (fun l => l[Le c y i + k]?) (a.trans b)
  rw [getElem?_eq_getElem hk, getElem?_append_right (by exact Nat.le_add_right _ _),
    show Le c y i + k - (E c (pr i y)).length = k from Nat.add_sub_cancel_left _ _,
    getElem?_replicate_of_lt h] at t
  exact Option.some.inj t

lemma Ex_first (c : Bool) (y : ℕ → Bool) (i : ℕ) : Ex c y (Le c y i) = (c ^^ i.bodd) :=
  Ex_run c y i 0 (by cases y i <;> decide)

lemma Ex_second (c : Bool) (y : ℕ → Bool) (i : ℕ) :
    Ex c y (Le c y i + 1) = ((c ^^ i.bodd) ^^ !y i) := by
  cases h : y i
  · have := Ex_first c y (i + 1)
    rw [Le_succ, h] at this
    rw [show Le c y i + 1 = Le c y i + val false from rfl, this, Nat.bodd_succ]
    cases c <;> cases i.bodd <;> rfl
  · rw [Ex_run c y i 1 (by rw [h]; decide)]; simp

/-- Two different neighbours mark the beginning of a run. -/
lemma exists_run {m : ℕ} (h : Ex c y m ≠ Ex c y (m + 1)) : ∃ i, m + 1 = Le c y i := by
  classical
  have ex : ∃ i, m < Le c y i := ⟨m + 1, le_Le c y _⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find ex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec ex
    rw [h0] at this; exact absurd this (Nat.not_lt_zero _)
  have a := Nat.find_spec ex
  have b := Nat.find_min ex (m := i) (by omega)
  rw [hi] at a
  refine ⟨i + 1, by_contra fun hne => h ?_⟩
  have s := Le_succ c y i
  have := Ex_run c y i (m - Le c y i) (by omega)
  have t := Ex_run c y i (m + 1 - Le c y i) (by omega)
  rw [show Le c y i + (m - Le c y i) = m by omega] at this
  rw [show Le c y i + (m + 1 - Le c y i) = m + 1 by omega] at t
  rw [this, t]

/-- Equal words of the expansion that begin with a run come from equal words. -/
lemma up_eq {p q : ℕ} (hp : p.bodd = q.bodd) : ∀ K,
    (∀ k ≤ Le c y (p + K) - Le c y p, Ex c y (Le c y p + k) = Ex c y (Le c y q + k)) →
      (∀ k < K, y (p + k) = y (q + k)) ∧
        Le c y (p + K) - Le c y p = Le c y (q + K) - Le c y q := by
  intro K
  induction K with
  | zero => intro _; exact ⟨fun k hk => absurd hk (Nat.not_lt_zero _), by simp⟩
  | succ K ih =>
    intro h
    have s := Le_succ c y (p + K)
    have s' := Le_succ c y (q + K)
    have m := Le_mono c y (show p ≤ p + K by omega)
    have m' := Le_mono c y (show q ≤ q + K by omega)
    have v : 1 ≤ val (y (p + K)) := by cases y (p + K) <;> decide
    rw [← add_assoc, s] at h
    obtain ⟨a, b⟩ := ih fun k hk => h k (by omega)
    have t := h (Le c y (p + K) - Le c y p + 1) (by omega)
    have t1 := Ex_second c y (p + K)
    have t2 := Ex_second c y (q + K)
    rw [show Le c y p + (Le c y (p + K) - Le c y p + 1) = Le c y (p + K) + 1 by omega,
      show Le c y q + (Le c y (p + K) - Le c y p + 1) = Le c y (q + K) + 1 by omega, t1, t2,
      Nat.bodd_add, Nat.bodd_add, hp] at t
    have f : y (p + K) = y (q + K) := by
      revert t; generalize y (p + K) = r; generalize y (q + K) = r'
      cases c <;> cases q.bodd <;> cases K.bodd <;> cases r <;> cases r' <;> decide
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with g | rfl
      · exact a k g
      · exact f
    · rw [← add_assoc, ← add_assoc, s, s', f]; omega

/-- A row has arbitrarily good returns of even length ≥ 1. -/
lemma Row.even (h : Row y) (K : ℕ) : ∃ p ≥ 1, p.bodd = false ∧ Rt K y p := by
  obtain ⟨p, p1, hp⟩ := h K 1
  cases b : p.bodd
  · exact ⟨p, p1, b, hp⟩
  · obtain ⟨q, q1, hq⟩ := h (p + K) 1
    cases b' : q.bodd
    · exact ⟨q, q1, b', hq.mono (by omega)⟩
    · refine ⟨q + p, by omega, by rw [Nat.bodd_add, b, b']; rfl, fun k hk => ?_⟩
      rw [add_assoc, hq _ (by omega)]; exact hp k hk

/-- If the expansion has no `α`-lock, this is seen at even returns of `y`. -/
lemma odd_return (h : Row y) (hx : ¬ Lk al (Ex c y)) (K : ℕ) :
    ∃ i, Rt K y i ∧ Lp (pr i y) = false ∧ Ap c (pr i y) = true := by
  have lp (i : ℕ) : Lp (pr i y) = i.bodd := by rw [← Lp_eq, la_dv, len_pr]
  have ap (i : ℕ) : Ap c (pr i y) = al (dv (pr (Le c y i) (Ex c y))) := by
    rw [Le, pr_Ex, Ap_eq]
  obtain ⟨p, p1, p2, hp⟩ := h.even K
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' p1
  have hx' : ∃ j, Rt (Le c y (p' + 1 + K) + 1) (Ex c y) j ∧ al (dv (pr j (Ex c y))) = true := by
    by_contra hh
    push Not at hh
    exact hx ⟨_, fun i hi => by simpa using hh i hi⟩
  obtain ⟨j, hj, hj'⟩ := hx'
  have m := Le_mono c y (show p' + 1 ≤ p' + 1 + K by omega)
  have g := le_Le c y (p' + 1)
  obtain ⟨n, hn⟩ : ∃ n, Le c y (p' + 1) = n + 1 := ⟨Le c y (p' + 1) - 1, by omega⟩
  have ne : Ex c y n ≠ Ex c y (n + 1) := by
    rw [← hn, Ex_first]
    have := Ex_run c y p' (val (y p') - 1) (by cases y p' <;> decide)
    have s := Le_succ c y p'
    rw [show Le c y p' + (val (y p') - 1) = n by
      have : 1 ≤ val (y p') := by cases y p' <;> decide
      omega] at this
    rw [this, Nat.bodd_succ]; cases c <;> cases p'.bodd <;> decide
  have a1 := hj n (by omega)
  have a2 := hj (n + 1) (by omega)
  obtain ⟨q, hq⟩ := exists_run (c := c) (y := y) (m := j + n) (by rw [add_assoc, a1, a2]; exact ne)
  have hq' : Le c y q = j + Le c y (p' + 1) := by rw [hn, ← hq]; ring
  have q2 : q.bodd = false := by
    have u := Ex_first c y q
    rw [← hq, add_assoc, a2, ← hn, Ex_first, p2] at u
    revert u; cases c <;> cases q.bodd <;> decide
  have w := (up_eq (c := c) (y := y) (p2.trans q2.symm) K fun k hk => by
    rw [hq', add_assoc]; exact (hj _ (by omega)).symm).1
  have hq'' : Rt K y q := fun k hk => (w k hk).symm.trans (hp k hk)
  have r : Ap c (pr q y) = !Ap c (pr (p' + 1) y) := by
    rw [ap, ap, hq', pr_add, sg_eq.2 (hj.mono (by omega)), al_app, hj', Bool.true_xor]
  cases t : Ap c (pr (p' + 1) y)
  · exact ⟨q, hq'', by rw [lp, q2], by rw [r, t]; rfl⟩
  · exact ⟨_, hp, by rw [lp, p2], t⟩

/-- A return over which both parities are even gives returns in the twofold expansion. -/
lemma two_down {K i : ℕ} (h : Rt K y i) (h1 : i.bodd = false) (h2 : Np (pr i y) = false) :
    ∃ j, Rt K (Ex e (Ex c y)) j ∧ pr j (Ex e (Ex c y)) = E e (E c (pr i y)) := by
  have a := h.down (c := c) h1
  have b := a.down (c := e) (by rw [len_E_odd, h2])
  rw [pr_Ex] at b
  refine ⟨_, b.mono ?_, ?_⟩
  · refine le_trans ?_ (le_length_E e _)
    have := le_length_E c (pr K y); rwa [len_pr] at this
  · exact (pr_Ex e (Ex c y) (E c (pr i y)).length).trans (by rw [pr_Ex])

/-- **Lemma 5.** -/
theorem five (h : Row y) (h1 : Lk al y) (h2 : ¬ Lk la y) (h3 : ¬ Lk al (Ex c y)) :
    ¬ (Lk al (Ex e (Ex c y)) ∧ Lk al (Ex e' (Ex c' (co y)))) := by
  have lp (i : ℕ) : Lp (pr i y) = i.bodd := by rw [← Lp_eq, la_dv, len_pr]
  rintro ⟨⟨K4, h4⟩, ⟨K5, h5⟩⟩
  obtain ⟨K1, h1⟩ := h1
  refine five_fin (y := y) (c := c) (e := e) (c' := c') (e' := e')
    ⟨K1, fun i hi => by rw [← Np_eq]; exact h1 i hi⟩ (fun K => ?_) (odd_return h h3)
    ⟨K1 + K4, fun i hi b => ?_⟩ ⟨K1 + K5, fun i hi b => ?_⟩
  · by_contra hh
    push Not at hh
    exact h2 ⟨K, fun i hi => by rw [Lp_eq]; simpa using hh i hi⟩
  · obtain ⟨j, j1, j2⟩ := two_down (c := c) (e := e) hi (by rw [← lp, b])
      (by rw [← Np_eq]; exact h1 i (hi.mono (by omega)))
    rw [← Bp_eq, ← j2]; exact h4 j (j1.mono (by omega))
  · have n : Np (pr i y) = false := by rw [← Np_eq]; exact h1 i (hi.mono (by omega))
    obtain ⟨j, j1, j2⟩ := two_down (c := c') (e := e') (Rt_co.2 hi) (by rw [← lp, b])
      (by rw [pr_co, Np_co, b, n]; rfl)
    rw [← Bq_eq, ← pr_co, ← j2]; exact h5 j (j1.mono (by omega))

end Kol.Aer
