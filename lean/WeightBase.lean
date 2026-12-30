import ParityLoss

/-! Exceptional starts with a weighted count: transport along a path of cuts, and the
jumps of the last recurrent endpoint (results/returns/weighted-starts). -/
namespace Kol.Weight
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages Kol.EndsTest Kol.Pairs
variable {j n r q u v w x y z M : ℕ} {E : Set ℕ}

/-- The set S: some nonempty recurrent word starting at `y` has no arbitrarily late
copies at cuts of the parity of `y`. -/
def Slip : Set ℕ := {y | ∃ z > y, Far 0 y z ∧ ¬ Far 1 y z}

/-- The set T: some recurrent word starting at `x`, of any width, fails strong supply. -/
def Fault : Set ℕ := {x | ∃ z ≥ x, Far 0 x z ∧ ¬ Strong x z}

/-- The jumps J of the last recurrent endpoint. -/
def Jump : Set ℕ := {x | 1 ≤ x ∧ ∃ z ≥ x, Far 0 x z ∧ ¬ Far 0 (x-1) z}

/-- `Slip` in the words of the note. -/
lemma slip_iff : y ∈ Slip ↔ ∃ n > 0, (∀ N, ∃ c ≥ N, seg c (c+n) = seg y (y+n)) ∧
    {c | seg c (c+n) = seg y (y+n) ∧ c.bodd = y.bodd}.Finite := by
  have key (n : ℕ) : ¬ Far 1 y (y+n) ↔
      {c | seg c (c+n) = seg y (y+n) ∧ c.bodd = y.bodd}.Finite := by
    refine ⟨fun h => ?_,exceptional_far⟩
    unfold Far at h
    push Not at h
    obtain ⟨M,h⟩ := h
    apply (Set.finite_Iio M).subset
    rintro c ⟨e,b⟩
    by_contra l
    exact h c (by simpa using l) ⟨by rwa [Nat.add_sub_cancel_left],by simp [phs,b]⟩
  have far (n : ℕ) : Far 0 y (y+n) ↔ ∀ N, ∃ c ≥ N, seg c (c+n) = seg y (y+n) := by
    refine forall_congr' fun N => exists_congr fun c => and_congr_right fun _ => ?_
    refine ⟨fun h => ?_,fun h => ⟨by rwa [Nat.add_sub_cancel_left],rfl⟩⟩
    have := h.word
    rwa [Nat.add_sub_cancel_left] at this
  constructor
  · rintro ⟨z,hz,h1,h2⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt hz
    exact ⟨n+1,by omega,(far _).mp h1,(key _).mp h2⟩
  · rintro ⟨n,hn,h1,h2⟩
    exact ⟨y+n,by omega,(far _).mpr h1,(key _).mpr h2⟩

lemma slip_fault : Slip ⊆ Fault := by
  rintro y ⟨z,hz,h1,h2⟩
  exact ⟨z,by omega,h1,fun s => h2 ((far_strong (by omega)).mpr s 1)⟩

/-- An infinite path of cuts outside `E`, each a child of the one before. -/
structure Path (E : Set ℕ) (y : ℕ → ℕ) : Prop where
  lo : ∀ j, P (y j) ≤ y (j+1)
  hi : ∀ j, y (j+1) ≤ P (y j)+1
  out : ∀ j, y j ∉ E

lemma unpads (hx : 3 ≤ x) (xz : x ≤ z) (n : ℕ) :
    ∀ q, Far q (left^[n] x) (right^[n] z) → Far (q+n) x z := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro q h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
    have := grows hx n
    have := ih _ ((far_pad (by omega) (iter_order xz n)).mp h)
    rwa [show q+(n+1) = q+1+n by omega]

/-- A path outside `S` that starts six cuts before `x` supplies every word at `x`
that recurs with the piece before it. -/
theorem carry {y : ℕ → ℕ} (h : Path Slip y) (y0 : 1 ≤ y 0) (yx : y 0+6 ≤ x) (xz : x ≤ z)
    (f : Far 0 (y 0) z) : Strong x z := by
  have key (j : ℕ) : 1 ≤ y j ∧ y j+6 ≤ left^[j] x ∧ Far 0 (y j) (right^[j] z) := by
    induction j with
    | zero => exact ⟨y0,yx,f⟩
    | succ j ih =>
      obtain ⟨h1,h2,h3⟩ := ih
      have o := iter_order xz j
      have a := h.lo j
      have b := h.hi j
      have f1 : Far 1 (y j) (right^[j] z) := by
        by_contra no
        exact h.out j ⟨_,by omega,h3,no⟩
      have f2 := (far_pad h1 (by omega)).mpr f1
      have e := expand (show y j ≤ left^[j] x by omega)
      have l := le_P (y j)
      have o' := iter_order xz (j+1)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at o' ⊢
      have g : y (j+1)+6 ≤ left (left^[j] x) := by unfold left at *; omega
      exact ⟨by omega,g,f2.sub (by unfold left; omega) (by omega) le_rfl⟩
  rw [← far_strong xz]
  intro r
  have := unpads (by omega) xz r 0 ((key r).2.2.sub (by have := (key r).2.1; omega)
    (iter_order xz r) le_rfl)
  rwa [Nat.zero_add] at this

/-- Words of a fixed width recur from some cut on. -/
lemma wide (n : ℕ) : ∃ M, ∀ x ≥ M, Far 0 x (x+n) := by
  obtain ⟨B,h⟩ := starts n
  refine ⟨B+1,fun x hx => ?_⟩
  by_contra no
  have := h x (x+n) (by omega) (by omega) no
  omega

/-- A late jump is the left pad of a jump, or of the cut after a cut in `S`. -/
theorem jump_parent : ∃ M, ∀ x ≥ M, x ∈ Jump → ∃ u, 2 ≤ u ∧ x = left u ∧ (u ∈ Jump ∨ u-1 ∈ Slip) := by
  obtain ⟨M,hM⟩ := wide 2
  refine ⟨M+3,fun x hx ⟨_,z,xz,f,no⟩ => ?_⟩
  have xz2 : x+2 ≤ z := by
    by_contra! c
    exact no ((hM (x-1) (by omega)).sub le_rfl (by omega) (by omega))
  obtain ⟨u,v,u2,uv,_,hu,hv,h⟩ := parent_loss (by omega) xz2
  have f1 := (h 0).mp f
  have zr : z ≤ right v := by rcases hv with rfl | rfl <;> unfold right <;> omega
  have lu := le_P u
  have pu := P_lt_succ (u-1)
  rw [show u-1+1 = u by omega] at pu
  rcases hu with e | e
  · refine ⟨u,u2,e,?_⟩
    have no1 : ¬ Far 1 (u-1) v := by
      intro g
      apply no
      refine ((far_pad (by omega) (by omega)).mpr g).sub ?_ (by omega) zr
      rw [e]
      unfold left
      omega
    by_cases g : Far 0 (u-1) v
    · exact .inr ⟨v,by omega,g,no1⟩
    · exact .inl ⟨by omega,v,uv,f1.weaken (by omega),g⟩
  · refine (no ?_).elim
    refine ((far_pad (by omega) uv).mpr f1).sub ?_ (by omega) zr
    rw [e]
    unfold left
    omega

/-- Without jumps between them, two cuts have the same recurrent endpoints. -/
lemma level (h : ∀ i, y < i → i ≤ y+n → i ∉ Jump) (hz : y+n ≤ z) (f : Far 0 (y+n) z) :
    Far 0 y z := by
  induction n with
  | zero => exact f
  | succ n ih =>
    apply ih (fun i a b => h i a (by omega)) (by omega)
    by_contra no
    exact h (y+(n+1)) (by omega) le_rfl ⟨by omega,z,hz,f,by
      rwa [show y+(n+1)-1 = y+n by omega]⟩

#print axioms slip_iff
#print axioms carry
#print axioms jump_parent
end Kol.Weight
