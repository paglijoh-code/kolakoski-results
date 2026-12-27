import KolakoskiCore.SRCount

/-!
# Local determinism of the word of Theorem 2

Section 4.6 of the published note `structure/self-reader-barrier`. Two pairs of adjacent bases with
the same finite data have the same words over them at every depth `≤ T`.
-/

namespace Kol
namespace SR

open List

/-- The words of depth `v` over the bases `k, k+1` and `k', k'+1` are equal. -/
def Eqv (c : ℕ → ℕ) (k k' v : ℕ) : Prop :=
  it c v (k + 2) + it c v k' = it c v (k' + 2) + it c v k ∧
    ∀ r, it c v k + r < it c v (k + 2) → c (it c v k + r) = c (it c v k' + r)

/-- Corresponding cuts of depth `v`. -/
def Cr (c : ℕ → ℕ) (k k' v i i' : ℕ) : Prop :=
  ∃ r, i = it c v k + r ∧ i' = it c v k' + r ∧ i ≤ it c v (k + 2)

section cr
variable {c : ℕ → ℕ} {k k' : ℕ}

lemma Eqv.symm {v : ℕ} (h : Eqv c k k' v) : Eqv c k' k v :=
  ⟨h.1.symm, fun r hr => (h.2 r (by have := h.1; omega)).symm⟩

lemma Cr.symm {v i i' : ℕ} (e : Eqv c k k' v) (h : Cr c k k' v i i') : Cr c k' k v i' i := by
  obtain ⟨r, h1, h2, h3⟩ := h; exact ⟨r, h2, h1, by have := e.1; omega⟩

lemma Cr.uniq {v i i' i'' : ℕ} (h : Cr c k k' v i i') (h' : Cr c k k' v i i'') : i' = i'' := by
  obtain ⟨r, h1, h2, h3⟩ := h; obtain ⟨r', h1', h2', h3'⟩ := h'; omega

lemma Cr.le_iff {v i i' j j' : ℕ} (h : Cr c k k' v i i') (h' : Cr c k k' v j j') :
    i ≤ j ↔ i' ≤ j' := by
  obtain ⟨r, h1, h2, h3⟩ := h; obtain ⟨r', h1', h2', h3'⟩ := h'; omega

lemma Cr.lt_iff {v i i' j j' : ℕ} (h : Cr c k k' v i i') (h' : Cr c k k' v j j') :
    i < j ↔ i' < j' := by
  obtain ⟨r, h1, h2, h3⟩ := h; obtain ⟨r', h1', h2', h3'⟩ := h'; omega

lemma Cr.lt_end {v i i' : ℕ} (e : Eqv c k k' v) (h : Cr c k k' v i i') (hi : i < it c v (k + 2)) :
    i' < it c v (k' + 2) := by
  obtain ⟨r, h1, h2, h3⟩ := h; have := e.1; omega

lemma cr_mk (c : ℕ → ℕ) (k k' v i : ℕ) (h1 : it c v k ≤ i) (h2 : i ≤ it c v (k + 2)) :
    ∃ i', Cr c k k' v i i' := ⟨it c v k' + (i - it c v k), i - it c v k, by omega, rfl, h2⟩

lemma Cr.succ {v i i' : ℕ} (h : Cr c k k' v i i') (hi : i < it c v (k + 2)) :
    Cr c k k' v (i + 1) (i' + 1) := by
  obtain ⟨r, h1, h2, h3⟩ := h; exact ⟨r + 1, by omega, by omega, hi⟩

lemma Cr.letter {v i i' : ℕ} (e : Eqv c k k' v) (h : Cr c k k' v i i')
    (hi : i < it c v (k + 2)) : c i = c i' := by
  obtain ⟨r, rfl, rfl, h3⟩ := h; exact e.2 r hi

variable (hp : ∀ y, 1 ≤ c y)
include hp

lemma Cr.P {v i i' : ℕ} (e : Eqv c k k' v) (h : Cr c k k' v i i') :
    Cr c k k' (v + 1) (P c i) (P c i') := by
  obtain ⟨r, rfl, rfl, h3⟩ := h
  have key : ∀ r, it c v k + r ≤ it c v (k + 2) →
      SR.P c (it c v k + r) + it c (v + 1) k' = SR.P c (it c v k' + r) + it c (v + 1) k := by
    intro r
    induction r with
    | zero => intro _; rw [it_succ, it_succ]; simp only [add_zero]; omega
    | succ r ih =>
      intro hr
      rw [← add_assoc, ← add_assoc, P_succ, P_succ, e.2 r (by omega)]
      have := ih (by omega); omega
  have k1 := key r h3
  have k2 := P_mono hp (show it c v k ≤ it c v k + r by omega)
  have k3 := P_mono hp h3
  rw [← it_succ] at k2 k3
  exact ⟨SR.P c (it c v k + r) - it c (v + 1) k, by omega, by omega, k3⟩

lemma Cr.up {v j i i' : ℕ} (e : ∀ w, v ≤ w → w < v + j → Eqv c k k' w) (h : Cr c k k' v i i') :
    Cr c k k' (v + j) (it c j i) (it c j i') := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [it_succ, it_succ]
    exact Cr.P hp (e (v + j) (by omega) (by omega)) (ih fun w h1 h2 => e w h1 (by omega))

lemma Cr.down {v j l i' : ℕ} (e : ∀ w, v ≤ w → w < v + j → Eqv c k k' w)
    (h : Cr c k k' (v + j) (it c j l) i') : ∃ l', Cr c k k' v l l' ∧ i' = it c j l' := by
  have h1 : it c v k ≤ l := by
    obtain ⟨r, h1, -, -⟩ := h
    rw [add_comm v j, it_add] at h1
    exact (it_mono hp j).le_iff_le.1 (by omega)
  have h2 : l ≤ it c v (k + 2) := by
    obtain ⟨r, -, -, h1⟩ := h
    rw [add_comm v j, it_add] at h1
    exact (it_mono hp j).le_iff_le.1 h1
  obtain ⟨l', hl⟩ := cr_mk c k k' v l h1 h2
  exact ⟨l', hl, h.uniq (hl.up hp e)⟩

lemma exists_tile (v i : ℕ) : ∃ κ, it c v κ ≤ i ∧ i < it c v (κ + 1) := by
  induction v generalizing i with
  | zero => exact ⟨i, le_rfl, Nat.lt_succ_self i⟩
  | succ v ih =>
    obtain ⟨l, -, h1, h2⟩ := exists_par hp i
    obtain ⟨κ, h3, h4⟩ := ih l
    exact ⟨κ, by rw [it_succ]; exact (P_mono hp h3).trans h1,
      by rw [it_succ]; exact h2.trans_le (P_mono hp h4)⟩

end cr

/-- The words agree up to depth `v`, and so do the low bits of the left ends up to depth `v+1`. -/
structure Loc (p : Pr) (c : ℕ → ℕ) (k k' v : ℕ) : Prop where
  hk : p.b₀ ≤ k
  hk' : p.b₀ ≤ k'
  eq : ∀ w ≤ v, Eqv c k k' w
  bits : ∀ w ≤ v + 1, ∀ m < 2 * p.s + 2, X c (it c w k) m = X c (it c w k') m

lemma Loc.symm {p : Pr} {c : ℕ → ℕ} {k k' v : ℕ} (H : Loc p c k k' v) : Loc p c k' k v :=
  ⟨H.hk', H.hk, fun w hw => (H.eq w hw).symm, fun w hw m hm => (H.bits w hw m hm).symm⟩

lemma qn_congr {t : ℕ} {x y : Bits} (h : ∀ m < 2 * t + 2, x m = y m) : qn t x = qn t y := by
  unfold qn; congr 1; ext q
  have : A (t + 1) ((g 1)^[q] (tl x)) = A (t + 1) ((g 1)^[q] (tl y)) :=
    A_congr (g_iter_congr 1 q fun m hm => h (m + 1) (by omega))
  simp only [Set.mem_ofPred_eq, this]

lemma chi_congr {s : ℕ} (hs : 3 ≤ s) {x y : Bits} (h : ∀ m < 2 * s + 2, x m = y m) :
    chi s x = chi s y := by
  unfold chi
  rw [qn_congr (t := s - 2) (x := x) (y := y) fun m hm => h m (by omega)]
  have : C s ((g 1)^[qn (s - 2) y] (tl x)) 1 = C s ((g 1)^[qn (s - 2) y] (tl y)) 1 := by
    unfold C; apply xs_congr; intro q _
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    apply A_congr
    refine g_iter_congr 1 q (n := 2 * t + 1) fun m hm => ?_
    exact g_iter_congr 1 _ (n := 2 * t + 2) (fun m hm => h (m + 1) (by omega)) (m + 1) (by omega)
  rw [this]

section loc
variable {p : Pr} (hp : Good p) {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c) {k k' v : ℕ}
include hp h

omit hp in
lemma X_cr (H : Loc p c k k' v) {w i i' : ℕ} (hw : w ≤ v) (hi : Cr c k k' w i i') :
    ∀ m < 2 * p.s + 2, X c i m = X c i' m := by
  obtain ⟨r, rfl, rfl, h3⟩ := hi
  induction r with
  | zero => exact H.bits w (by omega)
  | succ r ih =>
    intro m hm
    rw [← add_assoc, ← add_assoc, X_succ h.1 _ le_rfl _ m hm, X_succ h.1 _ le_rfl _ m hm,
      (H.eq w hw).2 r (by omega)]
    exact g_congr _ (ih (by omega)) m hm

omit hp in
lemma par_cr (H : Loc p c k k' v) {w i i' : ℕ} (hw : w ≤ v) (hi : Cr c k k' w i i') :
    i % 2 = i' % 2 := by
  have := X_cr h H hw hi 0 (by omega)
  rw [X_zero, X_zero] at this
  rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd, this]

omit hp in
lemma late_cr (H : Loc p c k k' v) {w i i' : ℕ} (hi : Cr c k k' w i i') : p.b₀ ≤ i := by
  obtain ⟨r, h1, -, -⟩ := hi
  have := it_le h.1.pos w k; have := H.hk; omega

omit hp in
lemma Sv_cr (H : Loc p c k k' v) {j w i i' : ℕ} (hj : j ≤ w) (hw : w ≤ v)
    (hi : Cr c k k' w i i') (hS : Sv c j i) :
    ∃ l l', Cr c k k' (w - j) l l' ∧ it c j l = i ∧ it c j l' = i' := by
  obtain ⟨l, rfl⟩ := hS
  obtain ⟨n, rfl⟩ : ∃ n, w = n + j := ⟨w - j, by omega⟩
  obtain ⟨l', h1, h2⟩ := hi.down h.1.pos fun w _ h2 => H.eq w (by omega)
  exact ⟨l, l', by rwa [Nat.add_sub_cancel], rfl, h2.symm⟩

omit hp in
lemma Sv_iff_cr (H : Loc p c k k' v) {j w i i' : ℕ} (hj : j ≤ w) (hw : w ≤ v)
    (hi : Cr c k k' w i i') : Sv c j i ↔ Sv c j i' := by
  constructor
  · intro e; obtain ⟨l, l', -, -, h2⟩ := Sv_cr h H hj hw hi e; exact ⟨l', h2⟩
  · intro e
    obtain ⟨l, l', -, -, h2⟩ := Sv_cr h H.symm hj hw (hi.symm (H.eq w hw)) e; exact ⟨l', h2⟩

lemma Bir_iff_cr (H : Loc p c k k' v) {w i i' : ℕ} (h1 : 1 ≤ w) (hw : w ≤ v)
    (hi : Cr c k k' w i i') : Bir c i ↔ Bir c i' := by
  have a1 := late_cr h H hi
  have a2 := late_cr h H.symm (hi.symm (H.eq w hw))
  have a3 := hp.hb
  have a4 := Sv_iff_cr h H h1 hw hi
  unfold Bir
  constructor
  · rintro ⟨-, b⟩; exact ⟨by omega, fun e => b (a4.2 e)⟩
  · rintro ⟨-, b⟩; exact ⟨by omega, fun e => b (a4.1 e)⟩

lemma Age_cr (H : Loc p c k k' v) {D i i' : ℕ} (hD : D + 1 ≤ v) (hi : Cr c k k' v i i')
    (hA : Age c D i) : Age c D i' := by
  obtain ⟨l, h1, h2⟩ := hA
  obtain ⟨l₁, l', h3, h4, h5⟩ := Sv_cr h H (by omega) le_rfl hi ⟨l, h2⟩
  obtain rfl : l = l₁ := (it_mono h.1.pos D).injective (h2.trans h4.symm)
  exact ⟨l', (Bir_iff_cr hp h H (by omega) (by omega) h3).1 h1, h5⟩

lemma M0_cr (H : Loc p c k k' v) {w i i' : ℕ} (hu : p.u ≤ w) (hw : w ≤ v) (hi : Cr c k k' w i i')
    (hlt : i < it c w (k + 2)) (hM : M0 p c i) : M0 p c i' := by
  obtain ⟨a, b, e⟩ := hM
  refine ⟨by rw [← par_cr h H hw hi]; exact a, by rw [← hi.letter (H.eq w hw) hlt]; exact b, ?_⟩
  rwa [← Sv_iff_cr h H (by omega) hw hi]

/-- Marks over corresponding bases correspond. -/
lemma Mk_up (H : Loc p c k k' v) (t : ℕ) (ht : t + 1 ≤ p.s) : ∀ {w κ κ' i},
    w + (p.d₀ + t) ≤ v → Cr c k k' w κ κ' → κ < it c w (k + 2) → Mk p c κ t i →
    ∃ i', Cr c k k' (w + (p.d₀ + t)) i i' ∧ i < it c (w + (p.d₀ + t)) (k + 2) ∧ Mk p c κ' t i' := by
  have hd := hp.d1
  have hpos := h.1.pos
  induction t with
  | zero =>
    intro w κ κ' i hv hκ hlt hM
    rw [add_zero] at hv ⊢
    have e : ∀ x, w ≤ x → x < w + p.d₀ → Eqv c k k' x := fun x _ hx => H.eq x (by omega)
    have c1 := hκ.up hpos e
    have c2 := (hκ.succ hlt).up hpos e
    obtain ⟨a1, a2, a3, a4, a5⟩ := hM
    have a6 : it c p.d₀ (κ + 1) ≤ it c (w + p.d₀) (k + 2) := c2.choose_spec.2.2
    obtain ⟨i', hi⟩ := cr_mk c k k' (w + p.d₀) i
      (by obtain ⟨r, h1, -, -⟩ := c1; omega) (by omega)
    refine ⟨i', hi, by omega, ?_⟩
    have E := H.eq (w + p.d₀) hv
    refine ⟨late_cr h H.symm (c1.symm E), (c1.le_iff hi).1 a2, (hi.lt_iff c2).1 a3,
      M0_cr hp h H (by omega) hv hi (by omega) a4, fun j hj hj2 hM' => ?_⟩
    obtain ⟨j₀, hj₀⟩ := cr_mk c k' k (w + p.d₀) j
      (by obtain ⟨r, -, h1, -⟩ := c1; omega) (by have := (hi.symm E).choose_spec.2.2; omega)
    have hj1 := hj₀.symm E.symm
    exact a5 j₀ ((hj1.lt_iff hi).2 hj) ((c1.le_iff hj1).2 hj2)
      (M0_cr hp h H.symm (by omega) hv hj₀ (by have := (hi.symm E).choose_spec.2.2; omega) hM')
  | succ t ih =>
    intro w κ κ' i hv hκ hlt hM
    have L := (Mk_spec hp.hs hp.u1 h _ ht κ i hM).hi
    obtain ⟨l, hl, hi⟩ := hM
    obtain ⟨l', b1, b2, b3⟩ := ih (by omega) (by omega) hκ hlt hl
    have b4 := b1.P hpos (H.eq _ (by omega))
    have hq : qn t (Y c l) = qn t (Y c l') := qn_congr fun m hm => by
      rw [← X_eq_Y h.1 l m (by omega), ← X_eq_Y h.1 l' m (by omega)]
      exact X_cr h H (by omega) b1 m (by omega)
    have e : ∀ x, w ≤ x → x < w + (p.d₀ + (t + 1)) → Eqv c k k' x := fun x _ hx => H.eq x (by omega)
    have c2 := ((hκ.succ hlt).up hpos e).choose_spec.2.2
    rw [show w + (p.d₀ + (t + 1)) = w + (p.d₀ + t) + 1 by ring] at c2 ⊢
    refine ⟨SR.P c l' + qn t (Y c l'), ?_, by omega, l', b3, rfl⟩
    obtain ⟨r, r1, r2, r3⟩ := b4
    exact ⟨r + qn t (Y c l), by omega, by omega, by omega⟩

/-- The base of a mark lies in the window. -/
lemma Mk_cr (H : Loc p c k k' v) {t κ i i' : ℕ} (ht : t + 1 ≤ p.s) (hv : p.d₀ + t ≤ v)
    (hi : Cr c k k' v i i') (hlt : i < it c v (k + 2)) (hM : Mk p c κ t i) :
    ∃ κ', Cr c k k' (v - (p.d₀ + t)) κ κ' ∧ κ < it c (v - (p.d₀ + t)) (k + 2) ∧ Mk p c κ' t i' := by
  have L := Mk_spec hp.hs hp.u1 h _ ht κ i hM
  obtain ⟨w, rfl⟩ : ∃ w, v = w + (p.d₀ + t) := ⟨v - (p.d₀ + t), by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : it c w k ≤ κ := by
    obtain ⟨r, r1, -, -⟩ := hi
    rw [add_comm w, it_add] at r1
    have := (it_mono h.1.pos (p.d₀ + t)).lt_iff_lt.1 ((show it c (p.d₀ + t) (it c w k) ≤ i by omega).trans_lt L.hi); omega
  have h2 : κ < it c w (k + 2) := by
    rw [add_comm w, it_add] at hlt
    exact (it_mono h.1.pos (p.d₀ + t)).lt_iff_lt.1 (L.lo.trans_lt hlt)
  obtain ⟨κ', hκ⟩ := cr_mk c k k' w κ h1 h2.le
  obtain ⟨j, j1, -, j3⟩ := Mk_up hp h H t ht le_rfl hκ h2 hM
  rw [hi.uniq j1]
  exact ⟨κ', hκ, h2, j3⟩

lemma ex_Mk_iff (H : Loc p c k k' v) {t i i' : ℕ} (ht : t + 1 ≤ p.s) (hv : p.d₀ + t ≤ v)
    (hi : Cr c k k' v i i') (hlt : i < it c v (k + 2)) :
    (∃ κ, Mk p c κ t i) ↔ ∃ κ, Mk p c κ t i' := by
  constructor
  · rintro ⟨κ, e⟩; obtain ⟨κ', -, -, e'⟩ := Mk_cr hp h H ht hv hi hlt e; exact ⟨κ', e'⟩
  · rintro ⟨κ, e⟩
    obtain ⟨κ', -, -, e'⟩ := Mk_cr hp h H.symm ht hv (hi.symm (H.eq v le_rfl))
      (hi.lt_end (H.eq v le_rfl) hlt) e
    exact ⟨κ', e'⟩

lemma Opn_cr (H : Loc p c k k' v) {i i' r r' : ℕ} (hv : p.d ≤ v) (hi : Cr c k k' v i i')
    (hr : Cr c k k' v r r') (hri : r < i) (hO : Opn p c i r) : Opn p c i' r' := by
  have hs := hp.hs
  obtain ⟨κ, h1, h2⟩ := hO
  have hle := hi.choose_spec.2.2
  obtain ⟨κ', h3, h4, h5⟩ := Mk_cr hp h H (by omega) hv hr (by omega) h1
  refine ⟨κ', h5, ?_⟩
  have h6 := (h3.succ h4).up h.1.pos (j := p.d) fun w _ hw => H.eq w (by unfold Pr.d at *; omega)
  rw [show v - (p.d₀ + (p.s - 1)) + p.d = v by unfold Pr.d at *; omega] at h6
  exact (hi.lt_iff h6).1 h2

omit hp in
open Classical in
/-- The adjusted excess computed from a tile boundary on the left. -/
lemma Za_split (hs : 3 ≤ p.s) (hu : 1 ≤ p.u) {κ i : ℕ} (hi : it c p.d κ ≤ i) :
    Za p c i = Ex c (P c (it c p.d κ)) + ∑ r ∈ Finset.Ico (it c p.d κ) i,
      (c r : ℤ) * (25 * (if Opn p c i r then 1 else (c (P c r) : ℤ)) - 43) := by
  have e1 := Ex_run_sum h.1 (Nat.zero_le (it c p.d κ))
  have e0 : Ex c (P c 0) = 0 := by simp [Ex]
  rw [e1, e0, zero_add]
  unfold Za
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hi]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hr := (Finset.mem_Ico.1 hr).2
  have : ¬ Opn p c i r := by
    rintro ⟨κ', a, b⟩
    have L := (Mk_spec hs hu h _ (by omega) κ' r a).lo
    have h1 := (it_mono h.1.pos p.d).lt_iff_lt.1 (L.trans_lt hr)
    have h2 := (it_mono h.1.pos p.d).monotone (show κ' + 1 ≤ κ by omega)
    omega
  rw [ite_eq_right this]

/-- The run values before `i` agree, except perhaps at open reservations. -/
def Bef (p : Pr) (c : ℕ → ℕ) (k k' v i : ℕ) : Prop :=
  ∀ l l', Cr c k k' v l l' → l < i → c (P c l) = c (P c l') ∨ Opn p c i l

lemma Za_cr (H : Loc p c k k' v) {i i' : ℕ} (hv : p.d ≤ v) (hi : Cr c k k' v i i')
    (hE : Ex c (it c (v + 1) k) = Ex c (it c (v + 1) k')) (hb : Bef p c k k' v i) :
    Za p c i = Za p c i' := by
  classical
  have hE0 := H.eq v le_rfl
  have hi' := hi.symm hE0
  have hle := hi.choose_spec.2.2
  obtain ⟨n, h1, h2, h3⟩ := hi
  have t1 : it c v k = it c p.d (it c (v - p.d) k) := by rw [← it_add]; congr 1; omega
  have t2 : it c v k' = it c p.d (it c (v - p.d) k') := by rw [← it_add]; congr 1; omega
  rw [Za_split h hp.hs hp.u1 (κ := it c (v - p.d) k) (by omega),
    Za_split h hp.hs hp.u1 (κ := it c (v - p.d) k') (by omega), ← t1, ← t2, ← it_succ, ← it_succ, hE,
    Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
    show i - it c v k = n by omega, show i' - it c v k' = n by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hq := Finset.mem_range.1 hq
  have hC : Cr c k k' v (it c v k + q) (it c v k' + q) := ⟨q, rfl, rfl, by omega⟩
  have hi : Cr c k k' v i i' := ⟨n, h1, h2, h3⟩
  rw [hC.letter hE0 (by omega)]
  by_cases ho : Opn p c i (it c v k + q)
  · have := Opn_cr hp h H hv hi hC (by omega) ho
    simp only [ho, this, ite_true]
  · have h5 : ¬ Opn p c i' (it c v k' + q) := fun e =>
      ho (Opn_cr hp h H.symm hv hi' (hC.symm hE0) (by omega) e)
    simp only [ho, h5, ite_false, (hb _ _ hC (by omega)).resolve_right ho]

/-- The rule at corresponding runs that are not reserved. -/
lemma dec_cr (H : Loc p c k k' v) {i i' : ℕ} (hv : p.D + 1 ≤ v) (hi : Cr c k k' v i i')
    (hlt : i < it c v (k + 2)) (hE : Ex c (it c (v + 1) k) = Ex c (it c (v + 1) k'))
    (hb : Bef p c k k' v i) (hr : ¬ ∃ κ, Mk p c κ (p.s - 1) i) :
    c (P c i) = c (P c i') := by
  have hs := hp.hs
  have hE0 := H.eq v le_rfl
  have hi' := hi.symm hE0
  have hdv : p.d ≤ v := by unfold Pr.D at hv; omega
  have hd : p.d₀ + (p.s - 1) ≤ v := hdv
  have hr' : ¬ ∃ κ, Mk p c κ (p.s - 1) i' :=
    fun e => hr ((ex_Mk_iff hp h H (by omega) hd hi hlt).2 e)
  have e1 := par_cr h H le_rfl hi
  have e2 : ¬ i < p.b₀ := by have := late_cr h H hi; omega
  have e3 : ¬ i' < p.b₀ := by have := late_cr h H.symm hi'; omega
  have e4 := Sv_iff_cr h H (j := p.u) (by have := hp.uD; omega) le_rfl hi
  have e5 : Age c p.D i ↔ Age c p.D i' := ⟨Age_cr hp h H hv hi, Age_cr hp h H.symm hv hi'⟩
  have e6 : (∃ κ t, t + 3 ≤ p.s ∧ Mk p c κ t i) ↔ ∃ κ t, t + 3 ≤ p.s ∧ Mk p c κ t i' := by
    constructor
    · rintro ⟨κ, t, a, b⟩
      obtain ⟨κ', b'⟩ := (ex_Mk_iff hp h H (by omega) (by omega) hi hlt).1 ⟨κ, b⟩
      exact ⟨κ', t, a, b'⟩
    · rintro ⟨κ, t, a, b⟩
      obtain ⟨κ', b'⟩ := (ex_Mk_iff hp h H (by omega) (by omega) hi hlt).2 ⟨κ, b⟩
      exact ⟨κ', t, a, b'⟩
  have e7 := ex_Mk_iff hp h H (t := p.s - 2) (by omega) (by omega) hi hlt
  have e8 : chi p.s (Y c i) = chi p.s (Y c i') := chi_congr hs fun m hm => by
    rw [← X_eq_Y h.1 i m hm, ← X_eq_Y h.1 i' m hm]; exact X_cr h H le_rfl hi m hm
  have e9 := Za_cr hp h H hdv hi hE hb
  have e10 := hi.letter hE0 hlt
  rw [h.2 i, h.2 i']
  unfold dec
  rw [e1, ite_eq_right e2, ite_eq_right e3, propext e4, propext e5, propext e6, propext e7, e8, e9,
    e10, ite_eq_right hr, ite_eq_right hr']

/-- Equal run values give equal letters. -/
lemma letters_cr (H : Loc p c k k' v) {l₁ l₂ : ℕ} (h2 : l₂ ≤ it c v (k + 2))
    (hv : ∀ l l', Cr c k k' v l l' → l₁ ≤ l → l < l₂ → c (P c l) = c (P c l')) {y y' : ℕ}
    (hy : Cr c k k' (v + 1) y y') (hy1 : P c l₁ ≤ y) (hy2 : y < P c l₂) : c y = c y' := by
  have hpos := h.1.pos
  have hE0 := H.eq v le_rfl
  obtain ⟨l, -, a1, a2⟩ := exists_par hpos y
  have b1 : l₁ ≤ l := by have := (P_strictMono hpos).lt_iff_lt.1 (hy1.trans_lt a2); omega
  have b2 : l < l₂ := (P_strictMono hpos).lt_iff_lt.1 (a1.trans_lt hy2)
  have b3 : it c v k ≤ l := by
    obtain ⟨r, r1, -, -⟩ := hy
    rw [it_succ] at r1
    have := (P_strictMono hpos).lt_iff_lt.1 ((show P c (it c v k) ≤ y by omega).trans_lt a2); omega
  obtain ⟨l', hl⟩ := cr_mk c k k' v l b3 (by omega)
  have c1 := hl.P hpos hE0
  have c2 := (hl.succ (by omega)).P hpos hE0
  rw [h.1.run l y a1 a2, h.1.run l' y' ((c1.le_iff hy).1 a1) ((hy.lt_iff c2).1 a2)]
  exact hv l l' hl b1 b2

/-- **The reservation is determined** (the toggle for two places of one word). -/
lemma no_flip (H : Loc p c k k' v) {r r' e e' : ℕ} (hr : Cr c k k' v r r')
    (he : Cr c k k' v e e') (hre : r < e)
    (hv : ∀ l l', Cr c k k' v l l' → l < e → l ≠ r → c (P c l) = c (P c l'))
    (h1 : c (P c r) = 1) (hQ : c (P c r') = 2 ^ p.s + 1) (hC : C p.s (X c r) (c r) = true) :
    X c e (2 * p.s + 2) ≠ X c e' (2 * p.s + 2) := by
  have hs := hp.hs
  have hpos := h.1.pos
  have hE0 := H.eq v le_rfl
  have hee := he.choose_spec.2.2
  have hcr := hr.letter hE0 (by omega)
  rw [X_H h.1, X_H h.1]
  have hav : it c v k ≤ r := by obtain ⟨n, n1, -, -⟩ := hr; omega
  -- positions
  have q1 := hr.P hpos hE0
  have q2 := (hr.succ (by omega)).P hpos hE0
  have q3 := he.P hpos hE0
  set a := it c (v + 1) k with ha
  set a' := it c (v + 1) k' with ha'
  obtain ⟨n1, n1a, n1b, n1c⟩ := q1
  obtain ⟨n2, n2a, n2b, n2c⟩ := q2
  obtain ⟨n3, n3a, n3b, n3c⟩ := q3
  rw [P_succ] at n2a n2b
  have hle := P_mono hpos hre
  rw [Nat.succ_eq_add_one, P_succ] at hle
  obtain ⟨n, hn⟩ : ∃ n, n3 = n1 + (c r + n) := ⟨n3 - n1 - c r, by omega⟩
  have Yw : ∀ a : ℕ, Y c (a + (n1 + (c r + n))) =
      act ((List.range n).map fun q => c (a + n1 + (c r + q)))
        (act ((List.range (c r)).map fun q => c (a + n1 + q))
          (act ((List.range n1).map fun q => c (a + q)) (Y c a))) := by
    intro a
    unfold Y
    rw [← add_assoc, map_range_add, map_range_add, map_range_add, act_append, act_append, act_append]
  have w1 : ((List.range n1).map fun q => c (a + q)) = (List.range n1).map fun q => c (a' + q) := by
    apply map_congr_left; intro q hq
    have hq := List.mem_range.1 hq
    refine letters_cr hp h H (l₁ := it c v k) (l₂ := r) (by omega) (fun l l' hl _ hlr =>
      hv l l' hl (by omega) (by omega)) ⟨q, rfl, rfl, by omega⟩ (by rw [← it_succ]; omega) (by omega)
  have w3 : ((List.range n).map fun q => c (a + n1 + (c r + q))) =
      (List.range n).map fun q => c (a' + n1 + (c r + q)) := by
    apply map_congr_left; intro q hq
    have hq := List.mem_range.1 hq
    refine letters_cr hp h H (l₁ := r + 1) (l₂ := e) hee (fun l l' hl hl1 hl2 =>
      hv l l' hl hl2 (by omega)) ⟨n1 + (c r + q), by omega, by omega, by omega⟩
      (by rw [P_succ]; omega) (by omega)
  have w2 : ((List.range (c r)).map fun q => c (a + n1 + q)) = replicate (c r) 1 := by
    rw [List.eq_replicate_iff]; refine ⟨by simp, ?_⟩
    intro b hb; simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨q, hq, rfl⟩ := hb; rw [← n1a, h.1.letter hq, h1]
  have w2' : ((List.range (c r)).map fun q => c (a' + n1 + q)) = replicate (c r) (2 ^ p.s + 1) := by
    rw [List.eq_replicate_iff]; refine ⟨by simp, ?_⟩
    intro b hb; simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨q, hq, rfl⟩ := hb; rw [← n1b, h.1.letter (by omega), hQ]
  have base : ∀ m < 2 * p.s + 2, Y c a m = Y c a' m := fun m hm => by
    rw [← X_eq_Y h.1 a m hm, ← X_eq_Y h.1 a' m hm]; exact H.bits (v + 1) le_rfl m hm
  rw [n3a, n3b, hn, Yw, Yw, ← w1, ← w3, w2, w2']
  have hx := act_low (V := (List.range n1).map fun q => c (a + q)) base
  have hxr : act ((List.range n1).map fun q => c (a + q)) (Y c a) = Y c (P c r) := by
    rw [n1a]; unfold Y; rw [map_range_add, act_append]
  rw [hxr] at hx ⊢
  set x := Y c (P c r)
  set x' := act ((List.range n1).map fun q => c (a + q)) (Y c a')
  have d0 : act (replicate (c r) (2 ^ p.s + 1)) x (2 * p.s + 1) =
      act (replicate (c r) (2 ^ p.s + 1)) x' (2 * p.s + 1) :=
    act_congr _ fun m hm => hx m (by omega)
  have d1 := act_diff ((List.range n).map fun q => c (a + n1 + (c r + q)))
    (x := act (replicate (c r) (2 ^ p.s + 1)) x') (y := act (replicate (c r) 1) x)
    (n := 2 * p.s + 1)
    (by rw [act_rep, act_rep]; exact g_Q_iter p.s _ fun m hm => (hx m (by omega)).symm)
  rw [← d0, rep_toggle p.s (by omega)] at d1
  have d2 : (xs (c r) fun q => A p.s ((g 1)^[q] x)) = true := by
    rw [← hC]; unfold C
    apply xs_congr; intro q _
    obtain ⟨t, ht⟩ : ∃ t, p.s = t + 1 := ⟨p.s - 1, by omega⟩
    rw [ht]
    apply A_congr; intro m hm
    refine g_iter_congr 1 q (n := 2 * t + 1) ?_ m hm
    intro m hm
    show Y c _ m = X c (P c r) m
    exact (X_eq_Y h.1 _ m (by omega)).symm
  rw [d2] at d1
  intro hc
  rw [hc] at d1
  simp at d1

end loc

/-! ### Ranks and the prescribed bits -/

lemma rk_birth {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) {j : ℕ} (hj : Bir c j) :
    ∃ l, P c l < j ∧ j < P c (l + 1) ∧ rk c j + (l + 1) = j := by
  classical
  obtain ⟨l, -, h1, h2⟩ := exists_par h.pos j
  have h1' : P c l < j := lt_of_le_of_ne h1 fun e => hj.2 ⟨l, e⟩
  refine ⟨l, h1', h2, ?_⟩
  -- between `P l` and `P (l+1)` the rank goes up by one at every step but the first
  have up : ∀ a n, rk c (a + n) ≤ rk c a + n := by
    intro a n; induction n with
    | zero => rfl
    | succ n ih => rw [← add_assoc, rk_succ]; split_ifs <;> omega
  have e0 : rk c (P c l + 1) = rk c (P c l) := by
    rw [rk_succ, ite_eq_right (fun hB => hB.2 ⟨l, rfl⟩), add_zero]
  have u1 := up (P c l + 1) (j - (P c l + 1))
  have u2 := up j (P c (l + 1) - j)
  rw [show P c l + 1 + (j - (P c l + 1)) = j by omega, e0, rk_P h] at u1
  rw [show j + (P c (l + 1) - j) = P c (l + 1) by omega, rk_P h] at u2
  have := le_P h.pos l
  have := le_P h.pos (l + 1)
  omega

lemma gv_congr (om : Bool) {T ρ ρ' : ℕ} (e : ρ ≡ ρ' [MOD 2 ^ (T + 4)]) {α : ℕ} (hα : α ≤ T) :
    gv om ρ α = gv om ρ' α := by
  have h8 : ρ % 8 = ρ' % 8 := e.of_dvd ⟨2 ^ (T + 1), by rw [show T + 4 = 3 + (T + 1) by ring, pow_add]; norm_num⟩
  have hb : ∀ i < T + 4, ρ.testBit i = ρ'.testBit i := by
    intro i hi
    have := congrArg (fun x => x.testBit i) e
    simpa [Nat.ModEq, Nat.testBit_mod_two_pow, hi] using this
  have hb8 : ∀ i, i ≤ T → (ρ / 8).testBit i = (ρ' / 8).testBit i := by
    intro i hi
    rw [show 8 = 2 ^ 3 by norm_num, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact hb _ (by omega)
  cases α with
  | zero =>
    have h2 : ρ % 2 = ρ' % 2 := by omega
    show ρ.bodd = ρ'.bodd
    rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd] at h2
    revert h2; cases ρ.bodd <;> cases ρ'.bodd <;> simp
  | succ α =>
    show (em α ^^ wl om _ _ α) = (em α ^^ wl om _ _ α)
    rw [show ρ / 2 % 4 = ρ' / 2 % 4 by omega]
    unfold wl
    rw [hb8 α (by omega), hb8 (α / 2) (by omega)]

/-- The finite data of a pair of adjacent bases. -/
structure Dat (p : Pr) (c : ℕ → ℕ) (k k' T : ℕ) : Prop where
  hk : p.b₀ ≤ k
  hk' : p.b₀ ≤ k'
  lo : ∀ v ≤ p.D + 1, Eqv c k k' v
  md : ∀ w ≤ T + 2 * p.s + 2, it c w k ≡ it c w k' [MOD 2 ^ (T + 4)]
  ex : ∀ w ≤ T, Ex c (it c w k) = Ex c (it c w k')
  ry : ∀ q ≤ 2, ∀ n ≤ T + p.D, X c (k + q) n = X c (k' + q) n

lemma Dat.symm {p : Pr} {c : ℕ → ℕ} {k k' T : ℕ} (H : Dat p c k k' T) : Dat p c k' k T :=
  ⟨H.hk', H.hk, fun v hv => (H.lo v hv).symm, fun w hw => (H.md w hw).symm,
    fun w hw => (H.ex w hw).symm, fun q hq n hn => (H.ry q hq n hn).symm⟩

section det
variable {p : Pr} (hp : Good p) {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c) {om δ : Bool}
  (hδ : ∀ k, p.b₀ ≤ k → X c k p.D = (Gp om c k ^^ δ)) {k k' T : ℕ}
include hp h hδ

lemma Gp_cr (W : Dat p c k k' T) {v : ℕ} (H : Loc p c k k' v) (w : ℕ) (hw : w ≤ v) :
    ∀ j j', Cr c k k' w j j' → ∀ α, w + α ≤ T → Gp om c (it c α j) = Gp om c (it c α j') := by
  have hpos := h.1.pos
  induction w with
  | zero =>
    rintro j j' ⟨q, h1, h2, h3⟩ α hα
    change j = k + q at h1; change j' = k' + q at h2; change j ≤ k + 2 at h3
    have e1 := hδ (it c α j) (by have := it_le hpos α j; have := H.hk; omega)
    have e2 := hδ (it c α j') (by have := it_le hpos α j'; have := H.hk'; omega)
    have e3 := W.ry q (by omega) (α + p.D) (by omega)
    rw [X_add, X_add, ← h1, ← h2] at e3
    change X c (it c α j) p.D = X c (it c α j') p.D at e3
    rw [e1, e2] at e3
    revert e3
    cases Gp om c (it c α j) <;> cases Gp om c (it c α j') <;> cases δ <;> decide
  | succ w ih =>
    intro j j' hj α hα
    have hE := H.eq (w + 1) hw
    by_cases hS : ∃ l, P c l = j
    · obtain ⟨l, rfl⟩ := hS
      obtain ⟨l', l1, rfl⟩ := Cr.down (j := 1) (l := l) hpos (fun x h1 h2 => H.eq x (by omega)) hj
      have := ih (by omega) l l' l1 (α + 1) (by omega)
      rwa [it_add, it_add] at this
    · have hB : Bir c j := ⟨by have := late_cr h H hj; have := hp.hb; omega, hS⟩
      have hB' := (Bir_iff_cr hp h H (by omega) hw hj).1 hB
      rw [Gp_eq h.1 om hB, Gp_eq h.1 om hB']
      apply gv_congr om (T := T) _ (by omega)
      obtain ⟨l, a1, a2, a3⟩ := rk_birth h.1 hB
      obtain ⟨m, m1, m2, a4⟩ := rk_birth h.1 hB'
      have hE0 := H.eq w (by omega)
      have hl1 : it c w k ≤ l := by
        obtain ⟨r, r1, -, -⟩ := hj
        rw [it_succ] at r1
        have := (P_strictMono hpos).lt_iff_lt.1 ((show P c (it c w k) ≤ j by omega).trans_lt a2); omega
      have hl2 : l < it c w (k + 2) := by
        have := hj.choose_spec.2.2
        rw [it_succ] at this
        exact (P_strictMono hpos).lt_iff_lt.1 (a1.trans_le this)
      obtain ⟨l', hl⟩ := cr_mk c k k' w l hl1 hl2.le
      have b1 := ((hl.P hpos hE0).lt_iff hj).1 a1
      have b2 := (hj.lt_iff ((hl.succ hl2).P hpos hE0)).1 a2
      obtain rfl : l' = m := par_unique hpos b1.le b2 m1.le m2
      obtain ⟨r, r1, r2, -⟩ := hj
      obtain ⟨q, q1, q2, -⟩ := hl
      have e1 : rk c j + (it c w k + (q + 1)) = it c (w + 1) k + r := by omega
      have e2 : rk c j' + (it c w k' + (q + 1)) = it c (w + 1) k' + r := by omega
      have e3 := (W.md (w + 1) (by omega)).add_right r
      rw [← e1, ← e2] at e3
      exact Nat.ModEq.add_right_cancel ((W.md w (by omega)).add_right (q + 1)) e3

/-- One generation. -/
lemma step_cr (W : Dat p c k k' T) {v : ℕ} (H : Loc p c k k' v) (hv : p.D + 1 ≤ v)
    (hT : v + 1 ≤ T) : ∀ l l', Cr c k k' v l l' → l < it c v (k + 2) → c (P c l) = c (P c l') := by
  have hs := hp.hs
  have hpos := h.1.pos
  have hdD : p.d + (2 * p.s + 2) = p.D := rfl
  have hE0 := H.eq v le_rfl
  have hEx := W.ex (v + 1) hT
  have hup : ∀ {κ κ'}, Cr c k k' (v - p.d) κ κ' → Cr c k k' v (it c p.d κ) (it c p.d κ') := by
    intro κ κ' hκ
    have := hκ.up hpos (j := p.d) fun w _ hw => H.eq w (by omega)
    rwa [show v - p.d + p.d = v by omega] at this
  have key : ∀ κ, ∀ κ', Cr c k k' (v - p.d) κ κ' → κ < it c (v - p.d) (k + 2) →
      ∀ l l', Cr c k k' v l l' → l < it c p.d (κ + 1) → c (P c l) = c (P c l') := by
    intro κ
    induction κ using Nat.strong_induction_on with
    | _ κ IH =>
    intro κ' hκ hκe
    have ce := hup (hκ.succ hκe)
    have cee := ce.choose_spec.2.2
    have old : ∀ l l', Cr c k k' v l l' → l < it c p.d κ → c (P c l) = c (P c l') := by
      intro l l' hl hlt
      have h0 : it c (v - p.d) k < κ := by
        apply (it_mono hpos p.d).lt_iff_lt.1
        rw [← it_add, show p.d + (v - p.d) = v by omega]
        obtain ⟨r, r1, -, -⟩ := hl; omega
      obtain ⟨κ₁', h1⟩ := cr_mk c k k' (v - p.d) (κ - 1) (by omega) (by omega)
      exact IH (κ - 1) (by omega) κ₁' h1 (by omega) l l' hl (by rwa [show κ - 1 + 1 = κ by omega])
    have hopen : ∀ {l r κ₁}, l < it c p.d (κ + 1) → it c p.d κ ≤ r → r < l →
        Mk p c κ₁ (p.s - 1) r → Opn p c l r := by
      intro l r κ₁ hl h1 h2 hM
      refine ⟨κ₁, hM, ?_⟩
      have L := Mk_spec hs hp.u1 h _ (by omega) κ₁ r hM
      have h3 : κ < κ₁ + 1 := (it_mono hpos p.d).lt_iff_lt.1 (h1.trans_lt L.hi)
      exact hl.trans_le ((it_mono hpos p.d).monotone (by omega))
    have nonres : ∀ l, ∀ l', Cr c k k' v l l' → l < it c p.d (κ + 1) →
        (¬ ∃ κ₁, Mk p c κ₁ (p.s - 1) l) → c (P c l) = c (P c l') := by
      intro l
      induction l using Nat.strong_induction_on with
      | _ l IHl =>
      intro l' hl hlt hr
      refine dec_cr hp h H hv hl (by omega) hEx ?_ hr
      intro r r' hrr hrl
      by_cases h1 : r < it c p.d κ
      · exact Or.inl (old r r' hrr h1)
      · by_cases h2 : ∃ κ₁, Mk p c κ₁ (p.s - 1) r
        · obtain ⟨κ₁, h2⟩ := h2; exact Or.inr (hopen hlt (by omega) hrl h2)
        · exact Or.inl (IHl r hrl r' hrr (by omega) h2)
    intro l l' hl hlt
    by_cases h1 : l < it c p.d κ
    · exact old l l' hl h1
    by_cases h2 : ∃ κ₁, Mk p c κ₁ (p.s - 1) l
    · obtain ⟨κ₁, h2⟩ := h2
      have L := Mk_spec hs hp.u1 h _ (by omega) κ₁ l h2
      obtain rfl : κ₁ = κ := by
        have a1 : κ < κ₁ + 1 := (it_mono hpos p.d).lt_iff_lt.1 ((not_lt.1 h1).trans_lt L.hi)
        have a2 : κ₁ < κ + 1 := (it_mono hpos p.d).lt_iff_lt.1 (L.lo.trans_lt hlt)
        omega
      obtain ⟨κ₂, -, -, h3⟩ := Mk_cr hp h H (by omega) (by unfold Pr.d at *; omega) hl (by omega) h2
      have L' := Mk_spec hs hp.u1 h _ (by omega) κ₂ l' h3
      have others : ∀ j j', Cr c k k' v j j' → j < it c p.d (κ₁ + 1) → j ≠ l →
          c (P c j) = c (P c j') := by
        intro j j' hj hjl hne
        by_cases h4 : j < it c p.d κ₁
        · exact old j j' hj h4
        refine nonres j j' hj hjl ?_
        rintro ⟨κ₃, h5⟩
        have M := Mk_spec hs hp.u1 h _ (by omega) κ₃ j h5
        obtain rfl : κ₃ = κ₁ := by
          have a1 : κ₁ < κ₃ + 1 := (it_mono hpos p.d).lt_iff_lt.1 ((not_lt.1 h4).trans_lt M.hi)
          have a2 : κ₃ < κ₁ + 1 := (it_mono hpos p.d).lt_iff_lt.1 (M.lo.trans_lt hjl)
          omega
        exact hne (Mk_fun _ _ _ _ h5 h2)
      -- the programmed bit at the right end of the tile
      have bit : X c (it c p.d (κ₁ + 1)) (2 * p.s + 2) = X c (it c p.d (κ' + 1)) (2 * p.s + 2) := by
        have c1 := hκ.succ hκe
        have e1 := hδ (κ₁ + 1) (by have := late_cr h H hκ; omega)
        have e2 := hδ (κ' + 1) (by
          have := late_cr h H.symm (hκ.symm (H.eq _ (by omega))); omega)
        have e3 := Gp_cr hp h hδ W H (v - p.d) (by omega) _ _ c1 0 (by omega)
        rw [it_zero, it_zero] at e3
        rw [← hdD, X_add] at e1 e2
        change X c (it c p.d (κ₁ + 1)) _ = _ at e1
        change X c (it c p.d (κ' + 1)) _ = _ at e2
        rw [e1, e2, e3]
      have v1 := val_res hs hp.u1 h h2
      have v2 := val_res hs hp.u1 h h3
      have ce' := ce.symm hE0
      have hl' := hl.symm hE0
      by_contra hne
      cases t1 : θ κ₁ <;> cases t2 : θ κ₂ <;> rw [t1] at v1 <;> rw [t2] at v2 <;>
        simp only [ite_true, Bool.false_eq_true, ite_false] at v1 v2
      · exact hne (v1.trans v2.symm)
      · exact no_flip hp h H hl ce hlt others v1 v2 (L.chi (by omega)) bit
      · refine no_flip hp h H.symm hl' ce' ((hl.lt_iff ce).1 hlt) (fun j j' hj hje hjl => ?_) v2 v1
          (L'.chi (by omega)) bit.symm
        have hj' := hj.symm hE0.symm
        refine (others j' j hj' ((hj'.lt_iff ce).2 hje) ?_).symm
        rintro rfl; exact hjl (hj'.uniq hl)
      · exact hne (v1.trans v2.symm)
    · exact nonres l l' hl hlt h2
  intro l l' hl hlt
  obtain ⟨κ, a1, a2⟩ := exists_tile hpos p.d l
  have b1 : κ < it c (v - p.d) (k + 2) := by
    apply (it_mono hpos p.d).lt_iff_lt.1
    rw [← it_add, show p.d + (v - p.d) = v by omega]; omega
  have b2 : it c (v - p.d) k < κ + 1 := by
    apply (it_mono hpos p.d).lt_iff_lt.1
    rw [← it_add, show p.d + (v - p.d) = v by omega]
    obtain ⟨r, r1, -, -⟩ := hl; omega
  obtain ⟨κ', hκ⟩ := cr_mk c k k' (v - p.d) κ (by omega) b1.le
  exact key κ κ' hκ b1 l l' hl a2

/-- **Section 4.6, information for `T` steps**: the data determine the words over the bases at
every depth `≤ T`. -/
theorem determinism (W : Dat p c k k' T) : ∀ v ≤ T, Eqv c k k' v := by
  have hpos := h.1.pos
  intro v
  induction v using Nat.strong_induction_on with
  | _ v IH =>
  intro hv
  rcases Nat.lt_or_ge v (p.D + 2) with h1 | h1
  · exact W.lo v (by omega)
  obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have H : Loc p c k k' v := by
    refine ⟨W.hk, W.hk', fun w hw => IH w (by omega) (by omega), fun w hw m hm => ?_⟩
    have := (W.md (m + w) (by omega)).of_dvd (⟨2 ^ (T + 3), by ring⟩ : 2 ∣ 2 ^ (T + 4))
    rw [it_add, it_add] at this
    show (it c m (it c w k)).bodd = (it c m (it c w k')).bodd
    unfold Nat.ModEq at this
    rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd] at this
    revert this
    cases (it c m (it c w k)).bodd <;> cases (it c m (it c w k')).bodd <;> simp
  have key := step_cr hp h hδ W H (by omega) hv
  have hE0 := H.eq v le_rfl
  have hend : Cr c k k' v (it c v (k + 2)) (it c v (k' + 2)) := by
    have := (it_mono hpos v).monotone (show k ≤ k + 2 by omega)
    exact ⟨it c v (k + 2) - it c v k, by omega, by have := hE0.1; omega, le_rfl⟩
  have c1 := hend.P hpos hE0
  rw [← it_succ, ← it_succ] at c1
  constructor
  · obtain ⟨r, r1, r2, -⟩ := c1; omega
  · intro r hr
    exact letters_cr hp h H (l₁ := it c v k) (l₂ := it c v (k + 2)) le_rfl
      (fun l l' hl _ h2 => key l l' hl h2) ⟨r, rfl, rfl, hr.le⟩
      (by rw [← it_succ]; omega) (by rw [← it_succ]; exact hr)

end det

end SR
end Kol
