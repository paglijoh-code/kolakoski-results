import DcRows
import RestartParse

/-! dekking-chain, Theorem 3: the largest multiplicity against the opposite-seed count. -/

namespace Kol.Dc
open List Finset Kol.FG Kol.Es Filter Topology

/-- The number of cuts of row `g` with phase string `t` that are followed by the letter `c`. -/
def Sd (g n : ℕ) (t : List Bool) (c : Bool) : ℕ := ((I g).filter fun i => k i = c ∧ phs n i = t).card
/-- The opposite-seed count: the largest `min` over the two seeds. -/
def mg (g n : ℕ) : ℕ := (LS n).sup fun t => min (Sd g n t false) (Sd g n t true)

lemma le_mg {g n : ℕ} {t : List Bool} (h : t.length = n) : ∃ c, Sd g n t c ≤ mg g n := by
  have a := Finset.le_sup (f := fun t => min (Sd g n t false) (Sd g n t true)) (mem_LS.2 h)
  change min (Sd g n t false) (Sd g n t true) ≤ mg g n at a
  rcases min_le_iff.1 a with b | b
  · exact ⟨_, b⟩
  · exact ⟨_, b⟩

/-- The lower bound of Theorem 3. -/
theorem mg_le (g n : ℕ) : mg g n ≤ Cm g n := by
  refine Finset.sup_le fun t _ => (min_le_left _ _).trans ?_
  refine le_trans (Finset.card_le_card fun i hi => ?_) (C_le g n (false::t))
  obtain ⟨a, b, c⟩ := Finset.mem_filter.1 hi
  exact Finset.mem_filter.2 ⟨a, by unfold keyK; rw [b, c]⟩

/-- The seed after a run start: the letter at `P v + 1`. -/
lemma seed_psi (v : ℕ) : k (P v+1) = (v.bodd ^^ !k v) := by
  cases h : k v
  · have : P (v+1) = P v+1 := by rw [P_succ, h]; rfl
    rw [← this, k_P, Nat.bodd_succ]; simp
  · rw [k_P_succ h]; simp

lemma phs_next {n x y : ℕ} (h : phs n x = phs n y) (h' : k x = k y) : phs n (x+1) = phs n (y+1) := by
  rw [← B_phs, ← B_phs, h, h']

lemma phs_psi {n v w : ℕ} (h : phs (n+1) v = phs (n+1) w) : phs n (P v+1) = phs n (P w+1) := by
  rw [phs_succ, phs_succ] at h
  obtain ⟨a, b⟩ := List.cons.inj h
  exact phs_next b (by rw [k_P, k_P, a])

lemma P_lt {a b : ℕ} : P a < P b ↔ a < b := by
  constructor
  · intro h; by_contra c; have := P_mono (not_lt.1 c); omega
  · intro h
    have := P_mono (show a+1 ≤ b from h)
    rw [P_succ] at this; have := val_pos (k a); omega

/-- One of the two seeds is rare among cuts of row `j` with a common phase, away from the right end. -/
theorem minority (n : ℕ) : ∀ e j : ℕ, ∀ V : Finset ℕ, (∀ v ∈ V, u j ≤ v ∧ v+3 ≤ u (j+1)) →
    (∀ v ∈ V, ∀ w ∈ V, phs (n+e) v = phs (n+e) w) → ∃ c, (V.filter fun v => k v = c).card ≤ mg (j+e) n := by
  intro e
  induction e with
  | zero =>
    intro j V h1 h2
    rcases V.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
    · exact ⟨true, by simp⟩
    obtain ⟨c, hc⟩ := le_mg (g := j) (length_phs n v0)
    refine ⟨c, (Finset.card_le_card fun v hv => ?_).trans hc⟩
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(h1 v a).1, by have := (h1 v a).2; omega⟩, b, h2 v a v0 hv0⟩
  | succ e ih =>
    intro j V h1 h2
    rcases V.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
    · exact ⟨true, by simp⟩
    have inj : Function.Injective fun v => P v+1 := fun a b h => by
      have h' : P a = P b := by simpa using h
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with q | q
      · have := P_lt.2 q; omega
      · have := P_lt.2 q; omega
    obtain ⟨c, hc⟩ := ih (j+1) (V.image fun v => P v+1) (by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨a, b⟩ := h1 v hv
        have p1 := P_mono a
        have p2 := P_mono b
        have p3 := SRB.P_third v 3
        rw [← u_step] at p1 p2
        constructor <;> omega) (by
        intro x hx y hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        exact phs_psi (h2 v hv w hw))
    refine ⟨v0.bodd ^^ !c, ?_⟩
    rw [show j+(e+1) = j+1+e by omega]
    refine le_trans ?_ hc
    rw [← Finset.card_image_of_injective _ inj]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ a, ?_⟩
    have s := h2 v a v0 hv0
    rw [show n+(e+1) = (n+e)+1 by omega, phs_succ, phs_succ] at s
    rw [seed_psi, b, (List.cons.inj s).1]
    cases v0.bodd <;> cases c <;> rfl

/-- Two run starts with the same key and the same next letter come from cuts with the same key. -/
lemma parent_key {m p q : ℕ} (h1 : k (P p) = k (P q)) (h2 : phs m (P p) = phs m (P q))
    (h3 : k (P p+1) = k (P q+1)) : keyK (m+1) p = keyK (m+1) q := by
  rw [k_P, k_P] at h1
  rw [seed_psi, seed_psi, h1] at h3
  have : k p = k q := by revert h3; cases q.bodd <;> cases k p <;> cases k q <;> decide
  unfold keyK; rw [phs_succ, phs_succ, this, h1, h2]

lemma row_parent {j p : ℕ} (h1 : u (j+1) ≤ P p) (h2 : P p < u (j+2)) : u j ≤ p ∧ p < u (j+1) := by
  rw [u_step] at h1; rw [u_step (j+1)] at h2
  exact ⟨by by_contra c; have := P_lt.2 (not_le.1 c); omega, P_lt.1 h2⟩

/-- Passing a set of run starts to the parents. -/
lemma parents {m j B : ℕ} {T : Finset ℕ} (h0 : ∀ x ∈ T, u (j+1) ≤ x ∧ x < u (j+2)) (h1 : ∀ x ∈ T, ∃ p, P p = x)
    (h2 : ∀ x ∈ T, ∀ y ∈ T, k x = k y ∧ phs m x = phs m y ∧ k (x+1) = k (y+1))
    (ih : ∀ R : Finset ℕ, (∀ p ∈ R, u j ≤ p ∧ p < u (j+1)) → (∀ p ∈ R, ∀ q ∈ R, keyK (m+1) p = keyK (m+1) q) → R.card ≤ B) :
    T.card ≤ B := by
  refine le_trans ?_ (ih ((Finset.Ico (u j) (u (j+1))).filter fun p => P p ∈ T) ?_ ?_)
  · refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_image_le (f := P))
    obtain ⟨p, rfl⟩ := h1 x hx
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (row_parent (h0 _ hx).1 (h0 _ hx).2), hx⟩)
  · intro p hp; exact Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1
  · intro p hp q hq
    obtain ⟨a, b, c⟩ := h2 _ (Finset.mem_filter.1 hp).2 _ (Finset.mem_filter.1 hq).2
    exact parent_key a b c

lemma split_card (S : Finset ℕ) (F : ℕ → Bool) (c : Bool) :
    S.card = (S.filter fun i => F i = c).card+(S.filter fun i => F i = !c).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun i => F i = c)]
  congr 2; ext i; simp only [Finset.mem_filter]; cases F i <;> cases c <;> simp

lemma shifted (S : Finset ℕ) (d : ℕ) (c : Bool) :
    ((S.image (·+d)).filter fun v => k v = c).card = (S.filter fun i => k (i+d) = c).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (add_left_injective d)]

/-- The ascent: cuts of row `j` with a common key are few. -/
theorem ascent (g n : ℕ) : ∀ j e : ℕ, j+e = g → ∀ S : Finset ℕ, (∀ i ∈ S, u j ≤ i ∧ i < u (j+1)) →
    (∀ i ∈ S, ∀ i' ∈ S, keyK (n+e) i = keyK (n+e) i') → S.card ≤ 1+j*(4+2*mg g n) := by
  intro j
  induction j with
  | zero =>
    intro e _ S h _
    have : S ⊆ {2} := by
      intro i hi
      have a := h i hi
      have b : u 0 = 2 := rfl
      have c : u 1 = 3 := by decide
      rw [Finset.mem_singleton]; rw [b, c] at a; omega
    have := Finset.card_le_card this
    simp only [Finset.card_singleton] at this; omega
  | succ j ih =>
    intro e he S h1 h2
    set m := mg g n with hm
    have uu : u (j+1+1) = u (j+2) := rfl
    have ih' := ih (e+1) (by omega)
    set S1 := S.filter fun i => i+5 ≤ u (j+2) with hS1
    have c1 : S.card ≤ S1.card+4 := by
      rw [← Finset.card_filter_add_card_filter_not (s := S) (fun i => i+5 ≤ u (j+2))]
      refine Nat.add_le_add_left ?_ _
      refine (Finset.card_le_card (t := Finset.Ico (u (j+2)-4) (u (j+2))) fun i hi => ?_).trans (by rw [Nat.card_Ico]; omega)
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hi
      have := (h1 i a).2
      rw [Finset.mem_Ico]; omega
    have in1 : ∀ i ∈ S1, u (j+1) ≤ i ∧ i+5 ≤ u (j+2) := fun i hi =>
      ⟨(h1 i (Finset.mem_filter.1 hi).1).1, (Finset.mem_filter.1 hi).2⟩
    have key : ∀ i ∈ S1, ∀ i' ∈ S1, k i = k i' ∧ phs (n+e) i = phs (n+e) i' := fun i hi i' hi' => by
      have := h2 i (Finset.mem_filter.1 hi).1 i' (Finset.mem_filter.1 hi').1
      exact List.cons.inj this
    obtain ⟨c, hc⟩ := minority n e (j+1) (S1.image (·+1)) (by
        intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        have := in1 i hi; constructor <;> omega) (by
        intro v hv w hw
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨a, b⟩ := key i hi i' hi'
        exact phs_next b a)
    rw [he, shifted] at hc
    have c2 := split_card S1 (fun i => k (i+1)) c
    set S2 := S1.filter fun i => k (i+1) = !c with hS2
    have sub2 : ∀ i ∈ S2, i ∈ S1 ∧ k (i+1) = !c := fun i hi => Finset.mem_filter.1 hi
    have goal2 : S2.card ≤ m+(1+j*(4+2*m)) := by
      rcases S2.eq_empty_or_nonempty with z | ⟨i0, hi0⟩
      · rw [z, Finset.card_empty]; omega
      by_cases a : k i0 = !c
      · -- the next letter repeats: `i` itself is a run start
        refine le_trans (parents (m := n+e) (T := S2) (fun x hx => ?_) (fun x hx => ?_) (fun x hx y hy => ?_) ih') (by omega)
        · have := in1 x (sub2 x hx).1; omega
        · obtain ⟨x1, x2⟩ := sub2 x hx
          have xk : k x = !c := ((key x x1 i0 (sub2 i0 hi0).1).1).trans a
          have ge := (in1 x x1).1
          have g2 := two_le_u (j+1)
          have ne : k (x-1) ≠ k x := by
            intro q
            have t := no_111 (x-1)
            rw [show x-1+1 = x by omega, show x-1+2 = x+1 by omega] at t
            have t' := FC.no_222 (x-1)
            rw [show x-1+1 = x by omega, show x-1+2 = x+1 by omega] at t'
            rw [q, xk, x2] at t t'
            revert t t'; cases c <;> decide
          exact Restart.start (by omega) ne
        · obtain ⟨x1, x2⟩ := sub2 x hx
          obtain ⟨y1, y2⟩ := sub2 y hy
          obtain ⟨p, q⟩ := key x x1 y y1
          exact ⟨p, q, x2.trans y2.symm⟩
      · obtain ⟨c', hc'⟩ := minority n e (j+1) (S2.image (·+2)) (by
            intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
            have := in1 i (sub2 i hi).1; constructor <;> omega) (by
            intro v hv w hw
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
            obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hw
            obtain ⟨a, b⟩ := key i (sub2 i hi).1 i' (sub2 i' hi').1
            exact phs_next (phs_next b a) ((sub2 i hi).2.trans (sub2 i' hi').2.symm))
        rw [he, shifted] at hc'
        have c3 := split_card S2 (fun i => k (i+2)) c'
        set S3 := S2.filter fun i => k (i+2) = !c' with hS3
        have goal3 : S3.card ≤ 1+j*(4+2*m) := by
          rw [← Finset.card_image_of_injective S3 (add_left_injective 1)]
          refine parents (m := n+e) (fun x hx => ?_) (fun x hx => ?_) (fun x hx y hy => ?_) ih'
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
            have := in1 i (sub2 i (Finset.mem_filter.1 hi).1).1; constructor <;> omega
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
            obtain ⟨x1, x2⟩ := sub2 i (Finset.mem_filter.1 hi).1
            refine Restart.start (by omega) ?_
            rw [Nat.add_sub_cancel, x2, (key i x1 i0 (sub2 i0 hi0).1).1]; exact a
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
            obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hy
            obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hi
            obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hi'
            obtain ⟨x1, x2⟩ := sub2 i p1
            obtain ⟨y1, y2⟩ := sub2 i' q1
            obtain ⟨p, q⟩ := key i x1 i' y1
            exact ⟨x2.trans y2.symm, phs_next q p, p2.trans q2.symm⟩
        omega
    have r : (j+1)*(4+2*m) = j*(4+2*m)+4+2*m := by ring
    rw [r]; omega

/-- **Theorem 3**, upper bound, for every row `g` and every depth `n`. -/
theorem Cm_le (g n : ℕ) : Cm g n ≤ 1+g*(4+2*mg g n) := by
  refine Finset.sup_le fun y _ => ?_
  refine ascent g n g 0 rfl _ (fun i hi => Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1) fun i hi i' hi' => ?_
  exact (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hi').2.symm

/-- **Theorem 3**: `m_g ≤ C_max(r) ≤ 1 + g(4 + 2m_g)` with `g = r - n(r)`. -/
theorem theorem_three (r : ℕ) : mg (r-crit r) (crit r) ≤ Cmax r ∧
    Cmax r ≤ 1+(r-crit r)*(4+2*mg (r-crit r) (crit r)) := ⟨mg_le _ _, Cm_le _ _⟩

/-- **Corollary 4.** If `log(1+m_g) = o(n(r))` along some rows, every smooth word is a factor of K. -/
theorem corollary_four {s : ℕ → ℕ} (hs : StrictMono s) (h : Tendsto (fun j =>
    Real.log (1+mg (s j-crit (s j)) (crit (s j)))/(crit (s j):ℝ)) atTop (𝓝 0)) : Tgt.Dekking := by
  have t : Tendsto (fun j => (crit (s j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (crit_top.comp hs.tendsto_atTop)
  have l : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have z : Tendsto (fun j => Real.log 60/(crit (s j):ℝ)+Real.log (crit (s j):ℝ)/(crit (s j):ℝ)+
      Real.log (1+mg (s j-crit (s j)) (crit (s j)))/(crit (s j):ℝ)) atTop (𝓝 0) := by
    simpa using ((t.const_div_atTop (Real.log 60)).add (l.comp t)).add h
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((t.eventually_ge_atTop 1).and (hs.tendsto_atTop.eventually_ge_atTop 8))
  refine dekking_of_Cmax (s := fun j => s (J+j)) (fun a b h => hs (by omega))
    (z.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j J) tendsto_id)) fun j => ?_
  obtain ⟨c1, c8⟩ := hJ (J+j) (by omega)
  simp only [Function.comp_apply]
  set r := s (J+j)
  set m := mg (r-crit r) (crit r)
  have e : (Real.log 60/(crit r:ℝ)+Real.log (crit r:ℝ)/(crit r:ℝ)+Real.log (1+m)/(crit r:ℝ))*crit r =
      Real.log 60+Real.log (crit r:ℝ)+Real.log (1+m) := by field_simp
  rw [e, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith), Real.exp_log (by positivity)]
  have a : (Cmax r:ℝ) ≤ 1+((r-crit r:ℕ):ℝ)*(4+2*m) := by exact_mod_cast (theorem_three r).2
  have b : ((r-crit r:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
  have d := crit_ge r c8
  have g : (r:ℝ) ≤ 8*crit r := by linarith
  have m0 : (0:ℝ) ≤ m := by positivity
  have x1 := mul_le_mul_of_nonneg_right (b.trans g) (show (0:ℝ) ≤ 4+2*m by positivity)
  have x2 : 0 ≤ (crit r:ℝ)*m := by positivity
  linarith

/-- **Theorem 5** (Input R): both parts. -/
theorem theorem_five : (∀ r, Cmax r ≤ 1+(r-crit r)*(4+2*mg (r-crit r) (crit r))) ∧
    ∀ s : ℕ → ℕ, StrictMono s → ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) →
      (∀ j, (Cmax (s j):ℝ) ≤ Real.exp (e j*crit (s j))) → Tgt.Dekking :=
  ⟨fun r => (theorem_three r).2, fun _ hs _ he h => dekking_of_Cmax hs he h⟩

/-- The rows with `n(r) = 0`. -/
lemma crit_zero (r : ℕ) : crit r = 0 ↔ r ≤ 2 := by
  have e : crit r = 0 ↔ N r ≤ 2 := by unfold crit; rw [Nat.find_eq_zero]; simp
  rw [e]
  have b : N 3 = 3 := by decide +kernel
  constructor
  · intro h; by_contra c
    have : ∀ x, 3 ≤ x → 3 ≤ N x := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => omega
      | succ x _ ih => have := N_third x; omega
    have := this r (by omega); omega
  · intro h; interval_cases r <;> decide +kernel

lemma small_rows : (List.range 3).map Cmax = [1,2,1] := by
  have z : ∀ r, r ≤ 2 → Cmax r = Cm r 0 := by
    intro r h; unfold Cmax; rw [(crit_zero r).2 h, Nat.sub_zero]
  rw [show List.range 3 = [0,1,2] by rfl]
  simp only [List.map_cons, List.map_nil]
  rw [z 0 (by omega), z 1 (by omega), z 2 (by omega)]
  decide +kernel

end Kol.Dc
#print axioms Kol.Dc.theorem_five
#print axioms Kol.Dc.corollary_four
#print axioms Kol.Dc.small_rows
