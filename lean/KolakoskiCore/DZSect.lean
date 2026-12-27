import KolakoskiCore.DZNear

/-!
# dekking-zero-one §10.10: sections of the reflection

A prefix permutation is recorded by its changes: `e v` tells whether the letter after `v` changes.

* `act e`: the action on words; `comp`: composition; `act_eR`: `ρ` changes the letter after `v`
  exactly when `|Wf [2] v|` is even.
* `Sec κ e`: the identities (10.21), with a parameter `κ`; `sec_eR`: every section of `ρ` has them.
* `exists_zero`: a section of `ρ` has a zero at a nonempty word.
* `transitive`: a zero at a nonempty word makes the sections act transitively on every level.
* `level_bound`: a function on a level that changes little along the sections is nearly constant.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG

/-- The changes of a prefix permutation. -/
abbrev Por := List Bool → Bool

/-- The action on words. -/
def act : Por → List Bool → List Bool
  | _, [] => []
  | e, x :: xs => (x ^^ e []) :: act (fun v => e (x :: v)) xs

@[simp] lemma act_nil (e : Por) : act e [] = [] := rfl
@[simp] lemma length_act (e : Por) (w : List Bool) : (act e w).length = w.length := by
  induction w generalizing e with
  | nil => rfl
  | cons x xs ih => simp [act, ih]

lemma act_append (e : Por) (u v : List Bool) :
    act e (u ++ v) = act e u ++ act (fun z => e (u ++ z)) v := by
  induction u generalizing e with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, act, ih]

lemma act_snoc (e : Por) (u : List Bool) (x : Bool) : act e (u ++ [x]) = act e u ++ [x ^^ e u] := by
  rw [act_append]; simp [act]

lemma act_surj (e : Por) (w : List Bool) : ∃ z, act e z = w := by
  induction w generalizing e with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨z, hz⟩ := ih fun v => e ((x ^^ e []) :: v)
    exact ⟨(x ^^ e []) :: z, by simp [act, hz]⟩

lemma act_congr {e f : Por} {w : List Bool} (h : ∀ v, v.length < w.length → e v = f v) :
    act e w = act f w := by
  induction w generalizing e f with
  | nil => rfl
  | cons x xs ih =>
    rw [act, act, h [] (by simp), ih fun v hv => h (x :: v) (by simpa using hv)]

/-- `f` first, then `e`. -/
def comp (e f : Por) : Por := fun v => f v ^^ e (act f v)

lemma act_comp (e f : Por) (w : List Bool) : act (comp e f) w = act e (act f w) := by
  induction w generalizing e f with
  | nil => rfl
  | cons x xs ih =>
    have := ih (fun v => e ((x ^^ f []) :: v)) fun v => f (x :: v)
    simp only [act]
    refine congrArg₂ _ (by simp [comp]) (Eq.trans ?_ this)
    rfl

/-- The changes made by `ρ`. -/
def eR : Por := fun v => !(Wf [true] v).length.bodd

lemma act_par (w ts : List Bool) : act (fun v => !(Wf w v).length.bodd) ts = J (Bf w ts) := by
  induction ts generalizing w with
  | nil => rfl
  | cons x xs ih =>
    have := ih (E x w)
    simp only [act, Bf_cons, J, List.map_cons]
    refine congrArg₂ _ ?_ this
    change (x ^^ !w.length.bodd) = !(x ^^ w.length.bodd)
    simp

lemma act_eR (n : ℕ) (v : R) : pre n (rho v) = act eR (pre n v) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [pre_cons, pre_cons, act, rho_zero, rho, tl_cons, pre_cp, pre_g, pre_g]
    refine congrArg₂ _ (by simp [eR, Wf]) ?_
    have := act_par (E (v 0) [true]) (pre n (tl v))
    rw [show E (v 0) [true] = [v 0] ++ [v 0] from rfl, Bf_append] at this
    exact this.symm

/-- The identities (10.21), with the constant `κ`. -/
structure Sec (κ : Bool) (e : Por) : Prop where
  sib : ∀ v, e (v ++ [false]) = e (v ++ [true])
  par : ∀ v, (e (v ++ [false, false]) ^^ e (v ++ [true, false])) = (κ ^^ e (v ++ [false]))

lemma Sec.sib' {κ : Bool} {e : Por} (h : Sec κ e) (v : List Bool) (x : Bool) :
    e (v ++ [x]) = e (v ++ [false]) := by cases x <;> [rfl; exact (h.sib v).symm]

lemma Sec.section {κ : Bool} {e : Por} (h : Sec κ e) (u : List Bool) :
    Sec κ fun v => e (u ++ v) :=
  ⟨fun v => by simpa using h.sib (u ++ v), fun v => by simpa using h.par (u ++ v)⟩

lemma Sec.par' {κ : Bool} {e : Por} (h : Sec κ e) (v : List Bool) (x y : Bool) :
    (e (v ++ [x, y]) ^^ e (v ++ [!x, y])) = (κ ^^ e (v ++ [false])) := by
  have h1 : ∀ x y, e (v ++ [x, y]) = e (v ++ [x, false]) := fun x y => by
    simpa using h.sib' (v ++ [x]) y
  rw [h1 x, h1 (!x), ← h.par v]
  cases x <;> simp [Bool.xor_comm]

lemma Sec.comp {κ μ : Bool} {e f : Por} (h : Sec κ e) (h' : Sec μ f) : Sec (κ ^^ μ) (comp e f) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · simp only [Ray.comp, act_snoc, h'.sib v]
    rw [h.sib' _ (false ^^ f v), h.sib' _ (true ^^ f v)]
  · have e1 : ∀ x, act f (v ++ [x, false]) = act f v ++ [x ^^ f v, f (v ++ [false])] := fun x => by
      rw [show v ++ [x, false] = (v ++ [x]) ++ [false] by simp, act_snoc, act_snoc,
        h'.sib' v x]; simp
    simp only [Ray.comp, e1, act_snoc]
    have h1 := h.par' (act f v) (false ^^ f v) (f (v ++ [false]))
    have h2 := h'.par v
    rw [show (!(false ^^ f v)) = (true ^^ f v) by simp] at h1
    rw [h.sib' (act f v) (false ^^ f v)]
    revert h1 h2
    generalize e (act f v ++ [false ^^ f v, f (v ++ [false])]) = a
    generalize e (act f v ++ [true ^^ f v, f (v ++ [false])]) = b
    generalize e (act f v ++ [false]) = c
    generalize f (v ++ [false, false]) = p
    generalize f (v ++ [true, false]) = q
    generalize f (v ++ [false]) = r
    revert a b c p q r; clear h h'; revert κ μ; decide

lemma Wf_app' (w a b : List Bool) : Wf w (a ++ b) = Wf (Wf w a) b := by
  induction a generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih _

lemma sec_len (w : List Bool) : Sec true fun v => !(Wf w v).length.bodd := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · simp only [Wf_app', Wf, length_E']
  · simp only [Wf_app', Wf]
    set u := Wf w v
    have h1 : E true u = (E false u).map (!·) := E_not' false u
    have h2 : (E false (E false u)).length + (E false (E true u)).length = 3 * (E false u).length := by
      rw [length_E', length_E' _ (E true u), h1]
      have := List.count_false_add_count_true (E false u)
      have h3 : ((E false u).map (!·)).count true = (E false u).count false := by
        generalize E false u = l
        induction l with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [ih]
      rw [h3, List.length_map]; omega
    have h3 := congrArg Nat.bodd h2
    rw [Nat.bodd_add, Nat.bodd_mul] at h3
    revert h3
    generalize (E false (E false u)).length.bodd = a
    generalize (E false (E true u)).length.bodd = b
    generalize (E false u).length.bodd = c
    revert a b c; decide

/-- **(10.21)** for `ρ`. -/
theorem sec_eR : Sec true eR := sec_len [true]

/-! ### No section of `ρ` changes every letter -/

lemma len2 (c : Bool) (x : List Bool) :
    2 * (((E false (E c x)).length : ℤ) + (E false (E c (x.map (!·)))).length)
      = 9 * x.length + (if x.length.bodd then (if c then 3 else -3) else 0) := by
  induction x generalizing c with
  | nil => simp [E]
  | cons b x ih =>
    have h := ih (!c)
    simp only [length_E'] at h ⊢
    simp only [List.map_cons, E, List.count_append, List.length_cons, Nat.bodd_succ]
    cases b <;> cases c <;> cases hb : x.length.bodd <;>
      simp [val, hb, List.replicate_succ] at h ⊢ <;> omega

lemma pow_dvd (m : ℕ) : ∀ W : List Bool, (∀ v, v ≠ [] → (Wf W v).length.bodd = false) →
    2 ^ m ∣ (E false W).length := by
  induction m with
  | zero => exact fun _ _ => by simp
  | succ m ih =>
    intro W h
    have h1 := ih (E false (E false W)) fun v _ => h ([false, false] ++ v) (by simp)
    have h2 := ih (E false (E true W)) fun v _ => h ([true, false] ++ v) (by simp)
    have h3 := len2 false (E false W)
    rw [← E_not' false W] at h3
    have h0 : (E false W).length.bodd = false := h [false] (by simp)
    rw [h0] at h3
    simp only [Bool.false_eq_true, ite_false, add_zero] at h3
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have h4 : 2 ^ (m + 1) ∣ 9 * (E false W).length := ⟨a + b, by
      have : 9 * (E false W).length
          = 2 * ((E false (E false (E false W))).length + (E false (E false (E true W))).length) := by
        have := h3.symm; exact_mod_cast this
      rw [this, ha, hb]; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left _ (by norm_num)) h4

/-- No section of `ρ` changes every letter after the first. -/
theorem exists_zero {w : List Bool} (hw : w ≠ []) :
    ∃ v, v ≠ [] ∧ (!(Wf w v).length.bodd) = false := by
  by_contra H
  push Not at H
  have h := pow_dvd (E false w).length w fun v hv => by
    have := H v hv; revert this; cases (Wf w v).length.bodd <;> simp
  have h0 : 0 < (E false w).length := by
    rw [length_E']; have := List.length_pos_iff.2 hw; omega
  have := Nat.le_of_dvd h0 h
  exact absurd (Nat.lt_two_pow_self (n := (E false w).length)) (by omega)

/-! ### Transitivity -/

/-- Products of sections of `e`; the flag is the parity of their number. -/
inductive Gen (e : Por) : Bool → Por → Prop
  | sec (u : List Bool) : Gen e true fun v => e (u ++ v)
  | comp {a b f g} : Gen e a f → Gen e b g → Gen e (a ^^ b) (comp f g)

lemma Gen.isSec {e : Por} (he : Sec true e) {a : Bool} {f : Por} (h : Gen e a f) : Sec a f := by
  induction h with
  | sec u => exact he.section u
  | comp _ _ h1 h2 => exact h1.comp h2

lemma comp_root (f g : Por) : comp f g [] = (g [] ^^ f []) := rfl
lemma comp_one {κ : Bool} {f : Por} (h : Sec κ f) (g : Por) :
    comp f g [false] = (g [false] ^^ f [false]) := by
  have := h.sib' [] (false ^^ g [])
  simp only [comp, act]; rw [← List.nil_append [false ^^ g []], this]; rfl

/-- Transitivity on level `n` of a class closed under composition with `κ = 0` and all pairs. -/
lemma trans_aux (n : ℕ) : ∀ Γ : Por → Prop, (∀ f g, Γ f → Γ g → Γ (comp f g)) →
    (∀ f, Γ f → Sec false f) → (∀ a b, ∃ f, Γ f ∧ f [] = a ∧ f [false] = b) →
    ∀ w w' : List Bool, w.length = n → w'.length = n → ∃ f, Γ f ∧ act f w = w' := by
  induction n with
  | zero =>
    intro Γ _ _ h w w' hw hw'
    obtain ⟨f, hf, -⟩ := h false false
    rw [List.length_eq_zero_iff.1 hw, List.length_eq_zero_iff.1 hw']
    exact ⟨f, hf, rfl⟩
  | succ n ih =>
    intro Γ hc hs h w w' hw hw'
    -- sections at `1` of the elements fixing the first letter
    let Γ1 : Por → Prop := fun f => ∃ g, Γ g ∧ g [] = false ∧ f = fun v => g (false :: v)
    have c1 : ∀ f g, Γ1 f → Γ1 g → Γ1 (comp f g) := by
      rintro _ _ ⟨f, hf, f0, rfl⟩ ⟨g, hg, g0, rfl⟩
      refine ⟨comp f g, hc _ _ hf hg, by simp [comp_root, f0, g0], ?_⟩
      funext v; simp [comp, act, g0]
    have s1 : ∀ f, Γ1 f → Sec false f := by
      rintro _ ⟨f, hf, -, rfl⟩; exact (hs f hf).section [false]
    obtain ⟨g, hg, g0, -⟩ := h true false
    obtain ⟨k, hk, k0, k1⟩ := h false true
    have sg := hs g hg; have sk := hs k hk
    -- the three elements
    have hpar := sk.par []
    have hsib := sk.sib []
    simp only [List.nil_append, k1] at hpar hsib
    have hgsib := sg.sib []
    simp only [List.nil_append] at hgsib
    have hA : Γ1 fun v => k (false :: v) := ⟨k, hk, k0, rfl⟩
    have hP : Γ1 fun v => comp g g (false :: v) :=
      ⟨comp g g, hc _ _ hg hg, by simp [comp_root, g0], rfl⟩
    have hQ : Γ1 fun v => comp g (comp k g) (false :: v) :=
      ⟨comp g (comp k g), hc _ _ hg (hc _ _ hk hg), by simp [comp_root, g0, k0], rfl⟩
    have full : ∀ a b, ∃ f, Γ1 f ∧ f [] = a ∧ f [false] = b := by
      set A : Por := fun v => k (false :: v) with eA
      set P : Por := fun v => comp g g (false :: v) with eP
      set Q : Por := fun v => comp g (comp k g) (false :: v) with eQ
      have a0 : A [] = true := k1
      have a1 : A [false] = k [false, false] := rfl
      have gs2 : ∀ x y, g [x, y] = g [x, false] := fun x y => sg.sib' [x] y
      have ks2 : ∀ x y, k [x, y] = k [x, false] := fun x y => sk.sib' [x] y
      have p0 : P [] = false := by
        simp [eP, comp, act, g0, hgsib]
      have p1 : P [false] = (g [false, false] ^^ g [true, false]) := by
        simp only [eP, comp, act, g0]; rw [gs2 _ (false ^^ g [false])]; rfl
      have q0 : Q [] = true := by
        simp only [eQ, comp, act, g0, k0]
        simp [hgsib, ← hsib]
      have q1 : Q [false] = (g [false, false] ^^ k [true, false] ^^ g [true, false]) := by
        simp only [eQ, comp, act, g0, k0]
        rw [gs2 _ (_ ^^ _)]
        simp only [Bool.false_xor, Bool.xor_false]
        rw [ks2 _ (g [false])]
      have pr : ∀ {f f'}, Γ1 f → Γ1 f' → comp f f' [] = (f' [] ^^ f []) ∧
          comp f f' [false] = (f' [false] ^^ f [false]) := fun h1 _ =>
        ⟨rfl, comp_one (s1 _ h1) _⟩
      have AA := pr hA hA
      have AQ := pr hA hQ
      have PQ := pr hP hQ
      have gAQ := c1 _ _ hA hQ
      have gPQ := c1 _ _ hP hQ
      intro a b
      cases a
      · cases b
        · exact ⟨_, c1 _ _ hA hA, by rw [AA.1]; simp, by rw [AA.2]; simp⟩
        · by_cases hx : P [false] = true
          · exact ⟨_, hP, p0, hx⟩
          · refine ⟨_, gAQ, by rw [AQ.1, a0, q0]; rfl, ?_⟩
            rw [AQ.2, q1, a1]
            rw [p1] at hx
            revert hx hpar
            generalize g [false, false] = p; generalize g [true, false] = q
            generalize k [false, false] = r; generalize k [true, false] = s
            revert p q r s; decide
      · by_cases hx : A [false] = b
        · exact ⟨_, hA, a0, hx⟩
        · refine ⟨_, c1 _ _ hP hQ, by rw [PQ.1, p0, q0]; rfl, ?_⟩
          rw [PQ.2, q1, p1]
          rw [a1] at hx
          revert hx hpar
          generalize g [false, false] = p; generalize g [true, false] = q
          generalize k [false, false] = r; generalize k [true, false] = s
          revert p q r s b; decide
    have key : ∀ u u' : List Bool, u.length = n → u'.length = n →
        ∃ f, Γ f ∧ act f (false :: u) = false :: u' := fun u u' hu hu' => by
      obtain ⟨_, ⟨f, hf, f0, rfl⟩, e⟩ := ih Γ1 c1 s1 full u u' hu hu'
      exact ⟨f, hf, by rw [act, f0, e]; rfl⟩
    have key2 : ∀ (u : List Bool) (w' : List Bool), u.length = n → w'.length = n + 1 →
        ∃ f, Γ f ∧ act f (false :: u) = w' := fun u w' hu hw' => by
      obtain _ | ⟨x, u'⟩ := w'
      · simp at hw'
      have hu' : u'.length = n := by simpa using hw'
      cases x
      · exact key u u' hu hu'
      · obtain ⟨z, hz⟩ := act_surj (fun v => g (false :: v)) u'
        obtain ⟨f, hf, e⟩ := key u z hu (by rw [← hu', ← hz, length_act])
        exact ⟨comp g f, hc _ _ hg hf, by rw [act_comp, e, act, g0, hz]; rfl⟩
    obtain _ | ⟨x, u⟩ := w
    · simp at hw
    have hu : u.length = n := by simpa using hw
    cases x
    · exact key2 u w' hu hw'
    · obtain ⟨f, hf, e⟩ := key2 (act (fun v => g (true :: v)) u) w' (by simpa using hu) hw'
      exact ⟨comp f g, hc _ _ hf hg, by rw [act_comp, act, g0]; exact e⟩

/-- **Transitivity.** -/
theorem transitive {e : Por} (he : Sec true e) {v : List Bool} (hv : v ≠ []) (h0 : e v = false)
    {w w' : List Bool} (h : w.length = w'.length) : ∃ f, Gen e false f ∧ act f w = w' := by
  refine trans_aux w.length (Gen e false) (fun f g hf hg => .comp hf hg) (fun f hf => hf.isSec he)
    ?_ w w' rfl h.symm
  obtain ⟨u, x, rfl⟩ : ∃ u x, v = u ++ [x] := ⟨_, _, (List.dropLast_append_getLast hv).symm⟩
  rw [he.sib'] at h0
  have h1 : e (u ++ [true]) = false := by rw [he.sib', h0]
  have hp := he.par u
  rw [h0] at hp
  have gA := Gen.sec (e := e) (u ++ [false])
  have gB := Gen.sec (e := e) (u ++ [true])
  have gC := Gen.sec (e := e) (u ++ [false, false])
  have gD := Gen.sec (e := e) (u ++ [true, false])
  set A : Por := fun v => e (u ++ [false] ++ v) with eA
  set B : Por := fun v => e (u ++ [true] ++ v) with eB
  set C : Por := fun v => e (u ++ [false, false] ++ v) with eC
  set D : Por := fun v => e (u ++ [true, false] ++ v) with eD
  have a0 : A [] = false := by simpa [eA] using h0
  have b0 : B [] = false := by simpa [eB] using h1
  have ab : (A [false] ^^ B [false]) = true := by simpa [eA, eB] using hp
  have cd : (C [] ^^ D []) = true := by simpa [eC, eD] using hp
  obtain ⟨F, gF, f0⟩ : ∃ F, Gen e true F ∧ F [] = true := by
    by_cases hc : C [] = true
    · exact ⟨C, gC, hc⟩
    · exact ⟨D, gD, by revert cd hc; cases C [] <;> cases D [] <;> simp⟩
  have pr : ∀ {f f'}, Gen e true f → comp f f' [] = (f' [] ^^ f []) ∧
      comp f f' [false] = (f' [false] ^^ f [false]) := fun h1 =>
    ⟨rfl, comp_one (h1.isSec he) _⟩
  intro a b
  have P1 := pr (f' := A) gA
  have P2 := pr (f' := B) gA
  have P3 := pr (f' := A) gF
  have P4 := pr (f' := B) gF
  cases a
  · cases b
    · exact ⟨_, .comp gA gA, by rw [P1.1, a0]; rfl, by rw [P1.2]; simp⟩
    · exact ⟨_, .comp gA gB, by rw [P2.1, a0, b0]; rfl, by
        rw [P2.2]; revert ab; cases A [false] <;> cases B [false] <;> simp⟩
  · by_cases hx : (A [false] ^^ F [false]) = b
    · exact ⟨_, .comp gF gA, by rw [P3.1, a0, f0]; rfl, by rw [P3.2, hx]⟩
    · refine ⟨_, .comp gF gB, by rw [P4.1, b0, f0]; rfl, ?_⟩
      rw [P4.2]; revert ab hx
      cases A [false] <;> cases B [false] <;> cases F [false] <;> cases b <;> simp

/-- A function on level `n` that changes by at most `c` along every section of `e` varies by at
most `2ⁿ c`. -/
theorem level_bound {e : Por} (he : Sec true e) {v : List Bool} (hv : v ≠ []) (h0 : e v = false)
    {n : ℕ} {X : List Bool → ℝ} {c : ℝ}
    (hX : ∀ u w, w.length = n → |X (act (fun z => e (u ++ z)) w) - X w| ≤ c)
    {w w' : List Bool} (hw : w.length = n) (hw' : w'.length = n) : |X w - X w'| ≤ 2 ^ n * c := by
  classical
  let V := {l : List Bool // l.length = n}
  let r : V → V → Prop := fun a b => ∃ u, act (fun z => e (u ++ z)) a.1 = b.1
  let G : SimpleGraph V := SimpleGraph.fromRel r
  have hG : ∀ a b, G.Adj a b → |X a.1 - X b.1| ≤ c := by
    rintro a b h
    rcases ((SimpleGraph.fromRel_adj r a b).1 h).2 with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [abs_sub_comm, ← hu]; exact hX u a.1 a.2
    · rw [← hu]; exact hX u b.1 b.2
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hX [] w hw)
  have hwalk : ∀ a b (p : G.Walk a b), |X a.1 - X b.1| ≤ p.length * c := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b d h p ih =>
      rw [SimpleGraph.Walk.length_cons]; push_cast
      have h1 := hG _ _ h
      have h2 := abs_sub_le (X a.1) (X b.1) (X d.1)
      linarith
  have hreach : ∀ {a f}, Gen e a f → ∀ x : V, G.Reachable x ⟨act f x.1, by simp [x.2]⟩ := by
    intro a f hf
    induction hf with
    | sec u =>
      intro x
      by_cases hx : x = ⟨act (fun z => e (u ++ z)) x.1, by simp [x.2]⟩
      · rw [← hx]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj r _ _).2 ⟨hx, .inl ⟨u, rfl⟩⟩)
    | comp _ _ h1 h2 =>
      intro x
      have := (h2 x).trans (h1 _)
      simpa only [act_comp] using this
  obtain ⟨f, hf, ef⟩ := transitive he hv h0 (hw.trans hw'.symm)
  have hr := hreach hf ⟨w, hw⟩
  simp only [ef] at hr
  have : Finite V := List.finite_length_eq Bool n
  have : Fintype V := Fintype.ofFinite _
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have h1 := hp.length_lt
  have h2 : Fintype.card V = 2 ^ n := by
    have := card_vector (α := Bool) n
    rw [Fintype.card_bool] at this
    rw [← this]; exact Fintype.card_congr (Equiv.refl _)
  refine (hwalk _ _ p).trans (mul_le_mul_of_nonneg_right ?_ hc0)
  rw [h2] at h1; exact_mod_cast h1.le

end Ray
end DZ
end Kol
