import KolakoskiCore.SRWord

/-!
# The writing rule

Section 3 of the published note `structure/self-reader-barrier`, in a form without rows or grids:
every late base `k` carries its own chain of marks `m_0, m_1, …, m_{s-1}`, each a child of the
previous one, and the last mark is the reserved run of the tile of `k`.
-/

namespace Kol
namespace SR

open List

/-- The iterate `P^v (k)`. -/
abbrev it (c : ℕ → ℕ) (v k : ℕ) : ℕ := (P c)^[v] k

lemma it_succ (c : ℕ → ℕ) (v k : ℕ) : it c (v + 1) k = P c (it c v k) :=
  Function.iterate_succ_apply' _ _ _
lemma it_add (c : ℕ → ℕ) (v w k : ℕ) : it c (v + w) k = it c v (it c w k) :=
  Function.iterate_add_apply _ _ _ _

/-- Parameters: the exponent `s`, the forcing age `u`, the depth `d₀` of the first mark, the end
`b₀` of the Kolakoski prefix (counted in runs) and whether the balancing policy is on. -/
structure Pr where
  s : ℕ
  u : ℕ
  d₀ : ℕ
  b₀ : ℕ
  pol : Bool

namespace Pr
/-- The depth of the reserved tiles. -/
def d (p : Pr) : ℕ := p.d₀ + (p.s - 1)
/-- The programmed depth `D = d + H`. -/
def D (p : Pr) : ℕ := p.d + (2 * p.s + 2)
end Pr

/-- `i` lies in `S_v = P^v(ℕ)`. -/
def Sv (c : ℕ → ℕ) (v i : ℕ) : Prop := ∃ k, it c v k = i
/-- Births: cuts `≥ 2` that are not run starts. -/
def Bir (c : ℕ → ℕ) (k : ℕ) : Prop := 2 ≤ k ∧ ¬ ∃ l, P c l = k
/-- Cuts of age exactly `D`. -/
def Age (c : ℕ → ℕ) (D i : ℕ) : Prop := ∃ k, Bir c k ∧ it c D k = i

/-- The position in its run of the next mark. -/
noncomputable def qn (t : ℕ) (x : Bits) : ℕ :=
  sInf {q | min t 1 ≤ q ∧ A (t + 1) ((g 1)^[q] (tl x)) = true}

/-- Admissible first marks. -/
def M0 (p : Pr) (c : ℕ → ℕ) (i : ℕ) : Prop := i % 2 = 0 ∧ c i = 2 ∧ ¬ Sv c (p.u - 1) i

/-- `Mk p c k t i`: the cut `i` is the mark `m_t` of the base `k`. -/
def Mk (p : Pr) (c : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → Prop
  | 0, i => p.b₀ ≤ it c p.d₀ k ∧ it c p.d₀ k ≤ i ∧ i < it c p.d₀ (k + 1) ∧ M0 p c i ∧
      ∀ j < i, it c p.d₀ k ≤ j → ¬ M0 p c j
  | t + 1, i => ∃ l, Mk p c k t l ∧ i = P c l + qn t (Y c l)

/-- The value of the run `m_{s-2}`: it makes `C_s` odd at the reserved run. -/
noncomputable def chi (s : ℕ) (x : Bits) : ℕ :=
  if C s ((g 1)^[qn (s - 2) x] (tl x)) 1 = true then 1 else 2 ^ s + 1

/-- The reserved run `r` belongs to a tile that is not complete at `i`. -/
def Opn (p : Pr) (c : ℕ → ℕ) (i r : ℕ) : Prop := ∃ k, Mk p c k (p.s - 1) r ∧ i < it c p.d (k + 1)

open Classical in
/-- 25 times the excess of the written word before the run `i`, an unresolved reserved run
counting as 1. -/
noncomputable def Za (p : Pr) (c : ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ r ∈ Finset.range i, (c r : ℤ) * (25 * (if Opn p c i r then 1 else (c (P c r) : ℤ)) - 43)

open Classical in
/-- The value of run `i`. -/
noncomputable def dec (p : Pr) (θ : ℕ → Bool) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 2 = 1 then 2
  else if i < p.b₀ then 1
  else if Sv c p.u i then (if Age c p.D i then 1 else 2 ^ p.s + 1)
  else if ∃ k t, t + 3 ≤ p.s ∧ Mk p c k t i then 2 ^ p.s + 1
  else if ∃ k, Mk p c k (p.s - 2) i then chi p.s (Y c i)
  else if ∃ k, Mk p c k (p.s - 1) i then
    (if ∃ k, Mk p c k (p.s - 1) i ∧ θ k = true then 2 ^ p.s + 1 else 1)
  else if p.pol = true ∧ c i ≤ 2 ∧ Za p c i < 0 then 2 ^ p.s + 1 else 1

/-! ### Causality -/

section causal
variable {c c' : ℕ → ℕ} {n : ℕ}

lemma it_le (hp : ∀ y, 1 ≤ c y) (v k : ℕ) : k ≤ it c v k := by
  induction v with
  | zero => exact le_rfl
  | succ v ih => rw [it_succ]; exact ih.trans (le_P hp _)

lemma it_mono (hp : ∀ y, 1 ≤ c y) (v : ℕ) : StrictMono (it c v) := (P_strictMono hp).iterate v

lemma it_congr (hp : ∀ y, 1 ≤ c y) (h : ∀ y < n, c y = c' y) (v k : ℕ) (hk : it c v k ≤ n) :
    it c' v k = it c v k := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have h1 : it c v k ≤ n := by rw [it_succ] at hk; exact (le_P hp _).trans hk
    rw [it_succ, it_succ, ih h1, P_congr h h1]

variable (hp : ∀ y, 1 ≤ c y) (hp' : ∀ y, 1 ≤ c' y) (h : ∀ y < n, c y = c' y)
include hp hp' h

lemma it_eq_iff {i : ℕ} (hi : i ≤ n) (v k : ℕ) : it c v k = i ↔ it c' v k = i := by
  constructor
  · intro e; rw [it_congr hp h v k (by omega), e]
  · intro e; rw [it_congr hp' (fun y hy => (h y hy).symm) v k (by omega), e]

lemma it_le_iff {i : ℕ} (hi : i ≤ n) (v k : ℕ) : it c v k ≤ i ↔ it c' v k ≤ i := by
  constructor
  · intro e; rw [it_congr hp h v k (by omega)]; exact e
  · intro e; rw [it_congr hp' (fun y hy => (h y hy).symm) v k (by omega)]; exact e

lemma Sv_iff {i : ℕ} (hi : i ≤ n) (v : ℕ) : Sv c v i ↔ Sv c' v i :=
  exists_congr fun k => it_eq_iff hp hp' h hi v k

lemma Bir_iff {i : ℕ} (hi : i ≤ n) : Bir c i ↔ Bir c' i :=
  and_congr_right fun _ => not_congr (Sv_iff hp hp' h hi 1)

lemma Age_iff {i : ℕ} (hi : i ≤ n) (D : ℕ) : Age c D i ↔ Age c' D i := by
  refine exists_congr fun k => ?_
  have h1 := it_eq_iff hp hp' h hi D k
  constructor
  · rintro ⟨a, b⟩
    exact ⟨(Bir_iff hp hp' h (by have := it_le hp D k; omega)).1 a, h1.1 b⟩
  · rintro ⟨a, b⟩
    exact ⟨(Bir_iff hp hp' h (by have := it_le hp' D k; omega)).2 a, h1.2 b⟩

lemma M0_iff (p : Pr) {i : ℕ} (hi : i < n) : M0 p c i ↔ M0 p c' i := by
  unfold M0; rw [h i hi, Sv_iff hp hp' h hi.le]

lemma Mk_iff (p : Pr) (k t : ℕ) : ∀ i < n, (Mk p c k t i ↔ Mk p c' k t i) := by
  induction t with
  | zero =>
    intro i hi
    have h1 := it_le_iff hp hp' h hi.le p.d₀ k
    have h2 := it_le_iff hp hp' h hi.le p.d₀ (k + 1)
    have h3 : it c p.d₀ k ≤ i → it c' p.d₀ k = it c p.d₀ k := fun e => it_congr hp h _ _ (by omega)
    unfold Mk
    rw [M0_iff hp hp' h p hi]
    constructor
    · rintro ⟨a, b, e, f, g⟩
      refine ⟨by rw [h3 b]; exact a, h1.1 b, by omega, f, fun j hj hk => ?_⟩
      rw [← M0_iff hp hp' h p (hj.trans hi)]; exact g j hj (by rw [← h3 b]; exact hk)
    · rintro ⟨a, b, e, f, g⟩
      have b' := h1.2 b
      refine ⟨by rw [← h3 b']; exact a, b', by omega, f, fun j hj hk => ?_⟩
      rw [M0_iff hp hp' h p (hj.trans hi)]; exact g j hj (by rw [h3 b']; exact hk)
  | succ t ih =>
    intro i hi
    unfold Mk
    constructor
    · rintro ⟨l, a, b⟩
      have hl : l < n := by have := le_P hp l; omega
      exact ⟨l, (ih l hl).1 a, by
        rw [← P_congr h hl.le, ← Y_congr fun y hy => h y (by omega)]; exact b⟩
    · rintro ⟨l, a, b⟩
      have hl : l < n := by have := le_P hp' l; omega
      exact ⟨l, (ih l hl).2 a, by
        rw [P_congr h hl.le, Y_congr fun y hy => h y (by omega)]; exact b⟩

lemma Opn_iff (p : Pr) {i r : ℕ} (hi : i < n) (hr : r < i) : Opn p c i r ↔ Opn p c' i r := by
  refine exists_congr fun k => ?_
  rw [Mk_iff hp hp' h p k _ r (by omega)]
  have := it_le_iff hp hp' h hi.le p.d (k + 1)
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

/-- The rule at `i` depends on the letters up to `i`, on the values of the runs before `i` that
are not open reservations, and on the bit `θ` if `i` is a reserved run. -/
lemma dec_congr (p : Pr) {θ θ' : ℕ → Bool} {i : ℕ} (hi : i < n)
    (hθ : ∀ k, Mk p c k (p.s - 1) i → θ k = θ' k)
    (ha : ∀ r < i, c (P c r) = c' (P c' r) ∨ Opn p c i r) : dec p θ c i = dec p θ' c' i := by
  have hM := fun k t => Mk_iff hp hp' h p k t i hi
  have hθ' : (∃ k, Mk p c k (p.s - 1) i ∧ θ k = true) ↔
      ∃ k, Mk p c' k (p.s - 1) i ∧ θ' k = true := by
    refine exists_congr fun k => ?_
    constructor
    · rintro ⟨a, b⟩; exact ⟨(hM _ _).1 a, by rw [← hθ k a]; exact b⟩
    · rintro ⟨a, b⟩; have a' := (hM _ _).2 a; exact ⟨a', by rw [hθ k a']; exact b⟩
  have hZ : Za p c i = Za p c' i := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr := Finset.mem_range.1 hr
    have h1 := Opn_iff hp hp' h p hi hr
    rw [h r (by omega)]
    by_cases ho : Opn p c i r
    · simp only [ho, h1.1 ho, ite_true]
    · have : ¬ Opn p c' i r := fun e => ho (h1.2 e)
      simp only [ho, this, ite_false, (ha r hr).resolve_right ho]
  unfold dec
  classical
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ =>
    ite_congr (propext (Sv_iff hp hp' h hi.le _))
      (fun _ => ite_congr (propext (Age_iff hp hp' h hi.le _)) (fun _ => rfl) fun _ => rfl) fun _ =>
    ite_congr (propext (exists_congr fun k => exists_congr fun t => and_congr_right fun _ => hM k t))
      (fun _ => rfl) fun _ =>
    ite_congr (propext (exists_congr fun k => hM k _))
      (fun _ => by rw [Y_congr fun y hy => h y (hy.trans hi)]) fun _ =>
    ite_congr (propext (exists_congr fun k => hM k _))
      (fun _ => ite_congr (propext hθ') (fun _ => rfl) fun _ => rfl) fun _ =>
    ite_congr (by rw [hZ, h i hi]) (fun _ => rfl) fun _ => rfl

end causal

/-! ### Words written by the rule -/

/-- `c` is the word written by the rule with the reservation bits `θ`. -/
def Ws (p : Pr) (θ : ℕ → Bool) (c : ℕ → ℕ) : Prop :=
  Rd p.s c ∧ ∀ i, c (P c i) = dec p θ c i

lemma dec_odd (p : Pr) (θ : ℕ → Bool) (c : ℕ → ℕ) {i : ℕ} (hi : i % 2 = 1) : dec p θ c i = 2 := by
  simp [dec, hi]

lemma dec_even (p : Pr) (θ : ℕ → Bool) (c : ℕ → ℕ) {i : ℕ} (hi : i % 2 = 0) :
    dec p θ c i = 1 ∨ dec p θ c i = 2 ^ p.s + 1 := by
  unfold dec chi; split_ifs <;> simp_all

lemma dec_early (p : Pr) (θ : ℕ → Bool) (c : ℕ → ℕ) {i : ℕ} (hi : i < p.b₀) :
    dec p θ c i = 1 + i % 2 := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [dec, hi, e]

theorem exists_Ws (p : Pr) (hb : 2 ≤ p.b₀) (θ : ℕ → Bool) : ∃ c, Ws p θ c := by
  have hd0 : ∀ c, dec p θ c 0 = 1 := fun c => dec_early p θ c (by omega)
  have hd1 : ∀ c, dec p θ c 1 = 2 := fun c => dec_early p θ c (by omega)
  obtain ⟨c, h0, h1, hp, hr⟩ := exists_word (dec p θ) (fun c i => by
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rcases dec_even p θ c e with e | e <;> simp [e]
    · rw [dec_odd p θ c e]; omega) hd0 hd1
  have key : ∀ i, dec p θ (cut (P c i) c) i = dec p θ c i := by
    intro i
    rcases Nat.lt_or_ge i 2 with hi | hi
    · rw [dec_early p θ _ (by omega), dec_early p θ _ (by omega)]
    · have hi' : i < P c i := by
        have h2 : P c 2 = 3 := by simp [P, Finset.sum_range_succ, h0, h1]
        have := P_add_ge hp 2 (i - 2); rw [h2, show 2 + (i - 2) = i by omega] at this; omega
      have hag : ∀ y < P c i, c y = cut (P c i) c y := fun y hy => by simp [cut, hy]
      refine (dec_congr hp (fun y => by unfold cut; split_ifs <;> simp [hp]) hag p hi'
        (fun _ _ => rfl) fun r hr => Or.inl ?_).symm
      rw [← P_congr hag (by omega)]; exact hag _ (P_strictMono hp hr)
  have hv : ∀ i, c (P c i) = dec p θ c i := fun i => by
    rw [← key]; exact hr i _ le_rfl (P_lt_succ hp i)
  refine ⟨c, ⟨h0, h1, hp, fun i y a b => ?_, fun i e => ?_, fun i e => ?_⟩, hv⟩
  · rw [hr i y a b, key, hv]
  · rw [hv, dec_odd p θ c e]
  · rw [hv]; exact dec_even p θ c e

/-- Two self-readers with the same run values up to `n` agree below `P n`. -/
lemma agree {s : ℕ} {c c' : ℕ → ℕ} (h : Rd s c) (h' : Rd s c') (n : ℕ)
    (hv : ∀ i < n, (∀ y < P c i, c y = c' y) → c (P c i) = c' (P c' i)) :
    ∀ y < P c n, c y = c' y := by
  induction n with
  | zero => intro y hy; simp at hy
  | succ n ih =>
    have ih := ih fun i hi => hv i (by omega)
    intro y hy
    rcases Nat.lt_or_ge y (P c n) with e | e
    · exact ih y e
    · have e1 : P c n = P c' n := P_congr ih (le_P h.pos n)
      have e2 : c n = c' n := by
        rcases Nat.lt_or_ge n 2 with hn | hn
        · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
          · rw [h.h0, h'.h0]
          · rw [h.h1, h'.h1]
        · exact ih n (h.lt_P hn)
      rw [h.run n y e hy, h'.run n y (by omega) (by rw [P_succ] at hy ⊢; omega)]
      exact hv n (by omega) ih

/-! ### Structure of the marks -/

lemma qn_spec {t : ℕ} {x : Bits} (h : ∃ q, min t 1 ≤ q ∧ A (t + 1) ((g 1)^[q] (tl x)) = true) :
    min t 1 ≤ qn t x ∧ A (t + 1) ((g 1)^[qn t x] (tl x)) = true := by
  obtain ⟨q, hq⟩ := h
  exact Nat.sInf_mem (s := {q | min t 1 ≤ q ∧ A (t + 1) ((g 1)^[q] (tl x)) = true}) ⟨q, hq⟩

lemma qn_le {t q : ℕ} {x : Bits} (h : min t 1 ≤ q) (h' : A (t + 1) ((g 1)^[q] (tl x)) = true) :
    qn t x ≤ q := Nat.sInf_le ⟨h, h'⟩

lemma A_one (x : Bits) : A 1 x = !x 0 := by simp [A, B_one]

lemma bodd_of_even {i : ℕ} (h : i % 2 = 0) : i.bodd = false := by
  have := Nat.mod_two_of_bodd i; cases e : i.bodd <;> simp_all
lemma even_of_bodd {i : ℕ} (h : i.bodd = false) : i % 2 = 0 := by
  rw [Nat.mod_two_of_bodd, h]; rfl

section marks
variable {p : Pr} {θ : ℕ → Bool} {c : ℕ → ℕ} (hs : 3 ≤ p.s) (hu : 1 ≤ p.u) (h : Ws p θ c)
include hs h

omit h in
lemma pow_ge : 8 ≤ 2 ^ p.s := (by norm_num : (8 : ℕ) = 2 ^ 3) ▸ Nat.pow_le_pow_right (by norm_num) hs

omit hs h in
lemma X_A {i : ℕ} (h : Rd p.s c) {t : ℕ} (ht : t < p.s) (q : ℕ) :
    A (t + 1) ((g 1)^[q] (tl (Y c i))) = A (t + 1) ((g 1)^[q] (tl (X c i))) := by
  apply A_congr
  intro m hm
  refine g_iter_congr 1 q (n := 2 * t + 1) ?_ m hm
  intro m hm; exact (X_eq_Y h i (m + 1) (by omega)).symm

/-- What is known about a mark. -/
structure MS (p : Pr) (c : ℕ → ℕ) (k t i : ℕ) : Prop where
  lo : it c (p.d₀ + t) k ≤ i
  hi : i < it c (p.d₀ + t) (k + 1)
  late : p.b₀ ≤ i
  ev : i % 2 = 0
  nS : ¬ Sv c p.u i
  cand : 1 ≤ t → A t (X c i) = true
  l0 : t = 0 → c i = 2
  lQ : 1 ≤ t → t + 2 ≤ p.s → c i = 2 ^ p.s + 1
  par : 1 ≤ t → ∃ l, Mk p c k (t - 1) l ∧ P c l ≤ i ∧ i < P c (l + 1) ∧ l % 2 = 0
  chi : t + 1 = p.s → C p.s (X c i) (c i) = true

lemma Mk_uniq_aux (t : ℕ) (hM : ∀ t' ≤ t, ∀ k i, Mk p c k t' i → MS p c k t' i) :
    ∀ t₁ ≤ t, ∀ t₂ ≤ t, ∀ k₁ k₂ i, Mk p c k₁ t₁ i → Mk p c k₂ t₂ i → k₁ = k₂ ∧ t₁ = t₂ := by
  have hQ := pow_ge hs
  have c0 : ∀ {k k' t' i}, t' + 1 ≤ t → Mk p c k 0 i → Mk p c k' (t' + 1) i → False := by
    intro k k' t' i ht a b
    have a' := (hM 0 (by omega) k i a).l0 rfl
    obtain ⟨l, -, h1, h2, h3⟩ := (hM _ ht k' i b).par (by omega)
    rw [h.1.run l i h1 h2] at a'
    rcases h.1.even l h3 with e | e <;> omega
  intro t₁
  induction t₁ with
  | zero =>
    intro _ t₂ ht₂ k₁ k₂ i a b
    cases t₂ with
    | zero =>
      have m1 := hM 0 (by omega) _ _ a
      have m2 := hM 0 (by omega) _ _ b
      have e1 := (it_mono h.1.pos _).lt_iff_lt.1 (m1.lo.trans_lt m2.hi)
      have e2 := (it_mono h.1.pos _).lt_iff_lt.1 (m2.lo.trans_lt m1.hi)
      exact ⟨by omega, rfl⟩
    | succ t' => exact (c0 ht₂ a b).elim
  | succ t₁ ih =>
    intro ht₁ t₂ ht₂ k₁ k₂ i a b
    cases t₂ with
    | zero => exact (c0 ht₁ b a).elim
    | succ t₂ =>
      obtain ⟨l, a1, h1, h2, -⟩ := (hM _ ht₁ _ i a).par (by omega)
      obtain ⟨l', b1, h3, h4, -⟩ := (hM _ ht₂ _ i b).par (by omega)
      obtain rfl := par_unique h.1.pos h1 h2 h3 h4
      have := ih (by omega) t₂ (by omega) _ _ _ a1 b1
      exact ⟨this.1, by omega⟩

include hu in
/-- **The marks work.** -/
theorem Mk_spec (t : ℕ) (ht : t + 1 ≤ p.s) : ∀ k i, Mk p c k t i → MS p c k t i := by
  have hQ := pow_ge hs
  induction t using Nat.strong_induction_on with
  | _ t IH =>
  intro k i hm
  cases t with
  | zero =>
    obtain ⟨a, b, e, f, -⟩ := hm
    refine ⟨b, e, a.trans b, f.1, fun hS => f.2.2 ?_, by omega, fun _ => f.2.1, by omega, by omega,
      by omega⟩
    obtain ⟨k', hk'⟩ := hS
    refine ⟨it c 1 k', ?_⟩
    rw [← it_add, show p.u - 1 + 1 = p.u by omega]; exact hk'
  | succ t =>
    have hun := Mk_uniq_aux hs h t fun t' ht' => IH t' (by omega) (by omega)
    obtain ⟨l, hl, hi⟩ := hm
    have L := IH t (by omega) (by omega) k l hl
    -- the value of the parent run
    have hval : c (P c l) = if t + 3 ≤ p.s then 2 ^ p.s + 1 else chi p.s (Y c l) := by
      rw [h.2 l]
      unfold dec
      have e1 : ¬ l % 2 = 1 := by have := L.ev; omega
      have e2 : ¬ l < p.b₀ := by have := L.late; omega
      simp only [e1, e2, L.nS, ite_false]
      by_cases h3 : t + 3 ≤ p.s
      · have : ∃ k t, t + 3 ≤ p.s ∧ Mk p c k t l := ⟨k, t, h3, hl⟩
        simp only [this, h3, ite_true]
      · have h4 : ¬ ∃ k t, t + 3 ≤ p.s ∧ Mk p c k t l := by
          rintro ⟨k', t', h5, h6⟩
          have := (hun t' (by omega) t le_rfl _ _ _ h6 hl).2; omega
        have h5 : ∃ k, Mk p c k (p.s - 2) l := ⟨k, by rw [show p.s - 2 = t by omega]; exact hl⟩
        simp only [h4, h3, h5, ite_true, ite_false]
    -- the next mark exists and lies in the run
    have hex : ∃ q, min t 1 ≤ q ∧ q < c l ∧ A (t + 1) ((g 1)^[q] (tl (Y c l))) = true := by
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · rw [L.l0 rfl]
        simp only [zero_add, A_one]
        cases e : tl (Y c l) 0
        · exact ⟨0, by simp, by omega, by simp [e]⟩
        · exact ⟨1, by simp, by omega, by simp [e, g_zero]⟩
      · rw [L.lQ h0 (by omega)]
        obtain ⟨q, h1, h2, h3⟩ := next_cand (L.cand h0)
        refine ⟨q, by omega, ?_, by rw [X_A h.1 (by omega)]; exact h3⟩
        have : 2 ^ (t + 1) ≤ 2 ^ p.s := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    obtain ⟨q, h1, h2, h3⟩ := hex
    have hq := qn_spec ⟨q, h1, h3⟩
    have hq' : qn t (Y c l) < c l := (qn_le h1 h3).trans_lt h2
    set q := qn t (Y c l) with hqd
    have hA : A (t + 1) (X c i) = true := by
      rw [← hq.2, X_A h.1 (by omega), hi]
      apply A_congr; intro m hm
      exact X_run h.1 L.ev hq'.le m (by omega)
    have hlo : P c l ≤ i := by omega
    have hhi : i < P c (l + 1) := by rw [P_succ]; omega
    have hci : c i = c (P c l) := h.1.run l i hlo hhi
    refine ⟨?_, ?_, L.late.trans ((le_P h.1.pos l).trans hlo), ?_, ?_, fun _ => hA, by omega, ?_,
      fun _ => ⟨l, hl, hlo, hhi, L.ev⟩, ?_⟩
    · rw [← add_assoc, it_succ]; exact (P_mono h.1.pos L.lo).trans hlo
    · rw [← add_assoc, it_succ]; exact hhi.trans_le (P_mono h.1.pos L.hi)
    · apply even_of_bodd
      unfold A at hA; simp at hA; exact hA.1
    · rintro ⟨k', hk'⟩
      rw [show p.u = p.u - 1 + 1 by omega, it_succ] at hk'
      have e1 : it c (p.u - 1) k' = l := by
        apply par_unique h.1.pos (y := i) hk'.le _ hlo hhi
        rw [← hk']; exact P_lt_succ h.1.pos _
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · exact hl.2.2.2.1.2.2 ⟨k', e1⟩
      · rw [e1] at hk'; have := hq.1; omega
    · intro _ h2; rw [hci, hval, ite_eq_left (by omega)]
    · intro h2
      rw [hci, hval, ite_eq_right (by omega)]
      have hr : ∀ n, C p.s (X c i) n = C p.s ((g 1)^[qn (p.s - 2) (Y c l)] (tl (Y c l))) n := by
        intro n
        unfold C
        apply xs_congr; intro j _
        obtain ⟨s', hs'⟩ : ∃ s', p.s = s' + 1 := ⟨p.s - 1, by omega⟩
        rw [hs', show s' + 1 - 2 = t by omega, ← hqd]
        apply A_congr; intro m hm
        refine g_iter_congr 1 j (n := 2 * s' + 1) ?_ m hm
        intro m hm
        show X c i (m + 1) = ((g 1)^[q] (tl (Y c l))) (m + 1)
        rw [hi, X_run h.1 L.ev hq'.le (m + 1) (by omega)]
        refine g_iter_congr 1 q (n := 2 * s' + 2) ?_ (m + 1) (by omega)
        intro m hm; exact X_eq_Y h.1 l (m + 1) (by omega)
      unfold chi
      split_ifs with h4
      · rw [hr]; exact h4
      · obtain ⟨s', hs'⟩ : ∃ s', p.s = s' + 1 := ⟨p.s - 1, by omega⟩
        rw [← hr] at h4
        rw [hs'] at h4 ⊢
        rw [C_toggle (by rw [show s' = t + 1 by omega]; exact hA)]
        simpa using h4

include hu in
lemma Mk_uniq {t₁ t₂ k₁ k₂ i : ℕ} (h1 : t₁ + 1 ≤ p.s) (h2 : t₂ + 1 ≤ p.s) (a : Mk p c k₁ t₁ i)
    (b : Mk p c k₂ t₂ i) : k₁ = k₂ ∧ t₁ = t₂ :=
  Mk_uniq_aux hs h (p.s - 1) (fun t' ht' => Mk_spec hs hu h t' (by omega)) _ (by omega) _
    (by omega) _ _ _ a b

omit hs h in
lemma Mk_fun (k t : ℕ) : ∀ i j, Mk p c k t i → Mk p c k t j → i = j := by
  induction t with
  | zero =>
    rintro i j ⟨-, a1, -, a2, a3⟩ ⟨-, b1, -, b2, b3⟩
    rcases lt_trichotomy i j with e | e | e
    · exact (b3 i e a1 a2).elim
    · exact e
    · exact (a3 j e b1 b2).elim
  | succ t ih =>
    rintro i j ⟨l, a, rfl⟩ ⟨l', b, rfl⟩
    rw [ih _ _ a b]

omit hs h in
lemma Mk_exists {k : ℕ} (h0 : ∃ i, Mk p c k 0 i) (t : ℕ) : ∃ i, Mk p c k t i := by
  induction t with
  | zero => exact h0
  | succ t ih => obtain ⟨l, hl⟩ := ih; exact ⟨_, l, hl, rfl⟩

include hu in
/-- The value of a reserved run is its bit `θ`. -/
lemma val_res {k r : ℕ} (hm : Mk p c k (p.s - 1) r) :
    c (P c r) = if θ k = true then 2 ^ p.s + 1 else 1 := by
  have L := Mk_spec hs hu h _ (by omega) k r hm
  have e1 : ¬ r % 2 = 1 := by have := L.ev; omega
  have e2 : ¬ r < p.b₀ := by have := L.late; omega
  have e3 : ¬ ∃ k t, t + 3 ≤ p.s ∧ Mk p c k t r := by
    rintro ⟨k', t', h5, h6⟩
    have := (Mk_uniq hs hu h (by omega) (by omega) h6 hm).2; omega
  have e4 : ¬ ∃ k, Mk p c k (p.s - 2) r := by
    rintro ⟨k', h6⟩
    have := (Mk_uniq hs hu h (by omega) (by omega) h6 hm).2; omega
  have e5 : ∃ k, Mk p c k (p.s - 1) r := ⟨k, hm⟩
  have e6 : (∃ k, Mk p c k (p.s - 1) r ∧ θ k = true) ↔ θ k = true := by
    constructor
    · rintro ⟨k', a, b⟩; rwa [(Mk_uniq hs hu h (by omega) (by omega) a hm).1] at b
    · intro e; exact ⟨k, hm, e⟩
  rw [h.2 r]; unfold dec
  simp only [e1, e2, L.nS, e3, e4, e5, e6, ite_true, ite_false]

end marks

/-! ### Choosing the reservation bits -/

/-- Bits chosen one after the other. -/
lemma exists_theta (E : (ℕ → Bool) → ℕ → Prop)
    (hc : ∀ θ θ' k, (∀ j ≤ k, θ j = θ' j) → E θ k → E θ' k)
    (hf : ∀ θ k, ∃ b, E (Function.update θ k b) k) : ∃ θ, ∀ k, E θ k := by
  choose f hf using hf
  let T : ℕ → ℕ → Bool := fun n => Nat.rec (fun _ => false) (fun n θ => Function.update θ n (f θ n)) n
  have hT : ∀ n, T (n + 1) = Function.update (T n) n (f (T n) n) := fun _ => rfl
  have h1 : ∀ j n, T (j + 1 + n) j = T (j + 1) j := by
    intro j n; induction n with
    | zero => rfl
    | succ n ih => rw [← add_assoc, hT, Function.update_of_ne (by omega), ih]
  refine ⟨fun k => T (k + 1) k, fun k => hc (T (k + 1)) _ k (fun j hj => ?_) ?_⟩
  · have := h1 j (k - j); rwa [show j + 1 + (k - j) = k + 1 by omega] at this
  · rw [hT]; exact hf _ _

section theta
variable {p : Pr} {θ θ' : ℕ → Bool} {c c' : ℕ → ℕ} (hs : 3 ≤ p.s) (hu : 1 ≤ p.u)
  (h : Ws p θ c) (h' : Ws p θ' c')
include hs hu h h'

omit hs hu in
/-- The word up to run `n` depends on the bits of the reservations before `n`. -/
lemma agree_theta (hb : 2 ≤ p.b₀) (n : ℕ)
    (hθ : ∀ i < n, ∀ k, Mk p c k (p.s - 1) i → θ k = θ' k) : ∀ y < P c n, c y = c' y := by
  refine agree h.1 h'.1 n ?_
  intro i hi hag
  rw [h.2 i, h'.2 i]
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · rw [dec_early p θ _ (by omega), dec_early p θ' _ (by omega)]
  · refine dec_congr h.1.pos h'.1.pos hag p (h.1.lt_P h2) (hθ i hi) fun r hr => Or.inl ?_
    rw [← P_congr hag (hr.le.trans (le_P h.1.pos i))]; exact hag _ (P_strictMono h.1.pos hr)

lemma agree_block (hb : 2 ≤ p.b₀) (k : ℕ) (hθ : ∀ j < k, θ j = θ' j) :
    ∀ y < P c (it c p.d k), c y = c' y := by
  refine agree_theta h h' hb _ fun i hi k' hm => hθ k' ?_
  have := (Mk_spec hs hu h _ (by omega) k' i hm).lo
  exact (it_mono h.1.pos p.d).lt_iff_lt.1 (this.trans_lt hi)

/-- **The reservation equation can be flipped** (display (3.3)). -/
lemma flip (hb : 2 ≤ p.b₀){k : ℕ} (hk : 2 ≤ k) (hθ : ∀ j < k, θ j = θ' j) (h0 : θ k = false)
    (h1 : θ' k = true) (hm : ∃ i, Mk p c k 0 i) :
    X c' (it c p.d (k + 1)) (2 * p.s + 2) = !X c (it c p.d (k + 1)) (2 * p.s + 2) := by
  obtain ⟨r, hr⟩ := Mk_exists hm (p.s - 1)
  have L := Mk_spec hs hu h _ (by omega) k r hr
  have hlo : it c p.d k ≤ r := L.lo
  have hhi : r < it c p.d (k + 1) := L.hi
  have hc := h.1.pos
  have hc' := h'.1.pos
  have a1 : ∀ y < P c r, c y = c' y := by
    refine agree_theta h h' hb _ fun i hi k' hm' => hθ k' ?_
    have h2 := (Mk_spec hs hu h _ (by omega) k' i hm').lo
    have h3 := (it_mono hc p.d).lt_iff_lt.1 (h2.trans_lt (hi.trans hhi))
    rcases Nat.lt_or_ge k' k with h4 | h4
    · exact h4
    · obtain rfl : k' = k := by omega
      have := Mk_fun _ _ _ _ hm' hr; omega
  have a2 : it c p.d (k + 1) ≤ P c r := by
    calc it c p.d (k + 1) ≤ it c p.d (P c k) := (it_mono hc _).monotone (h.1.lt_P hk)
      _ = P c (it c p.d k) := by
        rw [← it_succ, it_add]; rfl
      _ ≤ _ := P_mono hc hlo
  set e := it c p.d (k + 1) with he
  have hr' : Mk p c' k (p.s - 1) r := (Mk_iff hc hc' a1 p k _ r (by omega)).1 hr
  have e1 : ∀ i ≤ e, P c i = P c' i := fun i hi => P_congr a1 (by omega)
  have a3 : ∀ i, r < i → i < e → c (P c i) = c' (P c' i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro h2 h3
    rw [h.2 i, h'.2 i]
    refine dec_congr hc hc' a1 p (by omega) ?_ ?_
    · intro k' hm'
      have h4 := (Mk_spec hs hu h _ (by omega) k' i hm').lo
      have h5 := (it_mono hc p.d).lt_iff_lt.1 (h4.trans_lt h3)
      refine hθ k' (lt_of_le_of_ne (by omega) ?_)
      rintro rfl
      have := Mk_fun _ _ _ _ hm' hr; omega
    · intro j hj
      rcases lt_trichotomy j r with h4 | h4 | h4
      · left; rw [← e1 j (by omega)]; exact a1 _ (P_strictMono hc h4)
      · right; subst h4; exact ⟨k, hr, h3⟩
      · left; exact ih j hj h4 (by omega)
  have v1 := val_res hs hu h hr
  have v2 := val_res hs hu h' hr'
  rw [h0] at v1; rw [h1] at v2
  refine toggle (by omega) h.1 h'.1 hhi (fun y hy => a1 y (by omega)) a1 (by simpa using v1)
    (by rw [e1 r hhi.le]; simpa using v2) ?_ (L.chi (by omega))
  intro y h2 h3
  obtain ⟨i, -, h4, h5⟩ := exists_par hc y
  have h6 : r < i := by have := (P_strictMono hc).lt_iff_lt.1 (h2.trans_lt h5); omega
  have h7 : i < e := (P_strictMono hc).lt_iff_lt.1 (h4.trans_lt h3)
  rw [h.1.run i y h4 h5, h'.1.run i y (by rw [← e1 i h7.le]; exact h4)
    (by rw [← e1 (i + 1) h7]; exact h5)]
  exact a3 i h6 h7

end theta

end SR
end Kol
