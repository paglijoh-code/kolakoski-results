import KolakoskiCore.EntropySearch
import KolakoskiCore.EntropyBoundSeq
import KolakoskiCore.BlockDiscK

/-!
# `entropy/entropy-bound` on `K`: inputs A and B, the path sums and (6)

A site is a cut `i < N`; its ancestor `s` steps up is `J^[s] i`; the key of a cut `c` with `t` phase
bits is `keyK t c`.

* `inputA`, `inputB`: the two imported inputs, from the density bound and Lemma 3 of
  block-discrepancy (hypotheses `DB.ThmA (±1)`).
* `FL`, `FL_weighted`, `FL_unweighted`: Lemma 1 at every cut of `K`; (4b) with 18-bit labels and
  `V = max(5, L₉)`, (4a) with 21-bit labels and `V = 1`. The rest holds for any such bound.
* `path_K`: (5'), for predictions depending on the exact starting cut.
* `main6`: (6), with one constant for all `k`, `N ≥ 4^k`, residue classes, observations and
  predictions.
-/

namespace Kol.EK
open Kol Finset Filter Topology

local notation "J" => BDK.J

/-! ### The tree of cuts -/

lemma Ji_iff (n c i : ℕ) : J^[n] i = c ↔ P^[n] c ≤ i ∧ i < P^[n] (c + 1) := by
  have h1 := (BDK.PJ n i).1
  have h2 : i < P^[n] (J^[n] i + 1) := by
    by_contra hc; push Not at hc
    have := BDK.Ji_mono n hc; rw [BDK.Ji_P] at this; omega
  constructor
  · rintro rfl; exact ⟨h1, h2⟩
  · rintro ⟨a, b⟩
    apply le_antisymm
    · by_contra hc; push Not at hc
      have := P_iter_mono n (show c + 1 ≤ J^[n] i from hc); omega
    · by_contra hc; push Not at hc
      have := P_iter_mono n (show J^[n] i + 1 ≤ c from hc); omega

/-- The `n`-step descendants of the cut `c`. -/
def desc (n c : ℕ) : Finset ℕ := Ico (P^[n] c) (P^[n] (c + 1))

lemma mem_desc {n c i : ℕ} : i ∈ desc n c ↔ J^[n] i = c := by rw [desc, mem_Ico, Ji_iff]

lemma desc_zero (c : ℕ) : desc 0 c = {c} := by
  ext i; rw [mem_desc, mem_singleton]; rfl

/-- Sums over sites are sums over ancestors of sums over their descendants. -/
lemma sum_desc (n M : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (P^[n] M), f i = ∑ c ∈ range M, ∑ i ∈ desc n c, f i := by
  rw [← sum_fiberwise_of_maps_to (s := range (P^[n] M)) (t := range M) (g := J^[n])]
  · refine sum_congr rfl fun c hc => sum_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_filter, mem_desc, and_iff_right_iff_imp, mem_range]
    intro h
    exact ((Ji_iff n c i).1 h).2.trans_le (P_iter_mono n (mem_range.1 hc))
  · intro i hi
    rw [mem_range] at hi ⊢
    by_contra hc; push Not at hc
    have := P_iter_mono n hc; have := (BDK.PJ n i).1; omega

lemma sum_desc_desc (n m e : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ desc (n + m) e, f i = ∑ c ∈ desc m e, ∑ i ∈ desc n c, f i := by
  rw [← sum_fiberwise_of_maps_to (s := desc (n + m) e) (t := desc m e) (g := J^[n])]
  · refine sum_congr rfl fun c hc => sum_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_filter, mem_desc, mem_desc, and_iff_right_iff_imp]
    intro h; rw [mem_desc] at hc
    rw [add_comm, Function.iterate_add_apply, h, hc]
  · intro i hi
    rw [mem_desc] at hi ⊢
    rwa [add_comm, Function.iterate_add_apply] at hi

/-! ### (4b) on `K` -/

/-- `V(c) = max(5, L₉(c))` at a cut. -/
def V9 (c : ℕ) : ℕ := max 5 (P^[9] (c + 1) - P^[9] c)

lemma V9_eq (c : ℕ) {t : ℕ} (ht : 9 ≤ t) : V9 c = EN.wgt true (keyK t c) := by
  rw [EN.wgt, ite_eq_left rfl, keyK, List.take_succ_cons, take_phs ht, ← keyK, V9, ← Lty_keyK]; rfl

lemma V9_le (c : ℕ) : V9 c ≤ 512 := by
  have := iter_sub_le 9 (Nat.le_succ c)
  refine max_le (by norm_num) (this.trans ?_); simp

/-- The labels along a segment of `K` are the `t`-bit keys of its cuts. -/
lemma lb_seg {t A B i : ℕ} (hi : i < B - A) :
    EN.lb (seg A B) (phs t A) i = keyK t (A + i) := by
  have hs : seg A B = seg A (A + i) ++ seg (A + i) B := (seg_append (by omega) (by omega)).symm
  have hl : (seg A (A + i)).length = i := by rw [length_seg]; omega
  have ht : (seg A B).take i = seg A (A + i) := by
    rw [hs, List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le]
  rw [EN.lb, ht, Bf_seg _ (by omega), keyK]
  congr 1
  rw [hs, List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self,
    seg_cons (show A + i < B by omega)]; rfl

lemma wcost_seg (b : Bool) {t A B : ℕ} :
    ∑ c ∈ Ico A B, ((Ico A B).filter fun c' => keyK t c' = keyK t c).card ^ 2 *
      EN.wgt b (keyK t c) ≤ EN.wcost b (seg A B) (phs t A) := by
  rw [EN.wcost, length_seg, EN.cost, sum_Ico_eq_sum_range]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [lb_seg hi']
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ 2)
  refine card_le_card_of_injOn (fun c => c - A) (fun c hc => ?_) fun a ha b hb hab => ?_
  · rw [mem_coe, mem_filter, mem_Ico] at hc
    rw [mem_coe, mem_filter, mem_range]
    refine ⟨show c - A < B - A by omega, ?_⟩
    show EN.lb (seg A B) (phs t A) (c - A) = _
    rw [lb_seg (show c - A < B - A by omega), Nat.add_sub_cancel' hc.1.1]; exact hc.2
  · rw [mem_coe, mem_filter, mem_Ico] at ha hb
    simp only at hab; omega

/-- What the proof uses of Lemma 1: labels of `t` bits, a weight `V` that the label determines, and
`Σ_f m_e(f)³ V(f) ≤ R · V(e)` at every cut `e`. -/
structure FL (t : ℕ) (V : ℕ → ℕ) (R : ℕ) : Prop where
  pos : ∀ c, 1 ≤ V c
  le : ∀ c, V c ≤ 512
  dep : ∀ c c', keyK t c = keyK t c' → V c = V c'
  R0 : 0 < R
  bound : ∀ e, ∑ c ∈ desc 18 e,
    ((desc 18 e).filter fun c' => keyK t c' = keyK t c).card ^ 2 * V c ≤ R * V e

/-- **(4b) at the cuts of `K`.** -/
theorem FL_weighted (H : EN.weightedOK 0 19 = true) : FL 18 V9 3650 where
  pos c := le_trans (by norm_num) (le_max_left _ _)
  le := V9_le
  dep c c' h := by rw [V9_eq c (show 9 ≤ 18 by norm_num), V9_eq c' (show 9 ≤ 18 by norm_num), h]
  R0 := by norm_num
  bound e := by
    have h1 := EN.lemma1b H (k e) (z := phs 18 e) (y := phs 18 (P^[18] e)) (length_phs _ _)
      (length_phs _ _)
    have h2 : W (k e) (phs 18 e) = seg (P^[18] e) (P^[18] (e + 1)) := Wty_keyK 18 e
    rw [h2, take_phs (by norm_num)] at h1
    have h3 : (W (k e) (phs 9 e)).length = P^[9] (e + 1) - P^[9] e := by
      rw [show W (k e) (phs 9 e) = seg (P^[9] e) (P^[9] (e + 1)) from Wty_keyK 9 e, length_seg]
    rw [h3] at h1
    refine le_trans (le_trans (le_of_eq ?_) (wcost_seg true (t := 18))) h1
    exact sum_congr rfl fun c _ => by rw [V9_eq c (show 9 ≤ 18 by norm_num)]; rfl

/-- **(4a) at the cuts of `K`**, with weight `1`. -/
theorem FL_unweighted (H : EN.unweightedOK 18 = true) : FL 21 (fun _ => 1) 5926 where
  pos _ := le_rfl
  le _ := by norm_num
  dep _ _ _ := rfl
  R0 := by norm_num
  bound e := by
    have h1 := EN.lemma1a H (k e) (z := phs 18 e) (y := phs 21 (P^[18] e)) (length_phs _ _)
      (length_phs _ _)
    have h2 : W (k e) (phs 18 e) = seg (P^[18] e) (P^[18] (e + 1)) := Wty_keyK 18 e
    rw [h2] at h1
    exact le_trans (wcost_seg false (t := 21)) h1

/-- The bound for observations `ob` refining the label. -/
theorem FL.refine {t : ℕ} {V : ℕ → ℕ} {R : ℕ} (F : FL t V R) {β : Type*} [DecidableEq β]
    (ob : ℕ → β) (hob : ∀ c c', ob c = ob c' → keyK t c = keyK t c') (e : ℕ) :
    ∑ c ∈ desc 18 e, ((desc 18 e).filter fun c' => ob c' = ob c).card ^ 2 * V c ≤ R * V e := by
  refine le_trans (sum_le_sum fun c _ => ?_) (F.bound e)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_card
    (monotone_filter_right _ fun c' _ h => hob _ _ h)) 2)

variable {t : ℕ} {V : ℕ → ℕ} {R : ℕ}

/-- One Hölder step (5) at a cut. -/
theorem step_K (F : FL t V R) {β : Type*} [Fintype β] [DecidableEq β] (ob : ℕ → β)
    (hob : ∀ c c', ob c = ob c' → keyK t c = keyK t c') (e : ℕ) (q : β → ℝ) (hq : ∀ f, 0 ≤ q f)
    (hq1 : ∑ f, q f ≤ 1) :
    ∑ c ∈ desc 18 e, q (ob c) ^ (2 / 3 : ℝ) * (V c : ℝ) ^ (1 / 3 : ℝ) ≤
      (R : ℝ) ^ (1 / 3 : ℝ) * (V e : ℝ) ^ (1 / 3 : ℝ) := by
  classical
  -- the weight as a function of the observation
  let Vf : β → ℝ := fun f => if h : ∃ c, ob c = f then (V h.choose : ℝ) else 0
  have hVf : ∀ c, Vf (ob c) = V c := by
    intro c
    have h : ∃ c', ob c' = ob c := ⟨c, rfl⟩
    simp only [Vf, dite_eq_left h]
    rw [F.dep _ _ (hob _ _ h.choose_spec)]
  have hVf0 : ∀ f, 0 ≤ Vf f := fun f => by simp only [Vf]; split_ifs <;> positivity
  let m : β → ℝ := fun f => ((desc 18 e).filter fun c => ob c = f).card
  have hfib : ∀ g : β → ℝ, ∑ c ∈ desc 18 e, g (ob c) = ∑ f, m f * g f := by
    intro g
    rw [← sum_fiberwise (desc 18 e) ob]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_congr rfl (g := fun _ => g f) fun c hc => by rw [(mem_filter.1 hc).2], sum_const,
      nsmul_eq_mul]
  have h1 : ∑ c ∈ desc 18 e, q (ob c) ^ (2 / 3 : ℝ) * (V c : ℝ) ^ (1 / 3 : ℝ) =
      ∑ f, m f * q f ^ (2 / 3 : ℝ) * Vf f ^ (1 / 3 : ℝ) := by
    rw [← sum_congr rfl fun c _ => by rw [← hVf c],
      hfib fun f => q f ^ (2 / 3 : ℝ) * Vf f ^ (1 / 3 : ℝ)]
    exact sum_congr rfl fun f _ => by ring
  rw [h1]
  refine (EB.holder_step univ m Vf q (fun f => Nat.cast_nonneg _) hVf0 hq hq1).trans ?_
  have h2 : ∑ f, m f ^ 3 * Vf f = ∑ c ∈ desc 18 e, m (ob c) ^ 2 * Vf (ob c) := by
    rw [hfib fun f => m f ^ 2 * Vf f]; exact sum_congr rfl fun f _ => by ring
  have h3 : ∑ f, m f ^ 3 * Vf f ≤ R * V e := by
    rw [h2]
    have := F.refine ob hob e
    calc _ = ((∑ c ∈ desc 18 e, ((desc 18 e).filter fun c' => ob c' = ob c).card ^ 2 * V c : ℕ) : ℝ) := by
          push_cast; exact sum_congr rfl fun c _ => by rw [hVf]
      _ ≤ _ := by exact_mod_cast this
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (sum_nonneg fun f _ => mul_nonneg (by positivity) (hVf0 f)) h3 (by norm_num)

/-! ### Path sums -/

/-- `pathW` for segments of `g` steps. -/
noncomputable def pathG {β : Type*} (g : ℕ) (ob : ℕ → ℕ → β) (q : ℕ → ℕ → β → ℝ) (n c : ℕ) : ℝ :=
  ∏ l ∈ range n, q l (J^[g] (J^[g * l] c)) (ob l (J^[g * l] c)) ^ (2 / 3 : ℝ)

lemma pathG_succ {β : Type*} (g : ℕ) (ob : ℕ → ℕ → β) (q : ℕ → ℕ → β → ℝ) (n c : ℕ) :
    pathG g ob q (n + 1) c =
      pathG g (fun l => ob (l + 1)) (fun l => q (l + 1)) n (J^[g] c) *
        q 0 (J^[g] c) (ob 0 c) ^ (2 / 3 : ℝ) := by
  rw [pathG, prod_range_succ', pathG, mul_zero, Function.iterate_zero, id]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  rw [show g * (l + 1) = g * l + g by ring, Function.iterate_add_apply (m := g * l)]

/-- `∏_l q_l(Y_l)^{2/3}` along the path above the cut `c`: `q l e f` is the prediction for the
segment ending `18 l` steps above `c`, starting from the exact cut `e`, and `ob l` is what is
observed at its end. -/
noncomputable def pathW {β : Type*} (ob : ℕ → ℕ → β) (q : ℕ → ℕ → β → ℝ) (n c : ℕ) : ℝ :=
  pathG 18 ob q n c

lemma pathW_nonneg {β : Type*} (ob : ℕ → ℕ → β) (q : ℕ → ℕ → β → ℝ) (hq : ∀ l e f, 0 ≤ q l e f)
    (n c : ℕ) : 0 ≤ pathW ob q n c := by
  rw [pathW, pathG]; exact prod_nonneg fun _ _ => Real.rpow_nonneg (hq _ _ _) _

/-- **(5')**, with the endpoint weight kept. -/
theorem path_K (F : FL t V R) {β : Type*} [Fintype β] [DecidableEq β] :
    ∀ (n : ℕ) (ob : ℕ → ℕ → β) (_ : ∀ l c c', ob l c = ob l c' → keyK t c = keyK t c')
      (q : ℕ → ℕ → β → ℝ) (_ : ∀ l e f, 0 ≤ q l e f) (_ : ∀ l e, ∑ f, q l e f ≤ 1) (e : ℕ),
    ∑ c ∈ desc (18 * n) e, pathW ob q n c * (V c : ℝ) ^ (1 / 3 : ℝ) ≤
      ((R : ℝ) ^ (1 / 3 : ℝ)) ^ n * (V e : ℝ) ^ (1 / 3 : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro ob _ q _ _ e
    rw [mul_zero, desc_zero, sum_singleton, pathW, pathG, prod_range_zero, pow_zero]
  | succ n ih =>
    intro ob hob q hq hq1 e
    rw [show 18 * (n + 1) = 18 + 18 * n by ring, sum_desc_desc]
    have key : ∀ c' ∈ desc (18 * n) e, ∑ c ∈ desc 18 c', pathW ob q (n + 1) c * (V c : ℝ) ^ (1 / 3 : ℝ)
        ≤ (R : ℝ) ^ (1 / 3 : ℝ) *
          (pathW (fun l => ob (l + 1)) (fun l => q (l + 1)) n c' * (V c' : ℝ) ^ (1 / 3 : ℝ)) := by
      intro c' _
      have e1 : ∀ c ∈ desc 18 c', pathW ob q (n + 1) c * (V c : ℝ) ^ (1 / 3 : ℝ) =
          pathW (fun l => ob (l + 1)) (fun l => q (l + 1)) n c' *
            (q 0 c' (ob 0 c) ^ (2 / 3 : ℝ) * (V c : ℝ) ^ (1 / 3 : ℝ)) := by
        intro c hc
        have hc' : J^[18] c = c' := mem_desc.1 hc
        rw [pathW, pathG_succ, hc', mul_assoc, pathW]
      rw [sum_congr rfl e1, ← mul_sum]
      have := mul_le_mul_of_nonneg_left (step_K F (ob 0) (hob 0) c' (q 0 c') (hq 0 c') (hq1 0 c'))
        (pathW_nonneg (fun l => ob (l + 1)) (fun l => q (l + 1)) (fun l => hq (l + 1)) n c')
      refine this.trans (le_of_eq (by ring))
    refine (sum_le_sum key).trans ?_
    rw [← mul_sum]
    have := ih (fun l => ob (l + 1)) (fun l => hob (l + 1)) (fun l => q (l + 1))
      (fun l => hq (l + 1)) (fun l => hq1 (l + 1)) e
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))

/-! ### Inputs A and B -/

/-- **Input A** in the form used: `J^j(N) ≤ a^{-j} N + O(1)`, `a = 1.49997`, uniformly in `j`. -/
theorem inputA {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N j : ℕ, (J^[j] N : ℝ) ≤ ((1.49997 : ℝ) ^ j)⁻¹ * N + C := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (DB.density_bound h₁ h₂ (ε := 5 / 1000000) (by norm_num))
  have h : ∀ m ≥ M, (1.49997 : ℝ) * m ≤ (P m : ℝ) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp
    have hq := (hM m hm).1
    have hp := BDK.P_h m
    have hm0 : (0 : ℝ) < m := by exact_mod_cast h0
    rw [DB.q, show ((d (pre m) : ℤ) : ℝ) = BDK.h m from rfl, le_div_iff₀ (by positivity)] at hq
    norm_num at hq ⊢; linarith
  obtain ⟨C, hC, hP⟩ := EB.input_A_uniform (P := P) (by norm_num) h
  exact ⟨C / (1.49997 - 1), div_nonneg hC (by norm_num), fun N j =>
    EB.iter_J_le (by norm_num) hC hP (fun n => (BDK.J_spec n).1) N j⟩

/-- **Input B** at the cuts of `K`: `L_s(c) ≤ C₀ b^s`, `b = 1.50008`. -/
theorem inputB {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s c : ℕ, ((desc s c).card : ℝ) ≤ C * (1.50008 : ℝ) ^ s := by
  obtain ⟨C, hC, H⟩ := BDK.lemma3_K h₁ h₂
  refine ⟨1 + (C + 4), by linarith, fun s c => ?_⟩
  have key : ∀ s, ((P^[s] (c + 1) : ℝ) - P^[s] c) + (C + 4) ≤ (1 + (C + 4)) * (1.50008 : ℝ) ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have huv : P^[s + 1] c ≤ P^[s + 1] (c + 1) := P_iter_mono _ (Nat.le_succ c)
      have a1 := H _ _ huv 1
      have a2 := BDK.L_id huv 0
      have e : ∀ x, J (P^[s + 1] x) = P^[s] x := fun x => by
        rw [Function.iterate_succ_apply', BDK.J_P]
      simp only [BDK.L, BDK.D, Function.iterate_zero, id, zero_add, Function.iterate_one, e] at a1 a2
      have h0 : (0 : ℝ) ≤ (P^[s] (c + 1) : ℝ) - P^[s] c :=
        sub_nonneg.2 (Nat.cast_le.2 (P_iter_mono s (Nat.le_succ c)))
      rw [abs_le] at a1 a2
      rw [pow_succ]
      have a3 := a1.2; have a4 := a2.2
      generalize (P^[s + 1] (c + 1) : ℝ) = X at *
      generalize (P^[s + 1] c : ℝ) = Y at *
      generalize (P^[s] (c + 1) : ℝ) = Z at *
      generalize (P^[s] c : ℝ) = T at *
      generalize (1.50008 : ℝ) ^ s = b at *
      nlinarith
  have := key s
  rw [desc, Nat.card_Ico, Nat.cast_sub (P_iter_mono s (Nat.le_succ c))]
  linarith

/-! ### (6) -/

lemma cuts_step {x z CA t : ℝ} (h : x ≤ z + CA) (h' : 1 ≤ z * t) (hC : 0 ≤ CA + 1) :
    x + 1 ≤ z * (1 + (CA + 1) * t) := by
  nlinarith [mul_le_mul_of_nonneg_left h' hC]

lemma growth_step {a b R θ : ℝ} {r n : ℕ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R)
    (hr : r ≤ 36 + 18 * n) (hθ : (b / a) ^ 18 * R ^ (1 / 3 : ℝ) / a ^ 18 = θ) :
    b ^ r * (a ^ (r + 18 * n))⁻¹ * (R ^ (1 / 3 : ℝ)) ^ n ≤ (b / a) ^ 36 * θ ^ n := by
  have hρ1 : 1 ≤ b / a := (one_le_div ha).2 hab
  have e1 : b ^ r * (a ^ (r + 18 * n))⁻¹ = (b / a) ^ r * (a ^ (18 * n))⁻¹ := by
    rw [pow_add, div_pow]; field_simp
  have e2 : θ ^ n = (b / a) ^ (18 * n) * (a ^ (18 * n))⁻¹ * (R ^ (1 / 3 : ℝ)) ^ n := by
    rw [← hθ, div_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  rw [e1, e2]
  have e3 : (b / a) ^ r ≤ (b / a) ^ 36 * (b / a) ^ (18 * n) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hρ1 hr
  calc _ ≤ (b / a) ^ 36 * (b / a) ^ (18 * n) * (a ^ (18 * n))⁻¹ * (R ^ (1 / 3 : ℝ)) ^ n := by gcongr
    _ = _ := by ring

/-- **(6).** One constant works for all `k`, all `N ≥ 4^k`, every residue class (smallest observed
depth `r ∈ [k, k+18)`, `n` depths below `2k`), every observation refining the `t`-bit labels and all
predictions depending on the exact starting cut of the segment. -/
theorem main6 {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (F : FL t V R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k N r n : ℕ), 4 ^ k ≤ N → r < k + 18 → 2 * k ≤ r + 18 * n →
      r + 18 * n < 2 * k + 18 → ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
      (∀ l c c', ob l c = ob l c' → keyK t c = keyK t c') →
      ∀ q : ℕ → ℕ → β → ℝ, (∀ l e f, 0 ≤ q l e f) → (∀ l e, ∑ f, q l e f ≤ 1) →
      (∑ i ∈ range N, pathW ob q n (J^[r] i)) / N ≤
        C * ((2 : ℝ) ^ (-(2 / 3 : ℝ) * EB.E 1.49997 1.50008 R)) ^ n := by
  obtain ⟨CA, hCA, HA⟩ := inputA h₁ h₂
  obtain ⟨CB, hCB, HB⟩ := inputB h₁ h₂
  set ρ : ℝ := 1.50008 / 1.49997 with hρ
  have hρ1 : 1 ≤ ρ := by rw [hρ]; norm_num
  refine ⟨(CB + 1) * 512 * (1 + (CA + 1) * 2 ^ 18) * ρ ^ 36, ?_, ?_⟩
  · have a1 : (1 : ℝ) ≤ (CB + 1) * 512 := by linarith
    have a2 : (1 : ℝ) ≤ 1 + (CA + 1) * 2 ^ 18 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) (one_le_pow₀ hρ1)
  intro k N r n hN hr h2k hs β _ _ ob hob q hq hq1
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set S := r + 18 * n with hS
  set M := J^[S] N + 1 with hM
  -- all sites below `N` descend from cuts below `M`
  have hsub : N ≤ P^[S] M := ((Ji_iff S _ N).1 rfl).2.le
  have hw : ∀ i, 0 ≤ pathW ob q n (J^[r] i) := fun i => pathW_nonneg ob q hq n _
  have hV1 : ∀ c, (1 : ℝ) ≤ (V c : ℝ) ^ (1 / 3 : ℝ) := fun c =>
    Real.one_le_rpow (by exact_mod_cast F.pos c) (by norm_num)
  have hV2 : ∀ c, (V c : ℝ) ^ (1 / 3 : ℝ) ≤ 512 := fun c => by
    have h5 : (1 : ℝ) ≤ V c := by exact_mod_cast F.pos c
    calc (V c : ℝ) ^ (1 / 3 : ℝ) ≤ (V c : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h5 (by norm_num)
      _ ≤ 512 := by rw [Real.rpow_one]; exact_mod_cast F.le c
  have s1 : ∑ i ∈ range N, pathW ob q n (J^[r] i) ≤
      CB * (1.50008 : ℝ) ^ r * (M * (((R : ℝ) ^ (1 / 3 : ℝ)) ^ n * 512)) := by
    calc ∑ i ∈ range N, pathW ob q n (J^[r] i)
        ≤ ∑ i ∈ range (P^[S] M), pathW ob q n (J^[r] i) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hsub) fun i _ _ => hw i
      _ = ∑ c ∈ range (P^[18 * n] M), (desc r c).card * pathW ob q n c := by
          rw [hS, Function.iterate_add_apply, sum_desc]
          refine sum_congr rfl fun c _ => ?_
          rw [sum_congr rfl (g := fun _ => pathW ob q n c) fun i hi => by rw [mem_desc.1 hi],
            sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ range (P^[18 * n] M),
            CB * (1.50008 : ℝ) ^ r * (pathW ob q n c * (V c : ℝ) ^ (1 / 3 : ℝ)) := by
          refine sum_le_sum fun c _ => mul_le_mul (HB r c) ?_ (pathW_nonneg ob q hq n c)
            (by positivity)
          exact le_mul_of_one_le_right (pathW_nonneg ob q hq n c) (hV1 c)
      _ = CB * (1.50008 : ℝ) ^ r * ∑ e ∈ range M, ∑ c ∈ desc (18 * n) e,
            pathW ob q n c * (V c : ℝ) ^ (1 / 3 : ℝ) := by rw [← mul_sum, sum_desc]
      _ ≤ CB * (1.50008 : ℝ) ^ r * ∑ e ∈ range M, ((R : ℝ) ^ (1 / 3 : ℝ)) ^ n * 512 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (by positivity)
          exact (path_K F n ob hob q hq hq1 e).trans
            (mul_le_mul_of_nonneg_left (hV2 e) (by positivity))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  -- the number of starting cuts
  have hpow : (1.49997 : ℝ) ^ S ≤ 2 ^ 18 * N := by
    calc (1.49997 : ℝ) ^ S ≤ 2 ^ S := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 2 ^ (2 * k + 18) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 18 * ((4 ^ k : ℕ) : ℝ) := by rw [pow_add, pow_mul]; push_cast; norm_num; ring
      _ ≤ _ := by gcongr
  have s2 : (M : ℝ) ≤ ((1.49997 : ℝ) ^ S)⁻¹ * N * (1 + (CA + 1) * 2 ^ 18) := by
    have h := HA N S
    have hp : (0 : ℝ) < (1.49997 : ℝ) ^ S := by positivity
    have h' : (1 : ℝ) ≤ ((1.49997 : ℝ) ^ S)⁻¹ * N * 2 ^ 18 := by
      rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hp]; linarith
    have hM' : (M : ℝ) = J^[S] N + 1 := by rw [hM]; push_cast; rfl
    rw [hM']
    exact cuts_step h h' (by linarith)
  have s3 := growth_step (a := 1.49997) (b := 1.50008) (R := R) (r := r) (n := n) (by norm_num)
    (by norm_num) (Nat.cast_nonneg R) (by omega)
    (EB.exponent_identity (by norm_num) (by norm_num) (by exact_mod_cast F.R0))
  rw [← hρ, ← hS] at s3
  rw [div_le_iff₀ hNr]
  refine s1.trans ?_
  have hR : (0 : ℝ) ≤ ((R : ℝ) ^ (1 / 3 : ℝ)) ^ n := by positivity
  calc CB * (1.50008 : ℝ) ^ r * (M * (((R : ℝ) ^ (1 / 3 : ℝ)) ^ n * 512))
      ≤ (CB + 1) * (1.50008 : ℝ) ^ r * ((((1.49997 : ℝ) ^ S)⁻¹ * N * (1 + (CA + 1) * 2 ^ 18)) *
          (((R : ℝ) ^ (1 / 3 : ℝ)) ^ n * 512)) := by gcongr; linarith
    _ = (CB + 1) * 512 * (1 + (CA + 1) * 2 ^ 18) * N *
          ((1.50008 : ℝ) ^ r * ((1.49997 : ℝ) ^ S)⁻¹ * ((R : ℝ) ^ (1 / 3 : ℝ)) ^ n) := by ring
    _ ≤ (CB + 1) * 512 * (1 + (CA + 1) * 2 ^ 18) * N *
          (ρ ^ 36 * ((2 : ℝ) ^ (-(2 / 3 : ℝ) * EB.E 1.49997 1.50008 R)) ^ n) := by gcongr
    _ = _ := by ring

end Kol.EK
