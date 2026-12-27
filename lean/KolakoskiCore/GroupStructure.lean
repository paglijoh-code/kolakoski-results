/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.MacaulayJ
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# group-structure, §0–§1: the decoding group `G`, its character, and `ℤ² ≤ G`

The group `G = ⟨A, B⟩ ≤ Aut(T)` acts on the infinite binary tree; an automorphism is determined
by its actions on the finite levels. So `G` is the free group on `A, B` modulo the words that act
trivially on every level, where level `m + 1` is MacAulay's `K_{m+1}^{1,2}` (`Kol.MC.gens 1 2 m`):

* `ev n : F →* W n` (the level-`n` action of words), `R = ⋂ ker (ev n)`, `G = F ⧸ R`;
* `secG : G →* G ≀ᵣ C₂`, the section map (injective: `secG_injective`), from
  `A = (A, B)·flip`, `B = (A², B²)·flip`;
* Lemma 0.1: `chi : G →* Multiplicative ℤ` with `χ(A) = 1`, `χ(B) = 2` (from MacAulay's `ψ_n`,
  `Kol.MJ.good`);
* Lemma 1.1: `secG_U`, `secG_V`, `secG_r`, `secG_t`;
* Theorem 1.2: `commute_r_t`, `zsq_injective` (`(a, b) ↦ r^a t^b` is injective), and
  `not_virtually_free`;
* Proposition 1.3: `chi_secs` (formula (1)) and `torsion_free_H`.
-/

namespace Kol.GS

open BinaryTreeAut Kol.MC Kol.MJ

/-! ### Two-level wreath notation -/

section Wreath

variable {D E : Type*} [Group D] [Group E]

/-- `wk L R s`: sections `L` (child `1`), `R` (child `fl`), root flip `s`. -/
def wk (L R : D) (s : C2) : RegularWreathProduct D C2 := ⟨fun z => if z = 1 then L else R, s⟩

omit [Group D] in
lemma wk_eta (a : RegularWreathProduct D C2) : wk (a.left 1) (a.left fl) a.right = a := by
  ext z
  · rcases C2_cases z with rfl | rfl <;> simp [wk]
  · rfl

omit [Group D] in
lemma wk_inj {L R L' R' : D} {s s' : C2} :
    wk L R s = wk L' R' s' ↔ L = L' ∧ R = R' ∧ s = s' := by
  constructor
  · intro h
    have h1 := congrArg (fun a => a.left 1) h
    have h2 := congrArg (fun a => a.left fl) h
    have h3 := congrArg (fun a => a.right) h
    simp [wk] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma wk_mul_one (L R L' R' : D) (s : C2) : wk L R 1 * wk L' R' s = wk (L * L') (R * R') s := by
  ext z
  · rcases C2_cases z with rfl | rfl <;> simp [wk, RegularWreathProduct.mul_def]
  · simp [wk, RegularWreathProduct.mul_def]

lemma wk_mul_fl (L R L' R' : D) (s : C2) :
    wk L R fl * wk L' R' s = wk (L * R') (R * L') (fl * s) := by
  ext z
  · rcases C2_cases z with rfl | rfl <;> simp [wk, RegularWreathProduct.mul_def, fl]
  · simp [wk, RegularWreathProduct.mul_def]

lemma wk_one : (1 : RegularWreathProduct D C2) = wk 1 1 1 := by
  ext z
  · simp [wk]
  · rfl

lemma fl_mul_fl : fl * fl = 1 := C2_mul_self fl

lemma wk_inv_one (L R : D) : (wk L R 1)⁻¹ = wk L⁻¹ R⁻¹ 1 := by
  rw [inv_eq_iff_mul_eq_one, wk_mul_one, wk_one]; simp

lemma wk_inv_fl (L R : D) : (wk L R fl)⁻¹ = wk R⁻¹ L⁻¹ fl := by
  rw [inv_eq_iff_mul_eq_one, wk_mul_fl, fl_mul_fl, wk_one]; simp

/-- Applying a homomorphism to all sections. -/
def wmap (f : D →* E) : RegularWreathProduct D C2 →* RegularWreathProduct E C2 where
  toFun a := ⟨fun z => f (a.left z), a.right⟩
  map_one' := by ext z <;> simp [RegularWreathProduct.one_left, RegularWreathProduct.one_right]
  map_mul' a b := by
    ext z
    · simp [RegularWreathProduct.mul_def]
    · rfl

@[simp] lemma wmap_left (f : D →* E) (a : RegularWreathProduct D C2) (z : C2) :
    (wmap f a).left z = f (a.left z) := rfl
@[simp] lemma wmap_right (f : D →* E) (a : RegularWreathProduct D C2) :
    (wmap f a).right = a.right := rfl

@[simp] lemma wmap_wk (f : D →* E) (L R : D) (s : C2) : wmap f (wk L R s) = wk (f L) (f R) s := by
  ext z
  · rcases C2_cases z with rfl | rfl <;> simp [wk, wmap]
  · rfl

/-- Pairs as root-fixing wreath elements. -/
def diag : D × D →* RegularWreathProduct D C2 where
  toFun a := wk a.1 a.2 1
  map_one' := wk_one.symm
  map_mul' _ _ := (wk_mul_one _ _ _ _ _).symm

lemma diag_apply (L R : D) : diag (L, R) = wk L R 1 := rfl

lemma wk_zpow (L R : D) (k : ℤ) : wk L R 1 ^ k = wk (L ^ k) (R ^ k) 1 := by
  rw [← diag_apply, ← map_zpow]; rfl

lemma wk_pow (L R : D) (k : ℕ) : wk L R 1 ^ k = wk (L ^ k) (R ^ k) 1 := by
  rw [← diag_apply, ← map_pow]; rfl

end Wreath

/-! ### Words, levels and the group `G` -/

/-- Words in `A` (`false`) and `B` (`true`). -/
abbrev F := FreeGroup Bool

/-- The exponent of `g_c`: `A = g₁`, `B = g₂`. -/
def ex (c : Bool) : ℕ := if c then 2 else 1

/-- MacAulay's generators `[1]_{m+1}`, `[2]_{m+1}`. Mathlib's wreath product indexes sections by
the *output* child, the note by the *input* child; so the note's `A`, `B` act as the inverses
`[1]⁻¹`, `[2]⁻¹` (same tree group). `ev_succ` below is the note's recursion in the note's
convention, and pins `ev` down uniquely. -/
def gen (m : ℕ) (c : Bool) : W (m + 1) := if c then (gens 1 2 m).2 else (gens 1 2 m).1

/-- The level-`n` action of words in the note's `A` (`false`) and `B` (`true`). -/
def ev : (n : ℕ) → F →* W n
  | 0 => 1
  | m + 1 => FreeGroup.lift fun c => (gen m c)⁻¹

/-- Formal sections of words (output-indexed): `A ↦ (B, A)·flip`, `B ↦ (B², A²)·flip`; in the
note's input-indexed notation, `A = (A, B)·flip` and `B = (A², B²)·flip`. -/
def psiW : F →* RegularWreathProduct F C2 :=
  FreeGroup.lift fun c => wk (FreeGroup.of true ^ ex c) (FreeGroup.of false ^ ex c) fl

lemma ev_of (m : ℕ) (c : Bool) : ev (m + 1) (FreeGroup.of c) = (gen m c)⁻¹ :=
  FreeGroup.lift_apply_of

lemma winv {n : ℕ} (g : W (n + 1)) :
    @Eq (RegularWreathProduct (W n) C2) (g⁻¹ : W (n + 1)) (toWreath g)⁻¹ := rfl

lemma gen_zero (c : Bool) : toWreath (gen 0 c) = wk 1 1 fl := by
  cases c <;> rfl

lemma gen_succ (m : ℕ) (c : Bool) : toWreath (gen (m + 1) c) =
    wk (gen m false ^ ex c) (gen m true ^ ex c) fl := by
  cases c <;> rfl

lemma ev_succ (n : ℕ) :
    (ev (n + 1) : F →* RegularWreathProduct (W n) C2) = (wmap (ev n)).comp psiW := by
  ext c
  have h2 : psiW (FreeGroup.of c) =
      wk (FreeGroup.of true ^ ex c) (FreeGroup.of false ^ ex c) fl := by simp [psiW]
  show (ev (n + 1) (FreeGroup.of c) : RegularWreathProduct (W n) C2) =
    wmap (ev n) (psiW (FreeGroup.of c))
  rw [ev_of, h2, wmap_wk, winv]
  cases n with
  | zero =>
    rw [gen_zero, wk_inv_fl]
    exact wk_inj.2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩
  | succ m =>
    rw [gen_succ, wk_inv_fl]
    refine wk_inj.2 ⟨?_, ?_, rfl⟩ <;> rw [map_pow, ev_of, inv_pow]

lemma ev_succ_apply (n : ℕ) (w : F) :
    (ev (n + 1) w : RegularWreathProduct (W n) C2) = wmap (ev n) (psiW w) :=
  DFunLike.congr_fun (ev_succ n) w

/-- The words acting trivially on every level. -/
def R : Subgroup F := ⨅ n, (ev n).ker

instance : R.Normal := Subgroup.normal_iInf_normal fun n => (ev n).normal_ker

lemma mem_R {w : F} : w ∈ R ↔ ∀ n, ev n w = 1 := by
  simp [R, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- **The decoding group** `G = ⟨A, B⟩`. -/
abbrev G := F ⧸ R

lemma psiW_R {w : F} (hw : w ∈ R) : (psiW w).right = 1 ∧ ∀ z, (psiW w).left z ∈ R := by
  have h := fun n => ev_succ_apply n w
  rw [mem_R] at hw
  refine ⟨?_, fun z => mem_R.2 fun n => ?_⟩
  · have := congrArg RegularWreathProduct.right (h 0)
    rw [hw 1, wmap_right] at this
    exact this.symm
  · have := congrArg (fun a => a.left z) (h n)
    rw [hw (n + 1), wmap_left] at this
    exact this.symm

/-- The section map of `G`. -/
def secG : G →* RegularWreathProduct G C2 :=
  QuotientGroup.lift R ((wmap (QuotientGroup.mk' R)).comp psiW) fun w hw => by
    obtain ⟨h1, h2⟩ := psiW_R hw
    ext z
    · simp only [MonoidHom.comp_apply]
      exact (QuotientGroup.eq_one_iff _).2 (h2 z)
    · exact h1

lemma secG_mk (w : F) : secG (w : G) = wmap (QuotientGroup.mk' R) (psiW w) := rfl

theorem secG_injective : Function.Injective secG := by
  rw [injective_iff_map_eq_one]
  rintro ⟨w⟩ h
  change secG (w : G) = 1 at h
  rw [secG_mk] at h
  refine (QuotientGroup.eq_one_iff _).2 (mem_R.2 fun n => ?_)
  rcases n with _ | n
  · exact Subsingleton.elim _ _
  · have hr := congrArg RegularWreathProduct.right h
    have hl := fun z => congrArg (fun a => a.left z) h
    show (ev (n + 1) w : RegularWreathProduct (W n) C2) = (1 : RegularWreathProduct (W n) C2)
    rw [ev_succ_apply]
    refine RegularWreathProduct.ext (funext fun z => ?_) hr
    have := (QuotientGroup.eq_one_iff _).1 (hl z)
    exact (mem_R.1 this) n

/-! ### Lemma 0.1: the character `χ` -/

/-- Signed weighted letter count of words. -/
def chiF : F →* Multiplicative ℤ := FreeGroup.lift fun c => Multiplicative.ofAdd (ex c : ℤ)

lemma ev_mem (n : ℕ) (w : F) : ev n w ∈ KK 1 2 n := by
  rcases n with _ | m
  · exact Subgroup.mem_top _
  · induction w using FreeGroup.induction_on with
    | one => exact one_mem _
    | of c =>
      rw [ev_of]
      refine inv_mem ?_
      cases c
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
    | inv_of c h => rw [map_inv]; exact inv_mem h
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb

lemma hpq : Odd (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) := by decide

lemma psi_ev (n : ℕ) (w : F) :
    ((psi 1 2 n (ev n w) : ℤ) : ZMod (2 ^ (n / 2))) =
      ((-Multiplicative.toAdd (chiF w) : ℤ) : _) := by
  obtain ⟨hψ, -, hV⟩ := good hpq n
  have hinv : ∀ g ∈ KK 1 2 n, ((psi 1 2 n g⁻¹ : ℤ) : ZMod (2 ^ (n / 2))) = -psi 1 2 n g := by
    intro g hg
    have := hψ g⁻¹ (inv_mem hg) g hg
    rw [inv_mul_cancel, psi_one_of hψ] at this
    linear_combination -this
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, psi_one_of hψ]; simp
  | of c =>
    rcases n with _ | m
    · exact @Subsingleton.elim _ (ZMod.subsingleton_iff.2 rfl) _ _
    · have hm : gen m c ∈ KK 1 2 (m + 1) := by
        cases c
        · exact Subgroup.subset_closure (Or.inl rfl)
        · exact Subgroup.subset_closure (Or.inr rfl)
      rw [ev_of, hinv _ hm]
      obtain ⟨h1, h2, -⟩ := hV
      cases c
      · simp only [gen, Bool.false_eq_true, ↓reduceIte, h1, chiF, FreeGroup.lift_apply_of,
          toAdd_ofAdd, ex]; simp
      · simp only [gen, ↓reduceIte, h2, chiF, FreeGroup.lift_apply_of, toAdd_ofAdd, ex]; simp
  | inv_of c h =>
    rw [map_inv, hinv _ (ev_mem n _), h, map_inv, toAdd_inv]; push_cast; ring
  | mul a b ha hb =>
    rw [map_mul, hψ _ (ev_mem n a) _ (ev_mem n b), ha, hb, map_mul, toAdd_mul]; push_cast; ring

lemma chiF_R {w : F} (hw : w ∈ R) : chiF w = 1 := by
  set c : ℤ := Multiplicative.toAdd (chiF w)
  have hdvd : ∀ n, ((2 : ℤ) ^ (n / 2)) ∣ c := fun n => by
    have h := psi_ev n w
    rw [(mem_R.1 hw) n, psi_one_of (good hpq n).1] at h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (-c) (2 ^ (n / 2))).1 h.symm
    exact (dvd_neg.1 (by exact_mod_cast this))
  have hc : c = 0 := by
    have h := hdvd (2 * c.natAbs)
    rw [show 2 * c.natAbs / 2 = c.natAbs by omega] at h
    by_contra hne
    have := Int.natAbs_le_of_dvd_ne_zero h hne
    have h2 : c.natAbs < 2 ^ c.natAbs := Nat.lt_two_pow_self
    rw [Int.natAbs_pow] at this
    simp at this
    omega
  exact hc

/-- **Lemma 0.1.** The character `χ : G → ℤ`, `χ(A) = 1`, `χ(B) = 2`. -/
def chi : G →* Multiplicative ℤ := QuotientGroup.lift R chiF fun _ hw => chiF_R hw

/-! ### Named elements -/

/-- `A = g₁`, `B = g₂`. -/
def gA : G := (FreeGroup.of false : F)
def gB : G := (FreeGroup.of true : F)
/-- The root flip `s = A B⁻¹ A`, `x = A⁻¹ B`, `y = s x s`. -/
def s : G := gA * gB⁻¹ * gA
def x : G := gA⁻¹ * gB
def y : G := s * x * s

lemma secG_A : secG gA = wk gB gA fl := by
  simp [gA, gB, secG_mk, psiW, ex]
lemma secG_B : secG gB = wk (gB ^ 2) (gA ^ 2) fl := by
  simp [gA, gB, secG_mk, psiW, ex]

@[simp] lemma chi_A : chi gA = Multiplicative.ofAdd 1 := by simp [chi, gA, chiF, ex]
@[simp] lemma chi_B : chi gB = Multiplicative.ofAdd 2 := by simp [chi, gB, chiF, ex]

lemma secG_s : secG s = wk 1 1 fl := by
  simp only [s, map_mul, map_inv, secG_A, secG_B, wk_inv_fl, wk_mul_fl, fl_mul_fl, wk_mul_one]
  rw [wk_inj]; refine ⟨?_, ?_, rfl⟩ <;> group

lemma secG_x : secG x = wk gA gB 1 := by
  simp only [x, map_mul, map_inv, secG_A, secG_B, wk_inv_fl, wk_mul_fl, fl_mul_fl]
  rw [wk_inj]; refine ⟨?_, ?_, rfl⟩ <;> group

lemma secG_y : secG y = wk gB gA 1 := by
  simp only [y, map_mul, secG_s, secG_x, wk_mul_fl, fl_mul_fl, one_mul, mul_one]

lemma s_sq : s * s = 1 := secG_injective (by
  rw [map_mul, secG_s, wk_mul_fl, fl_mul_fl, map_one, wk_one]; simp)

lemma A_eq : gA = s * x := by simp only [s, x]; group
lemma B_eq : gB = s * x ^ 2 := by simp only [s, x, sq]; group

@[simp] lemma chi_s : chi s = 1 := by simp [s]; rfl
@[simp] lemma chi_x : chi x = Multiplicative.ofAdd 1 := by simp [x]; rfl

lemma s_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right s_sq

/-! ### §1: a free abelian subgroup of rank two -/

/-- `U = x y⁻¹ x`, `V = y x⁻¹ y`, `r = U²`, `t = V²`, `p = (s x³)²`. -/
def U : G := x * y⁻¹ * x
def V : G := y * x⁻¹ * y
def r : G := U ^ 2
def t : G := V ^ 2
def p : G := (s * x ^ 3) ^ 2

lemma p_eq : p = y ^ 3 * x ^ 3 := by
  have hy : y = s * x * s⁻¹ := by rw [s_inv]; rfl
  calc p = s * x ^ 3 * s⁻¹ * x ^ 3 := by rw [p, sq, s_inv]; group
    _ = y ^ 3 * x ^ 3 := by rw [hy]; simp only [pow_succ, pow_zero, one_mul]; group

lemma ABA : gA * gB⁻¹ * gA = s := rfl
lemma BAB : gB * gA⁻¹ * gB = s * x ^ 3 := by
  rw [A_eq, B_eq]; simp only [pow_succ, pow_zero, one_mul]; group

/-- **Lemma 1.1.** `U = (s, s x³)`, `V = (s x³, s)`, `r = (1, p)`, `t = (p, 1)`. -/
theorem secG_U : secG U = wk s (s * x ^ 3) 1 := by
  rw [U, map_mul, map_mul, map_inv, secG_x, secG_y, wk_inv_one, wk_mul_one, wk_mul_one, ABA, BAB]

theorem secG_V : secG V = wk (s * x ^ 3) s 1 := by
  rw [V, map_mul, map_mul, map_inv, secG_x, secG_y, wk_inv_one, wk_mul_one, wk_mul_one, ABA, BAB]

theorem secG_r : secG r = wk 1 p 1 := by
  rw [r, map_pow, secG_U, wk_pow, sq s, s_sq]; rfl

theorem secG_t : secG t = wk p 1 1 := by
  rw [t, map_pow, secG_V, wk_pow, sq s, s_sq]; rfl

@[simp] lemma toAdd_chi_p : Multiplicative.toAdd (chi p) = 6 := by
  simp [p, map_pow, map_mul]

lemma p_zpow_eq_one {a : ℤ} (h : p ^ a = 1) : a = 0 := by
  have := congrArg (fun g => Multiplicative.toAdd (chi g)) h
  simp only [map_zpow, toAdd_zpow, toAdd_chi_p, map_one, toAdd_one, smul_eq_mul] at this
  omega

/-- **Theorem 1.2 (a).** `r` and `t` commute. -/
theorem commute_r_t : Commute r t := secG_injective (by
  rw [map_mul, map_mul, secG_r, secG_t, wk_mul_one, wk_mul_one]; simp)

lemma secG_rt (a b : ℤ) : secG (r ^ a * t ^ b) = wk (p ^ b) (p ^ a) 1 := by
  rw [map_mul, map_zpow, map_zpow, secG_r, secG_t, wk_zpow, wk_zpow, wk_mul_one]; simp

/-- **Theorem 1.2 (b).** `(a, b) ↦ r^a t^b` is injective: `⟨r, t⟩ ≅ ℤ²`. -/
theorem zsq_injective : Function.Injective fun ab : ℤ × ℤ => r ^ ab.1 * t ^ ab.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h2 := congrArg secG h
  simp only [secG_rt, wk_inj] at h2
  have e1 : p ^ (a - a') = 1 := by rw [zpow_sub, h2.2.1, mul_inv_cancel]
  have e2 : p ^ (b - b') = 1 := by rw [zpow_sub, h2.1, mul_inv_cancel]
  have := p_zpow_eq_one e1
  have := p_zpow_eq_one e2
  simp only [Prod.mk.injEq]; omega

/-- **Theorem 1.2 (c).** `G` is not virtually free: no subgroup of finite index is free. -/
theorem not_virtually_free (K : Subgroup G) (hK : K.index ≠ 0) : ¬ IsFreeGroup K := by
  intro hfree
  obtain ⟨m, hm0, -, hrm⟩ := K.exists_pow_mem_of_index_ne_zero hK r
  obtain ⟨n, hn0, -, htn⟩ := K.exists_pow_mem_of_index_ne_zero hK t
  set u : K := ⟨r ^ m, hrm⟩
  set v : K := ⟨t ^ n, htn⟩
  have huv : ({u, v} : Set K).Pairwise Commute := by
    have hc : Commute u v := Subtype.ext ((commute_r_t.pow_pow m n).eq)
    rintro a (rfl | rfl) b (rfl | rfl) _
    · rfl
    · exact hc
    · exact hc.symm
    · rfl
  let M := Subgroup.closure ({u, v} : Set K)
  have : IsMulCommutative M := Subgroup.isMulCommutative_closure huv
  have : IsCyclic M := (IsFreeGroup.isCyclic_iff_isMulCommutative).2 inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := M)
  obtain ⟨a, ha⟩ := hg ⟨u, Subgroup.subset_closure (by simp)⟩
  obtain ⟨b, hb⟩ := hg ⟨v, Subgroup.subset_closure (by simp)⟩
  -- `u^b = g^(ab) = v^a`, i.e. `r^(m b) = t^(n a)`.
  have key : (u : G) ^ b = (v : G) ^ a := by
    have h1 := congrArg (fun z : M => ((z : K) : G) ^ b) ha
    have h2 := congrArg (fun z : M => ((z : K) : G) ^ a) hb
    simp only at h1 h2
    rw [← h1, ← h2, Subgroup.coe_zpow, Subgroup.coe_zpow, Subgroup.coe_zpow,
      Subgroup.coe_zpow, ← zpow_mul, ← zpow_mul, mul_comm]
  have key' : r ^ ((m : ℤ) * b) * t ^ (0 : ℤ) = r ^ (0 : ℤ) * t ^ ((n : ℤ) * a) := by
    simp only [zpow_zero, mul_one, one_mul, zpow_mul, zpow_natCast]; exact key
  have := @zsq_injective ((m : ℤ) * b, 0) (0, (n : ℤ) * a) key'
  simp only [Prod.mk.injEq] at this
  obtain ⟨h1, h2⟩ := this
  have ha0 : a = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · omega
    · exact h
  have hu : u = 1 := by
    have := congrArg (fun z : M => (z : K)) ha
    simp only [ha0, zpow_zero] at this
    exact this.symm
  have : r ^ ((m : ℤ)) * t ^ (0 : ℤ) = r ^ (0 : ℤ) * t ^ (0 : ℤ) := by
    simp only [zpow_zero, mul_one, zpow_natCast]
    exact congrArg Subtype.val hu
  have := congrArg Prod.fst (@zsq_injective ((m : ℤ), 0) (0, 0) this)
  simp only at this
  omega

/-! ### Proposition 1.3 -/

/-- Words in `x` (`false`) and `y` (`true`), and their formal sections `φ₀`, `φ₁`. -/
def eta : F →* G := FreeGroup.lift fun c => if c then y else x
def phi0 : F →* G := FreeGroup.lift fun c => if c then gB else gA
def phi1 : F →* G := FreeGroup.lift fun c => if c then gA else gB
/-- Exponent sums `i` (on `x`) and `j` (on `y`). -/
def expX : F →* Multiplicative ℤ := FreeGroup.lift fun c => if c then 1 else Multiplicative.ofAdd 1
def expY : F →* Multiplicative ℤ := FreeGroup.lift fun c => if c then Multiplicative.ofAdd 1 else 1

/-- The action of a word of `E` is `(φ₀(w), φ₁(w))`. -/
theorem secG_eta (w : F) : secG (eta w) = wk (phi0 w) (phi1 w) 1 := by
  have : secG.comp eta = diag.comp (phi0.prod phi1) := FreeGroup.ext_hom _ _ fun c => by
    cases c <;> simp [eta, phi0, phi1, secG_x, secG_y, diag_apply]
  exact DFunLike.congr_fun this w

/-- **Proposition 1.3, formula (1)** (multiplicatively): `χ(h|₀) = i + 2j`, `χ(h|₁) = 2i + j`. -/
theorem chi_secs (w : F) :
    chi (phi0 w) = expX w * expY w ^ 2 ∧ chi (phi1 w) = expX w ^ 2 * expY w := by
  have h0 : chi.comp phi0 = expX * expY ^ 2 := by
    ext c; cases c <;> simp [phi0, expX, expY]
  have h1 : chi.comp phi1 = expX ^ 2 * expY := by
    ext c; cases c <;> simp [phi1, expX, expY]
  exact ⟨DFunLike.congr_fun h0 w, DFunLike.congr_fun h1 w⟩

/-- `(i, j)` is well defined on `H`: it is determined by the element `η(w)`. -/
theorem ij_welldefined {w w' : F} (h : eta w = eta w') : expX w = expX w' ∧ expY w = expY w' := by
  have hs := congrArg secG h
  rw [secG_eta, secG_eta, wk_inj] at hs
  have a := congrArg (fun g => Multiplicative.toAdd (chi g)) hs.1
  have b := congrArg (fun g => Multiplicative.toAdd (chi g)) hs.2.1
  simp only [(chi_secs w).1, (chi_secs w').1, (chi_secs w).2, (chi_secs w').2, toAdd_mul,
    toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at a b
  constructor
  · apply Multiplicative.toAdd.injective; omega
  · apply Multiplicative.toAdd.injective; omega

/-- The root flip. -/
def rho : G →* C2 := RegularWreathProduct.rightHom.comp secG

/-- `H = St_G(1)`. -/
def H : Subgroup G := rho.ker

lemma rho_A : rho gA = fl := by simp [rho, secG_A, wk, RegularWreathProduct.rightHom]
lemma rho_B : rho gB = fl := by simp [rho, secG_B, wk, RegularWreathProduct.rightHom]
lemma rho_s : rho s = fl := by simp [rho, secG_s, wk, RegularWreathProduct.rightHom]
lemma x_mem_H : x ∈ H := by simp [H, rho, secG_x, wk, RegularWreathProduct.rightHom]
lemma y_mem_H : y ∈ H := by simp [H, rho, secG_y, wk, RegularWreathProduct.rightHom]

lemma mem_H_iff {g : G} : g ∈ H ↔ (secG g).right = 1 := Iff.rfl

lemma closure_AB : Subgroup.closure {gA, gB} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨w⟩ -
  change ((w : F) : G) ∈ _
  induction w using FreeGroup.induction_on with
  | one => exact one_mem _
  | of c => cases c
            · exact Subgroup.subset_closure (Or.inl rfl)
            · exact Subgroup.subset_closure (Or.inr rfl)
  | inv_of c h => rw [QuotientGroup.mk_inv]; exact inv_mem h
  | mul a b ha hb => rw [QuotientGroup.mk_mul]; exact mul_mem ha hb

lemma ss (g : G) : s * (s * g) = g := by rw [← mul_assoc, s_sq, one_mul]

lemma conj_x (k : ℤ) : s * x ^ k * s = y ^ k := by
  have hy : y = s * x * s⁻¹ := by rw [s_inv]; rfl
  rw [hy, conj_zpow, s_inv]

/-- `H = ⟨x, y⟩`, of index `2`: every `g` has `g ∈ ⟨x, y⟩` or `s g ∈ ⟨x, y⟩`. -/
theorem H_eq_closure : H = Subgroup.closure {x, y} := by
  set M := Subgroup.closure ({x, y} : Set G)
  have hx : ∀ k : ℤ, x ^ k ∈ M := fun k => zpow_mem (Subgroup.subset_closure (Or.inl rfl)) k
  have hy : ∀ k : ℤ, y ^ k ∈ M := fun k => zpow_mem (Subgroup.subset_closure (Or.inr rfl)) k
  have hA : gA = s * x ^ (1 : ℤ) := by rw [zpow_one]; exact A_eq
  have hB : gB = s * x ^ (2 : ℤ) := by rw [B_eq]; rfl
  have step : ∀ k : ℤ, ∀ g : G, (g ∈ M ∨ s * g ∈ M) →
      ((s * x ^ k) * g ∈ M ∨ s * ((s * x ^ k) * g) ∈ M) ∧
      ((s * x ^ k)⁻¹ * g ∈ M ∨ s * ((s * x ^ k)⁻¹ * g) ∈ M) := by
    intro k g hg
    rcases hg with hg | hg
    · refine ⟨Or.inr ?_, Or.inr ?_⟩
      · rw [← mul_assoc, ← mul_assoc, s_sq, one_mul]; exact mul_mem (hx k) hg
      · have : s * ((s * x ^ k)⁻¹ * g) = y ^ (-k) * g := by
          rw [← conj_x, mul_inv_rev, s_inv, zpow_neg]; group
        rw [this]; exact mul_mem (hy _) hg
    · refine ⟨Or.inl ?_, Or.inl ?_⟩
      · have : s * x ^ k * g = y ^ k * (s * g) := by
          rw [← conj_x]; simp only [mul_assoc, ss]
        rw [this]; exact mul_mem (hy k) hg
      · have : (s * x ^ k)⁻¹ * g = x ^ (-k) * (s * g) := by
          rw [mul_inv_rev, s_inv, zpow_neg, mul_assoc]
        rw [this]; exact mul_mem (hx _) hg
  have hall : ∀ g : G, g ∈ M ∨ s * g ∈ M := by
    intro g
    have hg : g ∈ Subgroup.closure ({gA, gB} : Set G) := by rw [closure_AB]; trivial
    refine Subgroup.closure_induction_left (p := fun g _ => g ∈ M ∨ s * g ∈ M)
      (Or.inl (one_mem _)) ?_ ?_ hg
    · rintro a (rfl | rfl) b _ ih
      · rw [hA]; exact (step 1 b ih).1
      · rw [hB]; exact (step 2 b ih).1
    · rintro a (rfl | rfl) b _ ih
      · rw [hA]; exact (step 1 b ih).2
      · rw [hB]; exact (step 2 b ih).2
  have hMH : M ≤ H := (Subgroup.closure_le _).2 (by
    rintro g (rfl | rfl)
    · exact x_mem_H
    · exact y_mem_H)
  refine le_antisymm (fun g hg => ?_) hMH
  rcases hall g with h | h
  · exact h
  · exfalso
    have h1 : s * g ∈ H := hMH h
    have : rho s = 1 := by
      have := h1; simp only [H, MonoidHom.mem_ker, map_mul] at this
      rw [show rho g = 1 from hg, mul_one] at this; exact this
    rw [rho_s] at this; exact one_ne_fl this.symm

/-! #### Root flips of sections -/

lemma rho_left_eq (g : G) : rho ((secG g).left 1) = rho ((secG g).left fl) := by
  induction g using QuotientGroup.induction_on with | H w => ?_
  induction w using FreeGroup.induction_on with
  | one => rfl
  | of c =>
    cases c
    · change rho ((secG gA).left 1) = rho ((secG gA).left fl)
      rw [secG_A]; simp [wk, rho_A, rho_B]
    · change rho ((secG gB).left 1) = rho ((secG gB).left fl)
      rw [secG_B]; simp [wk, rho_A, rho_B]
  | inv_of c h =>
    rw [QuotientGroup.mk_inv, map_inv, RegularWreathProduct.inv_left]
    simp only [Pi.inv_apply, map_inv, mul_one]
    rcases C2_cases (secG ((FreeGroup.of c : F) : G)).right with hr | hr <;>
      simp only [hr, one_mul, h, fl_mul_fl]
  | mul a b ha hb =>
    rw [QuotientGroup.mk_mul, map_mul, RegularWreathProduct.mul_left]
    simp only [Pi.mul_apply, map_mul, ha]
    rcases C2_cases (secG (a : G)).right with hr | hr
    · simp [hr, hb]
    · simp only [hr, fl_inv, mul_one, fl_mul_fl, hb]

/-- `κ(g)`: the root flip of a section of `g` (the same at both children, `rho_left_eq`). -/
def kappa : G →* C2 where
  toFun g := rho ((secG g).left 1)
  map_one' := by simp [RegularWreathProduct.one_left]
  map_mul' a b := by
    rw [map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, map_mul]
    rcases C2_cases (secG a).right with hr | hr
    · simp [hr]
    · simp only [hr, fl_inv, mul_one, rho_left_eq b]

/-- `χ mod 2`. -/
def chi2 : G →* C2 := (Int.castAddHom (ZMod 2)).toMultiplicative.comp chi

/-- The root flip of either section of `g` is `χ(g) mod 2`. For `h = η(w) ∈ H`, `χ(h) = i + j`. -/
theorem kappa_eq_chi2 : kappa = chi2 := by
  refine QuotientGroup.monoidHom_ext R (FreeGroup.ext_hom _ _ fun c => ?_)
  cases c
  · change rho ((secG gA).left 1) = chi2 gA
    rw [secG_A]; simp [wk, rho_B, chi2]; rfl
  · change rho ((secG gB).left 1) = chi2 gB
    rw [secG_B]; simp [wk, chi2]; rfl

theorem rho_sec (g : G) (z : C2) :
    rho ((secG g).left z) = Multiplicative.ofAdd ((Multiplicative.toAdd (chi g) : ℤ) : ZMod 2) := by
  have h : rho ((secG g).left 1) = chi2 g := by rw [← kappa_eq_chi2]; rfl
  rcases C2_cases z with rfl | rfl
  · exact h
  · rw [← rho_left_eq]; exact h

/-! #### Levels and torsion-freeness -/

/-- The level-`n` action of `G`. -/
def levG (n : ℕ) : G →* W n := QuotientGroup.lift R (ev n) fun _ hw => (mem_R.1 hw) n

lemma levG_succ (n : ℕ) (g : G) :
    (levG (n + 1) g : RegularWreathProduct (W n) C2) = wmap (levG n) (secG g) := by
  induction g using QuotientGroup.induction_on with | H w => exact ev_succ_apply n w

lemma eq_one_of_levG {g : G} (h : ∀ n, levG n g = 1) : g = 1 := by
  induction g using QuotientGroup.induction_on with
  | H w => exact (QuotientGroup.eq_one_iff w).2 (mem_R.2 h)

lemma secG_of_mem_H {h : G} (hh : h ∈ H) : secG h = wk ((secG h).left 1) ((secG h).left fl) 1 := by
  conv_lhs => rw [← wk_eta (secG h)]
  rw [show (secG h).right = 1 from hh]

lemma chi_eq_one_of_pow {g : G} {k : ℕ} (hk : 0 < k) (h : g ^ k = 1) : chi g = 1 := by
  have := congrArg (fun g => Multiplicative.toAdd (chi g)) h
  simp only [map_pow, toAdd_pow, map_one, toAdd_one, nsmul_eq_mul] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · omega
  · exact h1

lemma tf_aux (n : ℕ) : ∀ h ∈ H, ∀ k : ℕ, 0 < k → h ^ k = 1 → levG n h = 1 := by
  induction n with
  | zero => intros; exact Subsingleton.elim _ _
  | succ n ih =>
    intro h hh k hk hpow
    show (levG (n + 1) h : RegularWreathProduct (W n) C2) = (1 : RegularWreathProduct (W n) C2)
    rw [levG_succ]
    have hsk : wk ((secG h).left 1 ^ k) ((secG h).left fl ^ k) 1 = wk 1 1 1 := by
      rw [← wk_pow, ← secG_of_mem_H hh, ← map_pow, hpow, map_one, wk_one]
    rw [wk_inj] at hsk
    have hchi : chi h = 1 := chi_eq_one_of_pow hk hpow
    have hsec : ∀ z, (secG h).left z ∈ H ∧ (secG h).left z ^ k = 1 := by
      intro z
      refine ⟨?_, ?_⟩
      · show rho _ = 1
        rw [rho_sec, hchi]; rfl
      · rcases C2_cases z with rfl | rfl
        · exact hsk.1
        · exact hsk.2.1
    refine RegularWreathProduct.ext (funext fun z => ?_) hh
    rw [wmap_left]
    exact ih _ (hsec z).1 k hk (hsec z).2

/-- **Proposition 1.3 (torsion).** `H` is torsion-free. -/
theorem torsion_free_H {h : G} (hh : h ∈ H) (hfin : IsOfFinOrder h) : h = 1 := by
  obtain ⟨k, hk, hpow⟩ := (isOfFinOrder_iff_pow_eq_one).1 hfin
  exact eq_one_of_levG fun n => tf_aux n h hh k hk hpow

/-! #### `H_ab ≅ ℤ²` -/

/-- The sections, as a homomorphism on `H`. -/
def secH : H →* G × G where
  toFun h := ((secG h).left 1, (secG h).left fl)
  map_one' := by simp [RegularWreathProduct.one_left]
  map_mul' a b := by
    have hb : (secG (a : G)).right = 1 := a.2
    simp [RegularWreathProduct.mul_left, hb]

def hx : H := ⟨x, x_mem_H⟩
def hy : H := ⟨y, y_mem_H⟩

/-- `(i, j) ↦ x^i y^j` in `H_ab`. -/
def toAb : Multiplicative ℤ × Multiplicative ℤ →* Group.Abelianization H :=
  (zpowersHom _ (Group.Abelianization.of hx)).coprod (zpowersHom _ (Group.Abelianization.of hy))

/-- `H_ab → ℤ²`, `h ↦ (χ(h|₀), χ(h|₁))`. -/
def fromAb : Group.Abelianization H →* Multiplicative ℤ × Multiplicative ℤ :=
  Group.Abelianization.lift ((chi.prodMap chi).comp secH)

lemma fromAb_toAb (a b : Multiplicative ℤ) :
    fromAb (toAb (a, b)) = (a * b ^ 2, a ^ 2 * b) := by
  have hX : (chi.prodMap chi) (secH hx) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 2) := by
    simp [secH, hx, secG_x, wk, MonoidHom.prodMap]
  have hY : (chi.prodMap chi) (secH hy) = (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) := by
    simp [secH, hy, secG_y, wk, MonoidHom.prodMap]
  simp only [toAb, fromAb, MonoidHom.coprod_apply, zpowersHom_apply, map_mul, map_zpow,
    Group.Abelianization.lift_apply_of, MonoidHom.comp_apply, hX, hY]
  ext <;> simp [← ofAdd_zsmul]

lemma toAb_injective : Function.Injective toAb := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h2 := congrArg fromAb h
  rw [fromAb_toAb, fromAb_toAb, Prod.mk.injEq] at h2
  obtain ⟨h3, h4⟩ := h2
  have e3 := congrArg Multiplicative.toAdd h3
  have e4 := congrArg Multiplicative.toAdd h4
  simp only [toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at e3 e4
  have ha : Multiplicative.toAdd a = Multiplicative.toAdd a' := by omega
  have hb : Multiplicative.toAdd b = Multiplicative.toAdd b' := by omega
  simp only [Prod.mk.injEq]
  exact ⟨Multiplicative.toAdd.injective ha, Multiplicative.toAdd.injective hb⟩

lemma toAb_surjective : Function.Surjective toAb := by
  have hMH : Subgroup.closure ({x, y} : Set G) ≤ H := H_eq_closure.symm.le
  have key : ∀ g (hg : g ∈ Subgroup.closure ({x, y} : Set G)),
      Group.Abelianization.of (⟨g, hMH hg⟩ : H) ∈ toAb.range := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨(Multiplicative.ofAdd 1, 1), by simp [toAb]; rfl⟩
      · exact ⟨(1, Multiplicative.ofAdd 1), by simp [toAb]; rfl⟩
    | one => exact ⟨1, by rw [map_one]; exact (map_one _).symm⟩
    | mul a b ha hb iha ihb =>
      have : (⟨a * b, hMH (mul_mem ha hb)⟩ : H) = ⟨a, hMH ha⟩ * ⟨b, hMH hb⟩ := rfl
      rw [this, map_mul]; exact mul_mem iha ihb
    | inv a ha iha =>
      have : (⟨a⁻¹, hMH (inv_mem ha)⟩ : H) = (⟨a, hMH ha⟩ : H)⁻¹ := rfl
      rw [this, map_inv]; exact inv_mem iha
  rintro ⟨h⟩
  rw [Group.Abelianization.mk_eq_of]
  · have hc : (h : G) ∈ Subgroup.closure ({x, y} : Set G) := H_eq_closure ▸ h.2
    obtain ⟨v, hv⟩ := key _ hc
    exact ⟨v, hv⟩

/-- **Proposition 1.3.** `H_ab ≅ ℤ²`, with coordinates `(i, j)` (`x ↦ (1, 0)`, `y ↦ (0, 1)`). -/
noncomputable def abelianizationH : Group.Abelianization H ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (MulEquiv.ofBijective toAb ⟨toAb_injective, toAb_surjective⟩).symm

lemma abelianizationH_x :
    abelianizationH (Group.Abelianization.of hx) = (Multiplicative.ofAdd 1, 1) := by
  rw [abelianizationH, MulEquiv.symm_apply_eq]; simp [toAb]

lemma abelianizationH_y :
    abelianizationH (Group.Abelianization.of hy) = (1, Multiplicative.ofAdd 1) := by
  rw [abelianizationH, MulEquiv.symm_apply_eq]; simp [toAb]

end Kol.GS
