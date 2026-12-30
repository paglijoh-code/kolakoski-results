import EbOne

/-! equal-types-phases: the bound φ_{n,H} ≤ 1 - 2^{1-q}. The phases of the copies of one cell have
one parity. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x : ℤ → Bool} {η : Law} {q n H : ℕ}

section finite
open Finset
variable {α β δ : Type*} [DecidableEq β] [DecidableEq δ] [Fintype δ] {A : Finset α} {f : α → β} {e : α → δ}

/-- If each group carries at most M values of e, then the mean share of the own value is at least 1/M. -/
lemma share_ge {M : ℕ} (hM : 0 < M) (h : ∀ z ∈ A, (univ.filter fun a => rat A f e z a ≠ 0).card ≤ M) :
    (A.card : ℝ)/M ≤ ∑ z ∈ A, rat A f e z (e z) := by
  have m : (0:ℝ) < M := by exact_mod_cast hM
  have p : ∀ z ∈ A, 0 < rat A f e z (e z) := fun z hz => by
    unfold rat
    have a : z ∈ A.filter fun w => f w = f z ∧ e w = e z := mem_filter.2 ⟨hz,rfl,rfl⟩
    have b : z ∈ A.filter fun w => f w = f z := mem_filter.2 ⟨hz,rfl⟩
    have := card_pos.2 ⟨z,a⟩
    have := card_pos.2 ⟨z,b⟩
    positivity
  have key := project (A := A) (f' := f) (e := e) (fun z a => (rat A f e z a)⁻¹) fun z _ w _ k a => by
    rw [rat_congr k]
  have up : ∑ z ∈ A, ∑ a, rat A f e z a*(rat A f e z a)⁻¹ ≤ A.card*M := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun z hz => ?_
    have : ∀ a, rat A f e z a*(rat A f e z a)⁻¹ = if rat A f e z a ≠ 0 then 1 else 0 := fun a => by
      by_cases c : rat A f e z a = 0
      · rw [c,zero_mul,ite_eq_right (not_not.2 rfl)]
      · rw [mul_inv_cancel₀ c,ite_eq_left c]
    rw [sum_congr rfl fun a _ => this a,sum_boole]
    exact_mod_cast h z hz
  rw [key] at up
  have t : ∀ z ∈ A, 2/(M:ℝ)-(rat A f e z (e z))⁻¹/M^2 ≤ rat A f e z (e z) := fun z hz => by
    have r := p z hz
    have : 0 ≤ (rat A f e z (e z)-1/M)^2/rat A f e z (e z) := by positivity
    have q : (rat A f e z (e z)-1/M)^2/rat A f e z (e z) =
        rat A f e z (e z)-(2/(M:ℝ)-(rat A f e z (e z))⁻¹/M^2) := by field_simp; ring
    linarith
  refine le_trans ?_ (sum_le_sum t)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div]
  have : (∑ z ∈ A, (rat A f e z (e z))⁻¹)/(M:ℝ)^2 ≤ A.card/M := by
    rw [div_le_div_iff₀ (by positivity) m]
    calc _ ≤ (A.card*M : ℝ)*M := mul_le_mul_of_nonneg_right up m.le
      _ = _ := by ring
  have e : (A.card:ℝ)*(2/M) = A.card/M+A.card/M := by ring
  linarith
end finite

lemma rn_unit (a : ℤ) (x : ℤ → Bool) : rn a (a+1) x = if x a ≠ x (a+1) then 1 else 0 := by
  have : Finset.Ico a (a+1) = {a} := by ext i; rw [Finset.mem_Ico,Finset.mem_singleton]; omega
  rw [rn,this,Finset.filter_singleton]
  split_ifs <;> simp

/-- The letter at z is the letter at a, changed once for each run start in between. -/
lemma letter_rn {a z : ℤ} (h : a ≤ z) (x : ℤ → Bool) : x z = (x a ^^ (rn a z x).bodd) := by
  induction z, h using Int.leInduction with
  | base => rw [rn_self]; simp
  | succ z h ih =>
    rw [rn_add h (by omega : z ≤ z+1),Nat.bodd_add,rn_unit]
    by_cases c : x z = x (z+1)
    · rw [ite_eq_right (not_not.2 c),← c]; simpa using ih
    · rw [ite_eq_left c]
      have : x (z+1) = !x z := by cases h : x z <;> cases k : x (z+1) <;> simp_all
      rw [this]; nth_rw 1 [ih]; cases x a <;> cases (rn a z x).bodd <;> rfl

/-- Equal keys at two sites: the phases have the same parity. -/
lemma parity (hq : 1 ≤ q) (hx : x ∈ Xs) {a z w : ℤ} (hz : a ≤ z) (hw : a ≤ w)
    (e : Sr.FF n (zsh w x) = Sr.FF n (zsh z x)) : red (m := 1) hq (pz q a x w) = red hq (pz q a x z) := by
  have t := tl_nonpos_th_pos n (zsh_mem_Xs hx w)
  have l : zsh w x 0 = zsh z x 0 := same_tile n (zsh_mem_Xs hx w) (zsh_mem_Xs hx z) (congrArg Prod.fst e)
    (congrArg Prod.snd e) t.1 t.2
  rw [zsh_apply,zsh_apply,zero_add,zero_add,letter_rn hz x,letter_rn hw x] at l
  have b : (rn a w x).bodd = (rn a z x).bodd := by
    revert l; cases x a <;> cases (rn a w x).bodd <;> cases (rn a z x).bodd <;> decide
  unfold pz
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff']
  rw [pow_one,Nat.mod_two_of_bodd,Nat.mod_two_of_bodd,b]

lemma fiber_card (hq : 1 ≤ q) (c : ZMod (2^1)) :
    ((Finset.univ : Finset (ZMod (2^q))).filter fun a => red (m := 1) hq a = c).card ≤ 2^(q-1) := by
  classical
  obtain ⟨b,hb⟩ := red_surj hq c
  have k := card_Ke (m := 1) hq
  have e : Nat.card (Ke (m := 1) hq) = 2^(q-1) := by
    have : 2^q = 2^(q-1)*2 := by rw [← pow_succ]; congr 1; omega
    omega
  rw [← e,Nat.card_eq_fintype_card,← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun a => if h : a-b ∈ Ke (m := 1) hq then ⟨a-b,h⟩ else 0)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro a ha a' ha' h
  have m : ∀ {a}, a ∈ (Finset.univ : Finset (ZMod (2^q))).filter (fun a => red (m := 1) hq a = c) →
      a-b ∈ Ke (m := 1) hq := fun h => mem_Ke.2 (by rw [map_sub,(Finset.mem_filter.1 h).2,hb,sub_self])
  dsimp only at h
  rw [dite_eq_left (m ha),dite_eq_left (m ha')] at h
  exact sub_left_injective (congrArg Subtype.val h)

lemma Dn_tile (hq : 1 ≤ q) (n H : ℕ) (hx : x ∈ Xs) : 2/2^q ≤ tileAvg H (Dn q n H) x := by
  classical
  have T := tl_nonpos_th_pos H hx
  unfold tileAvg
  rw [Finset.sum_congr rfl fun z hz => Dn_sub q n le_rfl hx (Finset.mem_Ico.1 hz),le_div_iff₀ (ln_pos H hx)]
  refine le_trans (le_of_eq ?_) (share_ge (M := 2^(q-1)) (by positivity) fun z hz => ?_)
  · rw [Int.card_Ico,ln]
    have a : (((th H x-tl H x).toNat : ℕ) : ℝ) = th H x-tl H x := by
      have : (((th H x-tl H x).toNat : ℕ) : ℤ) = th H x-tl H x := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have b : (2:ℝ)^q = 2^(q-1)*2 := by rw [← pow_succ]; congr 1; omega
    rw [a,b]; push_cast; field_simp
  · refine le_trans (Finset.card_le_card fun a ha => ?_) (fiber_card hq (red hq (pz q (tl H x) x z)))
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra c
    refine ha.2 ?_
    unfold rat
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w hw k => c ?_),Nat.cast_zero,zero_div]
    rw [← k.2]
    exact parity hq hx (Finset.mem_Ico.1 hz).1 (Finset.mem_Ico.1 hw).1 (Prod.mk.inj k.1).2

/-- **(2.1), the bound**: φ_{n,H}(λ) ≤ 1 - 2^{1-q}. -/
theorem phi_le (h : η ∈ MX) (hq : 1 ≤ q) (k : n ≤ H) : phi q n H η ≤ 1-2/2^q := by
  have := MX.prob h
  rw [phi_eq h q k,← avg_int h H (measurable_Dn q n H) (Dn_abs q n H)]
  have := (integral_const (μ := η) ((2:ℝ)/2^q)).symm.trans_le
    (integral_mono_ae (integrable_const _) (avg_integrable h H (measurable_Dn q n H) (Dn_abs q n H))
      ((ae_Xs h).mono fun x hx => Dn_tile hq n H hx))
  rw [probReal_univ,one_smul] at this
  linarith

theorem ps_le (h : η ∈ MX) (hq : 1 ≤ q) (n : ℕ) : ps q n η ≤ 1-2/2^q :=
  ciSup_le fun H => phi_le h hq (by omega)

/-- For a balanced ergodic law every share φ_n has the largest possible value. -/
theorem balanced_ps {ξ : Law} (k : Gd ξ) (b : ξ.map Kol.OM.cpl = ξ) (hq : 1 ≤ q) (n : ℕ) : ps q n ξ = 1-2/2^q :=
  le_antisymm (ps_le k.1 hq n) (le_of_tendsto (balanced_beta k b hq)
    ((eventually_ge_atTop n).mono fun _ i => ps_anti k.1 q i))

#print axioms phi_le
#print axioms balanced_ps
end Kol.Eb
