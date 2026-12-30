import CpRet

/-! two-copies, Lemma A: a rule of an ergodic law gives equal labels at the copies of a long word. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open scoped symmDiff
variable {c : (ℤ → Bool) → List Bool} {x y : ℤ → Bool} {η : Law} {p : Bool → Bool}

/-- The number mod 2 of the letters x₀, …, x_{n-1} that `p` marks (`true` is an odd number). -/
def lb (p : Bool → Bool) : ℕ → (ℤ → Bool) → Bool
  | 0, _ => false
  | n+1, x => p (x n) ^^ lb p n x

/-- The three forms: every site, the letters 1 (their number has the parity of the letter sum),
the letters 2. -/
def pI (_ : Bool) : Bool := true
def pS (b : Bool) : Bool := b == false
def pT (b : Bool) : Bool := b == true

lemma lb_index (n : ℕ) (x : ℤ → Bool) : lb pI n x = n.bodd := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lb,ih,Nat.bodd_succ,pI,Bool.true_xor]

/-- The sum of the letters x₀, …, x_{n-1}. -/
def ls (n : ℕ) (x : ℤ → Bool) : ℕ := ∑ i ∈ Finset.range n, val (x i)

lemma lb_sum (n : ℕ) (x : ℤ → Bool) : lb pS n x = (ls n x).bodd := by
  induction n with
  | zero => simp [lb,ls]
  | succ n ih =>
    rw [lb,ih,ls,ls,Finset.sum_range_succ,Nat.bodd_add]
    cases x n <;> cases (∑ i ∈ Finset.range n, val (x i)).bodd <;> rfl

lemma lb_third (n : ℕ) (x : ℤ → Bool) : lb pT n x = (lb pI n x ^^ lb pS n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lb,lb,lb,ih]
    generalize lb pI n x = a; generalize lb pS n x = b
    cases x n <;> revert a b <;> decide

lemma lb_congr {n : ℕ} (h : ∀ i < n, x (i:ℕ) = y (i:ℕ)) : lb p n x = lb p n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lb,lb,ih fun i hi => h i (by omega),h n (by omega)]

lemma meas_lb (p : Bool → Bool) (n : ℕ) : Measurable (lb p n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact meas_xor ((measurable_of_countable p).comp (meas_at n)) ih

lemma lb_add (m n : ℕ) (x : ℤ → Bool) : lb p (m+n) x = (lb p n (zsh m x) ^^ lb p m x) := by
  induction n with
  | zero => simp [lb]
  | succ n ih =>
    rw [← Nat.add_assoc,lb,ih,lb,zsh_apply,Bool.xor_assoc]
    congr 3
    push_cast; ring

/-- A law has a rule for the form `p`. -/
def Rl (p : Bool → Bool) (η : Law) : Prop := Cob η fun y => p (y 0)

lemma rl_index : Rl pI η ↔ Cob η neg := Iff.rfl
lemma rl_sum : Rl pS η ↔ Cob η (chi false) := Iff.rfl
lemma rl_third : Rl pT η ↔ Cob η (chi true) := Iff.rfl

/-- A rule changes along the sequence as the label says. -/
lemma rule_all (h : η ∈ MX) {g : (ℤ → Bool) → Bool}
    (hg : ∀ᵐ y ∂η, g (zsh 1 y) = (p (y 0) ^^ g y)) :
    ∀ᵐ x ∂η, ∀ n : ℕ, g (zsh n x) = (lb p n x ^^ g x) := by
  filter_upwards [ae_all_zsh h hg] with x a n
  induction n with
  | zero => simp [lb]
  | succ n ih =>
    have b := a n
    rw [zsh_zsh,ih,zsh_apply,zero_add,add_comm (1:ℤ)] at b
    rw [Nat.cast_succ,b,lb,Bool.xor_assoc]

/-- The words of the set `D` have length at least N. -/
def Long (c : (ℤ → Bool) → List Bool) (D : Set (List Bool)) (N : ℕ) : Prop :=
  ∀ x y, c x ∈ D → c y = c x → ∀ z : ℕ, z < N → y z = x z

lemma long_pw {n N : ℕ} (h : N ≤ n) : Long (pw n) univ N := fun x y _ e z hz => by
  have a := congrArg (fun l : List Bool => l[z]?) e
  simp only [pw,wd] at a
  rw [List.getElem?_eq_getElem (by simp; omega),List.getElem?_eq_getElem (by simp; omega)] at a
  simpa using a

/-- **Lemma A (prediction).** For r copy numbers, which may depend on the word, the labels at the
r places are all 0, except with probability at most (r+1)ε, once the words are long. -/
theorem lemma_a (h : η ∈ MX) (r : Rl p η) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ c, Cl c → ∀ D : Set (List Bool), Long c D N → ∀ F : Finset (List Bool → ℕ),
      η.real {x | c x ∈ D ∧ ∃ k ∈ F, lb p (tm c (k (c x)) x) x = true} ≤ (F.card+1)*ε := by
  have := MX.prob h
  obtain ⟨g,hg,e⟩ := r
  have mA : MeasurableSet {y | g y = true} := hg (measurableSet_singleton true)
  obtain ⟨G,R,mG,hG,loc⟩ := FG.exists_window (μ := η) mA hε
  refine ⟨2*R,fun c hc D hD F => ?_⟩
  let W : Set (ℤ → Bool) := zsh (R:ℤ) ⁻¹' ({y | g y = true} ∆ G)
  have mW : MeasurableSet W := measurable_zsh _ (mA.symmDiff mG)
  have vW : η.real W ≤ ε := by
    refine le_of_eq_of_le ?_ hG
    exact (mp_zsh h R).measureReal_preimage (mA.symmDiff mG).nullMeasurableSet
  have al := rule_all h e
  have sub : ({x | c x ∈ D ∧ ∃ k ∈ F, lb p (tm c (k (c x)) x) x = true} : Set (ℤ → Bool)) ≤ᵐ[η]
      (W ∪ ⋃ k ∈ F, Rk c k ⁻¹' W : Set (ℤ → Bool)) := by
    have al2 : ∀ᵐ x ∂η, ∀ k ∈ F, ∀ n : ℕ, g (zsh n (Rk c k x)) = (lb p n (Rk c k x) ^^ g (Rk c k x)) :=
      (ae_ball_iff F.countable_toSet).2 fun k _ => (rk_mp hc h k).quasiMeasurePreserving.ae al
    filter_upwards [al,al2,ae_rc hc h] with x a b rc hx
    obtain ⟨hx,k,hk,l⟩ := hx
    by_contra no
    have n1 : x ∉ W := fun q => no (.inl q)
    have n2 : Rk c k x ∉ W := fun q => no (.inr (Set.mem_iUnion₂.2 ⟨k,hk,q⟩))
    have s : c (Rk c k x) = c x := tm_mem rc _
    have eq := hD x (Rk c k x) hx s
    have i1 : g (zsh R x) = true ↔ zsh R x ∈ G := by
      by_contra q
      exact n1 (Set.mem_symmDiff.2 (by
        change (g (zsh R x) = true ∧ _) ∨ (_ ∧ ¬ g (zsh R x) = true); tauto))
    have i2 : g (zsh R (Rk c k x)) = true ↔ zsh R (Rk c k x) ∈ G := by
      by_contra q
      exact n2 (Set.mem_symmDiff.2 (by
        change (g (zsh R (Rk c k x)) = true ∧ _) ∨ (_ ∧ ¬ g (zsh R (Rk c k x)) = true); tauto))
    have i3 : zsh R x ∈ G ↔ zsh R (Rk c k x) ∈ G := loc _ _ fun z hz => by
      rw [abs_lt] at hz
      have := eq (z+R).toNat (by omega)
      rw [Int.toNat_of_nonneg (by omega)] at this
      rw [zsh_apply,zsh_apply,this]
    have i4 : g (zsh R x) = g (zsh R (Rk c k x)) := Bool.eq_iff_iff.2 (i1.trans (i3.trans i2.symm))
    rw [a R,b k hk R,lb_congr (x := x) (y := Rk c k x) fun i hi => (eq i (by omega)).symm] at i4
    rw [show g (Rk c k x) = (true ^^ g x) by rw [Rk,a,l]] at i4
    revert i4
    cases g x <;> cases lb p R (Rk c k x) <;> decide
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ?_
  change η.real _ ≤ _
  refine (measureReal_union_le _ _).trans ?_
  have : η.real (⋃ k ∈ F, Rk c k ⁻¹' W) ≤ F.card*ε := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul F _ ε fun k _ => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [(rk_mp hc h k).measureReal_preimage mW.nullMeasurableSet]
    exact vW
  linarith
end Kol.Cp
