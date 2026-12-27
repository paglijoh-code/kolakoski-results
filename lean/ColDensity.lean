import ColRate
import KolakoskiCore.BlockDiscK
namespace Kol.Columns
open Filter Topology Finset

noncomputable def density (q : ℕ → Prop) [DecidablePred q] :=
  liminf (fun n : ℕ => (total q n : ℝ) / n) atTop

lemma densityBound {q : ℕ → Prop} [DecidablePred q] {m : ℕ} {a b : ℝ}
    (block : ∀ᶠ x in atTop, Block q m x)
    (hb : 0 < b)
    (bounds : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (a-ε)*x ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ (b+ε)*x) :
    (a-1)/(D*b^m) ≤ density q := by
  have bu : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (total q n : ℝ)/n) := by
    refine isBoundedUnder_of ⟨1,fun n => ?_⟩
    by_cases e : n = 0
    · simp [e]
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show total q n ≤ n by simpa [total] using card_filter_le (range n) q)
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  apply le_liminf_of_le bu.isCoboundedUnder_ge
  by_cases pos : 0 ≤ c
  · rw [lt_div_iff₀ (by positivity),← mul_assoc] at hc
    have t : Tendsto (fun e : ℝ => c*D*(b+e)^m - (a-e-1)) (𝓝[>] 0)
        (𝓝 (c*D*b^m - (a-1))) := by
      simpa using (show Continuous (fun e : ℝ => c*D*(b+e)^m - (a-e-1)) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
    obtain ⟨ε,hε,r⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
      (t.eventually (gt_mem_nhds (sub_neg.mpr hc)))).exists
    change 0 < ε at hε
    obtain ⟨L,hL⟩ := eventually_atTop.1 (block.and (bounds ε hε))
    exact rate (L := L) (fun x l => (hL x l).1) (fun x l => (hL x l).2.1)
      (fun x l => (hL x l).2.2) (by positivity) pos (sub_neg.mp r)
  · exact Eventually.of_forall fun n => (le_of_not_ge pos).trans (by positivity)

theorem crude {q : ℕ → Prop} [DecidablePred q]
    (block : ∀ᶠ x in atTop, Block q 45 x) :
    (1.34 / 10^19 : ℝ) < density q := by
  apply lt_of_lt_of_le _ (densityBound (a := 4/3) (b := 5/3) block (by norm_num) ?_)
  · norm_num [D]
  intro ε he
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ he] at hL
  filter_upwards [eventually_ge_atTop L] with x hx
  have j := hL.trans_le (mul_le_mul_of_nonneg_right (show (L : ℝ) ≤ x by exact_mod_cast hx) he.le)
  have h := FC.run_sum 0 x
  rw [zero_add,P_zero,Nat.sub_zero] at h
  have u : 3*(P x : ℝ) ≤ 5*x+3 := by exact_mod_cast (show 3*P x ≤ 5*x+3 by omega)
  have l : 4*(x : ℝ) ≤ 3*P x+2 := by exact_mod_cast PR.P_four x
  constructor <;> linarith

theorem sharp {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (block : ∀ᶠ x in atTop, Block (fun y => phs 16 y = bits4) 45 x) :
    (2.31 / 10^17 : ℝ) < density (fun y => phs 16 y = bits4) ∧
    (1.499975-1 : ℝ)/(D*1.500025^48) ≤ @density joint (Classical.decPred _) := by
  classical
  have bounds (ε : ℝ) (he : 0 < ε) : ∀ᶠ x : ℕ in atTop,
      (1.499975-ε)*x ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ (1.500025+ε)*x := by
    filter_upwards [DB.density_bound h₁ h₂ he,eventually_ge_atTop 1] with x v l
    have hx : 0 < 2*(x : ℝ) := by have : (0 : ℝ) < x := by exact_mod_cast l
                                  positivity
    unfold DB.q at v
    have p := BDK.P_h x
    unfold BDK.h at p
    constructor <;> linarith only [(le_div_iff₀ hx).mp v.1,(div_le_iff₀ hx).mp v.2,p]
  constructor
  · exact lt_of_lt_of_le (by norm_num [D]) (densityBound block (by norm_num) bounds)
  · apply densityBound _ (by norm_num) bounds
    filter_upwards [block,eventually_gt_atTop 4] with x b l
    exact jointBlock l b

#print axioms sharp
#print axioms crude
end Kol.Columns
