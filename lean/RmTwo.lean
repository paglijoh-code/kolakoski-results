import RmF

/-! structure/rate-and-morphicity, §6.1: columns of cuts, (6.2)–(6.5); (F) implies (K1). -/
namespace Kol.Rm
open Finset Filter Topology Kol.Lc.Cut
open Kol.Lc (Ray co)
open Kol.Hist (Col)
variable {h n p q : ℕ}

/-- ω_h: the supremum over all cuts x of K. -/
noncomputable def om (h : ℕ) : ℝ := ⨆ x : ℕ,
  max |psi h (Col (x+1))-psi h (Col x)| |psi (h+1) (Col x)-psi h (Col (P x))|

lemma psi_gap (h h' : ℕ) (y z : Ray) : |psi h y-psi h' z| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [abs_psi h y,abs_psi h' z])

lemma om_ge (h x : ℕ) : |psi h (Col (x+1))-psi h (Col x)| ≤ om h ∧
    |psi (h+1) (Col x)-psi h (Col (P x))| ≤ om h := by
  have := le_ciSup (f := fun x : ℕ =>
    max |psi h (Col (x+1))-psi h (Col x)| |psi (h+1) (Col x)-psi h (Col (P x))|)
    ⟨2,by rintro _ ⟨x,rfl⟩; exact max_le (psi_gap _ _ _ _) (psi_gap _ _ _ _)⟩ x
  exact ⟨(le_max_left _ _).trans this,(le_max_right _ _).trans this⟩

lemma om_nonneg (h : ℕ) : 0 ≤ om h := (abs_nonneg _).trans (om_ge h 0).1

lemma col_co (x : ℕ) : Col x = co x.bodd (Col (P x)) := by
  funext n; cases n with
  | zero => rfl
  | succ n => rfl

/-- **(6.2)**, for every h. -/
theorem six_two (h : ℕ) : om h ≤ Lc.Cut.AA h := by
  refine ciSup_le fun x => max_le ?_ ?_
  · rw [Tr.col_next,Tr.gr_g]; exact lemma_seven_b h _ _
  · nth_rw 1 [col_co x]
    refine (lemma_seven_a h _ _).trans ?_
    unfold Lc.Cut.AA
    linarith [Lc.Cut.eta_nonneg h,Lc.Cut.eta_nonneg (h+1),Lc.Cut.eta_nonneg (h+2)]

/-- (K1). -/
def K1 : Prop := Tendsto (fun n => ∑ h ∈ Icc n (2*n), om h) atTop (𝓝 0)

lemma K1.zero (hK : K1) : Tendsto om atTop (𝓝 0) :=
  squeeze_zero om_nonneg (fun n => single_le_sum (f := om) (fun h _ => om_nonneg h)
    (mem_Icc.2 ⟨le_rfl,by omega⟩)) hK

lemma k1_of_ac (H : Op.Ac ee) : K1 := by
  have e0 := Lc.Cut.eta_nonneg
  have E := Op.ac_ee.1 H
  have h := ((E.smul 5).add (fun t => mul_nonneg (by norm_num) (e0 t))
    (fun t => mul_nonneg (by norm_num) (e0 (t+1))) ((E.ups e0 1).smul 5)).add
    (fun t => add_nonneg (mul_nonneg (by norm_num) (e0 t)) (mul_nonneg (by norm_num) (e0 (t+1))))
    (fun t => mul_nonneg (by norm_num) (e0 (t+2))) ((E.ups e0 2).smul 2)
  have o : Op.Ac om := Op.Ac.mono om_nonneg h (.of_forall six_two)
  have a := (o.first om_nonneg).add ((o.zero om_nonneg).comp (tendsto_id.const_mul_atTop' (r := 2) (by norm_num)))
  rw [add_zero] at a
  refine a.congr fun n => ?_
  simp only [Function.comp_def,id]
  rw [← sum_Ico_succ_top (by omega)]
  rfl

theorem k1_of_F (hF : CondF) : K1 := k1_of_ac (Op.of_tail hF)

/-- Lemma 6 for g steps. -/
lemma six_three' (g : ℕ) : ∀ h p r : ℕ, (r:ℝ)-5 < (4/3)^g →
    |psi h (Col (p+r))-psi h (Col p)| ≤ 5*∑ i ∈ Icc h (h+g), om i := by
  induction g with
  | zero =>
    intro h p r hr
    have r5 : (r:ℝ) ≤ 5 := by
      have : (r:ℝ) < 6 := by rw [pow_zero] at hr; linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this : r < 6)
    rw [add_zero,Icc_self,sum_singleton]
    have w : ∀ r : ℕ, |psi h (Col (p+r))-psi h (Col p)| ≤ r*om h := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        have a := (om_ge h (p+r)).1
        have b := abs_sub_le (psi h (Col (p+(r+1)))) (psi h (Col (p+r))) (psi h (Col p))
        rw [← add_assoc] at b ⊢
        push_cast; linarith
    exact (w r).trans (mul_le_mul_of_nonneg_right r5 (om_nonneg h))
  | succ g ih =>
    intro h p r hr
    have par (x : ℕ) : ∃ n, P n ≤ x ∧ x < P (n+1) ∧ |psi h (Col x)-psi (h+1) (Col n)| ≤ 2*om h := by
      obtain ⟨n,n1,n2⟩ := exists_run x
      refine ⟨n,n1,n2,?_⟩
      have a := (om_ge h n).2
      rw [abs_sub_comm] at a
      have o := om_nonneg h
      have := P_lt_succ n
      have := P_succ_le n
      rcases (show x = P n ∨ x = P n+1 by omega) with rfl | rfl
      · linarith
      · have b := (om_ge h (P n)).1
        have := abs_sub_le (psi h (Col (P n+1))) (psi h (Col (P n))) (psi (h+1) (Col n))
        linarith
    obtain ⟨n,n1,n2,n3⟩ := par p
    obtain ⟨m,m1,m2,m3⟩ := par (p+r)
    have nm : n ≤ m := by
      by_contra c
      have := P_mono (show m+1 ≤ n by omega); omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le nm
    have gr := P_growth nm
    have := P_succ_le n
    have q1 : (4:ℝ)*s ≤ 3*(r+1)+2 := by
      have a : 4*s ≤ 3*(r+1)+2 := by omega
      exact_mod_cast a
    have key : (s:ℝ)-5 < (4/3)^g := by rw [pow_succ] at hr; linarith
    have a := ih (h+1) n s key
    have e : ∑ i ∈ Icc h (h+(g+1)), om i = om h+∑ i ∈ Icc (h+1) (h+1+g), om i := by
      rw [show h+(g+1) = h+1+g by ring]
      rw [Finset.Icc_add_one_left_eq_Ioc]
      exact (add_sum_Ioc_eq_sum_Icc (f := om) (show h ≤ h+1+g by omega)).symm
    rw [e]
    have b := abs_sub_le (psi h (Col (p+r))) (psi (h+1) (Col (n+s))) (psi h (Col p))
    have c := abs_sub_le (psi (h+1) (Col (n+s))) (psi (h+1) (Col n)) (psi h (Col p))
    rw [abs_sub_comm] at n3
    linarith [om_nonneg h]

/-- **Lemma 6 (two cuts), (6.3).** -/
theorem six_three {w g : ℕ} (h p q : ℕ) (d1 : p ≤ q+w) (d2 : q ≤ p+w) (hg : (w:ℝ) ≤ (4/3)^g) :
    |psi h (Col p)-psi h (Col q)| ≤ 5*∑ i ∈ Icc h (h+g), om i := by
  rcases le_total p q with c | c
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le c
    rw [abs_sub_comm]
    have : (r:ℝ) ≤ w := by exact_mod_cast (show r ≤ w by omega)
    exact six_three' g h p r (by linarith)
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le c
    have : (r:ℝ) ≤ w := by exact_mod_cast (show r ≤ w by omega)
    exact six_three' g h q r (by linarith)

/-- **(6.4)** -/
theorem six_four (ho : Tendsto om atTop (𝓝 0)) (p : ℕ) :
    Tendsto (fun h => |psi h (Col p)-mr h|) atTop (𝓝 0) := by
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt ((p+2:ℕ):ℝ) (by norm_num : (1:ℝ) < 4/3)
  refine squeeze_zero (fun _ => abs_nonneg _)
    (fun h => six_three (w := p+2) h p 2 (by omega) (by omega) hg.le) ?_
  have e (h : ℕ) : ∑ i ∈ Icc h (h+g), om i = ∑ i ∈ range (g+1), om (i+h) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    rw [show h+g+1-h = g+1 by omega]
    exact sum_congr rfl fun i _ => by rw [add_comm]
  simp only [e]
  have := (tendsto_finsetSum (range (g+1)) fun i _ => (tendsto_add_atTop_iff_nat i).2 ho).const_mul 5
  simpa only [sum_const_zero,mul_zero,add_comm] using this

/-- **(6.5)** -/
theorem six_five (h : ℕ) : |mr (h+1)-mr h| ≤ 2*om h := by
  have a := (om_ge h 2).2
  have b := (om_ge h 2).1
  have := abs_sub_le (mr (h+1)) (psi h (Col 3)) (mr h)
  change |mr (h+1)-psi h (Col 3)| ≤ _ at a
  change |psi h (Col 3)-mr h| ≤ _ at b
  linarith

lemma om_steps (ho : Tendsto om atTop (𝓝 0)) : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0) :=
  squeeze_zero (fun _ => abs_nonneg _) six_five (by simpa using ho.const_mul 2)

/-- With finitely many columns, or only finitely many columns considered, (6.4) is uniform. -/
lemma six_four_fin (ho : Tendsto om atTop (𝓝 0)) {G : Set Ray} (fin : G.Finite) {ε : ℝ} (he : 0 < ε) :
    ∃ H0, ∀ h ≥ H0, ∀ x, Col x ∈ G → |psi h (Col x)-mr h| ≤ ε := by
  have a : ∀ y ∈ G, ∀ᶠ h in atTop, (∃ x, Col x = y) → |psi h y-mr h| ≤ ε := by
    intro y _
    by_cases c : ∃ x, Col x = y
    · obtain ⟨x,rfl⟩ := c
      filter_upwards [(six_four ho x).eventually (gt_mem_nhds he)] with h hh _ using hh.le
    · exact .of_forall fun h g => absurd g c
  obtain ⟨H0,h0⟩ := eventually_atTop.1 ((eventually_all_finite fin).2 a)
  exact ⟨H0,fun h hh x hx => h0 h hh _ hx ⟨x,rfl⟩⟩

end Kol.Rm
