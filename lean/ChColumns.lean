import ChFive
import FinColumns

/-! finitely-many-subsystems, Corollary 5(c): the growth of the number of parity columns. -/
namespace Kol.CH
open List Set TT TZ OM FG DZ Function Filter Topology
open Kol.ReturnGaps Kol.CX Kol.FS
set_option linter.concreteInstances false
variable (fin : Finite (Ms FC.Yh)) {Y : Ms FC.Yh} {p : ℕ}

/-- The rate of the cycle of Y is the same for every period. -/
lemma rate_eq (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p Y) :
    (free Y p : ℝ)/p*Real.log 2 = (fr (lang fin Y) 0 (turns fin) : ℝ)/turns fin*Real.log 2 := by
  obtain ⟨L,H⟩ := (turn_cyc (dc_base BY) Y p0 q).chain
  have H' : Chain (lang fin Y) p L := lang_turn fin p0 q ▸ H
  obtain ⟨M,G⟩ := lang_chain fin Y
  rw [← G.depth_rate.1,H'.depth_rate.1,lang_free fin p0 q]

/-- (5.10) -/
theorem records_rate [Fintype (Ms FC.Yh)] [Nonempty (Ms FC.Yh)] : ∃ A : Ms FC.Yh,
    (∀ Y, fr (lang fin Y) 0 (turns fin) ≤ fr (lang fin A) 0 (turns fin)) ∧
    Tendsto (fun k : ℕ => Real.log (layer RK k).card/k) atTop
      (𝓝 ((fr (lang fin A) 0 (turns fin) : ℝ)/turns fin*Real.log 2)) := by
  classical
  obtain ⟨A,-,mx⟩ := Finset.exists_max_image (Finset.univ : Finset (Ms FC.Yh))
    (fun Y => fr (lang fin Y) 0 (turns fin)) Finset.univ_nonempty
  have mx (Y : Ms FC.Yh) := mx Y (Finset.mem_univ _)
  refine ⟨A,mx,?_⟩
  obtain ⟨L,F⟩ := the_family fin
  obtain ⟨J,C,hC⟩ := F.layers
  set N := turns fin with hN
  set M := fr (lang fin A) 0 N
  set m := Fintype.card (Ms FC.Yh)
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (turns_pos fin)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos (k : ℕ) : 0 < (layer RK k).card := by
    obtain ⟨z,hz,l⟩ := RK_all k
    exact Finset.card_pos.2 ⟨z,mem_layer.2 ⟨l,hz⟩⟩
  have up (k : ℕ) : (layer RK (k+J)).card ≤ C*m*2^M*2^(M*(k/N)) := by
    refine (hC k).trans ?_
    rw [mul_assoc,mul_assoc,← pow_add]
    refine Nat.mul_le_mul_left _ ?_
    refine (Finset.sum_le_card_nsmul _ _ (2^(M+M*(k/N))) fun Y _ => ?_).trans
      (by rw [Finset.card_univ,smul_eq_mul])
    refine Nat.pow_le_pow_right (by norm_num) (((F.ch Y).toChain.free_count 0 k).2.trans ?_)
    have := Nat.mul_le_mul_right (k/N) (mx Y)
    have := mx Y
    change fr (lang fin Y) 0 N*(k/N)+fr (lang fin Y) 0 N ≤ _
    omega
  have C0 : 0 < C*m*2^M := by
    by_contra q
    have := (pos (0+J)).trans_le (up 0)
    rw [Nat.eq_zero_of_not_pos q,zero_mul] at this
    exact lt_irrefl _ this
  set c := Real.log ((C*m*2^M : ℕ) : ℝ)
  set h := (M : ℝ)/N*Real.log 2
  have lim : Tendsto (fun k : ℕ => (c+h*k)/((J : ℝ)+1*k)) atTop (𝓝 h) := by
    have := tendsto_add_mul_div_add_mul_atTop_nhds c (J : ℝ) h one_ne_zero
    rwa [div_one] at this
  obtain ⟨L',G⟩ := lang_chain fin A
  have low := (tendsto_add_atTop_iff_nat J).2 G.depth_rate.2
  rw [← tendsto_add_atTop_iff_nat J]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low lim (fun k => ?_) fun k => ?_
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos (layer (Rs (lang fin A)) (k+J)).card with z | z
    · change Real.log ((layer (Rs (lang fin A)) (k+J)).card : ℝ) ≤ _
      rw [z,Nat.cast_zero,Real.log_zero]
      exact Real.log_natCast_nonneg _
    · refine Real.log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_))
      obtain ⟨a,_,b⟩ := mem_layer.1 hw
      exact mem_layer.2 ⟨a,lang_occ fin b⟩
  · have a : Real.log ((layer RK (k+J)).card : ℝ) ≤ c+h*k := by
      have a := Real.log_le_log (Nat.cast_pos.2 (pos (k+J))) (Nat.cast_le (α := ℝ).2 (up k))
      rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.2 C0.ne') (by positivity)] at a
      refine a.trans (add_le_add le_rfl ?_)
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
      have b : ((k/N : ℕ) : ℝ) ≤ k/N := Nat.cast_div_le
      have d : (0 : ℝ) ≤ M*Real.log 2 := by positivity
      calc _ = M*Real.log 2*((k/N : ℕ) : ℝ) := by ring
        _ ≤ M*Real.log 2*(k/N) := mul_le_mul_of_nonneg_left b d
        _ = _ := by simp only [h]; ring
    rw [show (J : ℝ)+1*k = ((k+J : ℕ) : ℝ) by push_cast; ring]
    exact div_le_div_of_nonneg_right a (Nat.cast_nonneg _)

/-- Corollary 5(c), with the count of records of (5.10). -/
theorem five_c (hf : Finite (Ms FC.Yh)) : ∃ (A : Ms FC.Yh) (p : ℕ), 0 < p ∧
    IsPeriodicPt (der (dc_base BY)) p A ∧
    (∀ (Y : Ms FC.Yh) (q : ℕ), 0 < q → IsPeriodicPt (der (dc_base BY)) q Y →
      (free Y q : ℝ)/q ≤ (free A p : ℝ)/p) ∧
    Tendsto (fun k : ℕ => Real.log (layer RK k).card/k) atTop (𝓝 (Real.log 2*(free A p/p))) ∧
    Tendsto (fun k : ℕ => Real.log (kap k)/k) atTop (𝓝 (Real.log 2*(free A p/p))) := by
  have := Fintype.ofFinite (Ms FC.Yh)
  have ne : Nonempty (Ms FC.Yh) := by
    obtain ⟨B,b1,b2⟩ := exists_minSub (BY.ne) isClosed_Yh Yh_inv
    exact ⟨⟨B,b1,b2⟩⟩
  obtain ⟨A,mx,T⟩ := records_rate hf
  obtain ⟨p,p0,q⟩ := period hf A
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have N0 : (0 : ℝ) < turns hf := Nat.cast_pos.2 (turns_pos hf)
  rw [← rate_eq hf p0 q,mul_comm] at T
  refine ⟨A,p,p0,q,fun Y r r0 s => ?_,T,?_⟩
  · have a := rate_eq hf r0 s
    have b := rate_eq hf p0 q
    refine le_of_mul_le_mul_right ?_ l2
    rw [a,b]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.2 (mx Y)) N0.le) l2.le
  have up : Tendsto (fun k : ℕ => Real.log 3/k+Real.log (layer RK k).card/k) atTop
      (𝓝 (Real.log 2*(free A p/p))) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3)).add T
    rwa [zero_add] at this
  have pos (k : ℕ) : 0 < (layer RK k).card := by
    obtain ⟨z,hz,l⟩ := RK_all k
    exact Finset.card_pos.2 ⟨z,mem_layer.2 ⟨l,hz⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le T up (fun k => ?_) fun k => ?_
  · exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.2 (pos k))
      (Nat.cast_le.2 (lemma_five_one k).1)) (Nat.cast_nonneg _)
  · change _ ≤ Real.log 3/(k : ℝ)+Real.log ((layer RK k).card : ℝ)/k
    rw [← add_div,← Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 (pos k).ne')]
    have b := (lemma_five_one k).2
    have c := pos k
    refine div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.2 (c.trans_le
      (lemma_five_one k).1)) ?_) (Nat.cast_nonneg _)
    exact_mod_cast (show kap k ≤ 3*(layer RK k).card by omega)

end Kol.CH
#print axioms Kol.CH.records_rate
#print axioms Kol.CH.five_c
