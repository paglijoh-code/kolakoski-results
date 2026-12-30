import XbBad

/-! exact-birth, Theorem 1. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool}

lemma Vd_finite (d : ℕ) (lo hi b : ℝ) (v : List Bool) : (Vd d lo hi b v).Finite :=
  (List.finite_length_le Bool ⌊hi⌋₊).subset fun _ h => Nat.le_floor h.2.2.2.2.1

/-- The set 𝒱_d of the note, for the type v of the column. Here α = gam/log 2, so that
2^((α-ε)d) = exp((gam-ε log 2)d). -/
noncomputable def Vn (ep : ℝ) (d : ℕ) (v : List Bool) : Set (List Bool) :=
  Vd d (Real.exp ((gam-ep*Real.log 2)*d)) (Real.exp ((gam+ep*Real.log 2)*d)) (ep*d) v

/-- The types with few words. -/
def Tn (ep : ℝ) (d : ℕ) : Set (List Bool) :=
  {v | ((Vn ep d v).ncard:ℝ) < Real.exp ((Real.log 3+gam-ep*Real.log 2)*d)}

/-- **Step 2.** Many far copies of a column with few words are unlikely. -/
theorem far_rare {l ep a : ℝ} (hl : 0 < l) (he : 0 < ep) (ha : 0 < a)
    (hc : l*(bal*Real.log 2) < ep*Real.log (3/2)) (hb : 0 ≤ bal) :
    Tendsto (fun d : ℕ => nu.real {x | kz (md l d) x ∈ Tn ep d ∧ ¬Win (md l d) (d-12) a x ∧
      ¬pr (md l d) (md l d+(d-12)) 12 (Ix (md l d+(d-12)) 12 x) (KK (md l d) (md l d+(d-12)+12) x) < a})
      atTop (𝓝 0) := by
  have := MX.prob nu_mem
  obtain ⟨N,hN⟩ := lemma_four
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l32 : Real.log (3/2) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have b0 : 0 ≤ l*(bal*Real.log 2) := by positivity
  set M := ep*Real.log (3/2)-l*(bal*Real.log 2) with hM
  have M0 : 0 < M := by rw [hM]; linarith
  have el : ep*Real.log (3/2) < ep*Real.log 2 := mul_lt_mul_of_pos_left l32 he
  have t0 : 0 < M/4 := by linarith
  have te : M/4 ≤ ep*Real.log 2 := by linarith
  have E1 := long_tile (l := l) t0
  have E2 := edges (l := l) (mul_pos he l2)
  have E3 := few_copies hl t0
  have E4 := exp_zero (r := -(M/2)) (by linarith) (16/(3*a))
  have E5 := exp_zero (r := l*(bal*Real.log 2)+M/4-ep*Real.log 2) (by linarith) (4*N/a)
  refine squeeze (fun _ => measureReal_nonneg) ?_ (by simpa using (((E1.add E2).add E3).add E4).add E5)
  filter_upwards [eventually_ge_atTop 12] with d hd
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 12+e-12 = e by omega,show 12+e-1 = 11+e by omega]
  set d := 12+e with hde
  set m := md l d with hm
  set K := Real.exp ((gam-bal*Real.log 2*l-M/4)*d) with hK
  have K0 : 0 < K := Real.exp_pos _
  have t1 : 0 < a*K/2 := by positivity
  have F4 := forced_partners m d (b := ep*d) (L := Real.exp ((gam+M/4)*d)) (Real.exp_nonneg _) t1
  have F5 := few_partners hN m d (Vn ep d) (fun v => Vd_finite _ _ _ _ v) (fun v V hV => hV.2.1)
    (B := Real.exp ((Real.log 3+gam-ep*Real.log 2)*d)) (Real.exp_nonneg _) t1
  have r4 : Real.exp ((gam+M/4)*d)*(8/3)*(2/3)^(ep*d)/(a*K/2) =
      16/(3*a)*Real.exp (-(M/2)*d) := by
    have q : ((2:ℝ)/3)^(ep*d) = Real.exp (-(ep*Real.log (3/2))*d) := by
      rw [Real.rpow_def_of_pos (by norm_num),show (2:ℝ)/3 = (3/2)⁻¹ by norm_num,Real.log_inv]
      congr 1; ring
    have s : Real.exp ((gam+M/4)*d)*Real.exp (-(ep*Real.log (3/2))*d) = Real.exp (-(M/2)*d)*K := by
      rw [hK,← Real.exp_add,← Real.exp_add]; congr 1; rw [hM]; ring
    rw [q,div_eq_iff t1.ne']
    calc _ = (8/3)*(Real.exp ((gam+M/4)*d)*Real.exp (-(ep*Real.log (3/2))*d)) := by ring
      _ = _ := by rw [s]; field_simp; ring
  have r5 : 2*N*Real.exp ((Real.log 3+gam-ep*Real.log 2)*d)/3^d/(a*K/2) =
      4*N/a*Real.exp ((l*(bal*Real.log 2)+M/4-ep*Real.log 2)*d) := by
    have q : (3:ℝ)^d = Real.exp (Real.log 3*d) := by
      rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    have s : Real.exp ((Real.log 3+gam-ep*Real.log 2)*d) =
        Real.exp ((l*(bal*Real.log 2)+M/4-ep*Real.log 2)*d)*K*3^d := by
      rw [q,hK,← Real.exp_add,← Real.exp_add]; congr 1; ring
    rw [s]; field_simp; ring
  rw [r4] at F4
  rw [r5] at F5
  rw [show -(M/2*(d:ℝ)) = -(M/2)*d by ring]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl F4) F5)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (add_le_add_left ((measureReal_union_le _ _).trans
      (add_le_add_left ((measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_union_le _ _) _)) _)) _))
  filter_upwards [ae_Xs nu_mem,W0_pos nu_mem (m+e+12)] with x hx p h
  obtain ⟨hT,hW,hp⟩ := h
  by_contra c
  have hy := Es.it_Xs' m hx
  have c5 := fun q => c (.inr q)
  have c4 := fun q => c (.inl (.inr q))
  have c3 := fun q => c (.inl (.inl (.inr q)))
  have c2 := fun q => c (.inl (.inl (.inl (.inr q))))
  have c1 := fun q => c (.inl (.inl (.inl (.inl q))))
  have c1 : ln d (DD^[m] x) ≤ Real.exp ((gam+M/4)*d) := not_lt.1 c1
  have c3 : K ≤ NN m (m+d) x := not_lt.1 c3
  have c21 : Real.exp ((gam-ep*Real.log 2)*d) ≤ (th (11+e) (DD^[m] x):ℝ) :=
    not_lt.1 fun q => c2 (.inl q)
  have c22 : Real.exp ((gam-ep*Real.log 2)*d) ≤ 1-(tl (11+e) (DD^[m] x):ℝ) :=
    not_lt.1 fun q => c2 (.inr q)
  have far := (not_Win hx p hW).resolve_left hp
  have le := far_count (b := ep*d) hx (c1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (show gam+M/4 ≤ gam+ep*Real.log 2 by linarith) (Nat.cast_nonneg _)))) c21 c22
  have le := far.trans (Nat.cast_le.2 le)
  push_cast at le
  have g1 : ¬a*K/2 ≤ (G1 (ep*d) (Kol.FG.ps m x) (kz d (DD^[m] x)) (-tl d (DD^[m] x)).toNat).card :=
    fun q => c4 ⟨by rw [← ln_eq d hy]; exact c1,q⟩
  have g2 : ¬a*K/2 ≤ (G2 (Vn ep d (kz m x)) ((kz m x).take 1) (kz d (DD^[m] x))
      (-tl d (DD^[m] x)).toNat).card := fun q => c5 ⟨hT,q⟩
  have k := mul_le_mul_of_nonneg_left c3 ha.le
  have k := k.trans le
  have g1 := not_le.1 g1
  have g2 := not_le.1 g2
  unfold Vn at g2
  linarith

/-! ### The increments of the mean logarithm of the length -/

lemma el_step : Tendsto (fun n : ℕ => Es.el (n+1)-Es.el n) atTop (𝓝 gam) := by
  have an : Antitone fun n : ℕ => Es.el (n+1)-Es.el n := antitone_nat_of_succ_le Es.increments
  have bd : BddBelow (range fun n : ℕ => Es.el (n+1)-Es.el n) :=
    ⟨gam,by rintro _ ⟨n,rfl⟩; exact Es.increment_ge n⟩
  have t := tendsto_atTop_ciInf an bd
  have c := t.cesaro
  have g : Tendsto (fun n : ℕ => (n:ℝ)⁻¹*∑ i ∈ Finset.range n, (Es.el (i+1)-Es.el i)) atTop (𝓝 gam) := by
    have := growth_mean.sub (tendsto_const_div_atTop_nhds_zero_nat (Es.el 0))
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [Finset.sum_range_sub]; change Es.el n/n-_ = _; ring
  rwa [tendsto_nhds_unique c g] at t

lemma el_twelve (e : ℕ) : Es.el (e+12)-Es.el e ≤ 12*(Es.el (e+1)-Es.el e) := by
  have an : Antitone fun n : ℕ => Es.el (n+1)-Es.el n := antitone_nat_of_succ_le Es.increments
  have s := Finset.sum_range_sub (fun i => Es.el (e+i)) 12
  have q := Finset.sum_le_card_nsmul (Finset.range 12) (fun i => Es.el (e+(i+1))-Es.el (e+i))
    (Es.el (e+1)-Es.el e) fun i _ => an (Nat.le_add_right e i)
  rw [s] at q
  simpa using q

/-! ### The conclusion -/

/-- The inequality of Step 4 at one depth. -/
lemma one_depth {m e : ℕ} (T : Set (List Bool)) {a η : ℝ} (ha : 0 ≤ a) (h0 : 0 < η) (h1 : η < 1) :
    nu.real {x | kz m x ∈ T}*(Real.log 2/50) ≤
      12*(Sr.An m/((e+1:ℕ):ℝ)+Sr.eps m)+12*(Es.el (e+1)-Es.el e-gam)-Real.log (1-η)+
      (nu.real {x | kz m x ∈ T ∧ ¬Win m e a x ∧
        ¬pr m (m+e) 12 (Ix (m+e) 12 x) (KK m (m+e+12) x) < a}+2^13*a)*(-Real.log η+13*Real.log 2) := by
  have := MX.prob nu_mem
  have g := gibbs_step m e T a h0 h1
  have b := last_levels m e 12
  have q := el_twelve e
  have u := Es.increment_ge e
  have v := gam_ge
  have w : nu.real {x | kz m x ∈ T ∧ ¬Win m e a x} ≤ nu.real {x | kz m x ∈ T ∧ ¬Win m e a x ∧
        ¬pr m (m+e) 12 (Ix (m+e) 12 x) (KK m (m+e+12) x) < a}+2^13*a := by
    refine le_trans (measureReal_mono (fun x h => ?_) (measure_ne_top _ _))
      ((measureReal_union_le _ _).trans (add_le_add_right (small_places m (m+e) 12 ha) _))
    by_cases c : pr m (m+e) 12 (Ix (m+e) 12 x) (KK m (m+e+12) x) < a
    · exact .inr c
    · exact .inl ⟨h.1,h.2,c⟩
  have L0 : 0 ≤ -Real.log η+13*Real.log 2 := by
    have := Real.log_neg h0 h1
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    linarith
  have w := mul_le_mul_of_nonneg_right w L0
  have p0 : 0 ≤ nu.real {x | kz m x ∈ T} := measureReal_nonneg
  have p1 : nu.real {x | kz m x ∈ T} ≤ 1 := measureReal_le_one
  have z : 0 ≤ -Real.log (1-η) := neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
  rw [show m+(e+12) = m+e+12 by ring] at b
  push_cast at b ⊢
  generalize nu.real {x | kz m x ∈ T} = p at *
  have c1 := mul_le_mul_of_nonneg_left v p0
  have c2 := mul_le_mul_of_nonneg_left q (show 0 ≤ 1-p by linarith)
  have c3 := mul_le_mul_of_nonneg_left p1 z
  have c4 := mul_nonneg p0 (show 0 ≤ Es.el (e+1)-Es.el e-gam by linarith)
  nlinarith

/-- **Theorem 1**, in natural logarithms: the probability of a shortage of words. -/
theorem shortage {l ep : ℝ} (hl : 0 < l) (he : 0 < ep)
    (hc : l*(bal*Real.log 2) < ep*Real.log (3/2)) (hb : 0 ≤ bal) :
    limsup (fun d : ℕ => nu.real {x | kz (md l d) x ∈ Tn ep d}) atTop ≤ 600*(1+l)*bal := by
  have := MX.prob nu_mem
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_of_forall_pos_le_add fun s hs => ?_
  set η := 1-Real.exp (-(s*Real.log 2/100)) with hη
  have h1 : η < 1 := by have := Real.exp_pos (-(s*Real.log 2/100)); linarith
  have h0 : 0 < η := by
    have : Real.exp (-(s*Real.log 2/100)) < 1 := (Real.exp_lt_exp.2 (by
      have := mul_pos hs l2; linarith)).trans_eq Real.exp_zero
    linarith
  have hlog : -Real.log (1-η) = s*Real.log 2/100 := by
    rw [hη,sub_sub_cancel,Real.log_exp,neg_neg]
  set L := -Real.log η+13*Real.log 2 with hL
  have L0 : 0 < L := by have := Real.log_neg h0 h1; linarith
  set a := s*Real.log 2/100/(2^13*L) with ha
  have a0 : 0 < a := by positivity
  have aL : 2^13*a*L = s*Real.log 2/100 := by rw [ha]; field_simp
  have R := far_rare hl he a0 hc hb
  have A : Tendsto (fun d : ℕ => Sr.An (md l d)/((d-12+1:ℕ):ℝ)) atTop (𝓝 (bal*Real.log 2*l)) := by
    have u : Tendsto (fun d : ℕ => ((d-12+1:ℕ):ℝ)/d) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (11:ℝ))
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 12] with d hd
      have : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      rw [show d-12+1 = d-11 by omega,Nat.cast_sub (by omega)]; field_simp; norm_num
    have := (scale hl proposition_six.2.2.2.2.2).div u one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 12] with d hd
    have : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    change Sr.An (md l d)/d/(((d-12+1:ℕ):ℝ)/d) = _
    field_simp
  have B : Tendsto (fun d : ℕ => Sr.eps (md l d)) atTop (𝓝 (bal*Real.log 2)) :=
    eps_tendsto.comp (md_top hl)
  have C : Tendsto (fun d : ℕ => Es.el (d-12+1)-Es.el (d-12)-gam) atTop (𝓝 0) := by
    have := (el_step.comp (tendsto_sub_atTop_nat 12)).sub_const gam
    simpa using this
  have lim := ((((A.add B).const_mul 12).add (C.const_mul 12)).sub_const (Real.log (1-η))).add
    ((R.add_const (2^13*a)).mul_const L)
  have lim := lim.mul_const (50/Real.log 2)
  have le (d : ℕ) : nu.real {x | kz (md l d) x ∈ Tn ep d} ≤ (12*(Sr.An (md l d)/((d-12+1:ℕ):ℝ)+
      Sr.eps (md l d))+12*(Es.el (d-12+1)-Es.el (d-12)-gam)-Real.log (1-η)+
      (nu.real {x | kz (md l d) x ∈ Tn ep d ∧ ¬Win (md l d) (d-12) a x ∧
        ¬pr (md l d) (md l d+(d-12)) 12 (Ix (md l d+(d-12)) 12 x)
          (KK (md l d) (md l d+(d-12)+12) x) < a}+2^13*a)*L)*(50/Real.log 2) := by
    have := mul_le_mul_of_nonneg_right (one_depth (m := md l d) (e := d-12) (Tn ep d) a0.le h0 h1)
      (show 0 ≤ 50/Real.log 2 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have k := limsup_le_limsup (f := atTop) (.of_forall le)
    (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => measureReal_nonneg) lim.isBoundedUnder_le
  rw [lim.limsup_eq] at k
  refine k.trans (le_of_eq ?_)
  rw [zero_add,aL,sub_eq_add_neg,hlog]; field_simp; ring

end Kol.Xb
#print axioms Kol.Xb.shortage
