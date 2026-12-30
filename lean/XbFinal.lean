import XbMain

/-! exact-birth: Theorem 1 as printed, and the smaller statements of the note. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool}

/-- The growth constant α, to the base 2. -/
noncomputable def al : ℝ := gam/Real.log 2

/-- The constant α is the limit in probability of (1/n) log₂ L_n. -/
theorem al_growth {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => nu.real {x | s ≤ |Real.logb 2 (ln n x)/n-al|}) atTop (𝓝 0) := by
  refine in_prob (fun n => ((measurable_ln n).log.div_const _).div_const _) ?_ hs
  filter_upwards [growth] with x h
  refine (h.div_const (Real.log 2)).congr fun n => ?_
  ring

/-- The constant α is the limit of the means of (1/n) log₂ L_n. -/
theorem al_mean : Tendsto (fun n : ℕ => (∫ x, Real.logb 2 (ln n x) ∂nu)/n) atTop (𝓝 al) := by
  refine (growth_mean.div_const (Real.log 2)).congr fun n => ?_
  change _ = (∫ x, Real.log (ln n x)/Real.log 2 ∂nu)/n
  rw [integral_div]; ring

theorem al_ge : Real.logb 2 (3/2) ≤ al :=
  div_le_div_of_nonneg_right gam_ge (Real.log_nonneg (by norm_num))

/-- The set 𝒱_d of the note for the column of type v: (i) V begins with the first letter c of v and
Vc is born at height d; (ii) V fixes the other letters of v; (iii) the length of V is between
2^((α-ε)d) and 2^((α+ε)d); (iv) at most εd of the letters are forced for V. -/
def Vset (ep : ℝ) (d : ℕ) (v : List Bool) : Set (List Bool) :=
  {V | (V.head? = v.head? ∧ Born d (V++v.take 1)) ∧ Fx V v.tail ∧
    ((2:ℝ)^((al-ep)*d) ≤ V.length ∧ (V.length:ℝ) ≤ (2:ℝ)^((al+ep)*d)) ∧
    (fc (Fx V) v.tail:ℝ) ≤ ep*d}

lemma two_exp {c g : ℝ} (h : c*Real.log 2 = g) (d : ℕ) : (2:ℝ)^(c*d) = Real.exp (g*d) := by
  rw [Real.rpow_def_of_pos (by norm_num),← h]; congr 1; ring

lemma al_mul : al*Real.log 2 = gam := div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'

lemma Vset_eq (ep : ℝ) (d : ℕ) (v : List Bool) : Vset ep d v = Vn ep d v := by
  ext V
  unfold Vset Vn Vd
  rw [two_exp (g := gam-ep*Real.log 2) (by rw [sub_mul,al_mul]),
    two_exp (g := gam+ep*Real.log 2) (by rw [add_mul,al_mul])]
  constructor
  · rintro ⟨⟨a,b⟩,c,⟨e,f⟩,g⟩; exact ⟨a,b,c,e,f,g⟩
  · rintro ⟨a,b,c,e,f,g⟩; exact ⟨⟨a,b⟩,c,⟨e,f⟩,g⟩

theorem Vset_finite (ep : ℝ) (d : ℕ) (v : List Bool) : (Vset ep d v).Finite := by
  rw [Vset_eq]; exact Vd_finite _ _ _ _ _

/-- The event that the column of ⌊λd⌋ letters has fewer than 2^((log₂ 3+α-ε)d) words. -/
def Few (l ep : ℝ) (d : ℕ) : Set (ℤ → Bool) :=
  {x | ((Vset ep d (kz ⌊l*d⌋₊ x)).ncard:ℝ) < (2:ℝ)^((Real.logb 2 3+al-ep)*d)}

lemma Few_eq (l ep : ℝ) (d : ℕ) : Few l ep d = {x | kz (md l d) x ∈ Tn ep d} := by
  ext x
  have e := two_exp (c := Real.logb 2 3+al-ep) (g := Real.log 3+gam-ep*Real.log 2) (by
    rw [sub_mul,add_mul,al_mul,Real.logb,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']) d
  have q := Vset_eq ep d (kz ⌊l*d⌋₊ x)
  constructor
  · intro h
    have h : ((Vset ep d (kz ⌊l*d⌋₊ x)).ncard:ℝ) < (2:ℝ)^((Real.logb 2 3+al-ep)*d) := h
    rw [q,e] at h; exact h
  · intro h
    have h : ((Vn ep d (kz ⌊l*d⌋₊ x)).ncard:ℝ) < Real.exp ((Real.log 3+gam-ep*Real.log 2)*d) := h
    rw [← q,← e] at h; exact h

/-- **Theorem 1.** A shortage of words gives balanced components. -/
theorem theorem_one {l ep : ℝ} (hl : 0 < l) (he : 0 < ep) :
    min (ep*Real.logb 2 (3/2)/l) (limsup (fun d : ℕ => nu.real (Few l ep d)) atTop/(600*(1+l))) ≤ bal := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h : ep*Real.logb 2 (3/2)/l ≤ bal
  · exact (min_le_left _ _).trans h
  refine (min_le_right _ _).trans ?_
  have h := (lt_div_iff₀ hl).1 (not_le.1 h)
  have h := mul_lt_mul_of_pos_right h l2
  have e : ep*Real.logb 2 (3/2)*Real.log 2 = ep*Real.log (3/2) := by
    rw [mul_assoc,Real.logb,div_mul_cancel₀ _ l2.ne']
  rw [e] at h
  have s := shortage hl he (by linarith) Dk.bal_nonneg
  rw [div_le_iff₀ (by positivity)]
  simp only [Few_eq]
  linarith

/-- **Theorem 1, the case 𝔟 = 0**: the probability of enough words tends to 1. -/
theorem theorem_one_zero (h : bal = 0) {l ep : ℝ} (hl : 0 < l) (he : 0 < ep) :
    Tendsto (fun d : ℕ => nu.real {x | (2:ℝ)^((Real.logb 2 3+al-ep)*d) ≤
      (Vset ep d (kz ⌊l*d⌋₊ x)).ncard}) atTop (𝓝 1) := by
  have := MX.prob nu_mem
  have s := shortage hl he (by
    rw [h,zero_mul,mul_zero]; exact mul_pos he (Real.log_pos (by norm_num))) Dk.bal_nonneg
  rw [h,mul_zero] at s
  have bd : IsBoundedUnder (· ≤ ·) atTop (fun d : ℕ => nu.real {x | kz (md l d) x ∈ Tn ep d}) :=
    isBoundedUnder_of ⟨1,fun _ => measureReal_le_one⟩
  have bd' : IsBoundedUnder (· ≥ ·) atTop (fun d : ℕ => nu.real {x | kz (md l d) x ∈ Tn ep d}) :=
    isBoundedUnder_of ⟨0,fun _ => measureReal_nonneg⟩
  have t := tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le bd.isCoboundedUnder_ge (.of_forall fun _ => measureReal_nonneg)) s bd bd'
  have t := t.const_sub 1
  rw [sub_zero] at t
  refine t.congr fun d => ?_
  rw [← Few_eq,← probReal_compl_eq_one_sub (by
    rw [Few_eq]; exact (fm_kz (md l d)).set (Tn ep d))]
  congr 1; ext x
  exact not_lt (a := ((Vset ep d (kz ⌊l*d⌋₊ x)).ncard:ℝ)) (b := (2:ℝ)^((Real.logb 2 3+al-ep)*d))

/-- **How many is this?** At most 2·3^d·2^((α+ε)d) words satisfy (i) and (iii). -/
theorem how_many (ep : ℝ) (d : ℕ) (c : Bool) :
    {V : List Bool | V.head? = some c ∧ Born d (V++[c]) ∧ (2:ℝ)^((al-ep)*d) ≤ V.length ∧
      (V.length:ℝ) ≤ (2:ℝ)^((al+ep)*d)}.ncard ≤ 2*3^d*(2:ℝ)^((al+ep)*d) := by
  classical
  set M := (2:ℝ)^((al+ep)*d) with hM
  have M0 : 0 ≤ M := by positivity
  let F := (KS d).sigma fun v => (Finset.range (Lty v)) ×ˢ (Finset.Icc 1 ⌊M⌋₊)
  let f : (Σ _ : List Bool, ℕ × ℕ) → List Bool := fun p => ((Wty p.1).drop p.2.1).take p.2.2
  have sub : {V : List Bool | V.head? = some c ∧ Born d (V++[c]) ∧ (2:ℝ)^((al-ep)*d) ≤ V.length ∧
      (V.length:ℝ) ≤ M} ⊆ (F.image f : Finset (List Bool)) := by
    rintro V ⟨h1,h2,-,h4⟩
    obtain ⟨v,hv,a,b,e⟩ := h2.1
    have n : 1 ≤ V.length := by
      rcases V with _ | ⟨q,V⟩
      · simp at h1
      · simp
    have len : Lty v = a.length+(V.length+1)+b.length := by
      change (Wty v).length = _; rw [← e]; simp; omega
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨v,a.length,V.length⟩,?_,?_⟩)
    · exact Finset.mem_sigma.2 ⟨hv,Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp only; omega),
        Finset.mem_Icc.2 ⟨n,Nat.le_floor h4⟩⟩⟩
    · change ((Wty v).drop a.length).take V.length = V
      rw [← e]; simp
  have c1 := (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans
    ((Set.ncard_coe_finset _).trans_le Finset.card_image_le)
  have c2 : (F.card:ℝ) = 2*3^d*⌊M⌋₊ := by
    rw [Finset.card_sigma]
    simp only [Finset.card_product,Finset.card_range,Nat.card_Icc,Nat.add_sub_cancel]
    push_cast
    rw [← Finset.sum_mul]
    have := sum_L d
    rw [this]
  refine (Nat.cast_le.2 c1).trans (c2.trans_le ?_)
  gcongr
  exact Nat.floor_le M0

/-! ### Lemma 1(a): the digits -/

/-- **Lemma 1(a)**, second part: the k digits above the m-cell are uniform and independent, and
independent of its type. -/
theorem digits (m k : ℕ) (v : List Bool) (z : Fin k → Fin 3) :
    nu.real {x | kz m x = v ∧ ∀ i : Fin k, dig (DD^[m+i] x) = z i} = nu.real {x | kz m x = v}*(1/3)^k := by
  have := MX.prob nu_mem
  have m0 := measurableSet_addr k z
  have a := indep m {v} m0 (by ext x; change addr k (cpl x) = z ↔ addr k x = z; rw [addr_cpl])
  have b : nu.real {x | addr k x = z} = (1/3)^k := by
    have s := split_letter {x | addr k x = z}
    have q (b : Bool) : nu.real ({x | addr k x = z} ∩ at0 b) = 1/(2*3^k) := by
      rw [← cell_mass k b z]; congr 1; ext x; exact and_comm
    rw [q,q] at s
    rw [s,one_div_pow]; field_simp; norm_num
  rw [b] at a
  refine Eq.trans ?_ a
  congr 1; ext x
  refine and_congr Iff.rfl ?_
  change _ ↔ addr k (DD^[m] x) = z
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  change _ ↔ dig (DD^[i] (DD^[m] x)) = z i
  rw [← Function.iterate_add_apply,Nat.add_comm (i:ℕ) m]

/-! ### Lemma 2(c) and the remark: limits -/

/-- X(m,d), in bits. -/
noncomputable def Xd (m d : ℕ) : ℝ := (BB m (m+d)-BB m (m+(d-1)))/Real.log 2

/-- G_l, in bits: the mean increment of log₂ L. -/
noncomputable def Gl (l : ℕ) : ℝ := (Es.el l-Es.el (l-1))/Real.log 2

/-- **Lemma 5(a)**, first part: G_l decreases. -/
theorem Gl_anti {l : ℕ} (h : 1 ≤ l) : Gl (l+1) ≤ Gl l := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact div_le_div_of_nonneg_right (Es.increments n) (Real.log_nonneg (by norm_num))

/-- **Lemma 5(a)**, first part: G_l tends to α. -/
theorem Gl_lim : Tendsto Gl atTop (𝓝 al) := by
  refine ((el_step.comp (tendsto_sub_atTop_nat 1)).div_const (Real.log 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  change (Es.el (l-1+1)-Es.el (l-1))/_ = _
  rw [Nat.sub_add_cancel hl]; rfl

lemma Xb_ge {m d : ℕ} (h : 1 ≤ d) :
    al-(Sr.An m/d+Sr.eps m)/Real.log 2 ≤ Xd m d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  have := div_le_div_of_nonneg_right (X_ge m n) (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  refine le_trans (le_of_eq ?_) this
  unfold al; ring

lemma err_lim {m d : ℕ → ℕ} {l : ℝ} (hm : Tendsto m atTop atTop)
    (h : Tendsto (fun i => (m i:ℝ)/d i) atTop (𝓝 l)) :
    Tendsto (fun i => (Sr.An (m i)/d i+Sr.eps (m i))/Real.log 2) atTop (𝓝 ((1+l)*bal)) := by
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have a := (((proposition_six.2.2.2.2.2.comp hm).mul h).add (eps_tendsto.comp hm)).div_const (Real.log 2)
  have e : (bal*Real.log 2*l+bal*Real.log 2)/Real.log 2 = (1+l)*bal := by field_simp; ring
  rw [e] at a
  refine a.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1] with i hi
  have : (m i:ℝ) ≠ 0 := by exact_mod_cast (by omega : m i ≠ 0)
  change (Sr.An (m i)/m i*((m i:ℝ)/d i)+Sr.eps (m i))/Real.log 2 = _
  congr 2; field_simp

/-- **Lemma 2(c)**, the limit: if m → ∞, d ≥ 1 and m/d → λ, then liminf X(m,d) ≥ α-(1+λ)𝔟, in the
form with an arbitrary s > 0. -/
theorem two_c_lim {m d : ℕ → ℕ} {l : ℝ} (hm : Tendsto m atTop atTop) (hd : ∀ i, 1 ≤ d i)
    (h : Tendsto (fun i => (m i:ℝ)/d i) atTop (𝓝 l)) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ i in atTop, al-(1+l)*bal-s ≤ Xd (m i) (d i) := by
  filter_upwards [(err_lim hm h).eventually_lt_const (show (1+l)*bal < (1+l)*bal+s by linarith)] with i hi
  linarith [Xb_ge (m := m i) (hd i)]

/-- **Remark (one height)**: for H = ⌈Rm⌉ the information of the type T_m on the child of the
H-cell is at most R𝔟/(R-1), up to s, for all large m. -/
theorem one_height {R : ℝ} (hR : 1 < R) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ m : ℕ in atTop, Gl ⌈R*m⌉₊-Xd m (⌈R*m⌉₊-m) ≤ R*bal/(R-1)+s := by
  have R1 : R-1 ≠ 0 := (sub_pos.2 hR).ne'
  have c : Tendsto (fun m : ℕ => (⌈R*m⌉₊:ℝ)/m) atTop (𝓝 R) :=
    (tendsto_nat_ceil_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have ge (m : ℕ) : m ≤ ⌈R*m⌉₊ := by
    have : (m:ℝ) ≤ ⌈R*m⌉₊ := (by nlinarith [Nat.cast_nonneg (α := ℝ) m] : (m:ℝ) ≤ R*m).trans (Nat.le_ceil _)
    exact_mod_cast this
  have h : Tendsto (fun m : ℕ => (m:ℝ)/((⌈R*m⌉₊-m:ℕ):ℝ)) atTop (𝓝 (1/(R-1))) := by
    have := (c.sub_const 1).inv₀ R1
    rw [one_div]
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [Nat.cast_sub (ge m),div_sub_one this,inv_div]
  have g := Gl_lim.comp (tendsto_atTop_mono ge tendsto_id)
  have e := err_lim tendsto_id h
  have t := (g.sub_const al).add e
  have k : al-al+(1+1/(R-1))*bal = R*bal/(R-1) := by field_simp; ring
  rw [k] at t
  filter_upwards [t.eventually_lt_const (show R*bal/(R-1) < R*bal/(R-1)+s by linarith),
    eventually_ge_atTop 1,c.eventually_const_lt hR] with m a b q
  have b0 : (0:ℝ) < m := by exact_mod_cast b
  have q : m < ⌈R*m⌉₊ := by
    have := (one_lt_div b0).1 q
    exact_mod_cast this
  have x := Xb_ge (m := m) (d := ⌈R*m⌉₊-m) (by omega)
  change Gl ⌈R*m⌉₊-al+(Sr.An m/((⌈R*m⌉₊-m:ℕ):ℝ)+Sr.eps m)/Real.log 2 < _ at a
  linarith

end Kol.Xb
#print axioms Kol.Xb.theorem_one
#print axioms Kol.Xb.theorem_one_zero
#print axioms Kol.Xb.how_many
#print axioms Kol.Xb.digits
#print axioms Kol.Xb.one_height
