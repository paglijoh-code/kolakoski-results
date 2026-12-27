import FinUni
import LlHand

/-! limit-laws (1.3): mean letters of laws on X_K, and the
share of run starts in an invariant set. -/
namespace Kol.Ll
open List Set MeasureTheory Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.FS (DC Band dc_base mean_count law_MX)
open Kol.OM (Yh_sub_Xs)

variable {W : Set (ℤ → Bool)} {μ : Measure (ℤ → Bool)} {α β C bm bp : ℝ} {G : Set (ℤ → Bool)}

/-- Every law on W has a mean letter in [bm,bp]. -/
def MB (W : Set (ℤ → Bool)) (bm bp : ℝ) : Prop := ∀ μ ∈ Law W, bm ≤ mb μ ∧ mb μ ≤ bp

lemma small_of_mul {x y C : ℝ} (h : ∀ n : ℕ, n*x ≤ n*y+C) : x ≤ y := by
  by_contra! c
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(x-y))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [h n]

/-- The mean letter of a law on X_K is in the band of the factors of K. -/
theorem law_band (h : Band α β C) : MB FC.Yh α β := by
  intro μ hμ
  have M := law_MX Yh_sub_Xs hμ
  have := hμ.1
  have ae : ∀ᵐ x ∂μ, x ∈ FC.Yh := by rw [ae_iff]; exact hμ.2.2
  have pt (n : ℕ) (x) (hx : x ∈ FC.Yh) : n*(α-1)-C ≤ ((wd x 0 n).count true : ℝ) ∧
      ((wd x 0 n).count true : ℝ) ≤ n*(β-1)+C := by
    obtain ⟨p,e⟩ := hx 0 n
    have b := h p (p+n) (Nat.le_add_right _ _)
    have c : P (p+n) = P p+(n+(seg p (p+n)).count true) := by
      have a := congrArg List.length (E_seg (Nat.le_add_right p n))
      rw [length_E,length_seg,valsum_eq,length_seg] at a
      have := P_mono (Nat.le_add_right p n)
      omega
    rw [e]
    have c' : (P (p+n) : ℝ) = P p+(n+(seg p (p+n)).count true) := by exact_mod_cast c
    push_cast at b
    constructor <;> linarith [b.1,b.2]
  have up (n : ℕ) : n*μ.real TwA ≤ n*(β-1)+C := by
    obtain ⟨i,e⟩ := mean_count M n
    have := integral_mono_ae i (integrable_const (n*(β-1)+C)) (ae.mono fun x hx => (pt n x hx).2)
    simpa [e] using this
  have lo (n : ℕ) : n*(α-1) ≤ n*μ.real TwA+C := by
    obtain ⟨i,e⟩ := mean_count M n
    have := integral_mono_ae (integrable_const (n*(α-1)-C)) i (ae.mono fun x hx => (pt n x hx).1)
    simp only [integral_const,probReal_univ,one_smul,e] at this
    linarith
  have a := small_of_mul up
  have b := small_of_mul lo
  change α ≤ 1+μ.real TwA ∧ 1+μ.real TwA ≤ β
  constructor <;> linarith

theorem mb_hand : MB FC.Yh (13/9) (14/9) := law_band band_hand

/-- The derivative of a law on W is a law on W. -/
lemma palm_law (h : DC W) (hμ : μ ∈ Law W) : Palm μ ∈ Law W := by
  have M := law_MX h.sub hμ
  have p := MX.palm_mem M
  refine ⟨p.1,p.2.1,?_⟩
  rw [Palm_apply μ h.closed.measurableSet.compl]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := Wᶜ) (fun x hx hw => ?_) hμ.2.2)
  have := h.der x hw
  rw [DD_of_isRS (mem_Bs_iff.1 hx.1)] at this
  exact hx.2 this

/-- **(1.3).** -/
theorem share (h : DC W) (hb : MB W bm bp) (b0 : 0 < bm) (hμ : μ ∈ Law W) (hG : FG.Inv G) :
    μ.real G/bp ≤ μ.real (Bs ∩ G) ∧ μ.real (Bs ∩ G) ≤ μ.real G/bm := by
  have M := law_MX h.sub hμ
  have := hμ.1
  by_cases z : μ G = 0
  · have : μ (Bs ∩ G) = 0 := measure_mono_null inter_subset_right z
    simp [Measure.real,z,this]
  have q := cnd_mem M hG z
  have r : cnd μ G ∈ Law W := ⟨q.1,q.2.1,cnd_ac G hμ.2.2⟩
  have e := Bs_real q
  have s := hb _ (palm_law h r)
  have g0 : 0 < μ.real G := ENNReal.toReal_pos z (measure_ne_top _ _)
  have t : (cnd μ G).real Bs = (μ.real G)⁻¹*μ.real (Bs ∩ G) := by
    simp only [Measure.real]
    rw [cnd_apply hG.meas,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [t] at e
  have v : μ.real (Bs ∩ G) = μ.real G/mb (Palm (cnd μ G)) := by
    rw [div_eq_mul_inv,← e,mul_inv_cancel_left₀ g0.ne']
  rw [v]
  have p : 0 < mb (Palm (cnd μ G)) := by linarith [s.1]
  exact ⟨div_le_div_of_nonneg_left g0.le p s.2,div_le_div_of_nonneg_left g0.le b0 s.1⟩

end Kol.Ll
#print axioms Kol.Ll.mb_hand
#print axioms Kol.Ll.share
