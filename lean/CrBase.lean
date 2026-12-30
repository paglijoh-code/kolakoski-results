import DkPress
import KolakoskiCore.DZDensity

/-! critical-order: averages over fair phases, for expansions and for padded expansions. -/
namespace Kol.Cr
open Kol.CX Kol.Dk MeasureTheory Filter Topology
open Kol.DZ (Wt)
open Kol.DZ.Ray (R Fil DepN flp fm Agr)
variable {S : Bool → List Bool → List Bool} {F G : List Bool → ℝ} {t w : List Bool} {k n : ℕ} {v : R}

/-- The mean of F over the 2ⁿ words that arise from w by n steps with free letters. -/
noncomputable def Ew (S : Bool → List Bool → List Bool) : ℕ → (List Bool → ℝ) → List Bool → ℝ
  | 0,F,w => F w
  | n+1,F,w => (Ew S n F (S true w)+Ew S n F (S false w))/2

lemma Ew_mono (h : ∀ w, F w ≤ G w) : ∀ (n : ℕ) (w : List Bool), Ew S n F w ≤ Ew S n G w
  | 0,w => h w
  | n+1,w => by
    have a := Ew_mono h n (S true w)
    have b := Ew_mono h n (S false w)
    rw [Ew,Ew]; linarith

lemma Ew_add : ∀ (n : ℕ) (w : List Bool), Ew S n (fun w => F w+G w) w = Ew S n F w+Ew S n G w
  | 0,_ => rfl
  | n+1,w => by rw [Ew,Ew,Ew,Ew_add n,Ew_add n]; ring

lemma Ew_mul (c : ℝ) : ∀ (n : ℕ) (w : List Bool), Ew S n (fun w => c*F w) w = c*Ew S n F w
  | 0,_ => rfl
  | n+1,w => by rw [Ew,Ew,Ew_mul c n,Ew_mul c n]; ring

lemma Ew_const (c : ℝ) : ∀ (n : ℕ) (w : List Bool), Ew S n (fun _ => c) w = c
  | 0,_ => rfl
  | n+1,w => by rw [Ew,Ew_const c n,Ew_const c n]; ring

lemma Ew_nonneg (h : ∀ w, 0 ≤ F w) (n : ℕ) (w : List Bool) : 0 ≤ Ew S n F w := by
  simpa [Ew_const] using Ew_mono (S := S) h n w

lemma Ew_snoc : ∀ (n : ℕ) (w : List Bool),
    Ew S (n+1) F w = Ew S n (fun u => (F (S true u)+F (S false u))/2) w
  | 0,_ => rfl
  | n+1,w => by rw [Ew,Ew_snoc n,Ew_snoc n]; rfl

lemma Ew_step : ∀ (n k : ℕ) (w : List Bool), Ew S (n+k) F w = Ew S n (fun u => Ew S k F u) w
  | 0,k,w => by rw [zero_add]; rfl
  | n+1,k,w => by rw [Nat.add_right_comm,Ew,Ew_step n,Ew_step n]; rfl

/-- The chain that uses the letters v₀, v₁, … in turn. -/
def ch (S : Bool → List Bool → List Bool) (t : List Bool) (v : R) : ℕ → List Bool
  | 0 => t
  | n+1 => S (v n) (ch S t v n)

lemma ch_dep (n : ℕ) : DepN n fun v => ch S t v n := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro v w h
    change S _ (ch S t v n) = S _ (ch S t w n)
    rw [h n n.lt_succ_self,show ch S t v n = ch S t w n from ih _ _ (h.mono n.le_succ)]

lemma dep_F (F : List Bool → ℝ) (n : ℕ) : DepN n fun v => F (ch S t v n) :=
  fun v w h => congrArg F (ch_dep n v w h)

lemma flp_ch (v : R) (n : ℕ) : ch S t (flp n v) (n+1) = S (!v n) (ch S t v n) := by
  change S _ (ch S t (flp n v) n) = _
  rw [DZ.Ray.flp_self,show ch S t (flp n v) n = ch S t v n from ch_dep n _ _ (DZ.Ray.flp_agr n v)]

lemma pair_ch (F : List Bool → ℝ) (v : R) (n : ℕ) : F (ch S t v (n+1))+F (ch S t (flp n v) (n+1)) =
    F (S true (ch S t v n))+F (S false (ch S t v n)) := by
  rw [flp_ch,ch]
  cases v n
  · rw [Bool.not_false,add_comm]
  · rfl

/-- One step, on an event decided by the earlier letters. -/
lemma set_step (F : List Bool → ℝ) (n : ℕ) {A : Set R} (hA : MeasurableSet[Fil n] A) :
    ∫ v in A, F (ch S t v (n+1)) ∂fm =
      ∫ v in A, (F (S true (ch S t v n))+F (S false (ch S t v n)))/2 ∂fm := by
  have h := DZ.Ray.setIntegral_flp hA (dep_F (S := S) (t := t) F (n+1)).integrable
  simp only [pair_ch] at h
  rw [integral_div]; linarith

/-- [Change of law] The mean over the letters is the mean over the words. -/
theorem int_ch : ∀ (n : ℕ) (F : List Bool → ℝ), ∫ v, F (ch S t v n) ∂fm = Ew S n F t
  | 0,F => by simp [ch,Ew]
  | n+1,F => by
    rw [Ew_snoc,← int_ch n,← setIntegral_univ,set_step F n MeasurableSet.univ,setIntegral_univ]

lemma ch_E (v : R) : ∀ n, ch E [true] v n = Wt v n
  | 0 => rfl
  | n+1 => by rw [ch,ch_E v n]; rfl

lemma Sw_Ew (t : List Bool) : ∀ (n : ℕ) (F : List Bool → ℝ),
    Sw n (fun p => F (Jt t p)) = 2^n*Ew Pd n F t
  | 0,F => by simp [Sw,Jt,Ew]
  | n+1,F => by
    rw [Ew_snoc,Sw,Fintype.sum_bool]
    simp only [Jt]
    rw [Sw_Ew t n (fun u => F (Pd true u)),Sw_Ew t n (fun u => F (Pd false u)),
      show (fun u => (F (Pd true u)+F (Pd false u))/2) =
        fun u => (1/2)*(F (Pd true u)+F (Pd false u)) from funext fun u => by ring,Ew_mul,Ew_add]
    ring

end Kol.Cr
