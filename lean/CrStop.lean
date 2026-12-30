import CrBase

/-! critical-order, section 4: the padded chain, stopped when its length passes a bound. -/
namespace Kol.Cr
open Kol.CX Kol.Dk Filter Topology
variable {t w u : List Bool} {k n f g j : ℕ} {N : ℝ} {F G : ℕ → List Bool → ℝ}
  {P Q : List Bool → Prop}

/-- The common length, plus 4, of the two padded expansions of w. -/
noncomputable def zz (w : List Bool) : ℝ := (w.length:ℝ)+w.count true+6

lemma yy_Pd (e : Bool) (w : List Bool) : yy (Pd e w) = zz w := by
  unfold yy zz; rw [length_Pd,valsum_eq]; push_cast; ring

lemma zz_eq (w : List Bool) : zz w = yy w+w.count true+2 := by unfold zz yy; ring
lemma zz_ge (w : List Bool) : yy w+2 ≤ zz w := by
  rw [zz_eq]; linarith [Nat.cast_nonneg (α := ℝ) (w.count true)]
lemma zz_pos (w : List Bool) : 0 < zz w := by linarith [zz_ge w,yy_pos w]
lemma zz_lt (w : List Bool) : zz w < 2*yy w := by
  have h : (w.count true:ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  rw [zz_eq]; unfold yy; linarith
lemma zz_Pd (e : Bool) (w : List Bool) : zz w+2 ≤ zz (Pd e w) := by
  have := zz_ge (Pd e w); rwa [yy_Pd] at this

/-- Two steps of the chain multiply the length by 3/2 in the mean. -/
lemma zz_mean (w : List Bool) : zz (Pd true w)+zz (Pd false w) = 3*zz w := by
  have h : ((Pd true w).count true:ℝ)+(Pd false w).count true = valsum w+2 := by
    exact_mod_cast count_flip w
  rw [zz_eq,zz_eq,yy_Pd,yy_Pd]
  have e : zz w = valsum w+6 := by unfold zz; rw [valsum_eq]; push_cast; ring
  linarith

open Classical in
/-- The mean of F at the first word with property P, or after f steps if there is none before. -/
noncomputable def St (P : List Bool → Prop) (F : ℕ → List Bool → ℝ) : ℕ → ℕ → List Bool → ℝ
  | 0,j,w => F j w
  | f+1,j,w => if P w then F j w else (St P F f (j+1) (Pd true w)+St P F f (j+1) (Pd false w))/2

lemma St_stop (h : P w) : ∀ f, St P F f j w = F j w
  | 0 => rfl
  | f+1 => by rw [St,ite_eq_left h]

lemma St_go (h : ¬ P w) : St P F (f+1) j w =
    (St P F f (j+1) (Pd true w)+St P F f (j+1) (Pd false w))/2 := by rw [St,ite_eq_right h]

lemma St_sub (h : ∀ j w, 2*F j w ≤ F (j+1) (Pd true w)+F (j+1) (Pd false w)) :
    ∀ (f j : ℕ) (w : List Bool), F j w ≤ St P F f j w
  | 0,_,_ => le_rfl
  | f+1,j,w => by
    by_cases c : P w
    · rw [St_stop c]
    · rw [St_go c]
      linarith [h j w,St_sub h f (j+1) (Pd true w),St_sub h f (j+1) (Pd false w)]

/-- Optional stopping for a process with constant mean. -/
lemma St_mean (h : ∀ j w, F (j+1) (Pd true w)+F (j+1) (Pd false w) = 2*F j w) :
    ∀ (f j : ℕ) (w : List Bool), St P F f j w = F j w
  | 0,_,_ => rfl
  | f+1,j,w => by
    by_cases c : P w
    · rw [St_stop c]
    · rw [St_go c,St_mean h f,St_mean h f]; linarith [h j w]

/-- Optional stopping: a later rule gives a larger mean. -/
lemma St_later (h : ∀ j w, 2*F j w ≤ F (j+1) (Pd true w)+F (j+1) (Pd false w))
    (hQ : ∀ w, Q w → P w) : ∀ {f g : ℕ} (_ : f ≤ g) (j : ℕ) (w : List Bool),
      St P F f j w ≤ St Q F g j w
  | 0,g,_,j,w => St_sub h g j w
  | f+1,g+1,hg,j,w => by
    by_cases c : P w
    · rw [St_stop c]; exact St_sub h _ j w
    · rw [St_go c,St_go (mt (hQ w) c)]
      linarith [St_later h hQ (Nat.le_of_succ_le_succ hg) (j+1) (Pd true w),
        St_later h hQ (Nat.le_of_succ_le_succ hg) (j+1) (Pd false w)]

/-- Stopping after f steps, whatever the word. -/
lemma St_never : ∀ (f j : ℕ) (w : List Bool), St (fun _ => False) F f j w = Ew Pd f (F (j+f)) w
  | 0,_,_ => rfl
  | f+1,j,w => by
    rw [St_go not_false,St_never f,St_never f,Ew,show j+1+f = j+(f+1) by ring]

lemma St_lin (a b : ℝ) : ∀ (f j : ℕ) (w : List Bool),
    St P (fun j w => a*F j w+b*G j w) f j w = a*St P F f j w+b*St P G f j w
  | 0,_,_ => rfl
  | f+1,j,w => by
    by_cases c : P w
    · rw [St_stop c,St_stop c,St_stop c]
    · rw [St_go c,St_go c,St_go c,St_lin a b f,St_lin a b f]; ring

/-- The rule of the note: the next length has reached N. -/
def Up (N : ℝ) (w : List Bool) : Prop := N ≤ zz w

/-- Comparison at the stopping time. -/
lemma St_mono (h : ∀ j w, N ≤ zz w → yy w < N → F j w ≤ G j w) :
    ∀ (f j : ℕ) (w : List Bool), N ≤ zz w+f → yy w < N → St (Up N) F f j w ≤ St (Up N) G f j w
  | 0,j,w,a,b => h j w (by simpa using a) b
  | f+1,j,w,a,b => by
    by_cases c : Up N w
    · rw [St_stop c,St_stop c]; exact h j w c b
    · rw [St_go c,St_go c]
      have s (e : Bool) := St_mono h f (j+1) (Pd e w)
        (by have := zz_Pd e w; push_cast at a; linarith) (by rw [yy_Pd]; exact not_le.1 c)
      linarith [s true,s false]

/-! ### The sum of the truncated lengths -/

lemma cut_big : ∀ (k : ℕ) (w : List Bool), N ≤ yy w → Ew Pd k (fun u => min N (yy u)) w = N
  | 0,_,h => min_eq_left h
  | k+1,w,h => by
    have s (e : Bool) := cut_big k (Pd e w) (by rw [yy_Pd]; linarith [zz_ge w])
    rw [Ew,s,s]; ring

/-- M_j, the length after j+1 steps over (3/2)^(j+1). -/
noncomputable def Mm (j : ℕ) (w : List Bool) : ℝ := zz w*(2/3)^(j+1)

lemma Mm_mean (j : ℕ) (w : List Bool) : Mm (j+1) (Pd true w)+Mm (j+1) (Pd false w) = 2*Mm j w := by
  unfold Mm; rw [← add_mul,zz_mean,pow_succ _ (j+1)]; ring

/-- (4.1) and (4.2) together: the sum over all later generations, by the stopped chain. -/
lemma later : ∀ (f j : ℕ) (w : List Bool), N ≤ zz w+f →
    HasSum (fun k => (2/3:ℝ)^(j+1)*((2/3)^k*((Ew Pd k (fun u => min N (yy u)) (Pd true w)+
      Ew Pd k (fun u => min N (yy u)) (Pd false w))/2)))
    (St (Up N) (fun j w => 3*N*(2/3)^(j+1)+j*Mm j w) f j w-j*Mm j w) := by
  have stop (j : ℕ) (w : List Bool) (c : N ≤ zz w) :
      HasSum (fun k => (2/3:ℝ)^(j+1)*((2/3)^k*((Ew Pd k (fun u => min N (yy u)) (Pd true w)+
        Ew Pd k (fun u => min N (yy u)) (Pd false w))/2))) (3*N*(2/3)^(j+1)+j*Mm j w-j*Mm j w) := by
    have g := (hasSum_geometric_of_lt_one (r := (2/3:ℝ)) (by norm_num) (by norm_num)).mul_left
      ((2/3:ℝ)^(j+1)*N)
    rw [show 3*N*(2/3)^(j+1)+j*Mm j w-j*Mm j w = (2/3:ℝ)^(j+1)*N*(1-2/3)⁻¹ by ring]
    refine g.congr_fun fun k => ?_
    rw [cut_big k _ (by rwa [yy_Pd]),cut_big k _ (by rwa [yy_Pd])]; ring
  intro f
  induction f with
  | zero => exact fun j w a => stop j w (by simpa using a)
  | succ f ih =>
    intro j w a
    by_cases c : Up N w
    · rw [St_stop c]; exact stop j w c
    · rw [St_go c,← hasSum_nat_add_iff' 1]
      have s (e : Bool) := ih (j+1) (Pd e w) (by have := zz_Pd e w; push_cast at a; linarith)
      have h := ((s true).add (s false)).div_const 2
      have v : min N (zz w) = zz w := min_eq_right (not_le.1 c).le
      convert h using 1
      · funext k
        simp only [Ew]
        rw [pow_succ _ (j+1),pow_succ _ k]; ring
      · have := Mm_mean j w
        rw [Finset.sum_range_one]
        simp only [Ew,yy_Pd,v]
        push_cast
        have e : (2/3:ℝ)^(j+1)*((2/3)^0*((zz w+zz w)/2)) = Mm j w := by unfold Mm; ring
        rw [e]; linear_combination ((j+1:ℝ)/2)*this

end Kol.Cr
