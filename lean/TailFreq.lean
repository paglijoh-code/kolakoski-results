import TailCount

/-! Reversal preserves an existing natural frequency under an exact match at 2. -/
namespace Kol.TailTwo
open Kol.Seeds Filter
open scoped Topology

noncomputable section
def total (w : Letters) (n : ℕ) : ℝ := cnt w (pre n)
def Rate (g : ℕ → ℝ) (f : ℝ) := Tendsto (fun n => g n / n) atTop (𝓝 f)
def Freq (w : Letters) (f : ℝ) := Rate (total w) f

theorem affine {g : ℕ → ℝ} {f : ℝ} : Rate g f ↔
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |g n - f*n| ≤ ε*n+B := by
  unfold Rate
  simp only [Metric.tendsto_atTop,Real.dist_eq]
  constructor
  · intro h ε he
    obtain ⟨N,hN⟩ := h ε he
    let B := ∑ n ∈ Finset.range (N+1), |g n - f*n|
    refine ⟨B,by unfold B; positivity,fun n => ?_⟩
    by_cases hn : n ≤ N
    · have p : |g n - f*n| ≤ B :=
        Finset.single_le_sum (f := fun i : ℕ => |g i - f*i|) (fun i _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      exact p.trans (le_add_of_nonneg_left (by positivity))
    have p : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have a := hN n (by omega)
    rw [div_sub' p.ne',mul_comm (n : ℝ) f,abs_div,abs_of_pos p,div_lt_iff₀ p] at a
    exact a.le.trans (le_add_of_nonneg_right (by unfold B; positivity))
  · intro h ε he
    obtain ⟨B,_,t⟩ := h (ε/2) (by positivity)
    obtain ⟨N,l⟩ := exists_nat_gt (2*B/ε)
    refine ⟨N+1,fun n hn => ?_⟩
    have p : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have k : 2*B/ε < n := l.trans (by exact_mod_cast hn : (N : ℝ) < n)
    rw [div_lt_iff₀ he] at k
    rw [div_sub' p.ne',mul_comm (n : ℝ) f,abs_div,abs_of_pos p,div_lt_iff₀ p]
    linarith [t n]

lemma pre_part {a b : Letters} {n : ℕ} (e : a ++ b = pre n) : a = pre a.length := by
  have t := congrArg List.length e
  rw [List.length_append,length_pre] at t
  rw [pre_take (show a.length ≤ n by omega),← e,List.take_left]

lemma trim_two (w : Letters) (l : ℕ) :
    |total w l - (cnt w (seg 2 (2+l)) : ℝ)| ≤ 2 := by
  have p := extend_count w (pre 2) (seg 2 (2+l))
  rw [pre_append_seg (by omega),length_pre] at p
  have q := monotone_count w (show l ≤ 2+l by omega)
  unfold total
  rw [abs_le]
  have a : (cnt w (pre l) : ℝ) ≤ cnt w (seg 2 (2+l)) + (2:ℝ) := by
    exact_mod_cast (by omega : cnt w (pre l) ≤ cnt w (seg 2 (2+l)) + 2)
  have b : (cnt w (seg 2 (2+l)) : ℝ) ≤ cnt w (pre l) + (2:ℝ) := by
    exact_mod_cast (by omega : cnt w (seg 2 (2+l)) ≤ cnt w (pre l) + 2)
  constructor <;> linarith

variable {C N l : ℕ} {f B : ℝ}

theorem reversal_error (h : Both C) (w : Letters) (hl : l ≤ N)
    (p : ∀ n, n ≤ 2*C*N → |total w n - f*n| ≤ B) :
    |total w.reverse l - f*l| ≤ 2*B + w.length + 2 := by
  have bp := (abs_nonneg _).trans (p 0 (by omega))
  by_cases z : l = 0 ∨ w = []
  · have r : total w.reverse l = total w l := by
      rcases z with rfl|rfl
      · simp [total,pre,cnt]
      · rfl
    rw [r]
    by_cases c : C = 0
    · obtain ⟨n,g,k,_⟩ := h 1 le_rfl
      simp [c] at k; omega
    have le : l ≤ 2*C*N := hl.trans (Nat.le_mul_of_pos_left N (by omega))
    linarith [p l le,Nat.cast_nonneg (α := ℝ) w.length]
  have wl : 1 ≤ w.length := List.length_pos_iff.mpr (by tauto)
  obtain ⟨n,_,bd,⟨a,b,eq⟩,_⟩ := h l (by omega)
  let v := (seg 2 (2+l)).reverse
  have vl : v.length = l := by simp [v,length_seg]
  change a ++ v ++ b = pre n at eq
  have ln := congrArg List.length eq
  rw [List.length_append,List.length_append,vl,length_pre] at ln
  have hi : a.length+l ≤ 2*C*N := by
    have := Nat.mul_le_mul_left C (show l+1 ≤ N+N by omega)
    rw [Nat.mul_add C N N] at this
    rw [Nat.mul_assoc, two_mul]
    omega
  have t := pre_part eq
  rw [List.length_append,vl] at t
  have d := pre_part (a := a) (b := v++b) (n := n) (by rwa [← List.append_assoc])
  have j := join w a v
  rw [t,d,length_pre] at j
  have j1 : total w a.length + (cnt w v : ℝ) ≤ total w (a.length+l) + w.length := by
    unfold total
    exact_mod_cast (by omega : cnt w (pre a.length) + cnt w v ≤ cnt w (pre (a.length+l)) + w.length)
  have j2 : total w (a.length+l) ≤ total w a.length + (cnt w v : ℝ) + w.length := by
    unfold total
    exact_mod_cast (by omega : cnt w (pre (a.length+l)) ≤ cnt w (pre a.length) + cnt w v + w.length)
  have q := trim_two w.reverse l
  rw [flip_count] at q
  change |total w.reverse l - (cnt w v : ℝ)| ≤ 2 at q
  have x := p _ hi
  have y := p a.length (by omega)
  rw [Nat.cast_add] at x
  rw [abs_le] at q x y ⊢
  constructor <;> linarith

theorem reversal_freq (e : ExactTwo) (w : Letters) (h : Freq w f) : Freq w.reverse f := by
  obtain ⟨M,hm,t⟩ := e
  obtain ⟨C,c,_⟩ := D1 hm t
  apply affine.mpr
  intro ε he
  let δ := ε/(4*C+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,b,p⟩ := affine.mp h δ hd
  refine ⟨2*B+w.length+2,by positivity,fun l => ?_⟩
  have q := reversal_error (N := l) (l := l) (f := f) (B := δ*(↑(2*C*l) : ℝ)+B) c w le_rfl
    (fun n hn => (p n).trans (by gcongr))
  push_cast at q
  have eq : δ*(4*C+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith [congrArg (· * (l : ℝ)) eq,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) l)]

theorem D3a (r : Recurrent) (o : ¬ Universal) (w : Letters) (h : Freq w f) : Freq w.reverse f :=
  reversal_freq ((theoremD.mp (fun a b _ => r a b)).resolve_left o) w h

#print axioms reversal_error
#print axioms D3a
end
end Kol.TailTwo
