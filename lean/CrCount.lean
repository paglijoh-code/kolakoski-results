import CrStop
import CxOmit
import DkSum

/-! critical-order, (6.1) and Theorem 5: the number of smooth words as a sum over padded words. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset
variable {t w u : List Bool} {k n f g j : ℕ} {N : ℝ} {F G : ℕ → List Bool → ℝ}

lemma layer_Sw : ∀ (k : ℕ) (f : List Bool → ℝ), ∑ p ∈ layer Set.univ k, f p = Sw k f
  | 0,f => by
    have : layer Set.univ 0 = {[]} := by ext p; simp [mem_layer]
    rw [this,sum_singleton]; rfl
  | k+1,f => by
    rw [layer_succ,layer_Sw k,Sw_add,Sw,Fintype.sum_bool]

/-- A sum over the paths of length k is 2^k times a mean over the fair chain. -/
lemma layer_Ew (k : ℕ) (f : List Bool → ℝ) :
    ∑ p ∈ layer Set.univ k, f (Mk p) = 2^k*Ew Pd k f [] := by
  rw [layer_Sw,← Sw_Ew]; exact Sw_congr k fun p _ => by rw [Jt_nil]

lemma Y_yy (p : List Bool) : (Y p:ℝ) = yy (Mk p) := by unfold Y yy; push_cast; ring

lemma ps_zero : ps 0 = 1 := by
  have : wn LS 0 = {[]} := by
    ext w
    rw [mem_wn,mem_singleton]
    exact ⟨fun h => List.length_eq_zero_iff.1 h.1,fun h => by
      rw [h]; exact ⟨rfl,(pad_rt none).smooth⟩⟩
  rw [ps,this,card_singleton]

lemma ps_paths (n : ℕ) : HasSum (fun p => max ((n:ℝ)+3-Y p) 0) (ps n-(1+n)) := by
  induction n with
  | zero =>
    have z : HasSum (fun _ : List Bool => (0:ℝ)) 0 := hasSum_zero
    have e : ((ps 0:ℕ):ℝ)-(1+((0:ℕ):ℝ)) = 0 := by
      have : ps 0 = 1 := ps_zero
      rw [this]; norm_num
    rw [e]
    refine z.congr_fun fun p => max_eq_right ?_
    have : (4:ℝ) ≤ Y p := by exact_mod_cast Y_ge p
    push_cast; linarith
  | succ n ih =>
    have h : HasSum (fun p => if p ∈ short Set.univ n then (1:ℝ) else 0)
        (∑ p ∈ short Set.univ n, if p ∈ short Set.univ n then (1:ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right hj
    rw [sum_congr rfl fun j hj => ite_eq_left hj,sum_const,nsmul_eq_mul,mul_one] at h
    have e : ((ps (n+1):ℕ):ℝ)-(1+((n+1:ℕ):ℝ)) = ps n-(1+n)+(short Set.univ n).card := by
      rw [(first_difference n).1]; push_cast; ring
    rw [e]
    refine (ih.add h).congr_fun fun p => ?_
    have y : (Y p:ℝ) = (Mk p).length+4 := by unfold Y; push_cast; ring
    by_cases c : p ∈ short Set.univ n
    · have : ((Mk p).length:ℝ)+1 ≤ n := by exact_mod_cast (mem_short.1 c).2
      rw [ite_eq_left c,max_eq_left (by push_cast; linarith),max_eq_left (by linarith)]
      push_cast; ring
    · have : (n:ℝ) ≤ (Mk p).length := by
        exact_mod_cast not_lt.1 fun h => c (mem_short.2 ⟨trivial,h⟩)
      rw [ite_eq_right c,max_eq_right (by push_cast; linarith),max_eq_right (by linarith)]; ring

/-- **(6.1)** p(n) = 1 + n + Σ_k 2^k E(n+3−Y_k)₊. -/
theorem formula_61 (n : ℕ) : HasSum (fun k : ℕ => (2:ℝ)^k*
    Ew Pd k (fun u => max ((n:ℝ)+3-yy u) 0) []) (ps n-(1+n)) := by
  have h := lists_sum (ps_paths n).summable
  rw [(ps_paths n).tsum_eq] at h
  refine h.congr_fun fun k => ?_
  rw [← layer_Ew,layer_Sw]
  exact Sw_congr k fun p _ => by rw [Y_yy]

lemma mean_yy (k : ℕ) : (2:ℝ)^k*Ew Pd k yy [] = 4*3^k := by
  rw [← layer_Ew,← mean_Y]; exact sum_congr rfl fun p _ => (Y_yy p).symm

lemma geo_two (x : ℝ) (H : ℕ) :
    ∑ k ∈ range H, ((2:ℝ)^k*x-4*3^k) = (2^H-1)*x-2*(3^H-1) := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ,ih]; ring

/-- **Theorem 5**, the lower bound at every length: h of the note is H − 1. -/
theorem five_a (n H : ℕ) : (2:ℝ)^H*(n+3)-2*3^H ≤ ps n := by
  have h := formula_61 n
  have s : ∑ k ∈ range H, ((2:ℝ)^k*(n+3)-4*3^k) ≤ ps n-(1+n) := by
    have q := h.summable.sum_le_tsum (range H)
      fun k _ => mul_nonneg (by positivity) (Ew_nonneg (fun _ => le_max_right _ _) k _)
    rw [h.tsum_eq] at q
    refine le_trans (sum_le_sum fun k _ => ?_) q
    have a := Ew_mono (S := Pd) (F := fun u => ((n:ℝ)+3)+(-1)*yy u)
      (fun u => (show _ ≤ max ((n:ℝ)+3-yy u) 0 by
        have := le_max_left ((n:ℝ)+3-yy u) 0; linarith)) k []
    rw [Ew_add,Ew_const,Ew_mul] at a
    have := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2^k by positivity)
    linarith [mean_yy k]
  rw [geo_two] at s; linarith

end Kol.Cr
