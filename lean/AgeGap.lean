import AgePad
import KolakoskiCore.RangeF4

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m : ℕ}

lemma gap (h : a+9 ≤ b) (n : ℕ) :
    (right^[n] a : ℝ)+8+(4/3:ℝ)^n ≤ left^[n] b := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero]
    norm_cast
  | succ n ih =>
    let x := right^[n] a
    let y := left^[n] b
    change (x : ℝ)+8+(4/3:ℝ)^n ≤ y at ih
    have xy : x ≤ y := by
      have : (x : ℝ) ≤ y := by linarith [show 0 < (4/3:ℝ)^n by positivity]
      exact_mod_cast this
    have z : 4*y+3*right x ≤ 3*left y+4*x+8 := by
      have := P_growth xy
      have mono := P_mono xy
      unfold right left
      omega
    have w : 4*(y:ℝ)+3*right x ≤ 3*(left y:ℝ)+4*x+8 := by exact_mod_cast z
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    change (right x:ℝ)+8+_ ≤ left y
    linarith

lemma truncBits (h : m ≤ n) (p : phs n a = phs n b) : phs m a = phs m b := by
  simpa only [take_phs h] using congrArg (List.take m) p

def Arm (n a b d : ℕ) := seg (left^[n] a) (right^[n] b) =
  seg (left^[n] a+d) (right^[n] b+d)

lemma strip (ha : 3 ≤ a) (ab : a ≤ b) (p : Arm n a b d) :
    ∃ u, (0 < d → 0 < u) ∧ phs n (a+u) = phs n a ∧ phs n (b+u) = phs n b ∧
    left^[n] a+d = left^[n] (a+u) ∧ right^[n] b+d = right^[n] (b+u) := by
  by_cases hd : 0 < d
  · have s : Shift 0 (left^[n] a) (right^[n] b) d := ⟨hd,p,by simp [phs]⟩
    obtain ⟨u,q,l,r⟩ := pull ha ab s
    rw [Nat.zero_add] at q
    exact ⟨u,fun _ => q.pos,q.bits.symm,(q.inner ab le_rfl le_rfl).bits.symm,l,r⟩
  · exact ⟨0,by omega,rfl,rfl,by simp [show d = 0 by omega],by simp [show d = 0 by omega]⟩

theorem separated (p : (i,j) ∈ Bridge.failures) (bad : ¬ Supply i j) :
    ∃ N, ∀ n ≥ N, ∀ d e, 0 < d ∨ 0 < e → Arm n i (j-1) d → Arm n (i+1) j e →
      ((right^[n] (j-1)+d : ℕ) : ℝ)+8+(4/3:ℝ)^n ≤ (left^[n] (i+1)+e : ℕ) ∨
      ((right^[n] j+e : ℕ) : ℝ)+8+(4/3:ℝ)^n ≤ (left^[n] i+d : ℕ) := by
  unfold Supply at bad
  push Not at bad
  obtain ⟨m,hm⟩ := bad
  refine ⟨max m 17,?_⟩
  intro n hn d e pos l r
  have bounds : 3 ≤ i ∧ i+2 ≤ j ∧ j ≤ i+3 := by
    simp [Bridge.failures] at p
    omega
  obtain ⟨u,hu,x,_,ll,lr⟩ := strip (by omega) (by omega) l
  obtain ⟨v,hv,_,y,rl,rr⟩ := strip (by omega) (by omega) r
  rw [ll,lr,rl,rr]
  by_cases h : j+v > i+u+12
  · exact Or.inl (gap (by omega) n)
  by_cases g : i+u > j+v+12
  · exact Or.inr (gap (by omega) n)
  have t := Bridge.second_grid (i := i) (j := j) (List.mem_append_left _ p)
  have s := Bridge.second_grid (i := j) (j := i)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),p,rfl⟩))
  obtain ⟨eq,w,_⟩ := Bridge.aligned (by omega) t s (truncBits (by omega) x)
    (truncBits (by omega) y) (by omega) (by omega)
  have : v = u := by omega
  subst v
  exact False.elim (hm ⟨u,by omega,w.symm,truncBits (by omega) x.symm⟩)

#print axioms separated
#print axioms gap
end Kol.Ages
