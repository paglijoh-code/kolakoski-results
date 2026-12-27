import ColBlock
namespace Kol.Columns
open Filter Finset

def total (q : ℕ → Prop) [DecidablePred q] (N : ℕ) := ((range N).filter q).card

lemma floorCut {m N L : ℕ} (h : P^[m] L ≤ N) :
    ∃ x ≥ L, P^[m] x ≤ N ∧ N < P^[m] x + 2^m := by
  have ex : ∃ y, N < P^[m] y := ⟨N+1,le_P_iter m _⟩
  have p := Nat.find_spec ex
  have r : L < Nat.find ex := by
    by_contra! h'
    exact Nat.not_lt_of_ge ((P_iter_mono _ h').trans h) p
  cases e : Nat.find ex with
  | zero => omega
  | succ x =>
    have f := Nat.find_min ex (show x < Nat.find ex by omega)
    rw [e] at p
    have := stride m x
    exact ⟨x,by omega,by omega,by omega⟩

lemma rate {q : ℕ → Prop} [DecidablePred q] {m L : ℕ} {a b c : ℝ}
    (block : ∀ x ≥ L, Block q m x)
    (low : ∀ x ≥ L, a*x ≤ (P x : ℝ)) (high : ∀ x ≥ L, (P x : ℝ) ≤ b*x)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (gap : c*D*b^m < a-1) :
    ∀ᶠ N : ℕ in atTop, c ≤ (total q N : ℝ) / N := by
  have growth (x : ℕ) (l : L ≤ x) (i : ℕ) : (P^[i] x : ℝ) ≤ b^i*x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (high _ (l.trans (le_P_iter i x))).trans (mul_le_mul_of_nonneg_left ih hb)
  let d := a-1-c*D*b^m
  have hd : 0 < d := sub_pos.mpr gap
  obtain ⟨K,hK⟩ := exists_nat_gt (((D : ℝ)+c*D*2^m)/d)
  rw [div_lt_iff₀ hd] at hK
  filter_upwards [eventually_ge_atTop (P^[m] (max L K)),eventually_ge_atTop 1] with N u v
  obtain ⟨x,r,l,f⟩ := floorCut u
  obtain ⟨s,t⟩ := max_le_iff.mp r
  have h := countBlocks (x := x) (m := m) (q := q) (fun y g => block y (s.trans g))
  have co : (P x-x)/D ≤ total q N := by
    apply h.trans
    apply card_le_card
    intro y hy
    obtain ⟨o,p⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_Ioo.mp o).2.trans_le l),p⟩
  have w : (P x : ℝ) ≤ x + ((total q N : ℝ)+1)*D := by
    have : P x ≤ x + (total q N+1)*D := by unfold D at *; omega
    exact_mod_cast this
  have z : (N : ℝ) ≤ (P^[m] x : ℝ) + 2^m := by exact_mod_cast f.le
  have g := mul_le_mul_of_nonneg_left (z.trans (add_le_add_left (growth x s m) _))
    (show 0 ≤ c*D by positivity)
  have i := hK.trans_le (mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ x by exact_mod_cast t) hd.le)
  unfold d at i
  rw [le_div_iff₀ (show (0 : ℝ) < N by exact_mod_cast v)]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < D by positivity)
  linarith only [g,i,w,low x s]

#print axioms rate
end Kol.Columns
