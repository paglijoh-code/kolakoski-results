import CxGrow
import CxMain

/-! complexity-exponent, Proposition 4.4: the tags of a record (Step 1) and the numbers of Step 4. -/
namespace Kol.CX
open List Kol.ReturnGaps
variable {a b g i j m n h s r : ℕ} {z z' w : List Bool} {α β : ℝ}

/-- Step 1: the ancestor whose word is about 1000/n times as long. -/
lemma level (hn : 1000 ≤ n) (hz : n ≤ z.length) :
    ∃ h ≤ n, n*Y (z.drop h) ≤ 1000*Y z ∧ 3000*Y z ≤ 5*n*Y (z.drop h) := by
  classical
  have ex : ∃ h, n*Y (z.drop h) ≤ 1000*Y z := by
    refine ⟨n,?_⟩
    have h1 := (Y_append (z.take n) (z.drop n)).1
    rw [take_append_drop,length_take,min_eq_left hz] at h1
    have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/3 by norm_num) n
    rw [show (1 : ℝ)+1/3 = 4/3 by norm_num] at h2
    have p := Y_pos (z.drop n)
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (n : ℝ)*Y (z.drop n) ≤ 1000*Y z := by nlinarith
    exact_mod_cast this
  have sp := Nat.find_spec ex
  have mn := fun h (q : h < Nat.find ex) => Nat.find_min ex q
  have ub : Nat.find ex ≤ n := by
    by_contra! q
    have := mn n q
    refine this ?_
    have h1 := (Y_append (z.take n) (z.drop n)).1
    rw [take_append_drop,length_take,min_eq_left hz] at h1
    have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/3 by norm_num) n
    rw [show (1 : ℝ)+1/3 = 4/3 by norm_num] at h2
    have p := Y_pos (z.drop n)
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (n : ℝ)*Y (z.drop n) ≤ 1000*Y z := by nlinarith
    exact_mod_cast this
  refine ⟨Nat.find ex,ub,sp,?_⟩
  rcases q : Nat.find ex with - | h
  · rw [drop_zero]; nlinarith [Y_ge z]
  · have h1 := mn h (by omega)
    push Not at h1
    have h2 := (Y_step ((z.drop h).head!) (z.drop (h+1))).2
    have h3 : (z.drop h).head! :: z.drop (h+1) = z.drop h := by
      rw [drop_eq_getElem_cons (show h < z.length by omega)]; rfl
    rw [h3] at h2
    nlinarith

/-- The number of starts in the row h that are used for tags. -/
def width (z : List Bool) (n h : ℕ) : ℕ := (Mk (z.drop h)).length-2*n-40

/-- The site of a tag. -/
def site (z : List Bool) (g n h t : ℕ) : ℕ := lo z g h+n+t

/-- The tags of a record: a site and the start of a window of length n which contains the images of
the next 40 sites. -/
def tags (z : List Bool) (g n h : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (width z n h)).sigma fun t =>
    Finset.Icc (P^[h] (site z g n h t+40)-n) (P^[h] (site z g n h t))

lemma mem_tags {τ : Σ _ : ℕ, ℕ} : τ ∈ tags z g n h ↔ τ.1 < width z n h ∧
    P^[h] (site z g n h τ.1+40) ≤ τ.2+n ∧ τ.2 ≤ P^[h] (site z g n h τ.1) := by
  rw [tags,Finset.mem_sigma,Finset.mem_range,Finset.mem_Icc]
  omega

lemma iter_low (a : ℕ) : ∀ r, left^[r] a ≤ P^[r] a ∧ P^[r] a ≤ right^[r] a
  | 0 => ⟨le_rfl,le_rfl⟩
  | r+1 => by
    obtain ⟨h1,h2⟩ := iter_low a r
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := P_mono h1; have := P_mono h2
    constructor
    · change P (left^[r] a)-1 ≤ _; omega
    · change _ ≤ P (right^[r] a)+1; omega

/-- The row h comes from the row h+r by r steps. -/
lemma lo_iter (z : List Bool) (g : ℕ) (hr : h+r ≤ z.length) :
    lo z g h = left^[r] (lo z g (h+r)) ∧ hi z g h = right^[r] (hi z g (h+r)) := by
  unfold lo hi
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply]
  have : (z.drop h).length = r+(z.drop (h+r)).length := by rw [length_drop,length_drop]; omega
  rw [this]; exact ⟨rfl,rfl⟩

lemma iter_mono (r : ℕ) (h : i ≤ j) : P^[r] i ≤ P^[r] j := (image_len h r).2

/-- The windows of tags are blocks of M(z). -/
lemma tag_inside (F : Frame z g) (hh : h ≤ z.length) {t : ℕ} (ht : t < width z n h)
    (h1 : P^[h] (site z g n h t+40) ≤ s+n) (h2 : s ≤ P^[h] (site z g n h t)) :
    lo z g 0 ≤ s ∧ s+n ≤ hi z g 0 := by
  have l := F.length h
  have w : t+2*n+40 < (Mk (z.drop h)).length := by unfold width at ht; omega
  obtain ⟨e1,e2⟩ := lo_iter z g (h := 0) (r := h) (by omega)
  rw [Nat.zero_add] at e1 e2
  have a1 := (iter_low (lo z g h) h).1
  have a2 := (iter_low (hi z g h) h).2
  have b1 := image_len (show lo z g h ≤ site z g n h t+40 by unfold site; omega) h
  have b2 := image_len (show site z g n h t ≤ hi z g h by unfold site; omega) h
  unfold site at *
  omega

/-- A telescoping bound. -/
lemma shift_sum (F : ℕ → ℕ) (hF : Monotone F) (N : ℕ) : ∀ q,
    ∑ t ∈ Finset.range N, (F (t+q)-F t) ≤ q*(F (N+q)-F 0)
  | 0 => by simp
  | q+1 => by
    have ih := shift_sum F hF N q
    have tel : ∑ t ∈ Finset.range N, (F (t+q+1)-F (t+q)) ≤ F (N+q)-F q := by
      clear ih
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have h1 := hF (show q ≤ N+q by omega)
        have h2 := hF (show N+q ≤ N+q+1 by omega)
        have e : N+1+q = N+q+1 := by omega
        rw [e]; omega
    have h1 := hF (show 0 ≤ q by omega)
    have h2 := hF (show N+q ≤ N+(q+1) by omega)
    calc ∑ t ∈ Finset.range N, (F (t+(q+1))-F t)
        = ∑ t ∈ Finset.range N, ((F (t+q)-F t)+(F (t+q+1)-F (t+q))) :=
          Finset.sum_congr rfl fun t _ => by
            have h3 := hF (show t ≤ t+q by omega)
            have h4 := hF (show t+q ≤ t+q+1 by omega)
            rw [← Nat.add_assoc]; omega
      _ ≤ q*(F (N+q)-F 0)+(F (N+q)-F q) := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add ih tel
      _ ≤ (q+1)*(F (N+(q+1))-F 0) := by
          rw [Nat.succ_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

/-- Step 1: each record has many tags. -/
theorem many_tags (F : Frame z g) (hh : h ≤ z.length) (up : 3000*Y z ≤ 5*n*Y (z.drop h))
    (big : 8*n+200 ≤ Y (z.drop h)) : n*Y (z.drop h) ≤ 2*(tags z g n h).card := by
  set N := width z n h with hN
  have eY : Y (z.drop h) = (Mk (z.drop h)).length+4 := rfl
  have eN : N+2*n+44 = Y (z.drop h) := by rw [hN,width]; omega
  have card : (tags z g n h).card = ∑ t ∈ Finset.range N,
      (P^[h] (site z g n h t)+1-(P^[h] (site z g n h t+40)-n)) := by
    rw [tags,Finset.card_sigma]
    exact Finset.sum_congr rfl fun t _ => Nat.card_Icc _ _
  have mono : Monotone fun t => P^[h] (site z g n h t) := fun x y q =>
    iter_mono h (by unfold site; omega)
  have sh : ∑ t ∈ Finset.range N, (P^[h] (site z g n h (t+40))-P^[h] (site z g n h t)) ≤
      40*(P^[h] (site z g n h (N+40))-P^[h] (site z g n h 0)) := shift_sum _ mono N 40
  have l := F.length h
  have tot : P^[h] (site z g n h (N+40))-P^[h] (site z g n h 0) ≤ Y z := by
    obtain ⟨e1,e2⟩ := lo_iter z g (h := 0) (r := h) (by omega)
    rw [Nat.zero_add] at e1 e2
    have a1 := (iter_low (lo z g h) h).1
    have a2 := (iter_low (hi z g h) h).2
    have b1 := iter_mono h (show lo z g h ≤ site z g n h 0 by unfold site; omega)
    have b2 := iter_mono h (show site z g n h (N+40) ≤ hi z g h by unfold site; omega)
    have l0 := F.length 0
    rw [drop_zero] at l0
    have : Y z = (Mk z).length+4 := rfl
    omega
  have each : N*n ≤ (tags z g n h).card+∑ t ∈ Finset.range N,
      (P^[h] (site z g n h (t+40))-P^[h] (site z g n h t)) := by
    rw [card,← Finset.sum_add_distrib]
    calc N*n = ∑ _t ∈ Finset.range N, n := by simp
      _ ≤ _ := Finset.sum_le_sum fun t _ => by
        have h1 := (image_len (show 0 ≤ site z g n h t by omega) h).1
        have h2 : P^[h] (site z g n h t) ≤ P^[h] (site z g n h (t+40)) := mono (by omega)
        have h3 : P^[h] (site z g n h (t+40)) = P^[h] (site z g n h t+40) := rfl
        have h4 : n ≤ site z g n h t := by unfold site; omega
        rw [h3] at h2 ⊢; omega
  have : 40*(P^[h] (site z g n h (N+40))-P^[h] (site z g n h 0)) ≤ 40*Y z :=
    Nat.mul_le_mul_left _ tot
  have : (N+2*n+44)*n = n*Y (z.drop h) := by rw [eN]; ring
  nlinarith

/-- A tag lies in the middle of the h-th derivative of its window. -/
lemma tag_deep {t : ℕ} (h1 : P^[h] (site z g n h t+40) ≤ s+n) (h2 : s ≤ P^[h] (site z g n h t)) :
    h < HH n s ∧ dn^[h] s ≤ site z g n h t+4 ∧ site z g n h t+36 ≤ up^[h] (s+n) := deep h2 h1

/-- (4.7), the sizes: the word of the ancestor h+r is shorter by a factor α^r. -/
theorem size_low (G : Grow α β) (α0 : 0 < α) : ∃ c : ℝ, 0 < c ∧ ∀ (z : List Bool) (g h r : ℕ),
    Frame z g → h+r < z.length → 7 ≤ Y (z.drop (h+r)) →
      c*α^r*Y (z.drop (h+r)) ≤ Y (z.drop h) := by
  obtain ⟨C,C1,hG⟩ := G
  refine ⟨1/(3*C),by positivity,fun z g h r F hr y => ?_⟩
  obtain ⟨e1,e2⟩ := lo_iter z g hr.le
  have l1 := F.length h
  have l2 := F.length (h+r)
  have y2 : Y (z.drop (h+r)) = (Mk (z.drop (h+r))).length+4 := rfl
  have y1 : Y (z.drop h) = (Mk (z.drop h)).length+4 := rfl
  have a1 := (iter_low (lo z g (h+r)) r).1
  have a2 := (iter_low (hi z g (h+r)) r).2
  have g1 := (hG (lo z g (h+r)) (hi z g (h+r)) r (by omega)).2 (by omega)
  have g2 := Y_le (p := z.drop (h+r)) (by
    intro q; have := congrArg List.length q; rw [length_drop] at this; simp at this; omega)
  have d2 : ((hi z g (h+r) : ℕ) : ℝ)-lo z g (h+r) = (Mk (z.drop (h+r))).length := by
    rw [l2]; push_cast; ring
  have d1 : (P^[r] (hi z g (h+r)) : ℝ)-P^[r] (lo z g (h+r)) ≤ Y (z.drop h) := by
    have : P^[r] (hi z g (h+r)) ≤ P^[r] (lo z g (h+r))+Y (z.drop h) := by omega
    have := (Nat.cast_le (α := ℝ)).2 this
    push_cast at this; linarith
  rw [d2] at g1
  have g3 : (Y (z.drop (h+r)) : ℝ) ≤ 3*(Mk (z.drop (h+r))).length := by exact_mod_cast g2
  have p : (0 : ℝ) < α^r := by positivity
  have c0 : (0 : ℝ) < C := by linarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  have q1 := mul_le_mul_of_nonneg_left g3 p.le
  have q2 := mul_le_mul_of_nonneg_left d1 c0.le
  nlinarith

/-- (4.7), the arithmetic. -/
lemma weight_bound {d N y1 y2 y3 x c C M : ℝ} (d0 : 0 ≤ d) (hN : 0 < N) (h3 : 0 < y3) (hx : 0 < x)
    (hc : 0 < c) (hC : 0 < C) (h1 : N*y2 ≤ 1000*y1) (h2 : c*x*y3 ≤ y2) (hM : M ≤ C*x^(1+d)) :
    M*(y1^(-d)/(N*y2)) ≤ C*1000^d*c^(-(1+d))*N^(-(1+d))*y3^(-(1+d)) := by
  have y20 : 0 < y2 := (by positivity : 0 < c*x*y3).trans_le h2
  have y10 : 0 < y1 := by nlinarith [mul_pos hN y20]
  have b1 : N*(c*x*y3)/1000 ≤ y1 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith [mul_le_mul_of_nonneg_left h2 hN.le]
  have e1 : y1^(-d) ≤ (N*(c*x*y3)/1000)^(-d) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) b1 (by linarith)
  have e2 : y1^(-d)/(N*y2) ≤ (N*(c*x*y3)/1000)^(-d)/(N*(c*x*y3)) :=
    div_le_div₀ (by positivity) e1 (by positivity) (mul_le_mul_of_nonneg_left h2 hN.le)
  have w0 : 0 ≤ y1^(-d)/(N*y2) := by positivity
  have k0 : 0 < N*(c*x*y3) := by positivity
  calc M*(y1^(-d)/(N*y2)) ≤ C*x^(1+d)*((N*(c*x*y3)/1000)^(-d)/(N*(c*x*y3))) :=
        mul_le_mul hM e2 w0 (by positivity)
    _ = C*x^(1+d)*(1000^d*(N*(c*x*y3))^(-(1+d))) := by
        congr 1
        rw [Real.div_rpow k0.le (by norm_num),Real.rpow_neg (by norm_num) (x := (1000 : ℝ)),
          div_inv_eq_mul,show -(1+d) = -d-1 by ring,Real.rpow_sub_one k0.ne']
        ring
    _ = _ := by
        rw [Real.mul_rpow hN.le (by positivity),Real.mul_rpow (by positivity) h3.le,
          Real.mul_rpow hc.le hx.le,Real.rpow_neg hx.le]
        field_simp
end Kol.CX
#print axioms Kol.CX.many_tags
#print axioms Kol.CX.size_low
#print axioms Kol.CX.weight_bound
