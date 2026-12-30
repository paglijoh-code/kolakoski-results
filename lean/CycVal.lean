import CycTab

/-! different-means: bounds of the frequencies for one value of u, by numbers after P·r steps. -/
namespace Kol.Cy.Dat
open Finset

variable {n : ℕ} [NeZero n] {d : Dat} {P : ℕ} {q : Cl} {cl cp : Tr ℕ}
  {i m : ℕ} {g : ℝ} {u : ℕ}

lemma wlen (v w : ℕ) (r : ℕ) (x : Fin n) (ab : d.a+d.t*u ≠ 1)
    (h : ct n d u (isb d) r x*w < v*ct n d u (fun _ => 1) r x) :
    (Z (d.p u) (d.a+d.t*u) (W (d.sg u) r x) : ℝ)*w < v*(W (d.sg u) r x).length := by
  rw [← len_ct,← Z_ct ab] at h
  exact_mod_cast h

lemma wlen' (v w : ℕ) (r : ℕ) (x : Fin n) (ab : d.a+d.t*u ≠ 1)
    (h : v*ct n d u (fun _ => 1) r x < ct n d u (isb d) r x*w) :
    (v:ℝ)*(W (d.sg u) r x).length < Z (d.p u) (d.a+d.t*u) (W (d.sg u) r x)*w := by
  rw [← len_ct,← Z_ct ab] at h
  exact_mod_cast h

/-- The share of b in the phase i, for this u, is less than v/w. -/
theorem Ok.lt_at (H : Ok n d P) (K : okq n m d q cl = true) (r v w : ℕ) (w0 : 0 < w)
    (hp : ∀ x : Fin n, cp.get (cl.get x.val) = d.ph.get x.val) (F : Fr n d u P i g)
    (c : ∀ c < m, cp.get c = i%d.c → ((qst u q)^[P*r] (qbs q)).get c*w <
      v*((qst u q)^[P*r] (qone q)).get c) : g < (v:ℝ)/w := by
  have ab : d.a+d.t*u ≠ 1 := by have := H.a2; omega
  have C := H.cyc u
  have pos : ∀ x, (0:ℝ) < (W (d.sg u) (P*r) x).length := fun x => by exact_mod_cast C.W_ne _ x
  have w1 : (0:ℝ) < w := by exact_mod_cast w0
  obtain ⟨x,hx,mx⟩ := exists_max_image (A n d i)
    (fun x => (Z (d.p u) (d.a+d.t*u) (W (d.sg u) (P*r) x) : ℝ)/(W (d.sg u) (P*r) x).length)
    ⟨_,C.zA i⟩
  obtain ⟨l,h⟩ := C.avg i (ib (d.p u) (d.a+d.t*u))
  have a := h.le_of F r fun v hv => by rw [Z_ib]; exact (div_le_iff₀ (pos v)).mp (mx v hv)
  have b := c _ (q_lt K x) ((hp x).trans (mem_filter.mp hx).2)
  rw [q_bs K,q_one K] at b
  refine a.trans_lt ?_
  rw [div_lt_div_iff₀ (pos x) w1]
  exact wlen v w _ x ab b

/-- The share of b in the phase i, for this u, is greater than v/w. -/
theorem Ok.gt_at (H : Ok n d P) (K : okq n m d q cl = true) (r v w : ℕ) (w0 : 0 < w)
    (hp : ∀ x : Fin n, cp.get (cl.get x.val) = d.ph.get x.val) (F : Fr n d u P i g)
    (c : ∀ c < m, cp.get c = i%d.c → v*((qst u q)^[P*r] (qone q)).get c <
      ((qst u q)^[P*r] (qbs q)).get c*w) : (v:ℝ)/w < g := by
  have ab : d.a+d.t*u ≠ 1 := by have := H.a2; omega
  have C := H.cyc u
  have pos : ∀ x, (0:ℝ) < (W (d.sg u) (P*r) x).length := fun x => by exact_mod_cast C.W_ne _ x
  have w1 : (0:ℝ) < w := by exact_mod_cast w0
  obtain ⟨x,hx,mx⟩ := exists_min_image (A n d i)
    (fun x => (Z (d.p u) (d.a+d.t*u) (W (d.sg u) (P*r) x) : ℝ)/(W (d.sg u) (P*r) x).length)
    ⟨_,C.zA i⟩
  obtain ⟨l,h⟩ := C.avg i (ib (d.p u) (d.a+d.t*u))
  have a := h.ge_of F r fun v hv => by rw [Z_ib]; exact (le_div_iff₀ (pos v)).mp (mx v hv)
  have b := c _ (q_lt K x) ((hp x).trans (mem_filter.mp hx).2)
  rw [q_bs K,q_one K] at b
  refine lt_of_lt_of_le ?_ a
  rw [div_lt_div_iff₀ w1 (pos x)]
  exact wlen' v w _ x ab b

/-! The same for the share of any symbols, with a mark t on the classes. -/

lemma sum_ct (g : Fin n → ℕ) (r : ℕ) (x : Fin n) :
    ((W (d.sg u) r x).map fun y => (g y : ℝ)).sum = ct n d u g r x := by
  unfold ct
  rw [Nat.cast_list_sum,List.map_map]; rfl

theorem Ok.share_lt (H : Ok n d P) (K : okq n m d q cl = true) (r v w : ℕ) (w0 : 0 < w)
    (hp : ∀ x : Fin n, cp.get (cl.get x.val) = d.ph.get x.val) {t : Tr ℕ} {g : Fin n → ℕ} {e : ℝ}
    (ht : ∀ x : Fin n, t.get (cl.get x.val) = g x)
    (F : Mean (d.sg u) P (A n d) i (fun x => (g x : ℝ)) e)
    (c : ∀ c < m, cp.get c = i%d.c → ((qst u q)^[P*r] t).get c*w ≤
      v*((qst u q)^[P*r] (qone q)).get c) : e ≤ (v:ℝ)/w := by
  have w1 : (0:ℝ) < w := by exact_mod_cast w0
  obtain ⟨l,h⟩ := (H.cyc u).avg i fun x => (g x : ℝ)
  refine h.le_of F r fun x hx => ?_
  have b := c _ (q_lt K x) ((hp x).trans (mem_filter.mp hx).2)
  rw [q_run K u ht,q_one K] at b
  rw [sum_ct,len_ct,div_mul_eq_mul_div,le_div_iff₀ w1]
  exact_mod_cast b

theorem Ok.share_gt (H : Ok n d P) (K : okq n m d q cl = true) (r v w : ℕ) (w0 : 0 < w)
    (hp : ∀ x : Fin n, cp.get (cl.get x.val) = d.ph.get x.val) {t : Tr ℕ} {g : Fin n → ℕ} {e : ℝ}
    (ht : ∀ x : Fin n, t.get (cl.get x.val) = g x)
    (F : Mean (d.sg u) P (A n d) i (fun x => (g x : ℝ)) e)
    (c : ∀ c < m, cp.get c = i%d.c → v*((qst u q)^[P*r] (qone q)).get c ≤
      ((qst u q)^[P*r] t).get c*w) : (v:ℝ)/w ≤ e := by
  have w1 : (0:ℝ) < w := by exact_mod_cast w0
  obtain ⟨l,h⟩ := (H.cyc u).avg i fun x => (g x : ℝ)
  refine h.ge_of F r fun x hx => ?_
  have b := c _ (q_lt K x) ((hp x).trans (mem_filter.mp hx).2)
  rw [q_run K u ht,q_one K] at b
  rw [sum_ct,len_ct,div_mul_eq_mul_div,div_le_iff₀ w1]
  exact_mod_cast b

#print axioms Ok.lt_at
#print axioms Ok.gt_at
end Kol.Cy.Dat
