import BcProp

/-!
# structure/balanced-columns, Theorem 3: few phases force long walks

Public note `results/structure/balanced-columns/NOTE.md`. The letters are `true` = b and `false` = a.

* `RunZ a b x y R`: y is the sequence of run lengths of the two-sided sequence x; run number i starts
  at the cut R i.
* `Tower a b k X R`: X i is the i-fold sequence of run lengths of X 0, for i ≤ k.
* `phase k X R q`: the phase of the cut q of X k. `Phases a b k Y`: the phases of k digits over Y.
* `theorem_three`: **Theorem 3**. `theorem_three_K`: its form over {1,2}.
-/

namespace Kol.Bc
open Finset Oa Filter Topology

variable {a b k : ℕ}

/-- y is the sequence of the run lengths of x. -/
structure RunZ (a b : ℕ) (x y : ℤ → Bool) (R : ℤ → ℤ) : Prop where
  succ : ∀ i, R (i+1) = R i+vl a b (y i)
  run : ∀ i z, R i ≤ z → z < R (i+1) → x z = x (R i)
  alt : ∀ i, x (R (i+1)) = !(x (R i))

/-- k times the sequence of run lengths. -/
def Tower (a b k : ℕ) (X : ℕ → ℤ → Bool) (R : ℕ → ℤ → ℤ) : Prop :=
  ∀ i < k, RunZ a b (X i) (X (i+1)) (R i)

/-- The cut that is reached j rows below the cut q of row k. -/
def dn (k : ℕ) (R : ℕ → ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0,q => q
  | j+1,q => R (k-1-j) (dn k R j q)

/-- The phase of the cut q of row k: digit j is the letter of the run that is met j+1 rows below. -/
def phase (k : ℕ) (X : ℕ → ℤ → Bool) (R : ℕ → ℤ → ℤ) (q : ℤ) : List.Vector Bool k :=
  ⟨(List.range k).map fun j => X (k-1-j) (dn k R (j+1) q),by simp⟩

/-- The phases of k digits over Y. -/
def Phases (a b k : ℕ) (Y : Set (ℤ → Bool)) : Set (List.Vector Bool k) :=
  {t | ∃ X R q, Tower a b k X R ∧ X 0 ∈ Y ∧ t = phase k X R q}

/-- The word of the n letters after the cut p. -/
def wz (x : ℤ → Bool) (p : ℤ) (n : ℕ) : List Bool := (List.range n).map fun i => x (p+(i : ℕ))

lemma wz_succ (x : ℤ → Bool) (p : ℤ) (n : ℕ) : wz x p (n+1) = wz x p n++[x (p+n)] := by
  simp [wz,List.range_succ]
lemma wz_length (x : ℤ → Bool) (p : ℤ) (n : ℕ) : (wz x p n).length = n := by simp [wz]
lemma wz_add (x : ℤ → Bool) (p : ℤ) (n m : ℕ) : wz x p (n+m) = wz x p n++wz x (p+n) m := by
  induction m with
  | zero => simp [wz]
  | succ m ih => rw [← add_assoc,wz_succ,ih,wz_succ,List.append_assoc]; push_cast; rw [add_assoc]

/-- One row down. -/
lemma RunZ.word {x y : ℤ → Bool} {R : ℤ → ℤ} (h : RunZ a b x y R) (p : ℤ) (n : ℕ) :
    R (p+n) = R p+((su a b (wz y p n) : ℕ) : ℤ) ∧ x (R (p+n)) = (x (R p) ^^ n.bodd) ∧
      ex a b (x (R p)) (wz y p n) = wz x (R p) (su a b (wz y p n)) := by
  induction n with
  | zero => simp [wz,su,ex,wr]
  | succ n ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    have e : p+((n+1 : ℕ) : ℤ) = p+n+1 := by push_cast; ring
    have s1 : su a b [y (p+n)] = vl a b (y (p+n)) := by simp [su]
    refine ⟨?_,?_,?_⟩
    · rw [e,h.succ,h1,wz_succ,su_app,s1]; push_cast; ring
    · rw [e,h.alt,h2,Nat.bodd_succ]; simp
    · rw [wz_succ,ex_app,h3,wz_length,su_app,s1,wz_add,← h1,ex_one,← h2]
      congr 1
      refine (List.eq_replicate_iff.mpr ⟨wz_length _ _ _,?_⟩).symm
      intro c hc
      simp only [wz,List.mem_map,List.mem_range] at hc
      obtain ⟨i,hi,rfl⟩ := hc
      exact h.run _ _ (by omega) (by rw [h.succ]; omega)

lemma phase_get (X : ℕ → ℤ → Bool) (R : ℕ → ℤ → ℤ) (q : ℤ) {j : ℕ} (hj : j < k) :
    (phase k X R q).1.take (j+1) = (phase k X R q).1.take j++[X (k-1-j) (dn k R (j+1) q)] := by
  rw [take_succ' (by rw [(phase k X R q).2]; exact hj)]
  simp [phase]

/-- The words j rows below. -/
lemma Tower.word {X : ℕ → ℤ → Bool} {R : ℕ → ℤ → ℤ} (h : Tower a b k X R) (p : ℤ) (n : ℕ) :
    ∀ j ≤ k, ∃ m : ℕ, Ex a b (wz (X k) p n) ((phase k X R p).1.take j) = wz (X (k-j)) (dn k R j p) m ∧
      dn k R j (p+n) = dn k R j p+m := by
  intro j
  induction j with
  | zero => intro _; exact ⟨n,rfl,rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨m,h1,h2⟩ := ih (by omega)
    have r := h (k-1-j) (by omega)
    have e : k-1-j+1 = k-j := by omega
    rw [e] at r
    obtain ⟨w1,-,w3⟩ := r.word (dn k R j p) m
    refine ⟨su a b (wz (X (k-j)) (dn k R j p) m),?_,?_⟩
    · rw [phase_get _ _ _ (by omega),Ex_snoc,h1]
      have e2 : k-(j+1) = k-1-j := by omega
      rw [e2]; exact w3
    · change R (k-1-j) (dn k R j (p+n)) = R (k-1-j) (dn k R j p)+_
      rw [h2,w1]

lemma sh_getElem (s : List Bool) : ∀ (x : List Bool) (j : ℕ) (h : j < s.length)
    (h' : j < (sh a b x s).length), (sh a b x s)[j] = (s[j] ^^ (Ex a b x (s.take j)).length.bodd) := by
  induction s with
  | nil => intro x j h; simp at h
  | cons q s ih =>
    intro x j h h'
    cases j with
    | zero => rfl
    | succ j =>
      have := ih (ex a b q x) j (by simpa using h) (by rw [sh_length]; simpa using h)
      simpa [sh,Ex] using this

/-- The phase further right. -/
lemma Tower.phase {X : ℕ → ℤ → Bool} {R : ℕ → ℤ → ℤ} (h : Tower a b k X R) (p : ℤ) (n : ℕ) :
    sh a b (wz (X k) p n) (phase k X R p).1 = (phase k X R (p+n)).1 := by
  have l : ∀ q, (Bc.phase k X R q).1.length = k := fun q => (Bc.phase k X R q).2
  refine List.ext_getElem (by rw [sh_length,l,l]) fun j h1 h2 => ?_
  have hj : j < k := by rwa [l] at h2
  rw [sh_getElem _ _ _ (by rw [l]; exact hj)]
  obtain ⟨m,e1,e2⟩ := h.word p n j hj.le
  have r := h (k-1-j) (by omega)
  have w := (r.word (dn k R j p) m).2.1
  rw [e1,wz_length]
  simp only [Bc.phase,List.getElem_map,List.getElem_range]
  change _ = X (k-1-j) (R (k-1-j) (dn k R j (p+n)))
  rw [e2,w]; rfl

/-- **Mean lengths**, if the walks in the lower rows are small against n. -/
lemma means (s : ℕ → Bool) (t : List.Vector Bool k)
    (h : ∀ j < k, Tendsto (fun n : ℕ => (sc (Ex a b (wn s n) (t.1.take j)) : ℝ)/n) atTop (𝓝 0)) :
    ∀ j ≤ k, Tendsto (fun n : ℕ => ((Ex a b (wn s n) (t.1.take j)).length : ℝ)/n) atTop
      (𝓝 ((((a+b : ℕ) : ℝ)/2)^j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [Ex,wn,this]
  | succ j ih =>
    intro hj
    have l := ((ih (by omega)).const_mul (((a+b : ℕ) : ℝ)/2)).add
      ((h j (by omega)).const_mul (((b : ℝ)-a)/2))
    rw [mul_zero,add_zero,← pow_succ'] at l
    refine l.congr fun n => ?_
    have e := two_su (a := a) (b := b) (Ex a b (wn s n) (t.1.take j))
    have e' : 2*(su a b (Ex a b (wn s n) (t.1.take j)) : ℝ) =
        (a+b)*((Ex a b (wn s n) (t.1.take j)).length : ℝ)+((b : ℝ)-a)*
        (sc (Ex a b (wn s n) (t.1.take j)) : ℝ) := by exact_mod_cast e
    rw [take_succ' (by rw [t.2]; omega),Ex_snoc,length_ex]
    have : (su a b (Ex a b (wn s n) (t.1.take j)) : ℝ) = ((a+b)*((Ex a b (wn s n)
        (t.1.take j)).length : ℝ)+((b : ℝ)-a)*(sc (Ex a b (wn s n) (t.1.take j)) : ℝ))/2 := by linarith
    rw [this]; push_cast; ring

/-- The bound in Proposition 4 grows with the number of phases. -/
lemma bound_mono {N r n G : ℝ} (hN : 1 ≤ N) (hr : 1 ≤ r) (h : r ≤ n) (hG : 0 ≤ G) :
    r*Real.logb 2 (2*N*r^2*(1+G)) ≤ n*Real.logb 2 (2*N*n^2*(1+G)) := by
  have p1 : 1 ≤ 2*N*r^2*(1+G) := by
    have : 1 ≤ r^2 := one_le_pow₀ hr
    have : 1 ≤ 2*N*r^2 := by nlinarith
    nlinarith
  have l0 := Real.logb_nonneg (b := 2) (by norm_num) p1
  have l1 : Real.logb 2 (2*N*r^2*(1+G)) ≤ Real.logb 2 (2*N*n^2*(1+G)) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by linarith) ?_
    have : r^2 ≤ n^2 := pow_le_pow_left₀ (by linarith) h 2
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2*N*(1+G))
    linarith
  exact mul_le_mul h l1 l0 (by linarith)

/-- **Theorem 3.** Y is any set of sequences that contains y = X 0, for example the closure of the
set of its shifts. The hypothesis bounds the walks of the rows 1, …, k. -/
theorem theorem_three (k0 : 1 ≤ k) (ha : 1 ≤ a) (hb : a < b) (odd : Odd (a+b)) {X : ℕ → ℤ → Bool} {R : ℕ → ℤ → ℤ}
    (h : Tower a b k X R) {Y : Set (ℤ → Bool)} (hY : X 0 ∈ Y) {G : ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ k → ∀ p n, |(sc (wz (X i) p n) : ℝ)| ≤ G) :
    (k : ℝ) ≤ (Phases a b k Y).ncard*Real.logb 2 (2*(a+b : ℕ)*(Phases a b k Y).ncard^2*(1+G)) := by
  classical
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hG k k0 le_rfl 0 0)
  let s : ℕ → Bool := fun n => X k n
  let t₀ := phase k X R 0
  have ws : ∀ n, wn s n = wz (X k) 0 n := fun n => by simp [wn,wz,s]
  have hp : ∀ n : ℕ, ph a b s t₀ n = phase k X R n := by
    intro n
    apply Subtype.ext
    change sh a b (wn s n) (phase k X R 0).1 = _
    rw [ws,h.phase,zero_add]
  let V : Finset (List.Vector Bool k) := univ.filter fun t => ∃ n : ℕ, ph a b s t₀ n = t
  let E : Finset (Ed k) := univ.filter fun e => ∃ n : ℕ, (ph a b s t₀ n,s n) = e
  have low : ∀ (p : ℤ) (n : ℕ), ∀ j < k,
      |(sc (Ex a b (wz (X k) p n) ((phase k X R p).1.take j)) : ℝ)| ≤ G := by
    intro p n j hj
    obtain ⟨m,e,-⟩ := h.word p n j hj.le
    rw [e]; exact hG _ (by omega) (by omega) _ _
  obtain ⟨x,hx,px,lx⟩ := exists_circ (a := a) (b := b) s t₀ (E := E)
    (fun n => mem_filter.mpr ⟨mem_univ _,n,rfl⟩) (means s t₀ fun j hj => by
      have b0 : ∀ n : ℕ, |(sc (Ex a b (wn s n) (t₀.1.take j)) : ℝ)/n| ≤ G/n := by
        intro n
        rw [ws,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact div_le_div_of_nonneg_right (low 0 n j hj) (Nat.cast_nonneg _)
      exact squeeze_zero_norm b0 (tendsto_const_div_atTop_nhds_zero_nat G))
  have main := prop_four ha hb odd (V := V) (E := E) (by
    intro e he
    obtain ⟨n,hn⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,n,by rw [← hn]⟩) hx px lx G0 (by
    intro e he j hj
    obtain ⟨n,hn⟩ := (mem_filter.mp he).2
    rw [← hn]
    have := low n 1 j hj
    rw [hp]
    simpa [wz,s] using this)
  have sub : (V : Set (List.Vector Bool k)) ⊆ Phases a b k Y := by
    intro t ht
    obtain ⟨n,hn⟩ := (mem_filter.mp ht).2
    exact ⟨X,R,n,h,hY,by rw [← hn,hp]⟩
  have cV : V.card ≤ (Phases a b k Y).ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard sub (Set.toFinite _)
  have V1 : 1 ≤ V.card := card_pos.mpr ⟨ph a b s t₀ 0,mem_filter.mpr ⟨mem_univ _,0,rfl⟩⟩
  exact main.trans (bound_mono (by exact_mod_cast (by omega : 1 ≤ a+b)) (by exact_mod_cast V1)
    (by exact_mod_cast cV) G0)

/-- **Theorem 3 over {1,2}.** -/
theorem theorem_three_K (k0 : 1 ≤ k) {X : ℕ → ℤ → Bool} {R : ℕ → ℤ → ℤ}
    (h : Tower 1 2 k X R) {Y : Set (ℤ → Bool)} (hY : X 0 ∈ Y) {G : ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ k → ∀ p n, |(sc (wz (X i) p n) : ℝ)| ≤ G) :
    (2 : ℝ)^((k : ℝ)/(Phases 1 2 k Y).ncard)/(6*(Phases 1 2 k Y).ncard^2)-1 ≤ G := by
  have m := theorem_three k0 le_rfl (by norm_num) (by decide) h hY hG
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hG k k0 le_rfl 0 0)
  have n1 : 1 ≤ (Phases 1 2 k Y).ncard := by
    rw [Nat.one_le_iff_ne_zero,Ne,Set.ncard_eq_zero (Set.toFinite _)]
    exact Set.Nonempty.ne_empty ⟨_,X,R,0,h,hY,rfl⟩
  have n0 : (0 : ℝ) < (Phases 1 2 k Y).ncard := by exact_mod_cast n1
  generalize ((Phases 1 2 k Y).ncard : ℝ) = n at m n0 ⊢
  have q : (k : ℝ)/n ≤ Real.logb 2 (2*((1+2 : ℕ) : ℝ)*n^2*(1+G)) := by
    rw [div_le_iff₀ n0,mul_comm]; exact m
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)] at q
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  refine q.trans_eq ?_
  push_cast; ring

end Kol.Bc
#print axioms Kol.Bc.theorem_three
#print axioms Kol.Bc.theorem_three_K
