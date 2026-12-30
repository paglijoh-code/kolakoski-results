import RmTile

/-! structure/rate-and-morphicity, Section 3: the partition of a tile (Lemma 4).

* `st f h`: the maximal function f*_h.
* `fk k h`: η_h for h ≥ ⌈k/4⌉, and 0 below. (The note also cuts f at H. As f*_h depends only on the
  values up to h, this does not change f*_h for h < H.)
* `Dl k h`: Δ_h = 11·f*_h + 5·0.892^h.
* `Pt k Δ m N w`: w has an ordered binary partition into blocks of at most m letters. Every split has a
  code n < N, the codes decrease strictly on each path down, and the label of a split is n/2. So the
  labels do not increase on a path, and each label occurs at most twice. The labels are at least k,
  and the biases of the two parts of a split with label h differ by at most Δ h. -/
namespace Kol.Rm
open List Kol.Lc Kol.Lc.Schr Kol.Lc.Cut
open Kol.FS (Ex)
variable {a h i j l n k N m : ℕ} {u v x y z : Ray} {A B w : List Bool} {Δ : ℕ → ℝ}

/-! ### The maximal function -/

/-- f*_h. -/
noncomputable def st (f : ℕ → ℝ) (h : ℕ) : ℝ := ⨆ s : ℕ, (∑ t ∈ Finset.range (s+1), f (h-t))/((s:ℝ)+1)

lemma st_bdd {f : ℕ → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) (h : ℕ) :
    BddAbove (Set.range fun s : ℕ => (∑ t ∈ Finset.range (s+1), f (h-t))/((s:ℝ)+1)) := by
  refine ⟨c,?_⟩
  rintro _ ⟨s,rfl⟩
  rw [div_le_iff₀ (by positivity)]
  have := Finset.sum_le_card_nsmul (Finset.range (s+1)) (fun t => f (h-t)) c fun t _ => hf _
  rw [Finset.card_range,nsmul_eq_mul] at this
  push_cast at this; linarith

lemma sum_le_st {f : ℕ → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) (h s : ℕ) :
    ∑ t ∈ Finset.range s, f (h-t) ≤ s*st f h := by
  cases s with
  | zero => simp
  | succ s =>
    have := le_ciSup (st_bdd hf h) s
    rw [div_le_iff₀ (by positivity)] at this
    push_cast; unfold st; linarith

lemma st_nonneg {f : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ℕ) : 0 ≤ st f h :=
  Real.iSup_nonneg fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => h0 _) (by positivity)

lemma st_le {f : ℕ → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) (h : ℕ) : st f h ≤ c := by
  refine ciSup_le fun s => ?_
  rw [div_le_iff₀ (by positivity)]
  have := Finset.sum_le_card_nsmul (Finset.range (s+1)) (fun t => f (h-t)) c fun t _ => hf _
  rw [Finset.card_range,nsmul_eq_mul] at this
  push_cast at this; linarith

lemma le_st {f : ℕ → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) (h : ℕ) : f h ≤ st f h := by
  have := sum_le_st hf h 1
  simpa using this

/-- Weights that do not increase, against means that are at most c. -/
lemma abel {κ F : ℕ → ℝ} {c : ℝ} (h0 : ∀ s, 0 ≤ κ s) (ha : Antitone κ)
    (hF : ∀ s : ℕ, ∑ t ∈ Finset.range s, F t ≤ s*c) (n : ℕ) :
    ∑ s ∈ Finset.range n, κ s*F s ≤ c*∑ s ∈ Finset.range n, κ s := by
  have key : ∀ n : ℕ, ∑ s ∈ Finset.range n, κ s*(F s-c) ≤ κ (n-1)*(∑ t ∈ Finset.range n, F t-n*c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_sub_cancel]
      have a := mul_nonneg (sub_nonneg.2 (ha (show n-1 ≤ n by omega))) (sub_nonneg.2 (hF n))
      push_cast; nlinarith
  have a := key n
  have b := mul_nonneg (h0 (n-1)) (sub_nonneg.2 (hF n))
  have e : ∑ s ∈ Finset.range n, κ s*(F s-c) =
      ∑ s ∈ Finset.range n, κ s*F s-c*∑ s ∈ Finset.range n, κ s := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e] at a; linarith

/-- The weights q(1−q)^⌊s/5⌋ have the sum 5. -/
lemma five_sum {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : ℕ) :
    ∑ s ∈ Finset.range n, q*(1-q)^(s/5) ≤ 5 := by
  have p : 0 ≤ 1-q := by linarith
  have key : ∀ m : ℕ, ∑ s ∈ Finset.range (5*m), q*(1-q)^(s/5) = 5*(1-(1-q)^m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 5*(m+1) = 5*m+5 by ring,Finset.sum_range_add,ih]
      have : ∀ t ∈ Finset.range 5, q*(1-q)^((5*m+t)/5) = q*(1-q)^m := fun t ht => by
        rw [show (5*m+t)/5 = m by have := Finset.mem_range.1 ht; omega]
      rw [Finset.sum_congr rfl this,Finset.sum_const,Finset.card_range,pow_succ]
      ring
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => q*(1-q)^(s/5))
    (Finset.range_subset_range.2 (show n ≤ 5*n by omega)) fun s _ _ => by positivity
  have := key n
  have := pow_nonneg p n
  linarith

/-! ### The bounds for the splits -/

/-- f: the constant η_h from the height ⌈k/4⌉ on. -/
noncomputable def fk (k h : ℕ) : ℝ := if (k+3)/4 ≤ h then Lc.Cut.eta h else 0

/-- Δ_h. -/
noncomputable def Dl (k h : ℕ) : ℝ := 11*st (fk k) h+5*(0.892:ℝ)^h

lemma eta_two (h : ℕ) : Lc.Cut.eta h ≤ 2 := by
  refine ciSup_le fun y => ?_
  have := abs_sub (psi h y) (psi h (C y))
  have := abs_psi h y
  have := abs_psi h (C y)
  linarith

lemma fk_nonneg (k h : ℕ) : 0 ≤ fk k h := by
  unfold fk; split_ifs
  · exact eta_nonneg h
  · exact le_rfl
lemma fk_two (k h : ℕ) : fk k h ≤ 2 := by
  unfold fk; split_ifs
  · exact eta_two h
  · exact zero_le_two
lemma fk_eq (g : k ≤ 4*h) : fk k h = Lc.Cut.eta h := ite_eq_left (by omega)

lemma fs_nonneg (k h : ℕ) : 0 ≤ st (fk k) h := st_nonneg (fk_nonneg k) h

/-- (3.3), before the factor q_i. -/
theorem three_three (a : ℕ) (u : Ray) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (i : ℕ) (hq : q ≤ qw a u i) :
    Dw a u i ≤ 2*∑ s ∈ Finset.range (i+2), (1-q)^(s/5)*Lc.Cut.eta (a+1+i-s) := by
  have p : 0 ≤ 1-q := by linarith
  have e0 := eta_nonneg
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases c : i < 4
    · have t := two_seven a u i
      interval_cases i
      · simp only [Finset.sum_range_succ,Finset.sum_range_zero] at t ⊢
        norm_num at t ⊢
        linarith [e0 a,e0 (a+1)]
      · simp only [Finset.sum_range_succ,Finset.sum_range_zero] at t ⊢
        norm_num at t ⊢
        linarith [e0 a,e0 (a+1),e0 (a+1+1)]
      · simp only [Finset.sum_range_succ,Finset.sum_range_zero] at t ⊢
        norm_num at t ⊢
        rw [show a+1+1 = a+2 from rfl] at t
        linarith [e0 a,e0 (a+1),e0 (a+2),e0 (a+1+2)]
      · simp only [Finset.sum_range_succ,Finset.sum_range_zero] at t ⊢
        norm_num at t ⊢
        rw [show a+1+1 = a+2 from rfl,show a+1+2 = a+3 from rfl] at t
        linarith [e0 a,e0 (a+1),e0 (a+2),e0 (a+3),e0 (a+1+3)]
    · obtain ⟨r,rfl⟩ : ∃ r, i = r+4 := ⟨i-4,by omega⟩
      have t := two_six a u (r+4) (by omega)
      rw [Nat.add_sub_cancel] at t
      have b := ih r (by omega) (hq.trans (qw_anti a u (by omega)))
      have c1 := mul_le_mul (sub_le_sub_left hq 1) b (Dw_nonneg _ _ _) p
      have c2 : (1-q)*(2*∑ s ∈ Finset.range (r+2), (1-q)^(s/5)*Lc.Cut.eta (a+1+r-s)) ≤
          2*∑ s ∈ Finset.range (r+2), (1-q)^((4+s)/5)*Lc.Cut.eta (a+1+(r+4)-(4+s)) := by
        rw [← mul_assoc,mul_comm (1-q) 2,mul_assoc,Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) zero_le_two
        rw [show a+1+(r+4)-(4+s) = a+1+r-s by omega,← mul_assoc,← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p (by linarith) (by omega)) (e0 _)
      rw [show r+4+2 = 4+(r+2) by omega,Finset.sum_range_add]
      simp only [Finset.sum_range_succ (n := 3),Finset.sum_range_succ (n := 2),
        Finset.sum_range_succ (n := 1),Finset.sum_range_succ (n := 0),Finset.sum_range_zero]
      norm_num
      rw [show a+(r+4)-1 = a+1+(r+4)-2 by omega] at t
      linarith [e0 (a+1+(r+3)),e0 (a+1+(r+4)-3),e0 (a+1+(r+4)),e0 (a+1+(r+4)-2)]

/-- (3.2). -/
theorem three_two (hk : 8 ≤ k) (hc : k ≤ a+1+i) (u : Ray) :
    qw a u i*Dw a u i ≤ 10*st (fk k) (a+1+i)+5*(0.892:ℝ)^(a+1+i) := by
  have q0 := (qw_pos a u i).le
  have q1 := qw_le a u i
  have s0 := fs_nonneg k (a+1+i)
  have r0 : (0:ℝ) ≤ (0.892:ℝ)^(a+1+i) := by positivity
  by_cases c : a+1+i ≤ 4*a
  · have t := mul_le_mul_of_nonneg_left (three_three a u q0 q1 i le_rfl) q0
    set q := qw a u i
    have p : 0 ≤ 1-q := by linarith
    have e : q*(2*∑ s ∈ Finset.range (i+2), (1-q)^(s/5)*Lc.Cut.eta (a+1+i-s)) =
        2*∑ s ∈ Finset.range (i+2), q*(1-q)^(s/5)*fk k (a+1+i-s) := by
      rw [mul_left_comm,Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun s hs => ?_)
      rw [fk_eq (by have := Finset.mem_range.1 hs; omega),mul_assoc]
    have b := abel (κ := fun s => q*(1-q)^(s/5)) (F := fun s => fk k (a+1+i-s)) (c := st (fk k) (a+1+i))
      (fun s => by positivity)
      (fun s t h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p (by linarith)
        (Nat.div_le_div_right h)) q0) (fun s => sum_le_st (fk_two k) _ s) (i+2)
    have b2 := mul_le_mul_of_nonneg_left (five_sum q0 q1 (i+2)) s0
    rw [e] at t
    linarith
  · have d := Dw_two a u i
    have l1 : Lw a u ≤ 2^a := by unfold Lw; exact_mod_cast ex_le a u
    have l0 := Lw_pos a u
    have m0 := Mw_pos a u i
    have m1 : (4/3:ℝ)^(a+1+i-3) ≤ Mw a u i := ex_ge _ (by omega)
    set h := a+1+i with hh
    have x1 : qw a u i ≤ 2^a*(3/4:ℝ)^(h-3) := by
      unfold qw
      rw [div_le_iff₀ (by linarith)]
      have e : (3/4:ℝ)^(h-3)*(4/3:ℝ)^(h-3) = 1 := by rw [← mul_pow]; norm_num
      have := mul_le_mul_of_nonneg_left m1 (by positivity : (0:ℝ) ≤ 2^a*(3/4:ℝ)^(h-3))
      rw [mul_assoc,e] at this
      have : 0 ≤ (2:ℝ)^a*(3/4:ℝ)^(h-3)*Lw a u := by positivity
      linarith
    have x2 : 2*(2^a*(3/4:ℝ)^(h-3)) ≤ 5*(0.892:ℝ)^h := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      have y1 : ((2:ℝ)^a)^4 ≤ 2^h := by
        rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
      have y2 : (3/4:ℝ)^(h-3) = (3/4)^h*(4/3)^3 := by
        obtain ⟨r,hr⟩ : ∃ r, h = r+3 := ⟨h-3,by omega⟩
        rw [hr,Nat.add_sub_cancel,pow_add]; ring
      have y3 : (2:ℝ)^h*((3/4)^4)^h ≤ ((0.892:ℝ)^4)^h := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) h
      have y4 : (0:ℝ) ≤ ((0.892:ℝ)^4)^h := by positivity
      have y5 := mul_le_mul_of_nonneg_right y1 (by positivity : (0:ℝ) ≤ ((3/4:ℝ)^4)^h)
      rw [y2]
      have e1 : (2*(2^a*((3/4:ℝ)^h*(4/3)^3)))^4 = (16*(4/3:ℝ)^12)*(((2:ℝ)^a)^4*((3/4:ℝ)^4)^h) := by
        rw [← pow_mul (3/4:ℝ) 4 h,mul_comm 4 h,pow_mul (3/4:ℝ) h 4]; ring
      have e2 : (5*(0.892:ℝ)^h)^4 = 625*((0.892:ℝ)^4)^h := by
        rw [← pow_mul (0.892:ℝ) 4 h,mul_comm 4 h,pow_mul (0.892:ℝ) h 4]; ring
      rw [e1,e2]
      have := mul_le_mul_of_nonneg_left (y5.trans y3) (by positivity : (0:ℝ) ≤ 16*(4/3:ℝ)^12)
      have c1 : (16:ℝ)*(4/3:ℝ)^12 ≤ 625 := by norm_num
      have := mul_le_mul_of_nonneg_right c1 y4
      linarith
    have := mul_le_mul x1 d (Dw_nonneg _ _ _) (by positivity)
    linarith

/-! ### The partition -/

/-- The ordered binary partitions of §3. -/
inductive Pt (k : ℕ) (Δ : ℕ → ℝ) (m : ℕ) : ℕ → List Bool → Prop
  | block (N : ℕ) (w : List Bool) (h0 : w ≠ []) (h : w.length ≤ m) : Pt k Δ m N w
  | split (N n : ℕ) (u v : List Bool) (h1 : n < N) (h2 : k ≤ n/2) (h3 : |be u-be v| ≤ Δ (n/2))
      (hu : Pt k Δ m n u) (hv : Pt k Δ m n v) : Pt k Δ m N (u++v)

lemma Pt.mono (h : Pt k Δ m n w) (g : n ≤ N) : Pt k Δ m N w := by
  cases h with
  | block _ _ h0 h => exact .block _ _ h0 h
  | split _ l u v h1 h2 h3 hu hv => exact .split _ l u v (h1.trans_le g) h2 h3 hu hv

lemma Pt.ne (h : Pt k Δ m n w) : w ≠ [] := by
  induction h with
  | block _ _ h0 _ => exact h0
  | split _ _ _ _ _ _ _ _ _ hu _ => exact append_ne_nil_of_left_ne_nil hu _

lemma Pt.reverse (h : Pt k Δ m n w) : Pt k Δ m n w.reverse := by
  induction h with
  | block _ _ h0 h => exact .block _ _ (by simpa using h0) (by simpa using h)
  | split _ _ _ _ h1 h2 h3 _ _ hu hv =>
    rw [reverse_append]
    exact .split _ _ _ _ h1 h2 (by rwa [be_reverse,be_reverse,abs_sub_comm]) hv hu

lemma ex_ne (n : ℕ) (y : Ray) : ex n y ≠ [] := length_pos_iff.1 (by exact_mod_cast ex_pos n y)

/-- The chain WR_0, WR_1, …; b is the height of R_0. -/
lemma chain {W : List Bool} {R Z : ℕ → List Bool} {b : ℕ} (hW : W ≠ []) (lW : W.length ≤ 2^b)
    (hR : ∀ i, R (i+1) = R i++Z i) (lR : ∀ i, (R i).length ≤ 2^(b+i))
    (st0 : k ≤ b → |be W-be (R 0)| ≤ Dl k b ∧ Pt k (Dl k) (2^(k+1)) (2*b) W ∧
      Pt k (Dl k) (2^(k+1)) (2*b) (R 0))
    (st1 : ∀ i, k ≤ b+i → |be (W++R i)-be (Z i)| ≤ Dl k (b+i))
    (i : ℕ) (hZ : ∀ t < i, Pt k (Dl k) (2^(k+1)) (2*(b+t)) (Z t)) :
    Pt k (Dl k) (2^(k+1)) (2*(b+i)+1) (W++R i) := by
  have bl : ∀ i, b+i ≤ k → (W++R i).length ≤ 2^(k+1) := fun i h => by
    have a1 := lW.trans (Nat.pow_le_pow_right two_pos (show b ≤ k by omega))
    have a2 := (lR i).trans (Nat.pow_le_pow_right two_pos h)
    rw [length_append,pow_succ]; omega
  induction i with
  | zero =>
    by_cases c : k ≤ b
    · obtain ⟨x,y,z⟩ := st0 c
      refine .split _ (2*b) _ _ (by omega) (by omega) ?_ y z
      rwa [Nat.mul_div_cancel_left _ two_pos]
    · exact .block _ _ (append_ne_nil_of_left_ne_nil hW _) (bl 0 (by omega))
  | succ i ih =>
    by_cases c : k ≤ b+i
    · have d : (2*(b+i)+1)/2 = b+i := by omega
      rw [hR,← append_assoc]
      refine .split _ (2*(b+i)+1) _ _ (by omega) (by omega) ?_ (ih fun t ht => hZ t (by omega))
        ((hZ i (by omega)).mono (by omega))
      rw [d]; exact st1 i c
    · exact .block _ _ (append_ne_nil_of_left_ne_nil hW _) (bl (i+1) (by omega))

lemma sib (h : ℕ) (hk : k ≤ 4*h) : Lc.Cut.eta h ≤ st (fk k) h := by
  rw [← fk_eq hk]; exact le_st (fk_two k) h

/-- The split of WR_{i+1}, from (3.2). -/
lemma split_le {W R Z : List Bool} (hR : R ≠ []) {h : ℕ} (hk : k ≤ h)
    (h1 : (W.length:ℝ)/(W.length+R.length)*|be W-be R| ≤ 10*st (fk k) h+5*(0.892:ℝ)^h)
    (h2 : |be R-be Z| ≤ Lc.Cut.eta h) : |be (W++R)-be Z| ≤ Dl k h := by
  have a := abs_sub_le (be (W++R)) (be R) (be Z)
  have p : (0:ℝ) ≤ (W.length:ℝ)/(W.length+R.length) := by positivity
  rw [be_second hR,abs_mul,abs_of_nonneg p] at a
  have := sib h (k := k) (by omega)
  unfold Dl; linarith

/-- A letter 2 with two children 11, the first of which waits. -/
lemma wait_split (hk : 8 ≤ k) (l a : ℕ) (u : Ray)
    (ih : ∀ n < a+l+3, ∀ y, Pt k (Dl k) (2^(k+1)) (2*n) (ex n y)) :
    Pt k (Dl k) (2^(k+1)) (2*(a+l+3)) (ex (a+l+3) (cf (l+2) (co true u))) := by
  have e : ex (a+l+3) (cf (l+2) (co true u)) = ex a u++Rw a u l := by
    rw [cf_succ,ex_f,g_cf,ct_succ]
    congr 1
    · rw [show a+l+2 = a+1+(l+1) by omega,wait_ex]; rfl
    · rw [g1t,show a+l+2 = a+1+l+1 by omega]; rfl
  rw [e]
  refine (chain (k := k) (b := a+1) (Z := fun i => ex (a+1+i) (Lc.g true (ct i (co false (Lc.g true u)))))
    (ex_ne a u) ((ex_le a u).trans (Nat.pow_le_pow_right two_pos (by omega))) (Rw_succ a u)
    (fun i => ex_le _ _) (fun c => ⟨?_,?_,?_⟩) (fun i c => ?_) l fun t ht => ih _ (by omega) _).mono (by omega)
  · have t := two_two a u
    have x := sum_le_st (fk_two k) (a+1) 2
    rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.sub_zero,Nat.add_sub_cancel,
      fk_eq (by omega),fk_eq (by omega)] at x
    have := fs_nonneg k (a+1)
    have r0 : (0:ℝ) ≤ (0.892:ℝ)^(a+1) := by positivity
    rw [abs_sub_comm]
    unfold Dl
    push_cast at x
    exact t.trans (by linarith)
  · exact (ih a (by omega) u).mono (by omega)
  · exact ih (a+1) (by omega) _
  · refine split_le (ex_ne _ _) c ?_ ?_
    · rw [abs_sub_comm]; exact three_two hk c u
    · rw [abs_sub_comm]; exact psi_g2 _ _

/-- A letter 2 with two children 11, the first of which stays single down to height 0. -/
lemma single_split (hk : 8 ≤ k) (j : ℕ) (z : Ray)
    (ih : ∀ n < j+2, ∀ y, Pt k (Dl k) (2^(k+1)) (2*n) (ex n y)) :
    Pt k (Dl k) (2^(k+1)) (2*(j+2)) (ex (j+2) (cf (j+2) z)) := by
  have e : ex (j+2) (cf (j+2) z) = [false]++ex j (ct j (Lc.g false z)) := by
    rw [cf_succ,ex_f,g_cf,ct_succ]
    congr 1
    have := wait_ex (j+1) 0 z
    rw [Nat.zero_add] at this; exact this
  rw [e]
  refine (chain (k := k) (b := 0) (W := [false]) (R := fun i => ex i (ct i (Lc.g false z)))
    (Z := fun i => ex i (Lc.g true (ct i (Lc.g false z))))
    (by simp) (by simp) (fun i => ?_) (fun i => ?_) (fun c => by omega) (fun i c => ?_) j
    fun t ht => ?_).mono (by omega)
  · rw [ct_succ]; exact ex_t _ _
  · rw [Nat.zero_add]; exact ex_le _ _
  · rw [Nat.zero_add] at c ⊢
    refine split_le (ex_ne _ _) c ?_ ?_
    · have m1 := ex_ge (ct i (Lc.g false z)) (show 3 ≤ i by omega)
      have m0 := ex_pos i (ct i (Lc.g false z))
      have d1 := abs_sub (be [false]) (be (ex i (ct i (Lc.g false z))))
      have d2 := be_abs [false]
      have d3 := be_abs (ex i (ct i (Lc.g false z)))
      have s0 := fs_nonneg k i
      have x1 : (([false]:List Bool).length:ℝ)/(([false]:List Bool).length+(ex i (ct i (Lc.g false z))).length) ≤
          (3/4:ℝ)^(i-3) := by
        rw [length_singleton,Nat.cast_one,div_le_iff₀ (by positivity)]
        have e : (3/4:ℝ)^(i-3)*(4/3:ℝ)^(i-3) = 1 := by rw [← mul_pow]; norm_num
        have := mul_le_mul_of_nonneg_left m1 (by positivity : (0:ℝ) ≤ (3/4:ℝ)^(i-3))
        have : (0:ℝ) ≤ (3/4:ℝ)^(i-3) := by positivity
        linarith
      have x2 : 2*(3/4:ℝ)^(i-3) ≤ 5*(0.892:ℝ)^i := by
        obtain ⟨r,rfl⟩ : ∃ r, i = r+3 := ⟨i-3,by omega⟩
        rw [Nat.add_sub_cancel,pow_add]
        have := pow_le_pow_left₀ (by norm_num) (by norm_num : (3/4:ℝ) ≤ 0.892) r
        have : (0:ℝ) ≤ (3/4:ℝ)^r := by positivity
        have c1 : (2:ℝ) ≤ 5*(0.892:ℝ)^3 := by norm_num
        have := mul_le_mul_of_nonneg_right c1 (by positivity : (0:ℝ) ≤ (0.892:ℝ)^r)
        linarith
      have := mul_le_mul x1 (d1.trans (add_le_add d2 d3)) (abs_nonneg _) (by positivity)
      linarith
    · rw [abs_sub_comm]; exact psi_g2 _ _
  · rw [Nat.zero_add]; exact ih t (by omega) _

lemma run_split (y : Ray) (j : ℕ) : (∃ l < j, ∃ u, y = cf l (co true u)) ∨ ∃ z, Ag j y (cf j z) := by
  induction j generalizing y with
  | zero => exact .inr ⟨y,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    rcases split y with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rcases ih u with ⟨l,hl,v,rfl⟩ | ⟨z,hz⟩
      · exact .inl ⟨l+1,by omega,v,(cf_succ _ _).symm⟩
      · refine .inr ⟨z,fun i hi => ?_⟩
        rw [cf_succ]
        cases i with
        | zero => rfl
        | succ i => exact hz i (by omega)
    · exact .inl ⟨0,by omega,u,rfl⟩

/-- **Lemma 4.** Every 2-tile of height n has the partition. -/
theorem lemma_four (hk : 8 ≤ k) (n : ℕ) : ∀ y, Pt k (Dl k) (2^(k+1)) (2*n) (ex n y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y
  by_cases c : n ≤ k
  · exact .block _ _ (ex_ne n y) ((ex_le n y).trans (Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  have main : ∀ x : Ray, x 0 = false → Pt k (Dl k) (2^(k+1)) (2*(j+2)) (ex (j+2) (co false x)) := by
    intro x hx
    rcases run_split (co false x) (j+2) with ⟨l,hl,u,e⟩ | ⟨z,hz⟩
    · match l,hl,e with
      | 0,_,e => exact absurd (congrFun e 0) (by simp [cf,co])
      | 1,_,e =>
        have := congrFun e 1
        exact absurd (hx.symm.trans this) (by simp [cf,co])
      | l+2,hl,e =>
        obtain ⟨a,rfl⟩ : ∃ a, j = a+l+1 := ⟨j-l-1,by omega⟩
        rw [e]; exact wait_split hk l a u ih
    · rw [show ex (j+2) (co false x) = ex (j+2) (cf (j+2) z) from Ex_congr _ _ hz]
      exact single_split hk j z ih
  rcases split y with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · rcases hx : x 0 with _ | _
    · exact main x hx
    · have e := ex_rev (j+2) (co false x)
      rw [g2f,C_co,Bool.not_true] at e
      rw [← reverse_reverse (ex (j+2) (co false x)),← e]
      refine (main _ ?_).reverse
      obtain ⟨v,rfl⟩ : ∃ v, x = co true v := ⟨tl x,by rw [← hx,co_tl]⟩
      rw [g1t,g1f]; rfl
  · rw [ex_t]
    have d : (2*(j+1)+1)/2 = j+1 := by omega
    refine .split _ (2*(j+1)+1) _ _ (by omega) (by omega) ?_ ((ih _ (by omega) _).mono (by omega))
      ((ih _ (by omega) _).mono (by omega))
    rw [d,abs_sub_comm]
    have t := psi_g2 (j+1) x
    have := sib (k := k) (j+1) (by omega)
    have := fs_nonneg k (j+1)
    have r0 : (0:ℝ) ≤ (0.892:ℝ)^(j+1) := by positivity
    unfold Dl
    exact t.trans (by linarith)

end Kol.Rm
