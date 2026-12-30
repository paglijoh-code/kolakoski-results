import WmSep

/-!
# structure/self-reading-model, Section 5: the sums (6)
-/

namespace Kol.Wm
open Finset

variable {D j1 : ℕ} {X : St}

/-- The column of x begins with u₀, …, u_i. -/
def Dig (W : ℕ → Bool) (i : ℕ) (u : ℕ → Bool) (x : ℕ) : Prop := ∀ m ≤ i, (it W m x).bodd = u m

open Classical in
/-- The sum of (−1)^(P^(i+1)(x)) over the cuts x < N with the letter a behind them and with the digits u₀, …, u_i. -/
noncomputable def SS (W : ℕ → Bool) (i : ℕ) (a : Bool) (u : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ x ∈ range N with W x = a ∧ Dig W i u x, sg (it W (i+1) x).bodd

lemma sum_sg_le {s : Finset ℕ} (f : ℕ → Bool) : |∑ x ∈ s, sg (f x)| ≤ #s := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [sg_abs]

section
variable (h : Full (par D j1) X)
include h

lemma Full.A5 (l : ℕ) : 5*A X.W l ≤ 4*A X.W (l+1) := by
  have a := A_ge X.W l
  have g := (h.pre (l+1)).noTr
  have t := grow_it (W := X.W) g (p := 0) (q := A X.W l) (g := A X.W l-2) (by omega) 1 (by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact A_mono X.W (show l ≤ l+1+1 by omega))
  rw [(it_01 (h.pre 0).1 1).1] at t
  change _ ≤ 3^1*(A X.W l |> fun q => it X.W 1 q-0) at t
  have e : it X.W 1 (A X.W l) = A X.W (l+1) := (A_succ _ _).symm
  simp only [e] at t
  omega

/-- The cuts of level m that are not open. -/
lemma Full.closed_le (m : ℕ) (N : ℕ) [DecidablePred fun y => A X.W m ≤ y ∧ ¬ Opn X.B y] (hN : N ≤ A X.W (m+1)) :
    #{y ∈ range N | A X.W m ≤ y ∧ ¬ Opn X.B y} ≤ 33*nB X (A X.W m) (A X.W (m+1)) := by
  classical
  have bl : ∀ b, ∃ b', ∀ b'', Nx X.B b b'' → b'' = b' := by
    intro b
    by_cases c : ∃ b', Nx X.B b b'
    · obtain ⟨b',k⟩ := c
      refine ⟨b',fun b'' k' => ?_⟩
      rcases Nat.lt_trichotomy b'' b' with q | q | q
      · exact absurd k'.2.1 (k.2.2.2 b'' k'.2.2.1 q)
      · exact q
      · exact absurd k.2.1 (k'.2.2.2 b' k.2.2.1 q)
    · exact ⟨0,fun b'' k => absurd ⟨b'',k⟩ c⟩
  choose e he using bl
  have ch : ∀ y, ∃ b c, A X.W m ≤ y → ¬ Opn X.B y → X.B b ∧ A X.W m ≤ b ∧ b ≤ y ∧ c < 33 ∧
      ((c < 21 ∧ y = b+c) ∨ (21 ≤ c ∧ y+c = e b+20 ∧ y < e b)) := by
    intro y
    by_cases c : A X.W m ≤ y ∧ ¬ Opn X.B y
    swap
    · exact ⟨0,0,fun a b => absurd ⟨a,b⟩ c⟩
    obtain ⟨c1,c2⟩ := c
    obtain ⟨b,b',k,k1,k2,k3⟩ := h.nx ((A_ge _ _).trans c1)
    have k5 : A X.W m ≤ b := by
      by_contra f; exact k.2.2.2 (A X.W m) (by omega) (by omega) ((h.pre m).bA (by omega))
    have q := he b b' k
    by_cases d1 : y < b+21
    · exact ⟨b,y-b,fun _ _ => ⟨k.1,k5,k2,by omega,Or.inl ⟨by omega,by omega⟩⟩⟩
    have d2 : b' < y+12 := by
      by_contra f
      exact c2 ⟨b,b',k,by omega,by omega⟩
    exact ⟨b,b'+20-y,fun _ _ => ⟨k.1,k5,k2,by omega,Or.inr ⟨by omega,by omega,by omega⟩⟩⟩
  choose b c hz using ch
  have : #{y ∈ range N | A X.W m ≤ y ∧ ¬ Opn X.B y} ≤ #({b ∈ Ico (A X.W m) (A X.W (m+1)) | X.B b} ×ˢ range 33) := by
    refine card_le_card_of_injOn (fun p => (b p,c p)) (fun p hp => ?_) fun p hp q hq ee => ?_
    · obtain ⟨p1,p2,p3⟩ := mem_filter.1 hp
      have p1 := mem_range.1 p1
      obtain ⟨a2,a3,a4,a5,-⟩ := hz p p2 p3
      exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_Ico.2 ⟨a3,by change b p < _; omega⟩,a2⟩,mem_range.2 a5⟩)
    · obtain ⟨p1,p2,p3⟩ := mem_filter.1 hp
      obtain ⟨-,-,-,-,a5⟩ := hz p p2 p3
      obtain ⟨q1,q2,q3⟩ := mem_filter.1 hq
      obtain ⟨-,-,-,-,c5⟩ := hz q q2 q3
      simp only [Prod.mk.injEq] at ee
      obtain ⟨e1,e2⟩ := ee
      rw [← e1,← e2] at c5
      omega
  rw [card_product,card_range] at this
  unfold nB; omega

/-- The number of blocks in the level m. -/
lemma Full.nB_level : ∃ C > 0, ∀ m : ℕ, 1 ≤ m → (nB X (A X.W m) (A X.W (m+1)) : ℝ) ≤ C*(A X.W (m+1)/(m:ℝ)^D) := by
  obtain ⟨c,c0,hc⟩ := h.nB_sparse
  refine ⟨4^D/c+4^D*D.factorial,by positivity,fun m m1 => ?_⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  have g := (h.pre m).A_grow' (j := m) (by omega)
  have e : Real.exp ((m:ℝ)/4) ≤ A X.W m := by
    refine le_trans ?_ g
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
    have c : (1:ℝ)/4 ≤ Real.log (4/3) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num); norm_num at this ⊢; linarith
    nlinarith
  have a384 : 384 ≤ A X.W m := by rw [← (h.pre 0).1.A1]; exact A_mono _ m1
  have mo := A_mono X.W (show m ≤ m+1 by omega)
  have s := hc (m/4) (by positivity) _ _ a384 mo e
  have q : ((m:ℝ)/4)^D ≤ D.factorial*A X.W (m+1) := by
    have := Real.pow_div_factorial_le_exp ((m:ℝ)/4) (by positivity) D
    rw [div_le_iff₀ (by positivity),mul_comm] at this
    exact this.trans (by gcongr; exact e.trans (by exact_mod_cast mo))
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M = A X.W (m+1) := ⟨_,rfl⟩
  rw [← hM] at s q ⊢
  have P : 0 < ((m:ℝ)/4)^D := by positivity
  have r : (nB X (A X.W m) (A X.W (m+1)) : ℝ) ≤ (M/c+D.factorial*M)/((m:ℝ)/4)^D := by
    rw [le_div_iff₀ P]
    have : (nB X (A X.W m) (A X.W (m+1)) : ℝ)*(c*((m:ℝ)/4)^D) ≤ M+c*(D.factorial*M) := by
      have := mul_le_mul_of_nonneg_left q c0.le
      have : (0:ℝ) ≤ A X.W m := Nat.cast_nonneg _
      linarith
    have t : (nB X (A X.W m) (A X.W (m+1)) : ℝ)*((m:ℝ)/4)^D*c ≤ (M/c+D.factorial*M)*c := by
      have : (M/c+D.factorial*M)*c = M+c*(D.factorial*M) := by field_simp
      linarith
    exact le_of_mul_le_mul_right t c0
  refine r.trans (le_of_eq ?_)
  rw [div_pow]; field_simp

open Classical in
/-- The part of (6) in the level l. -/
lemma Full.part : ∃ C > 0, ∀ l i : ℕ, 1 ≤ l → j1+1 ≤ l → i ≤ D*Nat.clog 2 l → ∀ a u N,
    |∑ x ∈ range N with (A X.W l ≤ x ∧ x < A X.W (l+1)) ∧ X.W x = a ∧ Dig X.W i u x, sg (it X.W (i+1) x).bodd| ≤
      C*2^i*(A X.W l/(l:ℝ)^D) := by
  obtain ⟨C,C0,hC⟩ := h.nB_level
  refine ⟨2*(1+33*C),by positivity,fun l i l1 lj hi a u N => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, j+1 = l+i := ⟨l+i-1,by omega⟩
  have dp : i ≤ dep (par D j1) j := by
    refine hi.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega)))
  have t := (h.tst j (by change j1 ≤ j; omega)).one i dp (by omega) a u N
  have e1 : j+1-i = l := by omega
  have e2 : j+2 = l+i+1 := by omega
  rw [e2] at t
  set F := {x ∈ range N | (A X.W l ≤ x ∧ x < A X.W (l+1)) ∧ X.W x = a ∧ Dig X.W i u x} with hF
  have s1 : tset X j i a u N = {x ∈ F | Opn X.B (it X.W i x)} := by
    ext x
    unfold tset
    rw [e1,hF]
    simp only [mem_filter]
    constructor
    · rintro ⟨q1,q2,q3,q4,q5,q6⟩
      exact ⟨⟨q1,⟨q2,q3⟩,q4,q5⟩,q6⟩
    · rintro ⟨⟨q1,⟨q2,q3⟩,q4,q5⟩,q6⟩
      exact ⟨q1,q2,q3,q4,q5,q6⟩
  have s2 := sum_filter_add_sum_filter_not F (fun x => Opn X.B (it X.W i x)) fun x => sg (it X.W (i+1) x).bodd
  rw [← s1] at s2
  have s3 : #{x ∈ F | ¬ Opn X.B (it X.W i x)} ≤ 33*nB X (A X.W (l+i)) (A X.W (l+i+1)) := by
    refine le_trans ?_ (h.closed_le (l+i) (A X.W (l+i+1)) le_rfl)
    refine card_le_card_of_injOn (it X.W i) (fun x hx => ?_) ((it_strict i).injective.injOn)
    obtain ⟨hx,o⟩ := mem_filter.1 hx
    obtain ⟨-,⟨r1,r2⟩,-⟩ := mem_filter.1 hx
    obtain ⟨r3,r4⟩ := it_range r1 r2 i
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 r4,r3,o⟩)
  have s4 := sum_sg_le (s := {x ∈ F | ¬ Opn X.B (it X.W i x)}) fun x => (it X.W (i+1) x).bodd
  have b := hC (l+i) (by omega)
  have l0 : (0:ℝ) < l := by exact_mod_cast l1
  have q : (A X.W (l+i+1) : ℝ)/((l+i : ℕ):ℝ)^D ≤ 2*2^i*(A X.W l/(l:ℝ)^D) := by
    have a1 : (A X.W (l+i+1) : ℝ) ≤ 2^(i+1)*A X.W l := by
      have := it_le (W := X.W) (i+1) (A X.W l)
      rw [← A_add,show i+1+l = l+i+1 by ring] at this
      exact_mod_cast this
    calc _ ≤ (2^(i+1)*A X.W l : ℝ)/(l:ℝ)^D := by
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) i]
      _ = _ := by rw [pow_succ]; ring
  have t' : |∑ x ∈ tset X j i a u N, sg (it X.W (i+1) x).bodd| ≤ (A X.W (l+i+1) : ℝ)/((l+i : ℕ):ℝ)^D := by
    have : ((l+i : ℕ):ℝ) = (j:ℝ)+1 := by rw [← hj]; push_cast; rfl
    rw [this]; exact t
  rw [← s2]
  refine (abs_add_le _ _).trans ?_
  have s3' : (#{x ∈ F | ¬ Opn X.B (it X.W i x)} : ℝ) ≤ 33*(C*(A X.W (l+i+1)/((l+i : ℕ):ℝ)^D)) := by
    refine le_trans (by exact_mod_cast s3) (?_ : (33:ℝ)*(nB X (A X.W (l+i)) (A X.W (l+i+1)) : ℝ) ≤ _)
    gcongr
  calc _ ≤ (1+33*C)*((A X.W (l+i+1) : ℝ)/((l+i : ℕ):ℝ)^D) := by linarith
    _ ≤ (1+33*C)*(2*2^i*(A X.W l/(l:ℝ)^D)) := by gcongr
    _ = _ := by ring

/-- (6), in terms of the level L of N. -/
theorem Full.six : ∃ C > 0, ∀ L i : ℕ, 2*(j1+1) ≤ L → i ≤ D*Nat.clog 2 (L/2) → ∀ a u N,
    A X.W L ≤ N → N < A X.W (L+1) → |SS X.W i a u N| ≤ C*2^i*(N/(L:ℝ)^D) := by
  classical
  obtain ⟨C,C0,hC⟩ := h.part
  refine ⟨10^D*D.factorial+5*C*4^D,by positivity,fun L i hL hi a u N N1 N2 => ?_⟩
  set M := L/2 with hM
  have L0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have ML : (L:ℝ) ≤ 4*M := by exact_mod_cast (by omega : L ≤ 4*M)
  set K := C*2^i/(M:ℝ)^D with hK
  have K0 : 0 ≤ K := by positivity
  have key : ∀ n, M+n ≤ L → |∑ x ∈ range N with x < A X.W (M+n+1) ∧ X.W x = a ∧ Dig X.W i u x,
      sg (it X.W (i+1) x).bodd| ≤ A X.W M+K*(5*A X.W (M+n)) := by
    have pt : ∀ l, M ≤ l → |∑ x ∈ range N with (A X.W l ≤ x ∧ x < A X.W (l+1)) ∧ X.W x = a ∧ Dig X.W i u x,
        sg (it X.W (i+1) x).bodd| ≤ K*A X.W l := by
      intro l hl
      refine (hC l i (by omega) (by omega) (hi.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 hl))) a u N).trans ?_
      have : (M:ℝ) ≤ l := by exact_mod_cast hl
      calc C*2^i*(A X.W l/(l:ℝ)^D) ≤ C*2^i*(A X.W l/(M:ℝ)^D) := by gcongr
        _ = _ := by rw [hK]; ring
    have sp : ∀ l, ∑ x ∈ range N with x < A X.W (l+1) ∧ X.W x = a ∧ Dig X.W i u x, sg (it X.W (i+1) x).bodd =
        ∑ x ∈ range N with x < A X.W l ∧ X.W x = a ∧ Dig X.W i u x, sg (it X.W (i+1) x).bodd+
        ∑ x ∈ range N with (A X.W l ≤ x ∧ x < A X.W (l+1)) ∧ X.W x = a ∧ Dig X.W i u x, sg (it X.W (i+1) x).bodd := by
      intro l
      rw [← sum_union]
      · congr 1
        have := A_mono X.W (show l ≤ l+1 by omega)
        ext x
        simp only [mem_filter,mem_union,mem_range]
        constructor
        · rintro ⟨q1,q2,q3⟩
          rcases Nat.lt_or_ge x (A X.W l) with q | q
          · exact Or.inl ⟨q1,q,q3⟩
          · exact Or.inr ⟨q1,⟨q,q2⟩,q3⟩
        · rintro (⟨q1,q2,q3⟩ | ⟨q1,⟨-,q2⟩,q3⟩)
          · exact ⟨q1,by omega,q3⟩
          · exact ⟨q1,q2,q3⟩
      · refine disjoint_left.2 fun x hx hx' => ?_
        have := (mem_filter.1 hx).2.1
        have := (mem_filter.1 hx').2.1.1
        omega
    intro n
    induction n with
    | zero =>
      intro _
      rw [sp M]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (sum_sg_le _).trans ?_
        have : #{x ∈ range N | x < A X.W M ∧ X.W x = a ∧ Dig X.W i u x} ≤ #(range (A X.W M)) := by
          refine card_le_card fun x hx => ?_
          exact mem_range.2 (mem_filter.1 hx).2.1
        rw [card_range] at this
        exact_mod_cast this
      · refine (pt M le_rfl).trans ?_
        have : (0:ℝ) ≤ A X.W M := Nat.cast_nonneg _
        rw [add_zero]; gcongr; linarith
    | succ n ih =>
      intro hn
      have i1 := ih (by omega)
      rw [← add_assoc,sp (M+n+1)]
      refine (abs_add_le _ _).trans ?_
      have i2 := pt (M+n+1) (by omega)
      have i3 : (5:ℝ)*A X.W (M+n) ≤ 4*A X.W (M+n+1) := by exact_mod_cast h.A5 (M+n)
      have := mul_le_mul_of_nonneg_left i3 K0
      nlinarith
  have k := key (L-M) (by omega)
  rw [show M+(L-M) = L by omega] at k
  have e : SS X.W i a u N = ∑ x ∈ range N with x < A X.W (L+1) ∧ X.W x = a ∧ Dig X.W i u x,
      sg (it X.W (i+1) x).bodd := by
    unfold SS
    refine sum_congr (filter_congr fun x hx => ?_) fun _ _ => rfl
    have := mem_range.1 hx
    exact ⟨fun f => ⟨by omega,f⟩,fun f => f.2⟩
  rw [e]
  refine k.trans ?_
  have g1 : ∀ n, (5:ℝ)^n*A X.W M ≤ 4^n*A X.W (M+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have i3 : (5:ℝ)*A X.W (M+n) ≤ 4*A X.W (M+n+1) := by exact_mod_cast h.A5 (M+n)
      have := mul_le_mul_of_nonneg_left i3 (show (0:ℝ) ≤ 4^n by positivity)
      rw [pow_succ,pow_succ,← add_assoc]; linarith
  have g2 := g1 (L-M)
  rw [show M+(L-M) = L by omega] at g2
  have N1' : (A X.W L : ℝ) ≤ N := by exact_mod_cast N1
  have g3 : (A X.W M : ℝ) ≤ 10^D*D.factorial*(N/(L:ℝ)^D) := by
    have a1 : ((L:ℝ)/10)^D ≤ D.factorial*((5:ℝ)/4)^(L-M) := by
      have := Real.pow_div_factorial_le_exp ((L:ℝ)/10) (by positivity) D
      rw [div_le_iff₀ (by positivity),mul_comm] at this
      refine this.trans ?_
      gcongr
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
      have c : (1:ℝ)/5 ≤ Real.log (5/4) := by
        have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 5/4 by norm_num); norm_num at this ⊢; linarith
      have : (L:ℝ) ≤ 2*((L-M : ℕ):ℝ) := by exact_mod_cast (by omega : L ≤ 2*(L-M))
      nlinarith
    have a2 : ((5:ℝ)/4)^(L-M)*A X.W M ≤ N := by
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [show (0:ℝ) < 4^(L-M) by positivity]
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc (A X.W M : ℝ)*(L:ℝ)^D = 10^D*(((L:ℝ)/10)^D*A X.W M) := by rw [div_pow]; field_simp
      _ ≤ 10^D*(D.factorial*((5:ℝ)/4)^(L-M)*A X.W M) := by gcongr
      _ = 10^D*D.factorial*(((5:ℝ)/4)^(L-M)*A X.W M) := by ring
      _ ≤ _ := by gcongr
  have g4 : K*(5*A X.W L) ≤ 5*C*4^D*2^i*(N/(L:ℝ)^D) := by
    have : K ≤ C*2^i*4^D/(L:ℝ)^D := by
      rw [hK,div_le_div_iff₀ (by positivity) (by positivity)]
      have : (L:ℝ)^D ≤ 4^D*(M:ℝ)^D := by rw [← mul_pow]; gcongr
      nlinarith [show 0 < C*2^i by positivity]
    calc _ ≤ (C*2^i*4^D/(L:ℝ)^D)*(5*N) := by gcongr
      _ = _ := by ring
  have g5 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have g6 : 10^D*D.factorial*(N/(L:ℝ)^D) ≤ 10^D*D.factorial*2^i*(N/(L:ℝ)^D) := by
    have q : 0 ≤ 10^D*D.factorial*((N:ℝ)/(L:ℝ)^D) := by positivity
    nlinarith [mul_nonneg q (sub_nonneg.2 g5)]
  linarith

end

end Kol.Wm
