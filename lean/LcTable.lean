import LcCheck
import LcCertA
import LcCertN
import LcCertZ

/-! local-comparison, §1.2: every line of the table is equivalent to (CR) (Theorems 1, 3 and 4). -/
namespace Kol.Lc
open Ck

/-- The lines of the table. S1, S21, S22 are (S1) for z = 1…, 21…, 22…. -/
inductive Li
  | SC | FC | CH | OP | P1 | P2 | P3 | N1 | N2 | S1 | S21 | S22 | Q | B | FC1 | FC2 | CH21

/-- The line at height n with constant K, for given functions S, L. -/
def At (K : ℝ) (S L : ℕ → Ray → ℝ) (n : ℕ) : Li → Prop
  | .SC => ∀ z, S n z ≤ K*L n (C z)
  | .FC => ∀ v, L n (co true v) ≤ K*L n (co false v)
  | .CH => ∀ z, L n z ≤ K*(S n z+L n (C z))
  | .OP => ∀ x, L n (co false x) ≤ K*L n (co true (C x))
  | .P1 => ∀ x, L n (co false x) ≤ K*L n (co false (C x))
  | .P2 => ∀ x, L n (co true x) ≤ K*L n (co true (C x))
  | .P3 => ∀ z, L n z ≤ K*L (n+1) (co true (C z))
  | .N1 => ∀ u, L (n+1) (co true (g1 (g1 u))) ≤ K*(S n u+L n (g1 u))
  | .N2 => ∀ y, S n (g2 y) ≤ K*(S n y+L n (C y))
  | .S1 => ∀ z, z 0 = false → S n z ≤ K*L n (C z)
  | .S21 => ∀ z, z 0 = true → z 1 = false → S n z ≤ K*L n (C z)
  | .S22 => ∀ z, z 0 = true → z 1 = true → S n z ≤ K*L n (C z)
  | .Q => ∀ u, L n u ≤ K*L (n+2) (co true (co false (C u)))
  | .B => ∀ w, S n w ≤ K*(L n (C w)+L n (g2 (C w))+S n (g2 (g2 (C w))))
  | .FC1 => ∀ v, v 0 = false → L n (co true v) ≤ K*L n (co false v)
  | .FC2 => ∀ v, v 0 = true → L n (co true v) ≤ K*L n (co false v)
  | .CH21 => ∀ z, z 0 = true → z 1 = false → L n z ≤ K*(S n z+L n (C z))

variable {f : Ray → ℝ} {K : ℝ}

/-- (CR) implies every line. -/
theorem of_cr (h : Good f) (k0 : K0 ≤ K) (cr : CRf K f) (l : Li) (n : ℕ) :
    At (K^3) (S f) (L f) n l := by
  have M := h.toMass
  have k1 : 1 ≤ K := by linarith [K0_two]
  have p0 : 0 ≤ K := by linarith
  have fc := fc_of_cr h k0 cr
  have s (n : ℕ) (y : Ray) : 0 ≤ S f n y := (M.S_pos n y).le
  have l' (n : ℕ) (y : Ray) : 0 ≤ L f n y := (M.L_pos n y).le
  have sl (n : ℕ) (y : Ray) : S f n y ≤ L f n y := (M.S_lt_L n y).le
  have u1 {X Y : ℝ} (y : 0 ≤ Y) (q : X ≤ K*Y) : X ≤ K^3*Y :=
    q.trans (mul_le_mul_of_nonneg_right (by
      calc K = K^1 := (pow_one K).symm
        _ ≤ K^3 := pow_le_pow_right₀ k1 (by norm_num)) y)
  have u2 {X Y : ℝ} (y : 0 ≤ Y) (q : X ≤ K^2*Y) : X ≤ K^3*Y :=
    q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ k1 (by norm_num)) y)
  have sc (z : Ray) : S f n z ≤ K^3*L f n (C z) := u1 (l' _ _) ((sl n z).trans (cr n z))
  have ch (z : Ray) : L f n z ≤ K^3*(S f n z+L f n (C z)) :=
    u1 (add_nonneg (s _ _) (l' _ _)) (ch_of_cr h p0 cr n z)
  cases l with
  | SC => exact sc
  | FC => exact fun v => u2 (l' _ _) (fc n v)
  | CH => exact ch
  | OP => exact fun x => u1 (l' _ _) (op_of_cr cr n x)
  | P1 =>
    intro x
    calc _ ≤ K*L f n (co true (C x)) := op_of_cr cr n x
      _ ≤ K*(K^2*L f n (co false (C x))) := mul_le_mul_of_nonneg_left (fc n _) p0
      _ = _ := by ring
  | P2 =>
    intro x
    calc _ ≤ K^2*L f n (co false x) := fc n x
      _ ≤ K^2*(K*L f n (co true (C x))) :=
        mul_le_mul_of_nonneg_left (op_of_cr cr n x) (by positivity)
      _ = _ := by ring
  | P3 =>
    intro z
    refine u1 (l' _ _) ((cr n z).trans (mul_le_mul_of_nonneg_left ?_ p0))
    rw [Lt]; exact le_add_of_nonneg_right (l' _ _)
  | N1 =>
    intro u
    have a := fc (n+2) (co false u)
    rw [Lt,g2f,Lf,Lf,g1f,Sf,St] at a
    exact u2 (add_nonneg (s _ _) (l' _ _)) ((le_add_of_nonneg_left (add_nonneg (s _ _) (s _ _))).trans a)
  | N2 =>
    intro y
    have a := cr n (g true y)
    rw [M.L_refl] at a
    refine u2 (add_nonneg (s _ _) (l' _ _)) ?_
    calc _ ≤ L f n (g true y) := sl _ _
      _ ≤ K*L f n y := a
      _ ≤ K*(K*L f n (C y)) := mul_le_mul_of_nonneg_left (cr n y) p0
      _ = K^2*L f n (C y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (s _ _)) (by positivity)
  | S1 => exact fun z _ => sc z
  | S21 => exact fun z _ _ => sc z
  | S22 => exact fun z _ _ => sc z
  | Q =>
    intro u
    have a := cr (n+2) (co false (co true u))
    have b := sl (n+2) (co false (co true u))
    rw [Sf,St] at b
    rw [C_co,C_co] at a
    exact u1 (l' _ _) (b.trans a)
  | B =>
    intro w
    refine (sc w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [l' n (g true (C w)),s n (g true (g true (C w)))]
  | FC1 => exact fun v _ => u2 (l' _ _) (fc n v)
  | FC2 => exact fun v _ => u2 (l' _ _) (fc n v)
  | CH21 => exact fun z _ _ => ch z

lemma s1_of_q (h : Good f) (k0 : K0 ≤ K) (q : ∀ n, At K (S f) (L f) n .Q) :
    ∀ n, At K (S f) (L f) n .S1 := by
  have M := h.toMass
  have p0 : 0 ≤ K := by linarith [K0_two]
  have low (n : ℕ) (hn : n ≤ 3) (z : Ray) : S f n z ≤ K*L f n (C z) :=
    (M.S_lt_L n z).le.trans ((h.low n z).1.trans
      (mul_le_mul_of_nonneg_right ((low_le hn).trans k0) (M.L_pos _ _).le))
  intro n
  induction n with
  | zero => exact fun z _ => low 0 (by norm_num) z
  | succ n ih =>
    intro z hz
    cases n with
    | zero => exact low 1 (by norm_num) z
    | succ n =>
      obtain ⟨y,rfl⟩ | ⟨y,rfl⟩ := split z
      swap
      · cases hz
      obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y
      · refine (ih (co false u) rfl).trans (mul_le_mul_of_nonneg_left ?_ p0)
        rw [C_co,C_co]
        change _ ≤ L f (n+1+1) (co true _)
        rw [Lt]; exact le_add_of_nonneg_right (M.L_pos _ _).le
      · have := q n u
        rw [C_co,C_co]; exact this

/-- Every line implies (CR), with a constant that depends on K only. -/
theorem to_cr (l : Li) (K : ℝ) : ∃ R : ℝ, ∀ f, Good f → (∀ n, At K (S f) (L f) n l) → CRf R f := by
  have mono {K' : ℝ} (hK : K ≤ K') {X Y : ℝ} (y : 0 ≤ Y) (q : X ≤ K*Y) : X ≤ K'*Y :=
    q.trans (mul_le_mul_of_nonneg_right hK y)
  have m1 : K ≤ max K K0 := le_max_left _ _
  have m2 : K0 ≤ max K K0 := le_max_right _ _
  have m3 : K0 ≤ (max K K0)^40 := by
    have : 1 ≤ max K K0 := by linarith [K0_two]
    exact m2.trans (by simpa using pow_le_pow_right₀ this (show 1 ≤ 40 by norm_num))
  have go {H : Hy} (s : ∃ R : ℝ, ∀ f, Good f → Hyp H K f → CRf R f)
      (t : ∀ f, Good f → (∀ n, At K (S f) (L f) n l) → Hyp H K f) :
      ∃ R : ℝ, ∀ f, Good f → (∀ n, At K (S f) (L f) n l) → CRf R f := by
    obtain ⟨R,h⟩ := s
    exact ⟨R,fun f hf a => h f hf (t f hf a)⟩
  cases l with
  | SC =>
    exact ⟨_,fun f h a => cr_of_sc h m2 fun n z => mono m1 (h.L_pos _ _).le (a n z)⟩
  | FC =>
    exact ⟨_,fun f h a => cr_of_fc h m2 fun n z => mono m1 (h.L_pos _ _).le (a n z)⟩
  | CH =>
    exact ⟨_,fun f h a => cr_of_fc h m3 (fc_of_ch h m2 fun n z =>
      mono m1 (add_pos (h.S_pos _ _) (h.L_pos _ _)).le (a n z))⟩
  | OP =>
    have m4 : K0 ≤ ((max K K0)^40)^40 := by
      have : 1 ≤ (max K K0)^40 := by linarith [K0_two]
      exact m3.trans (by simpa using pow_le_pow_right₀ this (show 1 ≤ 40 by norm_num))
    exact ⟨_,fun f h a => cr_of_fc h m4 (fc_of_ch h m3 (ch_of_op h m2 fun n z =>
      mono m1 (h.L_pos _ _).le (a n z)))⟩
  | P1 =>
    refine go (sound hP1 _ _ covP1 chkP1 K) fun f h a n y _ => ?_
    have := a (n+1) y
    rw [Lf,Lf] at this
    simpa [PM,pm,mv,V,g1,g2,hP1,h.S_refl,g_C_g] using this
  | P2 =>
    refine go (sound hP2 _ _ covP2 chkP2 K) fun f h a n y _ => ?_
    have := a (n+1) y
    rw [Lt,Lt] at this
    simpa [PM,pm,mv,V,g1,g2,hP2,h.L_refl,g_C_g] using this
  | P3 =>
    refine go (sound hP3 _ _ covP3 chkP3 K) fun f h a n y _ => ?_
    have := a n y
    rw [Lt] at this
    simpa [PM,pm,mv,V,g1,g2,hP3,h.L_refl,g_C_g] using this
  | N1 =>
    refine go (sound hN1 _ _ covN1 chkN1 K) fun f _ a n y _ => ?_
    have := a n y
    rw [Lt] at this
    simpa [PM,pm,mv,V,g1,g2,hN1] using this
  | N2 =>
    refine go (sound hN2 _ _ covN2 chkN2 K) fun f h a n y _ => ?_
    have := a n y
    simpa [PM,pm,mv,V,g1,g2,hN2,h.L_refl] using this
  | S1 =>
    refine go (sound hS1_1 _ _ covS1_1 chkS1_1 K) fun f h a n y b => ?_
    have := a n y b.1
    simpa [PM,pm,mv,V,g1,g2,hS1_1,h.L_refl] using this
  | S21 =>
    refine go (sound hS1_21 _ _ covS1_21 chkS1_21 K) fun f h a n y b => ?_
    have := a n y b.1 b.2.1
    simpa [PM,pm,mv,V,g1,g2,hS1_21,h.L_refl] using this
  | S22 =>
    refine go (sound hS1_22 _ _ covS1_22 chkS1_22 K) fun f h a n y b => ?_
    have := a n y b.1 b.2.1
    simpa [PM,pm,mv,V,g1,g2,hS1_22,h.L_refl] using this
  | Q =>
    obtain ⟨R,hR⟩ := sound hS1_1 _ _ covS1_1 chkS1_1 (max K K0)
    refine ⟨R,fun f h a => hR f h fun n y b => ?_⟩
    have := s1_of_q h m2 (fun n u => mono m1 (h.L_pos _ _).le (a n u)) n y b.1
    simpa [PM,pm,mv,V,g1,g2,hS1_1,h.L_refl] using this
  | B =>
    refine go (sound hB _ _ covB chkB K) fun f h a n y _ => ?_
    have := a n y
    simpa [PM,pm,mv,V,g1,g2,hB,h.L_refl,h.S_refl,add_assoc] using this
  | FC1 =>
    refine go (sound hFC_1 _ _ covFC_1 chkFC_1 K) fun f _ a n y b => ?_
    have := a (n+1) y b.1
    rw [Lf,Lt] at this
    simpa [PM,pm,mv,V,g1,g2,hFC_1] using this
  | FC2 =>
    refine go (sound hFC_2 _ _ covFC_2 chkFC_2 K) fun f _ a n y b => ?_
    have := a (n+1) y b.1
    rw [Lf,Lt] at this
    simpa [PM,pm,mv,V,g1,g2,hFC_2] using this
  | CH21 =>
    refine go (sound hCH_21 _ _ covCH_21 chkCH_21 K) fun f h a n y b => ?_
    have := a n y b.1 b.2.1
    simpa [PM,pm,mv,V,g1,g2,hCH_21,h.L_refl] using this

/-! ### The lengths -/

open Kol.FS (Lx CR)
noncomputable def SR (n : ℕ) (y : Ray) : ℝ := Sx n y
noncomputable def LR (n : ℕ) (y : Ray) : ℝ := Lx n y

lemma shift (K : ℝ) (n : ℕ) (l : Li) : At K SR LR (n+1) l ↔
    At K (S fun _ => 1) (L fun _ => 1) n l := by
  have e1 (n : ℕ) (y : Ray) : SR (n+1) y = S (fun _ => 1) n y := Sx_eq n y
  have e2 (n : ℕ) (y : Ray) : LR (n+1) y = L (fun _ => 1) n y := Lx_eq n y
  cases l <;> simp only [At,e1,e2]

lemma zero (K : ℝ) (hK : 2 ≤ K) (l : Li) : At K SR LR 0 l := by
  have e1 (y : Ray) : SR 0 y = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
  have e2 (y : Ray) : LR 0 y = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
  have e3 (y : Ray) : LR 1 y = 2 := by change ((2 : ℕ) : ℝ) = 2; norm_num
  have e4 (y : Ray) : 1 ≤ LR 2 y := by
    rw [LR,Lx_eq]
    have a := good_one.L_pos 1 y
    rw [← Lx_eq] at a ⊢
    have : 0 < Lx 2 y := by exact_mod_cast a
    exact_mod_cast this
  cases l <;> simp only [At,e1,e2,e3,zero_add] <;> intros <;>
    first
      | linarith
      | nlinarith [e4 (co true (co false (C ‹Ray›)))]

/-- (CR) for the lengths and for f = 1. -/
lemma cr_iff : CR ↔ ∃ R : ℝ, CRf R fun _ => 1 := by
  constructor
  · rintro ⟨Q,h⟩
    refine ⟨Q,fun n y => ?_⟩
    rw [← Lx_eq,← Lx_eq]
    have := h (n+1) y
    exact_mod_cast this
  · rintro ⟨R,h⟩
    refine ⟨⌈max R 1⌉₊,fun n y => ?_⟩
    have c := Nat.le_ceil (max R 1)
    cases n with
    | zero =>
      change 1 ≤ _*1
      rw [mul_one]
      have : (1 : ℝ) ≤ ⌈max R 1⌉₊ := (le_max_right _ _).trans c
      exact_mod_cast this
    | succ n =>
      have a := h n y
      rw [← Lx_eq,← Lx_eq] at a
      have : (Lx (n+1) y : ℝ) ≤ ⌈max R 1⌉₊*Lx (n+1) (C y) :=
        a.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans c) (Nat.cast_nonneg _))
      exact_mod_cast this

/-- **Theorems 1, 3 and 4**: each line of the table is equivalent to (CR). -/
theorem table (l : Li) : CR ↔ ∃ K : ℝ, ∀ n, At K SR LR n l := by
  rw [cr_iff]
  constructor
  · rintro ⟨R,h⟩
    have m2 : K0 ≤ max R K0 := le_max_right _ _
    have h' : CRf (max R K0) fun _ => 1 := fun n y =>
      (h n y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (good_one.L_pos _ _).le)
    refine ⟨(max R K0)^3,fun n => ?_⟩
    cases n with
    | zero =>
      refine zero _ ?_ l
      have k : 2 ≤ max R K0 := K0_two.trans m2
      nlinarith [sq_nonneg (max R K0)]
    | succ n => exact (shift _ _ _).2 (of_cr good_one m2 h' l n)
  · rintro ⟨K,h⟩
    obtain ⟨R,hR⟩ := to_cr l K
    exact ⟨R,hR _ good_one fun n => (shift _ _ _).1 (h (n+1))⟩

end Kol.Lc
#print axioms Kol.Lc.table
#print axioms Kol.Lc.to_cr
