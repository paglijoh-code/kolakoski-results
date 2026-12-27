import LcTowerThm
import KolakoskiCore.TileZ

/-! local-comparison: Theorem 5 and its corollary for K. -/
namespace Kol.Lc
open List Kol.FS

/-- (b): consecutive letters 2 have comparable masses. -/
def TwoTwo : Prop := ∃ B : ℤ, ∀ (T : Tower) (n : ℕ) (i s t : ℤ), s < t → T.R i s = true →
  T.R i t = true → (∀ u, s < u → u < t → T.R i u = false) →
  T.M n i s (s+1) ≤ B*T.M n i t (t+1) ∧ T.M n i t (t+1) ≤ B*T.M n i s (s+1)

/-- (c): a letter against the b letters after it and before it. -/
def Local : Prop := ∃ (b : ℕ) (A : ℤ), ∀ (T : Tower) (n : ℕ) (i s : ℤ),
  T.M n i s (s+1) ≤ A*T.M n i (s+1) (s+1+b) ∧ T.M n i s (s+1) ≤ A*T.M n i (s-b) s

/-- (d): the block [u,u+b) without s, with a letter at distance at most ρ from s. -/
def Blocks : Prop := ∀ A ρ : ℕ, ∃ b : ℕ, ∀ (T : Tower) (n : ℕ) (i s u : ℤ),
  (s < u ∧ u ≤ s+ρ) ∨ (u+b ≤ s ∧ s ≤ u+b-1+ρ) → A*T.M n i s (s+1) ≤ T.M n i u (u+b)

namespace Tower
variable {T : Tower}

lemma lc_of_cr {Q : ℕ} (h : ∀ n x, Lx n x ≤ Q*Lx n (neg' x)) (T : Tower) : T.LC 3 Q := by
  intro n i s
  have Q0 : (0 : ℤ) ≤ Q := by positivity
  constructor
  · have a := T.le_left n i s
    have b := h n (C (T.ray i (s+1)))
    rw [show neg' (C (T.ray i (s+1))) = T.ray i (s+1) from C_C _] at b
    have c := T.three n i (s+1)
    have b' : (Lx n (C (T.ray i (s+1))) : ℤ) ≤ Q*Lx n (T.ray i (s+1)) := by exact_mod_cast b
    exact a.trans (b'.trans (mul_le_mul_of_nonneg_left c Q0))
  · have a := T.le_right n i s
    have b := h n (T.ray i s)
    have c := T.mirror.three n i (-s)
    rw [ray_mirror,neg_neg,M_mirror,neg_neg,show -(-s+3) = s-(3 : ℕ) by push_cast; ring] at c
    have b' : (Lx n (T.ray i s) : ℤ) ≤ Q*Lx n (C (T.ray i s)) := by exact_mod_cast b
    exact a.trans (b'.trans (mul_le_mul_of_nonneg_left c Q0))

/-- The two-sided row of K, with itself as every row. -/
noncomputable def K : Tower where
  R _ := FG.Kz
  p _ := TT.rs FG.Kz
  step _ z := by
    rw [TT.rs_succ_eq FG.noTri_Kz FG.isRS_Kz,FG.Dz_Kz]
  letter _ z w h1 h2 := by
    rw [TT.rs_zero]
    have hs := TT.rs_succ_eq FG.noTri_Kz FG.isRS_Kz z
    have e := Kol.TZ.letter_rsZ FG.noTri_Kz FG.isRS_Kz z
    rcases (show w = TT.rs FG.Kz z ∨ w = TT.rs FG.Kz z+1 by
      have := (val_bd (TT.Dz FG.Kz z)).2; omega) with q | q
    · rw [q,e]
    · cases d : TT.Dz FG.Kz z
      · rw [d] at hs; simp only [val_false] at hs; omega
      · have : FG.Kz (TT.rs FG.Kz z) = FG.Kz (TT.rs FG.Kz z+1) := of_decide_eq_true d
        rw [q,← this,e]

lemma K_pos (n : ℕ) : ∀ (i : ℤ) (s : ℕ), K.pos n i s = P^[n] s := by
  induction n with
  | zero => intro i s; rfl
  | succ n ih =>
    intro i s
    change K.pos n (i+1) (TT.rs FG.Kz s) = P^[n] (P s)
    rw [(FG.rs_Dz_nat s).1,ih]

end Tower
open Tower

theorem local_of_cr : CR → Local := fun ⟨Q,h⟩ => ⟨3,Q,fun T => Tower.lc_of_cr h T⟩

theorem two_of_local : Local → TwoTwo := by
  rintro ⟨b,A,h⟩
  refine ⟨Bc b A 3,fun T n i s t st hs ht no => ?_⟩
  have near : t ≤ s+3 := by
    by_contra q
    have a := no (s+1) (by omega) (by omega)
    have b := no (s+2) (by omega) (by omega)
    have c := no (s+3) (by omega) (by omega)
    refine T.no_three i (s+1) ⟨?_,?_⟩
    · rw [a,show s+1+1 = s+2 by ring,b]
    · rw [show s+1+1 = s+2 by ring,show s+1+2 = s+3 by ring,b,c]
  have h : T.LC b A := h T
  exact ⟨h.lemma_six n i (by push_cast; omega) (by push_cast; omega) ht,
    h.lemma_six n i (by push_cast; omega) (by push_cast; omega) hs⟩

theorem cr_of_two : TwoTwo → CR := by
  rintro ⟨B,h⟩
  refine ⟨B.toNat,fun n x => ?_⟩
  set T := K.regrow 0 2 x with hT
  have e : T.R 0 = FG.Kz := regrow_R _ le_rfl x
  have ray : T.ray 0 2 = x := regrow_ray _ 0 2 x
  have a := (h T n 0 1 2 (by norm_num) (by rw [e]; decide) (by rw [e]; decide)
    fun u h1 h2 => by omega).2
  have r := T.one_right n 0 2
  have l := T.one_left n 0 1
  rw [show (1 : ℤ)+1 = 2 by norm_num,ray,e,show FG.Kz 1 = true by decide] at l
  rw [ray,e,show FG.Kz 2 = true by decide] at r
  rw [r,show (1 : ℤ)+1 = 2 by norm_num,l] at a
  have q : (Lx n x : ℤ) ≤ B*Lx n (neg' x) := a
  have : (Lx n x : ℤ) ≤ (B.toNat : ℤ)*Lx n (neg' x) :=
    q.trans (mul_le_mul_of_nonneg_right (Int.self_le_toNat B) (by positivity))
  exact_mod_cast this

lemma right_blocks {b : ℕ} {A : ℤ} (h : ∀ T : Tower, T.LC b A) (a ρ : ℕ) : ∃ y : ℕ,
    ∀ (T : Tower) (n : ℕ) (i s u : ℤ), s < u → u ≤ s+ρ → a*T.M n i s (s+1) ≤ T.M n i u (u+y) := by
  classical
  have B0 : 0 < Bc b A 6 := by have := (h K).pos.1; unfold Bc; positivity
  -- a bound for all towers at once
  have key : ∃ y : ℕ, ∀ (T : Tower) (n : ℕ) (i s : ℤ),
      ((Bc b A 6).toNat*a : ℕ)*T.M n i s (s+1) ≤ Bc b A 6*T.M n i (s+1+ρ) (s+1+ρ+y) := by
    generalize (Bc b A 6).toNat*a = q
    have all (q : ℕ) : ∀ x : ℕ, ∃ y : ℕ, ∀ (T : Tower) (n : ℕ) (i s : ℤ),
        q*T.M n i s (s+1) ≤ Bc b A 6*T.M n i (s+1+x) (s+1+x+y) := by
      induction q with
      | zero => intro x; exact ⟨0,fun T n i s => by simp [M]⟩
      | succ q ih =>
        intro x
        obtain ⟨y,hy⟩ := ih (x+7*2^(3+x))
        refine ⟨7*2^(3+x)+y,fun T n i s => ?_⟩
        have a := hy T n i s
        have b := (h T).far n x i s
        rw [show s+1+((x+7*2^(3+x) : ℕ) : ℤ) = s+1+x+(7*2^(3+x) : ℕ) by push_cast; ring] at a
        have := T.M_add n i (s+1+x) (s+1+x+(7*2^(3+x) : ℕ)) (s+1+x+(7*2^(3+x) : ℕ)+y)
        rw [show s+1+(x : ℤ)+((7*2^(3+x)+y : ℕ) : ℤ) = s+1+x+(7*2^(3+x) : ℕ)+y by
          push_cast; ring,this]
        push_cast at a b ⊢; linarith
    exact all q ρ
  obtain ⟨y,hy⟩ := key
  refine ⟨1+ρ+y,fun T n i s u h1 h2 => ?_⟩
  have a1 := hy T n i s
  have m := T.M_mono (n := n) (i := i) (show u ≤ s+1+ρ by omega)
    (show s+1+ρ+y ≤ u+(1+ρ+y : ℕ) by push_cast; omega)
  push_cast at a1 m ⊢
  rw [Int.toNat_of_nonneg B0.le,mul_assoc] at a1
  exact (le_of_mul_le_mul_left a1 B0).trans m

theorem blocks_of_local : Local → Blocks := by
  rintro ⟨b,A,h⟩ a ρ
  obtain ⟨y,hy⟩ := right_blocks (b := b) (A := A) h a ρ
  refine ⟨y,fun T n i s u q => ?_⟩
  rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact hy T n i s u h1 h2
  · have := hy T.mirror n i (-(s+1)) (-(u+y)) (by omega) (by omega)
    rw [M_mirror,M_mirror] at this
    simpa [show -(-(s+1)+1) = s by ring,show -(-(u+(y : ℤ))+y) = u by ring] using this

theorem local_of_blocks (h : Blocks) : Local := by
  obtain ⟨b,h⟩ := h 1 1
  refine ⟨b,1,fun T n i s => ?_⟩
  have a := h T n i s (s+1) (.inl ⟨by omega,by push_cast; omega⟩)
  have c := h T n i s (s-b) (.inr ⟨by omega,by push_cast; omega⟩)
  rw [show s-(b : ℤ)+b = s by ring] at c
  exact ⟨by simpa using a,by simpa using c⟩

/-- **Theorem 5.** -/
theorem theorem_five : [CR,TwoTwo,Local,Blocks].TFAE := by
  tfae_have 1 → 3 := local_of_cr
  tfae_have 3 → 2 := two_of_local
  tfae_have 2 → 1 := cr_of_two
  tfae_have 3 → 4 := blocks_of_local
  tfae_have 4 → 3 := local_of_blocks
  tfae_finish

/-- **The corollary for K**, for all sites s: the letters of K are at the sites 0, 1, 2, …, the
mass of the letter s at height n is Pⁿ(s+1) − Pⁿ(s), and [u,u+b) is a block of b letters. -/
theorem corollary_five (h : CR) (A ρ : ℕ) : ∃ b : ℕ, ∀ n s u : ℕ,
    (s < u ∧ u ≤ s+ρ) ∨ (u+b ≤ s ∧ s+1 ≤ u+b+ρ) →
    A*(P^[n] (s+1)-P^[n] s) ≤ P^[n] (u+b)-P^[n] u := by
  obtain ⟨b,hb⟩ := blocks_of_local (local_of_cr h) A ρ
  refine ⟨b,fun n s u q => ?_⟩
  have := hb K n 0 s u (by omega)
  unfold M at this
  have e1 := K_pos n 0 (s+1)
  have e2 := K_pos n 0 (u+b)
  push_cast at e1 e2
  rw [K_pos,K_pos,e1,e2] at this
  have m1 := K.pos_mono n 0 (show (s : ℤ) < s+1 by omega)
  rw [e1,K_pos] at m1
  have m2 := (K.pos_mono n 0).monotone (show (u : ℤ) ≤ u+b by omega)
  rw [e2,K_pos] at m2
  zify
  rw [Nat.cast_sub (by exact_mod_cast m1.le),Nat.cast_sub (by exact_mod_cast m2)]
  exact this

end Kol.Lc
#print axioms Kol.Lc.theorem_five
#print axioms Kol.Lc.corollary_five
