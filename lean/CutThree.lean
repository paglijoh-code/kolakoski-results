import OneDefect

/-! cut-three: returns at cut 3, short defects and the count of finitely occurring words. -/
namespace Kol.One
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Filter
variable {a b c x z n j : ℕ}

/-- A defect of the note: a fixed occurrence (x,z] of length two or three inside some
W_j = (λ^j(3), ρ^j(3)], without supply, although deleting either end gives supply. -/
structure Defect (x z : ℕ) : Prop where
  len : z = x+2 ∨ z = x+3
  inside : ∃ j, Kol.ReturnGaps.left^[j] 3 ≤ x ∧ z ≤ Kol.ReturnGaps.right^[j] 3
  bad : ¬ Supply x z
  left : Supply (x+1) z
  right : Supply x (z-1)

lemma windows_ordered (j : ℕ) : 3 ≤ left^[j] 3 ∧ left^[j] 3 ≤ right^[j] 3 := by
  refine ⟨by have := left_iter_ge (le_refl 3) j; omega,?_⟩
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have := P_mono ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change P _-1 ≤ P _+1
    omega

/-- Supply at cut 3 gives supply for every W_j. -/
theorem windows (h : Supply 3 3) (j : ℕ) : Supply (left^[j] 3) (right^[j] 3) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have w := windows_ordered j
    have w' := (windows_ordered (j+1)).2
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at w' ⊢
    exact (hit_supply w').mp fun r =>
      (hit_pad (by omega) w.2).mpr ((hit_supply w.2).mpr ih (r+1))

lemma window_far (j : ℕ) : left^[j+6] 3 ≤ right^[j+3] 3 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have := P_mono ih
    rw [show j+1+6 = j+6+1 by omega,show j+1+3 = j+3+1 by omega,
      Function.iterate_succ_apply' left (j+6),Function.iterate_succ_apply' right (j+3)]
    change P _-1 ≤ P _+1
    omega

lemma iter_steps {m n : ℕ} (h : m ≤ n) : left^[m] 3 ≤ left^[n] 3 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm m i,Function.iterate_add_apply]
  have := left_iter_ge (windows_ordered m).1 i
  omega

/-- With supply at cut 3 the last start c of a word of length n satisfies 7c < 9n+19. -/
theorem last_start (h : Supply 3 3) (hn : 3 ≤ n) (l : LastStart n c) : 7*c < 9*n+19 := by
  rcases Nat.lt_or_ge c 6 with q | q
  · omega
  classical
  have ex : ∃ j, c < left^[j+1] 3 := ⟨c,by have := left_iter_ge (le_refl 3) (c+1); omega⟩
  have h1 := Nat.find_spec ex
  have j3 : 3 ≤ Nat.find ex := by
    by_contra! w
    have := iter_steps (show Nat.find ex+1 ≤ 3 by omega)
    rw [show left^[3] 3 = 6 by decide +kernel] at this
    omega
  have h2 : left^[Nat.find ex] 3 ≤ c := by
    have := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega
  generalize Nat.find ex = j at h1 h2 j3
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le j3
  have f := window_far i
  have g := iter_le (show 3 ≤ c+1 by omega) (show c+1 ≤ left^[3+i+1] 3 from h1) 2
  rw [← Function.iterate_add_apply,show 2+(3+i+1) = i+6 by omega] at g
  change P (P (c+1)-1)-1 ≤ _ at g
  have p := P_growth (Nat.zero_le (c+1))
  have p' := P_growth (Nat.zero_le (P (c+1)-1))
  rw [P_zero] at p p'
  have out : right^[3+i] 3 < c+n := by
    by_contra! w
    refine l ((hit_supply (by omega)).mpr (supply_sub (windows h (3+i)) h2 (by omega) w) 0)
  rw [show 3+i = i+3 by omega] at out
  omega

/-- The bound F(n) ≤ ⌈(9n+19)/7⌉. -/
theorem count_bound (h : Supply 3 3) (hn : 3 ≤ n) : Pairs.F n ≤ ⌈(9*n+19 : ℚ)/7⌉₊ := by
  have b := last_bij n
  unfold Pairs.F
  rw [← b.image_eq,b.injOn.ncard_image]
  have s : {x | LastStart n x} ⊆ (Finset.range ⌈(9*n+19 : ℚ)/7⌉₊ : Set ℕ) := by
    intro c hc
    have := last_start h hn hc
    rw [Finset.coe_range,Set.mem_Iio,Nat.lt_ceil,lt_div_iff₀ (by norm_num)]
    have : (7*c : ℚ) < 9*n+19 := by exact_mod_cast this
    linarith
  calc _ ≤ _ := Set.ncard_le_ncard s (Finset.finite_toSet _)
    _ = _ := by rw [Set.ncard_coe_finset,Finset.card_range]

lemma finite_ratio (h : Supply 3 3) :
    liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤ := by
  have e : ∀ᶠ n : ℕ in atTop, (Pairs.F n : ENNReal)/n ≤ 6 := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have b := count_bound h hn
    have c : ⌈(9*n+19 : ℚ)/7⌉₊ ≤ 6*n := by
      rw [Nat.ceil_le,div_le_iff₀ (by norm_num)]
      have : (3 : ℚ) ≤ n := by exact_mod_cast hn
      push_cast
      linarith
    apply ENNReal.div_le_of_le_mul
    exact_mod_cast b.trans c
  exact lt_of_le_of_lt (le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault) e))
    (by norm_num)

lemma in_window (hx : 5 ≤ x) : ∃ j, left^[j] 3 ≤ x ∧ x+3 ≤ right^[j] 3 := by
  classical
  have ex : ∃ j, x < left^[j+1] 3 := ⟨x,by have := left_iter_ge (le_refl 3) (x+1); omega⟩
  have h1 := Nat.find_spec ex
  have j2 : 2 ≤ Nat.find ex := by
    by_contra! w
    have := iter_steps (show Nat.find ex+1 ≤ 2 by omega)
    rw [show left^[2] 3 = 5 by decide +kernel] at this
    omega
  have h2 : left^[Nat.find ex] 3 ≤ x := by
    have := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega
  generalize Nat.find ex = j at h1 h2 j2
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le j2
  have key : left^[2+i+1] 3+2 ≤ right^[2+i] 3 := by
    clear h1 h2 j2
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      have := P_mono (show left^[2+i+1] 3 ≤ right^[2+i] 3 by omega)
      rw [show 2+(i+1)+1 = 2+i+1+1 by omega,show 2+(i+1) = 2+i+1 by omega,
        Function.iterate_succ_apply' left (2+i+1),Function.iterate_succ_apply' right (2+i)]
      have := le_P (left^[2+i+1] 3)
      have := (windows_ordered (2+i+1)).1
      change P _-1+2 ≤ P _+1
      omega
  exact ⟨2+i,h2,by omega⟩

/-- A short defect after cut 4 lies in some W_j when cut 3 has no supply. -/
lemma short_defect (A : ¬ Supply 3 3) (h : Short x z) : Defect x z := by
  have x4 := h.start
  have len := h.len
  refine ⟨h.len,?_,h.bad,h.left,h.right⟩
  rcases Nat.eq_or_lt_of_le x4 with e | e
  · subst e
    refine ⟨1,by decide +kernel,?_⟩
    have : z ≠ 7 := by rintro rfl; exact no_window A h.right
    rw [show right^[1] 3 = 6 by decide +kernel]
    omega
  · obtain ⟨j,p,q⟩ := in_window e
    exact ⟨j,p,by omega⟩

/-- The theorem of the note: cut 3 has supply exactly when there is no defect and the lower limit
of F(n)/n is finite. -/
theorem cut_three : Supply 3 3 ↔ (∀ x z, ¬ Defect x z) ∧
    liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤ := by
  constructor
  · intro h
    refine ⟨fun x z d => ?_,finite_ratio h⟩
    obtain ⟨j,p,q⟩ := d.inside
    exact d.bad (supply_sub (windows h j) p (by have := d.len; omega) q)
  · rintro ⟨no,L⟩
    by_contra A
    obtain ⟨p,hp,_⟩ := exactly_one A L fun x z _ _ g _ => (no x z (short_defect A g)).elim
    exact no _ _ (short_defect A hp)

/-- Without defects either the linear bound holds or F(n)/n tends to infinity. -/
theorem no_defects (no : ∀ x z, ¬ Defect x z) :
    (∀ n ≥ 3, Pairs.F n ≤ ⌈(9*n+19 : ℚ)/7⌉₊) ∨
      Tendsto (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop (nhds ⊤) := by
  by_cases L : liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤
  · exact Or.inl fun n hn => count_bound (cut_three.mpr ⟨no,L⟩) hn
  · right
    rw [not_lt,top_le_iff] at L
    exact tendsto_of_liminf_eq_limsup L (top_le_iff.mp (le_trans L.symm.le liminf_le_limsup))

#print axioms count_bound
#print axioms cut_three
#print axioms no_defects
end Kol.One
