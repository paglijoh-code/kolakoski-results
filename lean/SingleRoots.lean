import SingleStep
import OneTests

/-! singleton-doubling: the roots when the upper singleton ratio is below 1.1
(results/returns/singleton-doubling). -/
namespace Kol.Sg
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest Kol.StripTest
open Kol.Pairs Kol.One
variable {a b c p q x y z r t n m N L i j R : ℕ} {α β : ℕ → ℕ}

lemma P_real (x : ℕ) : 1.49995*(x:ℝ)-1385 ≤ P x ∧ (P x:ℝ) ≤ 1.50005*x+1385 := by
  have g := abs_le.mp (P_diff (Nat.zero_le x))
  rw [P_zero,Nat.cast_zero] at g
  norm_num at g
  constructor <;> linarith

lemma left_real (h : 1 ≤ x) : 1.49995*(x:ℝ)-1386 ≤ left x ∧ (left x:ℝ) ≤ 1.50005*x+1385 := by
  have g := P_real x
  have e : ((left x:ℕ):ℝ)+1 = P x := by
    have := le_P x
    have : left x+1 = P x := by rw [left_eq]; omega
    exact_mod_cast this
  constructor <;> linarith

lemma right_real (x : ℕ) : 1.49995*(x:ℝ)-1385 ≤ right x ∧ (right x:ℝ) ≤ 1.50005*x+1386 := by
  have g := P_real x
  have e : ((right x:ℕ):ℝ) = P x+1 := by rw [right_eq]; push_cast; rfl
  constructor <;> linarith

lemma left_two_real (h : 3 ≤ x) : ((left^[2] x:ℕ):ℝ) ≤ 2.2502*x+3500 := by
  have g1 := (left_real (show 1 ≤ x by omega)).2
  have := left_grows h
  have g2 := (left_real (show 1 ≤ left x by omega)).2
  change ((left (left x):ℕ):ℝ) ≤ _
  have : (0:ℝ) ≤ x := Nat.cast_nonneg _
  linarith

lemma left_four_real (h : 3 ≤ x) : ((left^[4] x:ℕ):ℝ) ≤ 5.0635*x+11400 := by
  have g1 := left_two_real h
  have := left_iter_ge h 2
  have g2 := left_two_real (show 3 ≤ left^[2] x by omega)
  rw [← Function.iterate_add_apply] at g2
  have : (0:ℝ) ≤ x := Nat.cast_nonneg _
  linarith

/-- The number of words with positive finite multiplicity is at least any set of last starts. -/
lemma F_ge (T : Finset ℕ) (h : ∀ x ∈ T, ¬ Hit 0 x (x+n)) : T.card ≤ Pairs.F n := by
  rw [← last_card n,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun x hx => h x (Finset.mem_coe.mp hx)) (last_finite n)

/-- Few singletons force one of the listed roots. -/
theorem listed_of (A : ¬ Supply 3 3) (h : ∀ N₀, ∃ n ≥ N₀, (U n:ℝ) < 1.99*n) : Listed := by
  by_contra no
  obtain ⟨C,C0,N,hN⟩ := single_words A no
  obtain ⟨n,hn,g⟩ := h (N+1000000)
  have n6 : (1000000:ℝ) ≤ n := by exact_mod_cast (show 1000000 ≤ n by omega)
  have := count_U n (Finset.range (⌊1.99*(n:ℝ)⌋₊+1)) fun x hx => by
    have hx : x ≤ ⌊1.99*(n:ℝ)⌋₊ := by have := Finset.mem_range.mp hx; omega
    have hx := (Nat.le_floor_iff (by positivity)).mp hx
    refine hN n (by omega) x ?_
    have := (P_real x).2
    have : 0 ≤ C*(n:ℝ)^StripTest.α := by positivity
    linarith
  rw [Finset.card_range] at this
  have : ((⌊1.99*(n:ℝ)⌋₊:ℝ)+1) ≤ U n := by exact_mod_cast this
  have := Nat.lt_floor_add_one (1.99*(n:ℝ))
  linarith

lemma no_two (F : ¬ Supply 5 5) : ∃ N, ∀ x ≥ N, ¬ Hit 0 x (left^[2] x) := by
  have := (two 0).2.not.mpr F
  unfold TestL at this
  push Not at this
  exact this

lemma no_four (nr : ¬ TailRec) : ∃ N, ∀ x ≥ N, ¬ Hit 0 x (left^[4] x) := by
  have := (four 0).2.not.mpr nr
  unfold TestL at this
  push Not at this
  exact this

namespace Ends
variable (E : Ends α β R)
include E

lemma ge (i : ℕ) : i ≤ α i := E.mono.le_apply

lemma hit : ∃ i₀, ∀ i ≥ i₀, α i ≤ β i ∧ Hit 0 (α i) (β i) := by
  obtain ⟨i₁,h1⟩ := E.late
  obtain ⟨i₂,h2⟩ := E.gap 0
  refine ⟨max i₁ i₂,fun i hi => ?_⟩
  have := h2 i (by omega)
  have := E.step i
  have w : α i ≤ β i := by omega
  exact ⟨w,(hit_supply w).mpr (h1 i (by omega)).forward 0⟩

lemma below {k : ℕ} (h : ∃ N, ∀ x ≥ N, ¬ Hit 0 x (left^[k] x)) :
    ∃ i₀, ∀ i ≥ i₀, β i < left^[k] (α i) := by
  obtain ⟨N,h⟩ := h
  obtain ⟨i₁,g⟩ := E.hit
  refine ⟨N+i₁+3,fun i hi => ?_⟩
  have a := E.ge i
  by_contra! o
  have := left_iter_ge (show 3 ≤ α i by omega) k
  exact h (α i) (by omega) ((g i (by omega)).2.sub le_rfl (by omega) o)

/-- The index of the cell of a large cut. -/
lemma index {i₀ : ℕ} (h : α i₀ ≤ x) : ∃ i ≥ i₀, α i ≤ x ∧ x < α (i+1) := by
  classical
  have ex : ∃ i, x < α i := ⟨x+1,by have := E.ge (x+1); omega⟩
  have s := Nat.find_spec ex
  have mi := fun k => Nat.find_min ex (m := k)
  generalize Nat.find ex = n at *
  have n0 : i₀ < n := by
    by_contra! o
    have := E.mono.monotone o
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt n0
  exact ⟨i₀+d,by omega,not_lt.mp (mi (i₀+d) (by omega)),s⟩

/-- Squeezing the endpoints. -/
theorem squeeze (A : ¬ Supply 3 3) (F : ¬ Supply 5 5)
    (last : ∃ i₀, ∀ i ≥ i₀, α (i+1) ≤ β i ∧ ¬ Hit 0 (α (i+1)-1) (β i+1)) {Q : ℝ}
    (hQ : ∃ N, ∀ n ≥ N, (U n:ℝ) ≤ Q*n) (Q0 : 0 ≤ Q) :
    ∃ i₀, ∀ i ≥ i₀, (α (i+1):ℝ) ≤ Q*(0.557*((β i:ℝ)+1)+1) := by
  obtain ⟨i₁,last⟩ := last
  obtain ⟨N,hN⟩ := no_two F
  obtain ⟨N',hQ⟩ := hQ
  obtain ⟨n₀,ag⟩ := E.agree
  obtain ⟨B,hB⟩ := bounded_upto A (N+1000000)
  refine ⟨i₁+2*(N'+n₀+B+1),fun i hi => ?_⟩
  obtain ⟨l1,l2⟩ := last i (by omega)
  have ig := E.ge (i+1)
  obtain ⟨z,hz⟩ : ∃ z, z = β i+1 := ⟨_,rfl⟩
  have hz' : (z:ℝ) = β i+1 := by rw [hz]; push_cast; rfl
  obtain ⟨n,hn⟩ : ∃ n, n = ⌈0.557*(z:ℝ)⌉₊ := ⟨_,rfl⟩
  have n1 : 0.557*(z:ℝ) ≤ n := by rw [hn]; exact Nat.le_ceil _
  have n2 : (n:ℝ) < 0.557*z+1 := by rw [hn]; exact Nat.ceil_lt_add_one (by positivity)
  have big : N'+n₀+B ≤ n := by
    have : (2*((N'+n₀+B:ℕ):ℝ)) ≤ z := by
      exact_mod_cast (show 2*(N'+n₀+B) ≤ z by omega)
    have : ((N'+n₀+B:ℕ):ℝ) ≤ n := by
      have : (0:ℝ) ≤ ((N'+n₀+B:ℕ):ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have all : ∀ t ∈ Finset.range (α (i+1)), ¬ Hit 0 t (t+n) := by
    intro t ht g
    have ht := Finset.mem_range.mp ht
    rcases Nat.lt_or_ge t (N+1000000) with s | s
    · exact hB t s n (by omega) g
    rcases Nat.lt_or_ge (t+n) z with o | o
    · have o' : (t:ℝ)+n < z := by exact_mod_cast o
      have s' : (1000000:ℝ) ≤ t := by exact_mod_cast (show 1000000 ≤ t by omega)
      have l := left_two_real (show 3 ≤ t by omega)
      have : ((left^[2] t:ℕ):ℝ) ≤ ((t+n:ℕ):ℝ) := by push_cast; linarith
      have : left^[2] t ≤ t+n := by exact_mod_cast this
      have := left_iter_ge (show 3 ≤ t by omega) 2
      exact hN t (by omega) (g.sub le_rfl (by omega) (by omega))
    · exact l2 (g.sub (by omega) (by omega) (by omega))
  have c := F_ge _ all
  rw [Finset.card_range,ag n (by omega)] at c
  have c : (α (i+1):ℝ) ≤ U n := by exact_mod_cast c
  refine (c.trans (hQ n (by omega))).trans (mul_le_mul_of_nonneg_left ?_ Q0)
  rw [← hz']
  exact n2.le

end Ends

/-- The pairs of ends of the maximal supplied intervals of width at most one. -/
def Roots : Set (ℕ × ℕ) := {e | Mx Supply e.1 e.2 ∧ e.2 ≤ e.1+1}

lemma roots_chain (A : ¬ Supply 3 3) (h : Chain p q x z) (pq : q ≤ p+1) : Roots = {(p,q)} := by
  have m : Mx Supply p q := (h.list p q).mpr ⟨0,rfl,rfl⟩
  ext ⟨a,b⟩
  constructor
  · rintro ⟨g,l⟩
    obtain ⟨t,e1,e2⟩ := (h.list a b).mp g
    rcases Nat.eq_zero_or_pos t with o | o
    · subst o; exact Prod.ext e1 e2
    · refine absurd ?_ (not_root A sup_supply m o)
      dsimp only at e1 e2 l g
      rw [← e1]
      exact ⟨b,g,l⟩
  · rintro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp e)
    exact ⟨m,pq⟩

/-- Supply at cut 5 leaves three root sets. -/
theorem roots_five (A : ¬ Supply 3 3) (h : Supply 5 5) :
    Roots = {(4,5)} ∨ Roots = {(4,4)} ∨ Roots = {(5,5)} := by
  rcases five A h with g | g | g
  · exact Or.inr (Or.inr (roots_chain A g.2 (by omega)))
  · exact Or.inr (Or.inl (roots_chain A g.2 (by omega)))
  · exact Or.inl (roots_chain A g.2 (by omega))

section
variable (A : ¬ Supply 3 3) (F : ¬ Supply 5 5) (M : Enum α β)
  (w : ∃ i₀, ∀ i ≥ i₀, 1.60*(α (i+1):ℝ) ≤ β i)
include A F M w

lemma root_eight (h : Mx Supply a b) (ba : b ≤ a+1) : (a,b) ∈ left8 := by
  obtain ⟨i₀,w⟩ := w
  have a6 := root_six F h
  obtain ⟨T,hT⟩ : ∃ T, T = α i₀+20000 := ⟨_,rfl⟩
  refine (root_bounded h a6 ba).2.mp ⟨T,?_⟩
  obtain ⟨i,e1,e2⟩ := M.all _ _ (h.iter A sup_supply T)
  have g := left_iter_ge (show 3 ≤ a by omega) T
  have ii : i₀ < i := M.mono.lt_iff_lt.mp (by omega)
  have w := w i ii.le
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',← e1,← e2]
  have s : (α i:ℝ) ≤ α (i+1) := by exact_mod_cast (M.mono (Nat.lt_succ_self i)).le
  have b0 : 20000 ≤ α i := by omega
  have b1 : (20000:ℝ) ≤ α i := by
    have := (Nat.cast_le (α := ℝ)).mpr b0
    rwa [Nat.cast_ofNat] at this
  have l := (left_real (show 1 ≤ α i by omega)).2
  have : (left (α i):ℝ) ≤ β i := by linarith
  exact_mod_cast this

/-- For large j some root meets the cell just before the j-th image of y and reaches the next
image of y. -/
lemma probe (y4 : 3 ≤ y) : ∃ j₀, ∀ j ≥ j₀, ∃ p q t, (p,q) ∈ left8 ∧ Mx Supply p q ∧
    left^[t] p < left^[j] y ∧ left^[j] (left y) ≤ right^[t] q := by
  obtain ⟨i₀,w'⟩ := w
  refine ⟨α i₀+20001,fun j hj => ?_⟩
  have g := left_iter_ge y4 j
  obtain ⟨x,hx⟩ : ∃ x, x+1 = left^[j] y := ⟨left^[j] y-1,by omega⟩
  classical
  have ex : ∃ i, x < α i := ⟨x+1,by have := M.mono.le_apply (x := x+1); omega⟩
  have s := Nat.find_spec ex
  have mi := fun k => Nat.find_min ex (m := k)
  generalize Nat.find ex = n at *
  have n0 : i₀ < n := by
    by_contra! o
    have := M.mono.monotone o
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt n0
  have l := not_lt.mp (mi (i₀+d) (by omega))
  have wd := w' (i₀+d) (by omega)
  obtain ⟨t,p,q,h,pq,e1,e2⟩ := from_root A _ _ (M.mem (i₀+d))
  refine ⟨p,q,t,root_eight A F M ⟨i₀,w'⟩ h pq,h,by omega,?_⟩
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',e2,← hx]
  have s' : (x:ℝ)+1 ≤ α (i₀+d+1) := by exact_mod_cast s
  have x2 : (20000:ℝ) ≤ x := by exact_mod_cast (show 20000 ≤ x by omega)
  have l := (left_real (show 1 ≤ x+1 by omega)).2
  push_cast at l
  have : (left (x+1):ℝ) ≤ β (i₀+d) := by linarith
  exact_mod_cast this

omit A F M w in
lemma left_iter_le (t : ℕ) (d : ℕ) (h : 3 ≤ a) : left^[t] a ≤ left^[t+d] a := by
  rw [Nat.add_comm,Function.iterate_add_apply]
  have := left_iter_ge h t
  have := left_iter_ge (show 3 ≤ left^[t] a by omega) d
  omega

omit A F M w in
lemma eight_cases (h : (p,q) ∈ left8) : (p = 6 ∧ q = 6) ∨ (p = 7 ∧ q = 7) ∨ (p = 7 ∧ q = 8) ∨
    (p = 8 ∧ q = 8) ∨ (p = 8 ∧ q = 9) ∨ (p = 9 ∧ q = 9) ∨ (p = 10 ∧ q = 11) ∨ (p = 11 ∧ q = 12) := by
  simpa [left8] using h

/-- The nonempty root from 7 to 8 occurs. -/
theorem root_seven : Mx Supply 7 8 := by
  obtain ⟨j₀,h⟩ := probe A F M w (show 3 ≤ 8 by omega)
  obtain ⟨p,q,t,l8,m,h1,h2⟩ := h (j₀+7) (by omega)
  have e := eight_cases l8
  rw [show left 8 = 11 by decide +kernel] at h2
  generalize hj : j₀+7 = j at *
  rcases Nat.lt_trichotomy t j with o | o | o
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt o
    rcases Nat.eq_zero_or_pos d with z | z
    · subst z
      rw [Nat.add_zero,Function.iterate_succ_apply,show left 8 = 11 by decide +kernel] at h1
      rw [Nat.add_zero,Function.iterate_succ_apply,show left 11 = 16 by decide +kernel] at h2
      have : p < 11 := (left_monotone.iterate t).reflect_lt h1
      exact (absurd_gap (t := 4) (y := 11) (z := 16) (by decide +kernel) (by omega) (by omega)
        le_rfl h2).elim
    · rw [show t+d+1 = t+(d+1) by omega,Function.iterate_add_apply] at h2
      have g : 18 ≤ left^[d+1] 11 := by
        obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_lt z
        have := left_iter_le 2 e (show 3 ≤ 11 by omega)
        rw [show left^[2] 11 = 23 by decide +kernel] at this
        rw [show 0+e+1+1 = 2+e by omega]
        omega
      exact (absurd_far (by omega) h2).elim
  · subst o
    have p8 : p < 8 := (left_monotone.iterate t).reflect_lt h1
    by_cases q7 : q ≤ 7
    · exact (absurd_gap (t := 5) (y := 7) (z := 11) (by decide +kernel) (by omega) q7
        le_rfl h2).elim
    · obtain ⟨rfl,rfl⟩ : p = 7 ∧ q = 8 := by omega
      exact m
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt o
    have a1 := (left_monotone.iterate (j+d+1)) (show 6 ≤ p by omega)
    have a2 := left_iter_le (a := 6) (j+1) d (by omega)
    rw [Function.iterate_succ_apply,show left 6 = 8 by decide +kernel] at a2
    rw [show j+1+d = j+d+1 by omega] at a2
    omega

/-- The empty root 6 or the root from 8 to 9 occurs. -/
theorem root_other : Mx Supply 6 6 ∨ Mx Supply 8 9 := by
  obtain ⟨j₀,h⟩ := probe A F M w (show 3 ≤ 9 by omega)
  obtain ⟨p,q,t,l8,m,h1,h2⟩ := h (j₀+7) (by omega)
  have e := eight_cases l8
  rw [show left 9 = 13 by decide +kernel] at h2
  generalize hj : j₀+7 = j at *
  rcases Nat.lt_trichotomy t j with o | o | o
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt o
    rw [show t+d+1 = t+(d+1) by omega,Function.iterate_add_apply] at h2
    have g : 18 ≤ left^[d+1] 13 := by
      have := left_iter_le 1 d (show 3 ≤ 13 by omega)
      rw [show left^[1] 13 = 19 by decide +kernel] at this
      rw [Nat.add_comm d 1]
      omega
    exact (absurd_far (by omega) h2).elim
  · subst o
    have p9 : p < 9 := (left_monotone.iterate t).reflect_lt h1
    by_cases q8 : q ≤ 8
    · exact (absurd_gap (t := 1) (y := 8) (z := 13) (by decide +kernel) (by omega) q8
        le_rfl h2).elim
    · obtain ⟨rfl,rfl⟩ : p = 8 ∧ q = 9 := by omega
      exact Or.inr m
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt o
    rcases Nat.eq_zero_or_pos d with z | z
    · subst z
      rw [Nat.add_zero,Function.iterate_succ_apply] at h1
      have h1 : left p < 9 := (left_monotone.iterate j).reflect_lt h1
      have p7 : p < 7 := by
        by_contra! o
        have := left_monotone o
        rw [show left 7 = 9 by decide +kernel] at this
        omega
      obtain ⟨rfl,rfl⟩ : p = 6 ∧ q = 6 := by omega
      exact Or.inl m
    · obtain ⟨e',rfl⟩ := Nat.exists_eq_add_of_lt z
      have a1 := (left_monotone.iterate (j+(0+e'+1)+1)) (show 6 ≤ p by omega)
      have a2 := left_iter_le (a := 6) (j+2) e' (by omega)
      rw [Function.iterate_add_apply left j 2,show left^[2] 6 = 11 by decide +kernel] at a2
      rw [show j+2+e' = j+(0+e'+1)+1 by omega] at a2
      have := (left_monotone.iterate j) (show 9 ≤ 11 by omega)
      omega

/-- The two alternatives with two roots. -/
theorem roots_two : Roots = {(6,6),(7,8)} ∨ Roots = {(7,8),(8,9)} := by
  have s := root_seven A F M w
  have s1 := s.pad A sup_supply
  rw [show left 7 = 9 by decide +kernel,show right 8 = 13 by decide +kernel] at s1
  have mem (e : ℕ × ℕ) (h : e ∈ Roots) := eight_cases (root_eight A F M w h.1 h.2)
  rcases root_other A F M w with o | o
  · left
    have o1 := o.pad A sup_supply
    have o2 := o1.pad A sup_supply
    rw [show left 6 = 8 by decide +kernel,show right 6 = 10 by decide +kernel] at o1 o2
    rw [show left 8 = 11 by decide +kernel,show right 10 = 16 by decide +kernel] at o2
    ext ⟨a,b⟩
    constructor
    · intro h
      have g := h.1
      dsimp only at g
      rcases mem _ h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl rfl
      · exact absurd (g.first s) (by omega)
      · exact Or.inr rfl
      · exact absurd (g.first o1) (by omega)
      · exact absurd (g.first o1) (by omega)
      · exact absurd (g.first s1) (by omega)
      · exact absurd (s1.lt g (by omega)) (by omega)
      · exact absurd (g.first o2) (by omega)
    · rintro (h | h)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact ⟨o,by omega⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h); exact ⟨s,by omega⟩
  · right
    have o1 := o.pad A sup_supply
    rw [show left 8 = 11 by decide +kernel,show right 9 = 15 by decide +kernel] at o1
    ext ⟨a,b⟩
    constructor
    · intro h
      have g := h.1
      dsimp only at g
      rcases mem _ h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have g1 := g.pad A sup_supply
        rw [show left 6 = 8 by decide +kernel,show right 6 = 10 by decide +kernel] at g1
        exact absurd (g1.first o) (by omega)
      · exact absurd (g.first s) (by omega)
      · exact Or.inl rfl
      · exact absurd (g.first o) (by omega)
      · exact Or.inr rfl
      · exact absurd (g.first s1) (by omega)
      · exact absurd (s1.lt g (by omega)) (by omega)
      · exact absurd (g.first o1) (by omega)
    · rintro (h | h)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact ⟨s,by omega⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h); exact ⟨o,by omega⟩

end

/-- A single root that meets its second image: long intervals from every large cut recur. -/
lemma single_long (h : Supply p q) (p4 : 4 ≤ p) (pq : p ≤ q)
    (st : ∀ a b, 4 ≤ a → a ≤ b → Supply a b → Strong a b)
    (c : left^[t] (left^[2] p) ≤ right^[t] q) (L : ℕ) :
    ∃ X, ∀ x ≥ X, Strong x (P x+L) := by
  refine ⟨left^[t+L+1] p,fun x hx => ?_⟩
  have g0 := left_iter_ge (show 3 ≤ p by omega) (t+L+1)
  obtain ⟨i,_,l,u⟩ := layer p4 (show p ≤ x by omega)
  have ii : t+L < i := by
    by_contra! o
    have := left_iter_le (a := p) (i+1) (t+L-i) (by omega)
    rw [Function.iterate_succ_apply,show i+1+(t+L-i) = t+L+1 by omega] at this
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
  have s := surplus c d
  have p2 := left_iter_ge (show 3 ≤ p by omega) 2
  have := left_iter_ge (show 3 ≤ left^[2] p by omega) (t+d)
  have sup : Supply (left^[t+d] p) (right^[t+d] q) := by
    refine (hit_supply (pads_le pq _)).mp fun r => ?_
    exact (full_test (by omega) pq (t+d) r).mpr ((hit_supply pq).mpr h _)
  have m := P_mono u.le
  have e : left^[t+d] (left^[2] p) = P (left^[t+d] (left p))-1 := by
    rw [show left^[2] p = left (left p) from rfl,← Function.iterate_succ_apply,
      Function.iterate_succ_apply',left_eq]
  have xp := le_P x
  exact st _ _ (by omega) (by omega) (supply_sub sup l (by omega) (by omega))

/-- Small upper singleton counts: the possible root sets, with long recurring intervals. -/
theorem small_upper (A : ¬ Supply 3 3) (hQ : ∃ N, ∀ n ≥ N, (U n:ℝ) ≤ 1.1*n) :
    (Roots = {(4,5)} ∨ Roots = {(4,4)} ∨ Roots = {(5,5)} ∨ Roots = {(6,6),(7,8)} ∨
      Roots = {(7,8),(8,9)}) ∧
    (∀ L, ∃ X, ∀ x ≥ X, Strong x (P x+L)) ∧
    (Roots = {(6,6),(7,8)} ∨ Roots = {(7,8),(8,9)} →
      (∀ α β, Enum α β → ∃ i₀, ∀ i ≥ i₀, 1.60*(α (i+1):ℝ) ≤ β i) ∧
      ∃ X, ∀ x ≥ X, Strong x ⌊1.60*(x:ℝ)⌋₊) := by
  have Li : Listed := listed_of A fun N₀ => by
    obtain ⟨N,hN⟩ := hQ
    refine ⟨N+N₀+1,by omega,?_⟩
    have := hN (N+N₀+1) (by omega)
    have : (0:ℝ) < ((N+N₀+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
    linarith
  have st (a b : ℕ) (h : 4 ≤ a) (ab : a ≤ b) (s : Supply a b) := supply_strong A Li h ab s
  by_cases F : Supply 5 5
  · have rf := roots_five A F
    have mem (e : ℕ × ℕ) (h : Roots = {e}) : Supply e.1 e.2 := by
      have : e ∈ Roots := by rw [h]; exact rfl
      exact this.1.2.2.1
    have ne (e : ℕ × ℕ) (h : Roots = {e}) : ¬ (Roots = {(6,6),(7,8)} ∨ Roots = {(7,8),(8,9)}) := by
      rintro (g | g)
      · have a1 : ((6,6) : ℕ × ℕ) ∈ Roots := by rw [g]; exact Or.inl rfl
        have a2 : ((7,8) : ℕ × ℕ) ∈ Roots := by rw [g]; exact Or.inr rfl
        rw [h] at a1 a2
        exact absurd (a1.trans a2.symm) (by decide)
      · have a1 : ((7,8) : ℕ × ℕ) ∈ Roots := by rw [g]; exact Or.inl rfl
        have a2 : ((8,9) : ℕ × ℕ) ∈ Roots := by rw [g]; exact Or.inr rfl
        rw [h] at a1 a2
        exact absurd (a1.trans a2.symm) (by decide)
    refine ⟨by tauto,?_,fun g => ?_⟩
    · rcases rf with h | h | h
      · exact single_long (t := 1) (mem _ h) (by omega) (by omega) st (by decide +kernel)
      · exact single_long (t := 2) (mem _ h) (by omega) (by omega) st (by decide +kernel)
      · exact single_long (t := 4) (mem _ h) (by omega) (by omega) st (by decide +kernel)
    · rcases rf with h | h | h <;> exact (ne _ h g).elim
  · obtain ⟨α,β,R,M,E,_,last⟩ := ends_listed A Li
    have wide : ∃ i₀, ∀ i ≥ i₀, 1.60*(α (i+1):ℝ) ≤ β i := by
      obtain ⟨i₁,h⟩ := E.squeeze A F last hQ (by norm_num)
      obtain ⟨i₂,g⟩ := E.gap 0
      refine ⟨i₁+i₂+1000,fun i hi => ?_⟩
      have := h i (by omega)
      have := g i (by omega)
      have := E.ge (i+1)
      have : (1000:ℝ) ≤ β i := by exact_mod_cast (show 1000 ≤ β i by omega)
      linarith
    have uni (α' β' : ℕ → ℕ) (M' : Enum α' β') : α' = α ∧ β' = β := by
      have r : Set.range α' = Set.range α := by
        ext a
        constructor
        · rintro ⟨i,rfl⟩; exact (M.all _ _ (M'.mem i)).imp fun j h => h.1
        · rintro ⟨i,rfl⟩; exact (M'.all _ _ (M.mem i)).imp fun j h => h.1
      have e := (M'.mono.range_inj_of_wellFoundedLT M.mono).mp r
      refine ⟨e,funext fun i => ?_⟩
      have := M'.mem i
      rw [e] at this
      exact this.first (M.mem i)
    have long : ∃ X, ∀ x ≥ X, Strong x ⌊1.60*(x:ℝ)⌋₊ := by
      obtain ⟨i₀,w⟩ := wide
      refine ⟨α i₀,fun x hx => ?_⟩
      obtain ⟨i,ii,l,u⟩ := E.index hx
      have w := w i ii
      have u' : (x:ℝ) ≤ α (i+1) := by exact_mod_cast u.le
      have x0 : (0:ℝ) ≤ x := Nat.cast_nonneg _
      have m := M.mem i
      refine (st _ _ m.1 m.2.1 m.2.2.1).sub l ?_ ?_
      · exact (Nat.le_floor_iff (by positivity)).mpr (by linarith)
      · have : ((⌊1.60*(x:ℝ)⌋₊:ℕ):ℝ) ≤ β i :=
          (Nat.floor_le (by positivity)).trans (by linarith)
        exact_mod_cast this
    have two := roots_two A F M wide
    refine ⟨by tauto,fun L => ?_,fun _ => ⟨fun α' β' M' => ?_,long⟩⟩
    · obtain ⟨X,h⟩ := long
      refine ⟨X+20*L+20000,fun x hx => (h x (by omega)).sub le_rfl (by have := le_P x; omega) ?_⟩
      refine (Nat.le_floor_iff (by positivity)).mpr ?_
      have := (P_real x).2
      have : (20*L+20000:ℝ) ≤ x := by exact_mod_cast (show 20*L+20000 ≤ x by omega)
      have : (0:ℝ) ≤ L := Nat.cast_nonneg _
      push_cast
      linarith
    · obtain ⟨rfl,rfl⟩ := uni α' β' M'
      exact wide

#print axioms listed_of
#print axioms small_upper
end Kol.Sg
