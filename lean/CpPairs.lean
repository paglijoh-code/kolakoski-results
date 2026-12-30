import CpRare
import CaEight
import RuleOne

/-! two-copies, Lemma J: the pairs of sites in the images of two copies. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool}

lemma lf_run (h : y ∈ Xs) (c : Bool) : wd (lf c y) 0 (val (y 0)) = List.replicate (val (y 0)) c := by
  have h0 : lf c y 0 = c := (lf_mem h c).2.2
  cases e : y 0
  · simp [wd,val,h0]
  · have h1 := Kol.Ru.lf_next h c e
    rw [zsh_apply,zero_add] at h1
    simp only [wd,val,List.ofFn_succ,List.ofFn_zero]
    simp [h0,h1]

lemma wd_head (y : ℤ → Bool) (n : ℕ) : wd y 0 (n+1) = y 0 :: wd (zsh 1 y) 0 n := by
  have : wd y 0 1 = [y 0] := by simp [wd]
  rw [Nat.add_comm,wd_add,this,wd_zsh]; rfl

/-- The word of the expansion. -/
theorem lf_wd (n : ℕ) : ∀ {y : ℤ → Bool}, y ∈ Xs → ∀ c,
    wd (lf c y) 0 (valsum (wd y 0 n)) = E c (wd y 0 n) ∧
      zsh (valsum (wd y 0 n)) (lf c y) = lf (c ^^ n.bodd) (zsh n y) := by
  induction n with
  | zero => intro y h c; simp [wd,valsum]
  | succ n ih =>
    intro y h c
    obtain ⟨a,b⟩ := ih (zsh_mem_Xs h 1) (!c)
    have e : valsum (y 0 :: wd (zsh 1 y) 0 n) = val (y 0)+valsum (wd (zsh 1 y) 0 n) := by simp [valsum]
    rw [wd_head,e]
    constructor
    · rw [wd_add,lf_run h,E,← a,← lf_step h c,wd_zsh (lf c y),add_comm (0:ℤ)]
    · rw [Nat.cast_add,add_comm,← zsh_zsh,lf_step h,b,zsh_zsh,Nat.bodd_succ,Nat.cast_succ]
      cases c <;> cases n.bodd <;> rfl

/-- The sum over the image of one site, over both first letters. -/
noncomputable def up (f : (ℤ → Bool) → ℝ) (y : ℤ → Bool) : ℝ :=
  (∑ e ∈ Finset.range (val (y 0)), f (zsh e (lf false y))+
    ∑ e ∈ Finset.range (val (y 0)), f (zsh e (lf true y)))/2

/-- The sum of f over the first n sites. -/
noncomputable def sf (f : (ℤ → Bool) → ℝ) (n : ℕ) (y : ℤ → Bool) : ℝ := ∑ i ∈ Finset.range n, f (zsh i y)

lemma sf_up (f : (ℤ → Bool) → ℝ) (h : y ∈ Xs) (n : ℕ) :
    (sf f (valsum (wd y 0 n)) (lf false y)+sf f (valsum (wd y 0 n)) (lf true y))/2 = sf (up f) n y := by
  induction n with
  | zero => simp [sf,wd,valsum]
  | succ n ih =>
    have e : valsum (wd y 0 (n+1)) = valsum (wd y 0 n)+val (zsh n y 0) := by
      rw [wd_add]; simp [wd,valsum]
    have q c : sf f (valsum (wd y 0 (n+1))) (lf c y) = sf f (valsum (wd y 0 n)) (lf c y)+
        ∑ e ∈ Finset.range (val (zsh n y 0)), f (zsh e (lf (c ^^ n.bodd) (zsh n y))) := by
      rw [e,sf,Finset.sum_range_add,← (lf_wd n h c).2]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zsh_zsh,Nat.cast_add,add_comm (i:ℤ)]
    rw [q,q]
    have r : sf (up f) (n+1) y = sf (up f) n y+up f (zsh n y) := Finset.sum_range_succ _ _
    rw [r,← ih,up]
    cases n.bodd
    · simp only [Bool.xor_false]; ring
    · simp only [Bool.xor_true,Bool.not_false,Bool.not_true]; ring

/-- E[(y_j − m)₊; J = j] for the words A (of the copy) and V (between the copies), over fair letters. -/
noncomputable def Wj (m : ℕ) : ℕ → List Bool → List Bool → ℝ
  | 0, A, V => if V.length.bodd then ((A.length-m:ℕ):ℝ) else 0
  | j+1, A, V => if V.length.bodd then 0 else
      (Wj m j (E false A) (E false V)+Wj m j (E true A) (E true V))/2

lemma wj_nonneg (m j : ℕ) : ∀ A V, 0 ≤ Wj m j A V := by
  induction j with
  | zero => intro A V; rw [Wj]; split_ifs <;> positivity
  | succ j ih =>
    intro A V; rw [Wj]; split_ifs
    · exact le_rfl
    · have := ih (E false A) (E false V); have := ih (E true A) (E true V); positivity

noncomputable def Hj (m j : ℕ) : (ℤ → Bool) → ℝ := up^[j] (ra (pw m))

/-- **Lemma J, for one sequence.** -/
theorem wj_le (m j : ℕ) : ∀ {x : ℤ → Bool}, x ∈ Xs → ∀ n t : ℕ, wd (zsh t x) 0 n = wd x 0 n →
    2*Wj m j (wd x 0 n) (wd x 0 t) ≤ sf (Hj m j) n x+sf (Hj m j) n (zsh t x) := by
  induction j with
  | zero =>
    intro x h n t e
    rw [Wj,length_wd,length_wd]
    have p f k (hf : ∀ z, 0 ≤ f z) (y : ℤ → Bool) : 0 ≤ sf f k y := Finset.sum_nonneg fun i _ => hf _
    have nn := ra_nonneg (pw m)
    change _ ≤ sf (ra (pw m)) n x+sf (ra (pw m)) n (zsh t x)
    split_ifs with o
    · have a (y : ℤ → Bool) : sf (ra (pw m)) (n-m) y ≤ sf (ra (pw m)) n y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) fun i _ _ => nn _
      refine le_trans (le_of_eq ?_) (add_le_add (a x) (a (zsh t x)))
      rw [sf,sf,← Finset.sum_add_distrib]
      have q i (hi : i ∈ Finset.range (n-m)) : ra (pw m) (zsh i x)+ra (pw m) (zsh i (zsh t x)) = 2 := by
        have hi := Finset.mem_range.1 hi
        rw [zsh_zsh,add_comm (i:ℤ),← zsh_zsh]
        refine ra_odd ?_ ?_
        · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show i+m ≤ n by omega)
          rw [hr,wd_add,wd_add,wd_add x,wd_add x] at e
          have := (List.append_inj (List.append_inj e (by simp [length_wd])).1 (by simp [length_wd])).2
          rw [zsh_zsh,add_comm (t:ℤ),← zsh_zsh,pw,pw,wd_zsh (zsh t x),wd_zsh x i]
          exact this
        · by_contra ne
          rw [Nat.not_odd_iff_even] at ne
          obtain ⟨k,rfl⟩ := ne
          simp at o
      rw [Finset.sum_congr rfl q]
      simp [mul_comm]
    · rw [mul_zero]; exact add_nonneg (p _ _ nn _) (p _ _ nn _)
  | succ j ih =>
    intro x h n t e
    have hs : Hj m (j+1) = up (Hj m j) := Function.iterate_succ_apply' _ _ _
    rw [Wj,length_wd,hs,← sf_up _ h,← sf_up _ (zsh_mem_Xs h t),e]
    have nn : ∀ j z, 0 ≤ Hj m j z := by
      intro j
      induction j with
      | zero => exact ra_nonneg _
      | succ j i =>
        intro z
        have : Hj m (j+1) = up (Hj m j) := Function.iterate_succ_apply' _ _ _
        rw [this,up]
        exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => i _)
          (Finset.sum_nonneg fun _ _ => i _)) zero_le_two
    have p k (y : ℤ → Bool) : 0 ≤ sf (Hj m j) k y := Finset.sum_nonneg fun i _ => nn j _
    split_ifs with o
    · rw [mul_zero]
      have := p (valsum (wd x 0 n))
      have := this (lf false x); have := p (valsum (wd x 0 n)) (lf true x)
      have := p (valsum (wd x 0 n)) (lf false (zsh t x)); have := p (valsum (wd x 0 n)) (lf true (zsh t x))
      positivity
    · have o : t.bodd = false := by simpa using o
      have q c := by
        have a := lf_wd n h c
        have b := lf_wd n (zsh_mem_Xs h t) c
        have d := lf_wd t h c
        rw [o,Bool.xor_false] at d
        rw [e] at b
        have := ih (lf_mem h c).1 (valsum (wd x 0 n)) (valsum (wd x 0 t)) (by rw [d.2,b.1,a.1])
        rwa [a.1,d.1,d.2] at this
      have := q false
      have := q true
      linarith
end Kol.Cp
