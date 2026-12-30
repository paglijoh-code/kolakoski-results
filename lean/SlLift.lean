import FinCycle
import KolakoskiCore.RangeF4

/-! structure/split-lifts, "Comparing adjacent systems": along the derivatives of a minimal
subsystem two consecutive systems that both differ from their exchanges occur again and again,
with a bound from the longest common word of two consecutive systems. -/
namespace Kol.Sl
open List Set TT TZ OM FG DZ Function
open Kol.FS (Ms der dc_base flip Meet DC no_two eq_of_meet limit_min flip_congr Lg_flip)
variable {A : Ms FC.Yh} {v w : List Bool} {i j m n L H : ℕ}

/-- The derivative of a minimal subsystem of X_K. -/
noncomputable abbrev D (A : Ms FC.Yh) : Ms FC.Yh := der (dc_base BY) A

/-- `C M = M`. -/
def Self (A : Ms FC.Yh) : Prop := flip A.1 = A.1

/-- `C M` lies in X_K and differs from `M`. -/
def Dist (A : Ms FC.Yh) : Prop := flip A.1 ⊆ FC.Yh ∧ flip A.1 ≠ A.1

lemma it (A : Ms FC.Yh) (i : ℕ) : D^[i+1] A = D (D^[i] A) := iterate_succ_apply' _ _ _

lemma lg_der : v ∈ Lg (D A).1 ↔ ∃ c, Fr c v ∈ Lg A.1 :=
  Lg_DD (fun x hx => (dc_base BY).noTri x (A.2.1 hx)) A.2.2.inv

lemma long (h : v ∈ Lg FC.Yh) (c : Bool) : 4*(v.length+4) ≤ 3*((Fr c v).length+4) := by
  obtain ⟨p,hp⟩ := Lg_Yh h
  have t := count_true_seg p v.length
  rw [hp] at t
  have := length_E_count c v
  have := length_count v
  simp only [Fr,Fx,length_cons,length_append,length_nil]
  omega

lemma one_mem (A : Ms FC.Yh) : [false] ∈ Lg A.1 := by
  obtain ⟨v,hv,h,-⟩ := OM.mixed A.2.1 A.2.2.ne
  obtain ⟨s,t,rfl⟩ := append_of_mem h
  exact Lg_infix ⟨s,t,by simp⟩ hv

/-- One step down with one system closed under exchange. -/
lemma down (s : Self A ∨ Self (D A)) (a : v ∈ Lg (D A).1) (b : v ∈ Lg (D (D A)).1) :
    ∃ c, Fr c v ∈ Lg A.1 ∧ Fr c v ∈ Lg (D A).1 := by
  obtain ⟨c,ha⟩ := lg_der.1 a
  obtain ⟨e,hb⟩ := lg_der.1 b
  by_cases q : c = e
  · exact ⟨c,ha,q ▸ hb⟩
  have r : e = !c := by revert q; cases c <;> cases e <;> simp
  rcases s with s | s
  · refine ⟨e,?_,hb⟩
    rw [← s,Lg_flip,cw_Fr,r,Bool.not_not]
    exact ha
  · refine ⟨c,ha,?_⟩
    rw [← s,Lg_flip,cw_Fr,← r]
    exact hb

/-- The growth of a common word: `(4/3)^L`. -/
theorem common (L : ℕ) : ∀ A : Ms FC.Yh, (∀ i < L, Self (D^[i] A) ∨ Self (D^[i+1] A)) →
    ∃ w ∈ Lg A.1, w ∈ Lg (D A).1 ∧ 5*4^L ≤ (w.length+4)*3^L := by
  induction L with
  | zero => exact fun A _ => ⟨_,one_mem A,one_mem _,by simp⟩
  | succ L ih =>
    intro A h
    obtain ⟨w,a,b,l⟩ := ih (D A) fun i hi => h (i+1) (by omega)
    obtain ⟨c,p,q⟩ := down (h 0 (by omega)) a b
    refine ⟨_,p,q,?_⟩
    have g := long ((D A).2.1 |> fun s => Lg_mono s a) c
    calc 5*4^(L+1) = 4*(5*4^L) := by ring
      _ ≤ 4*((w.length+4)*3^L) := by omega
      _ = 4*(w.length+4)*3^L := by ring
      _ ≤ 3*((Fr c w).length+4)*3^L := Nat.mul_le_mul_right _ g
      _ = ((Fr c w).length+4)*3^(L+1) := by ring

lemma shift (A : Ms FC.Yh) (i j : ℕ) : D^[i] (D^[j] A) = D^[j+i] A := by
  rw [← iterate_add_apply,Nat.add_comm]

/-- The finite bound: `H` bounds the common words of `M_j` and `M_{j+1}`. -/
theorem finite_bound (A : Ms FC.Yh) (j L H : ℕ)
    (h : ∀ i, j ≤ i → i < j+L → Self (D^[i] A) ∨ Self (D^[i+1] A))
    (hH : ∀ w ∈ Lg (D^[j] A).1, w ∈ Lg (D^[j+1] A).1 → w.length ≤ H) :
    5*4^L ≤ (H+4)*3^L := by
  obtain ⟨w,a,b,l⟩ := common L (D^[j] A) fun i hi => by
    rw [shift,shift]; exact h (j+i) (by omega) (by omega)
  rw [← it] at b
  exact l.trans (Nat.mul_le_mul_right _ (by have := hH w a b; omega))

/-- Different minimal systems have common words of bounded length. -/
theorem common_bound {A B : Ms FC.Yh} (h : A ≠ B) :
    ∃ H, ∀ w ∈ Lg A.1, w ∈ Lg B.1 → w.length ≤ H := by
  by_contra c
  push Not at c
  exact h (Subtype.ext (eq_of_meet A.2.2 B.2.2 fun n => by
    obtain ⟨w,a,b,l⟩ := c n
    exact ⟨w.length,l.le,w,a,b,le_rfl⟩))

lemma fixed (h : D A = A) (i : ℕ) : D^[i] A = A := iterate_fixed h i

/-- The case of equal neighbours: no later system is closed under exchange. -/
theorem equal_case (o : FC.Yh ≠ Xs) (h : D^[j+1] A = D^[j] A) (l : j ≤ i) :
    ¬ Self (D^[i] A) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [it] at h
  rw [← shift,fixed h]
  intro s
  exact no_two o _ s (by change Self (D _); rw [h]; exact s)

/-- Two consecutive systems that both differ from their exchanges occur arbitrarily deep. -/
theorem alternate (o : FC.Yh ≠ Xs) (A : Ms FC.Yh) (N : ℕ) :
    ∃ i ≥ N, ¬ Self (D^[i] A) ∧ ¬ Self (D^[i+1] A) := by
  by_contra c
  push Not at c
  have c' (i : ℕ) (h : N ≤ i) : Self (D^[i] A) ∨ Self (D^[i+1] A) := by
    by_cases s : Self (D^[i] A)
    · exact .inl s
    · exact .inr (c i h s)
  by_cases e : D^[N+1] A = D^[N] A
  · rcases c' N le_rfl with s | s
    · exact equal_case o e le_rfl s
    · exact equal_case o e (Nat.le_succ N) s
  · obtain ⟨H,hH⟩ := common_bound (Ne.symm e)
    have b (L : ℕ) := finite_bound A N L H (fun i h _ => c' i h) hH
    have g : ∀ L : ℕ, (L+3)*3^L ≤ 3*4^L := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        have : 3^L ≤ 4^L := Nat.pow_le_pow_left (by omega) L
        calc (L+1+3)*3^(L+1) = 3*((L+3)*3^L)+3*3^L := by ring
          _ ≤ 3*(3*4^L)+3*4^L := by omega
          _ = 3*4^(L+1) := by ring
    have h1 := b (3*H+12)
    have h2 := g (3*H+12)
    have p : 0 < 3^(3*H+12) := by positivity
    generalize 3^(3*H+12) = x at h1 h2 p
    generalize 4^(3*H+12) = y at h1 h2
    nlinarith

/-- A set `I` of indices that meets every adjacent pair and has `C M_i` in X_K. -/
theorem infinite_dist (o : FC.Yh ≠ Xs) (A : Ms FC.Yh) (I : Set ℕ) (adj : ∀ i, i ∈ I ∨ i+1 ∈ I)
    (sub : ∀ i ∈ I, flip (D^[i] A).1 ⊆ FC.Yh) (N : ℕ) : ∃ i ≥ N, i ∈ I ∧ Dist (D^[i] A) := by
  obtain ⟨i,h,a,b⟩ := alternate o A N
  rcases adj i with s | s
  · exact ⟨i,h,s,sub _ s,a⟩
  · exact ⟨i+1,by omega,s,sub _ s,b⟩

/-- The finite bound for such a set, for unequal neighbours. -/
theorem set_bound (A : Ms FC.Yh) (I : Set ℕ) (adj : ∀ i, i ∈ I ∨ i+1 ∈ I)
    (sub : ∀ i ∈ I, flip (D^[i] A).1 ⊆ FC.Yh)
    (no : ∀ i ∈ I, j ≤ i → i ≤ j+L → ¬ Dist (D^[i] A))
    (hH : ∀ w ∈ Lg (D^[j] A).1, w ∈ Lg (D^[j+1] A).1 → w.length ≤ H) :
    5*4^L ≤ (H+4)*3^L := by
  have s (i : ℕ) (hi : i ∈ I) (a : j ≤ i) (b : i ≤ j+L) : Self (D^[i] A) := by
    by_contra c
    exact no i hi a b ⟨sub i hi,c⟩
  refine finite_bound A j L H (fun i a b => ?_) hH
  rcases adj i with t | t
  · exact .inl (s i t a b.le)
  · exact .inr (s (i+1) t (by omega) (by omega))

/-- For equal neighbours every later index of `I` gives a distinct pair. -/
theorem set_equal (o : FC.Yh ≠ Xs) (I : Set ℕ) (sub : ∀ i ∈ I, flip (D^[i] A).1 ⊆ FC.Yh)
    (h : D^[j+1] A = D^[j] A) (l : j ≤ i) (hi : i ∈ I) : Dist (D^[i] A) :=
  ⟨sub i hi,equal_case o h l⟩

/-- The exchange of a minimal subsystem inside X_K. -/
def ex (A : Ms FC.Yh) (h : flip A.1 ⊆ FC.Yh) : Ms FC.Yh := ⟨flip A.1,h,A.2.2.cpl⟩

/-- A distinct pair gives two lifts of the next system. -/
theorem two_lifts (h : Dist A) : ∃ B ≠ A, D B = D A :=
  ⟨ex A h.1,fun e => h.2 (congrArg Subtype.val e),Subtype.ext (FS.DD_flip _)⟩

/-- Every lift of a derivative that is seen from `n` on is unique. -/
def Uniq (A : Ms FC.Yh) : Prop := ∃ N, ∀ i ≥ N, ∀ B, D B = D^[i+1] A → B = D^[i] A

lemma Uniq.no (h : Uniq A) : ∃ N, ∀ i ≥ N, ¬ Dist (D^[i] A) := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun i hi c => ?_⟩
  obtain ⟨B,ne,e⟩ := two_lifts c
  exact ne (h i hi B (by rw [it]; exact e))

/-- A minimal system read off from factor-closed families of words. -/
theorem descend (Q : ℕ → List Bool → Prop) (read : ∀ i c v, Q i (Fr c v) → Q (i+1) v)
    (A : Ms FC.Yh) (h : ∀ w ∈ Lg A.1, Q 0 w) : ∀ i, ∀ w ∈ Lg (D^[i] A).1, Q i w := by
  intro i
  induction i with
  | zero => exact h
  | succ i ih =>
    intro w hw
    rw [it] at hw
    obtain ⟨c,hc⟩ := lg_der.1 hw
    exact read i c w (ih _ hc)

theorem start (Q : List Bool → Prop) (fac : ∀ u v, u <:+: v → Q v → Q u)
    (lng : ∀ n, ∃ v, Q v ∧ n ≤ v.length) (K : ∀ v, Q v → ∃ p, seg p (p+v.length) = v) :
    ∃ A : Ms FC.Yh, ∀ w ∈ Lg A.1, Q w := by
  obtain ⟨A,hA,h⟩ := limit_min Q fac lng
  refine ⟨⟨A,fun x hx a n => ?_,hA⟩,h⟩
  obtain ⟨p,hp⟩ := K _ (h _ (wd_mem_Lg hx a n))
  rw [length_wd] at hp
  exact ⟨p,hp.symm⟩

lemma flip_sub (A : Ms FC.Yh) (h : ∀ w ∈ Lg A.1, ∃ p, seg p (p+w.length) = cw w) :
    flip A.1 ⊆ FC.Yh := by
  intro x hx a n
  have m : cw (wd x a n) ∈ Lg A.1 := Lg_flip.1 (wd_mem_Lg hx a n)
  obtain ⟨p,hp⟩ := h _ m
  rw [cw_cw] at hp
  exact ⟨p,by rw [← hp]; simp [cw]⟩

end Kol.Sl
