import LpLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! results/structure/lift-path-returns: random paths in a graph and the probability that they
are realized in `K`. -/
namespace Kol.Lp
open Filter Topology Function
open Kol.Stat
variable {c i : Bool} {m n r s j N b R x x' v h k : ℕ} {ε A : ℝ}
  {V : Set (List Bool)} {W U l f : List Bool} {δ : List Bool → Bool → ℤ}
  {q : List Bool → Bool → ℝ} {S S' : List Bool → Prop} {X Y : Set ℕ}

open Classical in
/-- The probability that the path of `n` steps from `W` has the property `S`, when each step uses
the available edge `i` at the current vertex `U` with probability `q U i`, independently. -/
noncomputable def pr (R : ℕ) (δ : List Bool → Bool → ℤ) (q : List Bool → Bool → ℝ) :
    ℕ → List Bool → (List Bool → Prop) → ℝ
  | 0, _, S => if S [] then 1 else 0
  | n+1, W, S => ∑ i, if Par R W i then q W i*pr R δ q n (nxt R δ W i) fun l => S (i :: l) else 0

open Classical in
/-- Transition probabilities bounded below by `ε`. -/
structure Wt (R : ℕ) (V : Set (List Bool)) (q : List Bool → Bool → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  low : ∀ W ∈ V, ∀ i, Par R W i → ε ≤ q W i
  sum : ∀ W ∈ V, (∑ i, if Par R W i then q W i else 0) = 1

/-- The path is realized from an occurrence of its start at some cut of `X`. -/
def Rl (R : ℕ) (δ : List Bool → Bool → ℤ) (X : Set ℕ) (W l : List Bool) :=
  ∃ x ∈ X, Real R δ W l x

lemma pr_nonneg (G : Gr R b V δ) (w : Wt R V q ε) (n) : ∀ W ∈ V, ∀ S, 0 ≤ pr R δ q n W S := by
  induction n with
  | zero => intro W _ S; unfold pr; split_ifs <;> norm_num
  | succ n ih =>
    intro W hW S
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs with p
    · exact mul_nonneg (w.pos.le.trans (w.low W hW i p)) (ih _ (G.step W hW i p) _)
    · exact le_rfl

lemma pr_mono (G : Gr R b V δ) (w : Wt R V q ε) (n) : ∀ W ∈ V, ∀ S S' : List Bool → Prop,
    (∀ l, S l → S' l) → pr R δ q n W S ≤ pr R δ q n W S' := by
  induction n with
  | zero =>
    intro W _ S S' h
    unfold pr
    split_ifs with a b
    · exact le_rfl
    · exact absurd (h _ a) b
    · norm_num
    · exact le_rfl
  | succ n ih =>
    intro W hW S S' h
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with p
    · exact mul_le_mul_of_nonneg_left (ih _ (G.step W hW i p) _ _ fun l => h _)
        (w.pos.le.trans (w.low W hW i p))
    · exact le_rfl

/-- An event containing all paths has probability one. -/
lemma pr_all (G : Gr R b V δ) (w : Wt R V q ε) (n) : ∀ W ∈ V, ∀ S : List Bool → Prop,
    (∀ l, Valid R δ W l → S l) → pr R δ q n W S = 1 := by
  induction n with
  | zero => intro W _ S h; unfold pr; exact ite_eq_left (h [] trivial)
  | succ n ih =>
    intro W hW S h
    rw [← w.sum W hW]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with p
    · rw [ih _ (G.step W hW i p) _ fun l hl => h (i :: l) ⟨p,hl⟩,mul_one]
    · rfl

lemma pr_le_one (G : Gr R b V δ) (w : Wt R V q ε) (n) (hW : W ∈ V) (S) : pr R δ q n W S ≤ 1 := by
  rw [← pr_all G w n W hW (fun _ => True) fun _ _ => trivial]
  exact pr_mono G w n W hW _ _ fun _ _ => trivial

/-- Longer paths are realized less often. -/
lemma pr_succ_le (G : Gr R b V δ) (w : Wt R V q ε) (n) : ∀ W ∈ V, ∀ S : List Bool → Prop,
    (∀ l i, S (l++[i]) → S l) → pr R δ q (n+1) W S ≤ pr R δ q n W S := by
  induction n with
  | zero =>
    intro W hW S h
    by_cases a : S []
    · rw [show pr R δ q 0 W S = 1 from ite_eq_left a]
      exact pr_le_one G w _ hW _
    · rw [show pr R δ q 0 W S = 0 from ite_eq_right a]
      refine (Finset.sum_eq_zero fun i _ => ?_).le
      split_ifs with p
      · rw [show pr R δ q 0 (nxt R δ W i) (fun l => S (i :: l)) = 0 from
          ite_eq_right fun g => a (h [] i g),mul_zero]
      · rfl
  | succ n ih =>
    intro W hW S h
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with p
    · exact mul_le_mul_of_nonneg_left (ih _ (G.step W hW i p) _ fun l j => h (i :: l) j)
        (w.pos.le.trans (w.low W hW i p))
    · exact le_rfl

lemma rl_prefix (l i) (h : Rl R δ X W (l++[i])) : Rl R δ X W l :=
  h.imp fun _ g => ⟨g.1,(real_snoc.mp g.2).1⟩

lemma pr_anti (G : Gr R b V δ) (w : Wt R V q ε) (hW : W ∈ V) (h : m ≤ n) :
    pr R δ q n W (Rl R δ X W) ≤ pr R δ q m W (Rl R δ X W) := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (pr_succ_le G w n W hW _ rl_prefix).trans ih

/-- The cuts reached by one step from the occurrences of `W` at cuts of `X`. -/
def push (R : ℕ) (δ : List Bool → Bool → ℤ) (W : List Bool) (i : Bool) (X : Set ℕ) : Set ℕ :=
  {x' | ∃ x ∈ X, At R x W ∧ x.bodd = i ∧ ((P x:ℤ)+δ W i).toNat = x'}

lemma rl_push (h : Rl R δ X W (i :: l)) : Rl R δ (push R δ W i X) (nxt R δ W i) l := by
  obtain ⟨x,hx,h1,h2,h3⟩ := h
  exact ⟨_,⟨x,hx,h1,h2,rfl⟩,h3⟩

lemma push_ge (G : Gr R b V δ) (hW : W ∈ V) (h : X ⊆ Set.Ici k) :
    push R δ W i X ⊆ Set.Ici (k+1) := by
  rintro _ ⟨x,hx,h1,h2,rfl⟩
  have p : Par R W i := ⟨x,h1,h2⟩
  have := (step_at G.mar (G.lo W hW i p) (G.hi W hW i p) h1).1
  have := h hx
  rw [Set.mem_Ici] at this ⊢
  omega

/-- **Loss.** If the path `f` from `W` is not realized from the cuts of `X`, all beyond `N`, the
probability of realization loses a fixed fraction in `|f|` steps. -/
lemma loss (G : Gr R b V δ) (w : Wt R V q ε) (hA : 0 ≤ A)
    (a : ∀ U ∈ V, pr R δ q h U (Rl R δ (Set.Ici N) U) ≤ A) (f : List Bool) :
    ∀ W ∈ V, ∀ X ⊆ Set.Ici N, Valid R δ W f → (∀ x ∈ X, ¬ Real R δ W f x) →
      pr R δ q (f.length+h) W (Rl R δ X W) ≤ (1-ε^f.length)*A := by
  classical
  induction f with
  | nil =>
    intro W hW X _ _ no
    rw [List.length_nil,pow_zero,sub_self,zero_mul]
    refine (pr_anti G w hW (Nat.zero_le _)).trans (ite_eq_right ?_).le
    rintro ⟨x,hx,g⟩
    exact no x hx g
  | cons i f ih =>
    intro W hW X hX vf no
    rw [List.length_cons,show f.length+1+h = f.length+h+1 by omega]
    have q0 (j) (p : Par R W j) : 0 ≤ q W j := w.pos.le.trans (w.low W hW j p)
    have t (j) : (if Par R W j then q W j*pr R δ q (f.length+h) (nxt R δ W j)
        (fun l => Rl R δ X W (j :: l)) else 0) ≤
        (if Par R W j then q W j else 0)*A-(if j = i then ε^(f.length+1)*A else 0) := by
      split_ifs with p e e
      · subst e
        have g := (pr_mono G w (f.length+h) _ (G.step W hW j p) _ _ fun l => rl_push).trans
          (ih _ (G.step W hW j p) (push R δ W j X)
            ((push_ge G hW hX).trans (Set.Ici_subset_Ici.mpr (by omega))) vf.2 (by
              rintro _ ⟨x,hx,h1,h2,rfl⟩ g
              exact no x hx ⟨h1,h2,g⟩))
        have g1 := mul_le_mul_of_nonneg_left g (q0 j p)
        have g2 := mul_le_mul_of_nonneg_right (w.low W hW j p)
          (mul_nonneg (pow_nonneg w.pos.le f.length) hA)
        rw [pow_succ]
        linarith
      · have g := (pr_mono G w (f.length+h) _ (G.step W hW j p) _ _ fun l => rl_push).trans
          ((pr_anti G w (G.step W hW j p) (show h ≤ f.length+h by omega)).trans
            ((pr_mono G w h _ (G.step W hW j p) _ (Rl R δ (Set.Ici N) _) fun l ⟨x,hx,k⟩ =>
              ⟨x,Set.Ici_subset_Ici.mpr (by omega) (push_ge G hW hX hx),k⟩).trans
              (a _ (G.step W hW j p))))
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left g (q0 j p)
      · subst e; exact absurd vf.1 p
      · simp
    refine (Finset.sum_le_sum fun j _ => t j).trans ?_
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,w.sum W hW,Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ,ite_true]
    linarith

/-- After a bounded number of steps every witness has passed the cutoff. -/
lemma passed (G : Gr R b V δ) (w : Wt R V q ε)
    (a : ∀ U ∈ V, pr R δ q h U (Rl R δ (Set.Ici N) U) ≤ A) (n) : ∀ W ∈ V, ∀ k, N ≤ k+n →
      ∀ X ⊆ Set.Ici k, pr R δ q (n+h) W (Rl R δ X W) ≤ A := by
  classical
  induction n with
  | zero =>
    intro W hW k hk X hX
    rw [zero_add]
    exact (pr_mono G w h W hW _ _ fun l ⟨x,hx,g⟩ =>
      ⟨x,Set.Ici_subset_Ici.mpr (by omega) (hX hx),g⟩).trans (a W hW)
  | succ n ih =>
    intro W hW k hk X hX
    rw [show n+1+h = n+h+1 by omega]
    calc _ ≤ ∑ i, (if Par R W i then q W i else 0)*A := Finset.sum_le_sum fun i _ => ?_
      _ = A := by rw [← Finset.sum_mul,w.sum W hW,one_mul]
    split_ifs with p
    · exact mul_le_mul_of_nonneg_left ((pr_mono G w _ _ (G.step W hW i p) _ _ fun l => rl_push).trans
        (ih _ (G.step W hW i p) (k+1) (by omega) _ (push_ge G hW hX)))
        (w.pos.le.trans (w.low W hW i p))
    · rw [zero_mul]

/-- From `U` every finite path is realized arbitrarily late. -/
def LateFrom (R : ℕ) (δ : List Bool → Bool → ℤ) (U : List Bool) :=
  ∀ l, Valid R δ U l → ∀ N, ∃ x ≥ N, Real R δ U l x

/-- **Exponential decay.** If from no vertex all finite paths are realized arbitrarily late, the
probability of realization decays exponentially. -/
theorem decay (G : Gr R b V δ) (w : Wt R V q ε) (no : ∀ U ∈ V, ¬ LateFrom R δ U) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h ≥ h₀ → ∀ W ∈ V,
      pr R δ q h W (Rl R δ Set.univ W) ≤ σ^h := by
  have e1 : ε ≤ 1 := by
    obtain ⟨W,hW⟩ := G.ne
    obtain ⟨x,hx⟩ := G.occ W hW
    have p : Par R W x.bodd := ⟨x,hx,rfl⟩
    classical
    rw [← w.sum W hW]
    refine (w.low W hW _ p).trans ?_
    have := Finset.single_le_sum (f := fun i => if Par R W i then q W i else 0) (fun i _ => by
      split_ifs with p
      · exact w.pos.le.trans (w.low W hW i p)
      · exact le_rfl) (Finset.mem_univ x.bodd)
    simpa only [p,ite_true] using this
  have bad : ∀ U : List Bool, ∃ f N, U ∈ V → Valid R δ U f ∧ ∀ x ≥ N, ¬ Real R δ U f x := fun U => by
    by_cases hU : U ∈ V
    · have := no U hU
      unfold LateFrom at this
      push Not at this
      obtain ⟨f,vf,N,g⟩ := this
      exact ⟨f,N,fun _ => ⟨vf,g⟩⟩
    · exact ⟨[],0,fun g => absurd g hU⟩
  choose f M hf using bad
  let T := G.finite.toFinset
  let m := T.sup (fun U => (f U).length)+1
  let N := T.sup M
  have hm {U} (hU : U ∈ V) : (f U).length ≤ m :=
    (Finset.le_sup (f := fun U => (f U).length) (G.finite.mem_toFinset.mpr hU)).trans (Nat.le_succ _)
  have hN {U} (hU : U ∈ V) : M U ≤ N := Finset.le_sup (G.finite.mem_toFinset.mpr hU)
  have one {h : ℕ} {A : ℝ} (hA : 0 ≤ A) (a : ∀ U ∈ V, pr R δ q h U (Rl R δ (Set.Ici N) U) ≤ A) :
      ∀ U ∈ V, pr R δ q (m+h) U (Rl R δ (Set.Ici N) U) ≤ (1-ε^m)*A := fun U hU => by
    refine (pr_anti G w hU (show (f U).length+h ≤ m+h by have := hm hU; omega)).trans
      ((loss G w hA a (f U) U hU _ Set.Subset.rfl (hf U hU).1 fun x hx =>
        (hf U hU).2 x ((hN hU).trans hx)).trans (mul_le_mul_of_nonneg_right ?_ hA))
    have := pow_le_pow_of_le_one w.pos.le e1 (hm hU)
    linarith
  let ρ := max (1-ε^m) (1/2)
  have r0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  have r1 : ρ < 1 := max_lt (by have := pow_pos w.pos m; linarith) (by norm_num)
  have it (t : ℕ) : ∀ U ∈ V, pr R δ q (m*t) U (Rl R δ (Set.Ici N) U) ≤ ρ^t := by
    induction t with
    | zero => intro U hU; rw [pow_zero]; exact pr_le_one G w _ hU _
    | succ t ih =>
      intro U hU
      rw [show m*(t+1) = m+m*t by ring,pow_succ']
      exact (one (pow_nonneg r0.le t) ih U hU).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg r0.le t))
  have m1 : 1 ≤ m := by omega
  let σ := ρ^(1/((4*m:ℕ):ℝ))
  have s0 : 0 < σ := Real.rpow_pos_of_pos r0 _
  have s1 : σ < 1 := Real.rpow_lt_one r0.le r1 (by positivity)
  have sp : σ^(4*m) = ρ := by
    change (ρ^(1/((4*m:ℕ):ℝ)))^(4*m) = ρ
    rw [one_div]
    exact Real.rpow_inv_natCast_pow r0.le (by omega)
  refine ⟨σ,s0,s1,N+m*(N+2),fun h hh W hW => ?_⟩
  let t := (h-N)/m
  have t1 : m*t ≤ h-N := Nat.mul_div_le _ _
  have t2 : h-N < m*(t+1) := by
    have := Nat.lt_div_mul_add (a := h-N) (b := m) (by omega)
    change h-N < m*((h-N)/m+1)
    rw [mul_add,mul_one,mul_comm]; exact this
  have t3 : N+2 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have a := (pr_anti (X := Set.univ) (q := q) G w hW (show N+m*t ≤ h by omega)).trans
    (passed G w (it t) N W hW 0 (by omega) _ fun x _ => Nat.zero_le x)
  refine a.trans ?_
  rw [← sp,← pow_mul]
  refine pow_le_pow_of_le_one s0.le s1.le ?_
  have u1 : m*(N+2) ≤ m*t := Nat.mul_le_mul_left m t3
  have u2 : 1*(N+2) ≤ m*(N+2) := Nat.mul_le_mul_right _ m1
  have u3 : m*1 ≤ m*t := Nat.mul_le_mul_left m (by omega)
  rw [mul_add] at t2
  rw [mul_assoc]
  omega

/-! ### The uniform choice of edges -/

open Classical in
/-- Each available edge at a vertex is chosen with the same probability. -/
noncomputable def unif (R : ℕ) (W : List Bool) (_ : Bool) : ℝ :=
  1/((Finset.univ.filter fun i => Par R W i).card:ℝ)

lemma unif_wt (G : Gr R b V δ) : Wt R V (unif R) (1/2) where
  pos := by norm_num
  low W hW i p := by
    classical
    have c1 : 0 < (Finset.univ.filter fun i => Par R W i).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,p⟩⟩
    have c2 : (Finset.univ.filter fun i => Par R W i).card ≤ 2 :=
      (Finset.card_le_univ _).trans (by simp)
    exact one_div_le_one_div_of_le (by exact_mod_cast c1) (by exact_mod_cast c2)
  sum W hW := by
    classical
    obtain ⟨x,hx⟩ := G.occ W hW
    have c1 : 0 < (Finset.univ.filter fun i => Par R W i).card :=
      Finset.card_pos.mpr ⟨x.bodd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩⟩
    rw [← Finset.sum_filter]
    simp only [unif]
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel (by exact_mod_cast c1.ne')

/-- The note's `p_h`: the probability that a uniformly chosen path of `h` edges from `W` is
realized from some occurrence of `W` in `K`. -/
noncomputable def p (R : ℕ) (δ : List Bool → Bool → ℤ) (W : List Bool) (h : ℕ) : ℝ :=
  pr R δ (unif R) h W fun l => ∃ x, Real R δ W l x

lemma p_eq : p R δ W h = pr R δ (unif R) h W (Rl R δ Set.univ W) := by
  unfold p Rl
  simp only [Set.mem_univ,true_and]

/-- The vertices reachable from `U`. -/
def reachable (R : ℕ) (δ : List Bool → Bool → ℤ) (U : List Bool) : Set (List Bool) :=
  {T | ∃ l, Valid R δ U l ∧ dest R δ U l = T}

lemma Gr.reach (G : Gr R b V δ) (hU : U ∈ V) : Gr R b (reachable R δ U) δ := by
  have sub {T} (hT : T ∈ reachable R δ U) : T ∈ V := by
    obtain ⟨l,h1,rfl⟩ := hT
    exact G.dest_mem hU h1
  refine ⟨⟨U,[],trivial,rfl⟩,G.mar,fun W hW => G.occ W (sub hW),fun W hW => G.lo W (sub hW),
    fun W hW => G.hi W (sub hW),?_⟩
  rintro _ ⟨l,h1,rfl⟩ i p
  exact ⟨l++[i],(valid_append _).mpr ⟨h1,p,trivial⟩,dest_snoc⟩

lemma real_append (l') : Real R δ W (l++l') x →
    Real R δ (dest R δ W l) l' (fin R δ W l x) := by
  induction l generalizing W x with
  | nil => exact id
  | cons j l ih => exact fun h => ih h.2.2

lemma Real.of_append (l') : Real R δ W (l++l') x → Real R δ W l x := by
  induction l generalizing W x with
  | nil => exact Real.at
  | cons j l ih => exact fun h => ⟨h.1,h.2.1,ih h.2.2⟩

/-- Every vertex reachable from such a vertex has the same property. -/
theorem Gr.late_reach (G : Gr R b V δ) (hU : U ∈ V) (L : LateFrom R δ U) :
    AllLate R (reachable R δ U) δ := by
  rintro _ ⟨l,h1,rfl⟩ l' h2 N
  obtain ⟨x,hx,g⟩ := L (l++l') ((valid_append _).mpr ⟨h1,h2⟩) N
  have := G.fin_ge hU (Real.of_append l' g)
  exact ⟨_,by omega,real_append l' g⟩

/-- On a graph as in condition 2 every `p_h` equals one. -/
theorem p_one (G : Gr R b V δ) (A : AllLate R V δ) (hW : W ∈ V) (h) : p R δ W h = 1 :=
  pr_all G (unif_wt G) h W hW _ fun l hl => (A W hW l hl 0).imp fun _ g => g.2

theorem limsup_one (G : Gr R b V δ) (hW : W ∈ V)
    (e : limsup (fun h : ℕ => p R δ W h^(1/(h:ℝ))) atTop = 1) : ∃ U ∈ V, LateFrom R δ U := by
  by_contra! no
  obtain ⟨σ,s0,s1,h₀,k⟩ := decay G (unif_wt G) no
  have nn (h) : 0 ≤ p R δ W h := pr_nonneg G (unif_wt G) h W hW _
  have bd : IsBoundedUnder (· ≥ ·) atTop fun h : ℕ => p R δ W h^(1/(h:ℝ)) :=
    isBoundedUnder_of ⟨0,fun h => Real.rpow_nonneg (nn h) _⟩
  have := limsup_le_of_le bd.isCoboundedUnder_le (a := σ) (by
    filter_upwards [eventually_ge_atTop (h₀+1)] with h hh
    have a := k h (by omega) W hW
    rw [← p_eq] at a
    calc _ ≤ (σ^h)^(1/(h:ℝ)) := Real.rpow_le_rpow (nn h) a (by positivity)
      _ = σ := by rw [one_div]; exact Real.pow_rpow_inv_natCast s0.le (by omega))
  linarith

/-- **The equivalent test by finite paths.** -/
theorem finite_paths : List.TFAE [
    ∃ F b, CondF F b,
    ∃ R b V δ, Gr R b V δ ∧ AllLate R V δ,
    ∃ R b V δ, Gr R b V δ ∧ ∃ W ∈ V,
      limsup (fun h : ℕ => p R δ W h^(1/(h:ℝ))) atTop = 1] := by
  tfae_have 1 ↔ 2 := condF_iff_graph
  tfae_have 2 → 3 := by
    rintro ⟨R,b,V,δ,G,A⟩
    obtain ⟨W,hW⟩ := G.ne
    refine ⟨R,b,V,δ,G,W,hW,?_⟩
    simp only [p_one G A hW,Real.one_rpow]
    exact limsup_const 1
  tfae_have 3 → 2 := by
    rintro ⟨R,b,V,δ,G,W,hW,e⟩
    obtain ⟨U,hU,L⟩ := limsup_one G hW e
    exact ⟨R,b,_,δ,G.reach hU,G.late_reach hU L⟩
  tfae_finish

end Kol.Lp
