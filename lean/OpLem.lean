import OpPoly
import Mathlib.Data.Finset.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! structure/one-path, Lemma 5: one path of a finite binary tree serves many tests. -/
namespace Kol.Op
open Finset

/-! ### Trees and paths -/

/-- A finite rooted tree in which every inner node has two children; inner nodes carry a : α, leaves b : β. -/
inductive BT (α β : Type*)
  | leaf (b : β) : BT α β
  | node (a : α) (l r : BT α β) : BT α β

variable {α β : Type*}

/-- Every inner node satisfies P, all labels are < n, and labels decrease strictly along every path. -/
def BT.Ok (P : α → Prop) (lab : α → ℕ) : ℕ → BT α β → Prop
  | _, .leaf _ => True
  | n, .node a l r => P a ∧ lab a < n ∧ l.Ok P lab (lab a) ∧ r.Ok P lab (lab a)

/-- q is the list of inner nodes on a path from the root to the leaf with c, with the turns
(true: to the left). -/
def BT.Path : BT α β → List (α × Bool) → β → Prop
  | .leaf b, q, c => q = [] ∧ c = b
  | .node a l r, q, c => (∃ q', q = (a,true) :: q' ∧ l.Path q' c) ∨ (∃ q', q = (a,false) :: q' ∧ r.Path q' c)

/-- X_v: 1-p_v to the left, -p_v to the right. -/
def turn (p : α → ℝ) (x : α × Bool) : ℝ := if x.2 then 1-p x.1 else -p x.1

lemma BT.Ok.mono {P : α → Prop} {lab : α → ℕ} {n m : ℕ} (h : n ≤ m) {t : BT α β} (o : t.Ok P lab n) :
    t.Ok P lab m := by
  cases t with
  | leaf b => trivial
  | node a l r => exact ⟨o.1,o.2.1.trans_le h,o.2.2⟩

/-! ### Many entries at once -/

section
variable {E : Type*} [DecidableEq E] {w : Sym2 E → ℝ}

lemma scale {T : Finset E} {z m K : E → ℝ} (z0 : ∀ k, 0 ≤ z k) (m0 : ∀ k, 0 ≤ m k) (m1 : ∀ k, m k ≤ 1)
    (K0 : ∀ k, 0 ≤ K k) (U : Finset E)
    (h : ∀ y : E → ℝ, (∀ k, 0 ≤ y k) → (∀ k, y k ≤ z k) → 0 ≤ Q w T y ∧ ∀ j ∈ U, j ∈ T →
      y j*Q w (T.erase j) (tw w y j) ≤ K j*Q w T y) :
    Q w T (fun k => if k ∈ U then z k*(1-m k) else z k) ≤ Q w T z*∏ j ∈ U, (1+m j*K j) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert j U hj ih =>
    have iu := ih fun y a b => ⟨(h y a b).1,fun i hi => (h y a b).2 i (mem_insert_of_mem hi)⟩
    set a : E → ℝ := fun k => if k ∈ U then z k*(1-m k) else z k with ha
    set b : E → ℝ := fun k => if k ∈ insert j U then z k*(1-m k) else z k with hb
    have a0 : ∀ k, 0 ≤ a k := fun k => by
      simp only [ha]; split_ifs
      · exact mul_nonneg (z0 k) (sub_nonneg.2 (m1 k))
      · exact z0 k
    have az : ∀ k, a k ≤ z k := fun k => by
      simp only [ha]; split_ifs
      · exact mul_le_of_le_one_right (z0 k) (sub_le_self _ (m0 k))
      · exact le_rfl
    obtain ⟨h1,h2⟩ := h a a0 az
    have ab : ∀ k, k ≠ j → a k = b k := fun k hk => by simp [ha,hb,hk]
    have aj : a j = z j := by simp [ha,hj]
    have bj : b j = z j*(1-m j) := by simp [hb]
    have mk := mul_nonneg (m0 j) (K0 j)
    have one : Q w T b ≤ Q w T a*(1+m j*K j) := by
      by_cases hT : j ∈ T
      · have c := h2 j (mem_insert_self j U) hT
        have e1 := Q_erase (w := w) hT a
        have e2 := Q_erase (w := w) hT b
        rw [← Q_congr (z := a) (y := b) fun k hk => ab k (mem_erase.1 hk).1,
          ← Q_congr (z := tw w a j) (y := tw w b j) fun k hk => by
            unfold tw; rw [ab k (mem_erase.1 hk).1],bj] at e2
        rw [aj] at e1 c
        have := mul_le_mul_of_nonneg_left c (m0 j)
        linarith
      · rw [← Q_congr (z := a) fun k hk => ab k fun e => hT (e ▸ hk)]
        have := mul_nonneg h1 mk
        linarith
    rw [prod_insert hj]
    refine one.trans ?_
    have := mul_le_mul_of_nonneg_right iu (by linarith : 0 ≤ 1+m j*K j)
    linarith
end

/-! ### The weights -/

variable {ι : Type*} [DecidableEq ι] {v : ℕ → ι → ℝ} {ρ : ι → ℝ}

/-- w_{ri} = 1-v_{ri} between a label and a test, and 1 for all other pairs. -/
def wf (v : ℕ → ι → ℝ) : ℕ ⊕ ι → ℕ ⊕ ι → ℝ
  | .inl r, .inr i => 1-v r i
  | .inr i, .inl r => 1-v r i
  | .inl _, .inl _ => 1
  | .inr _, .inr _ => 1

/-- The same on unordered pairs. -/
def ww (v : ℕ → ι → ℝ) : Sym2 (ℕ ⊕ ι) → ℝ :=
  Sym2.lift ⟨wf v,fun a b => by rcases a with a | a <;> rcases b with b | b <;> rfl⟩

omit [DecidableEq ι] in
lemma ww_nonneg (v1 : ∀ r i, v r i ≤ 1) (e : Sym2 (ℕ ⊕ ι)) : 0 ≤ ww v e := by
  induction e with | _ a b =>
  rcases a with a | a <;> rcases b with b | b
  · exact zero_le_one
  · exact sub_nonneg.2 (v1 _ _)
  · exact sub_nonneg.2 (v1 _ _)
  · exact zero_le_one
omit [DecidableEq ι] in
lemma ww_le (v0 : ∀ r i, 0 ≤ v r i) (e : Sym2 (ℕ ⊕ ι)) : ww v e ≤ 1 := by
  induction e with | _ a b =>
  rcases a with a | a <;> rcases b with b | b
  · exact le_rfl
  · exact sub_le_self _ (v0 _ _)
  · exact sub_le_self _ (v0 _ _)
  · exact le_rfl

/-- (1/5)e^{8U/7} ≤ (1/4+4U)/(5/4+4U) for 0 ≤ U ≤ 1/100. -/
lemma fifth {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1/100) : 1/5*Real.exp (8/7*U)*(5/4+4*U) ≤ 1/4+4*U := by
  have := Real.abs_exp_sub_one_sub_id_le (x := 8/7*U) (by rw [abs_le]; constructor <;> linarith)
  have a : Real.exp (8/7*U) ≤ 1+8/7*U+(8/7*U)^2 := by linarith [(abs_le.1 this).2]
  have := mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ 1/5*(5/4+4*U))
  nlinarith [mul_nonneg h0 h0,mul_nonneg h0 (sub_nonneg.2 h1),mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

variable [Fintype ι]

/-- U_r = Σ_i ρ_i v_{ri}. -/
def Ur (v : ℕ → ι → ℝ) (ρ : ι → ℝ) (r : ℕ) : ℝ := ∑ i, ρ i*v r i

/-- (4.3), the start vector for the labels below n. -/
noncomputable def zs (v : ℕ → ι → ℝ) (ρ : ι → ℝ) (n : ℕ) : ℕ ⊕ ι → ℝ :=
  Sum.elim (fun _ => 1/5) fun i => ρ i*Real.exp (-(4*∑ r ∈ range n, v r i*Ur v ρ r))*
    (∏ r ∈ range n, (1+v r i/4))⁻¹

/-- The labels below n and all tests. -/
def En (ι : Type*) [Fintype ι] (n : ℕ) : Finset (ℕ ⊕ ι) := (range n).disjSum univ

/-- The start vector is good. -/
theorem start (v0 : ∀ r i, 0 ≤ v r i) (v1 : ∀ r i, v r i ≤ 1) (r0 : ∀ i, 0 < ρ i) (r1 : ∀ i, ρ i ≤ 1/8)
    (hU : ∀ r, Ur v ρ r ≤ 1/100) (n : ℕ) : Gd (ww v) (En ι n) (zs v ρ n) := by
  have w0 := ww_nonneg v1
  have w1 := ww_le v0
  have U0 : ∀ r, 0 ≤ Ur v ρ r := fun r => sum_nonneg fun i _ => mul_nonneg (r0 i).le (v0 r i)
  have main : ∀ N, ∀ S ⊆ En ι n, (S.filter fun e => e.isRight).card = N → ∀ y : ℕ ⊕ ι → ℝ, (∀ k, 0 ≤ y k) →
      (∀ k, y k ≤ zs v ρ n k) → 0 < Q (ww v) S y ∧ ∀ i, .inr i ∈ S →
        (1-ρ i)*Q (ww v) (S.erase (.inr i)) y ≤ Q (ww v) S y := by
    intro N
    induction N using Nat.strong_induction_on with | _ N ih =>
    intro S hS hN y y0 yz
    have second : ∀ i, .inr i ∈ S → 0 < Q (ww v) (S.erase (.inr i)) y ∧
        (1-ρ i)*Q (ww v) (S.erase (.inr i)) y ≤ Q (ww v) S y := by
      intro i hi
      set T := S.erase (.inr i) with hT
      have TS : T ⊆ En ι n := (erase_subset _ _).trans hS
      have less : (T.filter fun e => e.isRight).card < N := by
        rw [← hN]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨filter_subset_filter _ (erase_subset _ _),fun e => ?_⟩)
        have : Sum.inr i ∈ S.filter fun e => e.isRight := mem_filter.2 ⟨hi,rfl⟩
        rw [← e] at this
        exact notMem_erase _ _ (mem_filter.1 this).1
      have IT := ih _ less T TS rfl
      have sc := scale (w := ww v) (T := T) (z := y) (m := fun k => 1-ww v s(.inr i,k))
        (K := Sum.elim (fun r => 1/4+4*Ur v ρ r) fun _ => 0) y0 (fun k => sub_nonneg.2 (w1 _))
        (fun k => sub_le_self _ (w0 _)) (by
          rintro (r | j)
          · have := U0 r; simp only [Sum.elim_inl]; linarith
          · exact le_rfl) ((range n).map .inl) (by
        intro x x0 xy
        have xz := fun k => (xy k).trans (yz k)
        have pT := (IT x x0 xz).1
        refine ⟨pT.le,fun j hj jT => ?_⟩
        obtain ⟨r,-,rfl⟩ := mem_map.1 hj
        change x (.inl r)*Q (ww v) (T.erase (.inl r)) (tw (ww v) x (.inl r)) ≤ (1/4+4*Ur v ρ r)*Q (ww v) T x
        set V := T.erase (.inl r) with hV
        have VS : V ⊆ En ι n := (erase_subset _ _).trans TS
        have VT : (V.filter fun e => e.isRight) = T.filter fun e => e.isRight := by
          ext e
          simp only [hV,mem_filter,Finset.mem_erase]
          constructor
          · rintro ⟨⟨-,a⟩,b⟩; exact ⟨a,b⟩
          · rintro ⟨a,b⟩
            refine ⟨⟨fun c => ?_,a⟩,b⟩
            rw [c] at b; simp at b
        have IV := ih _ less V VS (by rw [VT])
        have pV := (IV x x0 xz).1
        have s2 := scale (w := ww v) (T := V) (z := x) (m := fun k => 1-ww v s(.inl r,k))
          (K := Sum.elim (fun _ => 0) fun i => 8/7*ρ i) x0 (fun k => sub_nonneg.2 (w1 _))
          (fun k => sub_le_self _ (w0 _)) (by
            rintro (r | j)
            · exact le_rfl
            · have := r0 j; simp only [Sum.elim_inr]; linarith) (univ.map .inr) (by
          intro t t0 tx
          obtain ⟨a,b⟩ := IV t t0 fun k => (tx k).trans (xz k)
          refine ⟨a.le,fun j hj jV => ?_⟩
          obtain ⟨l,-,rfl⟩ := mem_map.1 hj
          change t (.inr l)*Q (ww v) (V.erase (.inr l)) (tw (ww v) t (.inr l)) ≤ 8/7*ρ l*Q (ww v) V t
          have b := b l jV
          have c := Q_erase (w := ww v) jV t
          change Q (ww v) V t = Q (ww v) (V.erase (.inr l)) t-
            t (.inr l)*Q (ww v) (V.erase (.inr l)) (tw (ww v) t (.inr l)) at c
          have p0 := r0 l
          have p1 := r1 l
          have e : Q (ww v) (V.erase (.inr l)) t ≤ 8/7*Q (ww v) V t := by
            by_contra! g
            have := mul_le_mul_of_nonneg_right (by linarith : 7/8 ≤ 1-ρ l) (by linarith :
              0 ≤ Q (ww v) (V.erase (.inr l)) t)
            linarith
          have := mul_le_mul_of_nonneg_left e p0.le
          linarith)
        have e2 : Q (ww v) V (fun k => if k ∈ univ.map ⟨(.inr : ι → ℕ ⊕ ι),Sum.inr_injective⟩ then
            x k*(1-(1-ww v s(.inl r,k))) else x k) = Q (ww v) V (tw (ww v) x (.inl r)) := by
          refine Q_congr fun k _ => ?_
          unfold tw
          rcases k with k | k
          · simp [ww,wf]
          · simp
        have e3 : ∏ j ∈ univ.map ⟨(.inr : ι → ℕ ⊕ ι),Sum.inr_injective⟩, (1+(1-ww v s(.inl r,j))*
            (Sum.elim (fun _ => 0) (fun i => 8/7*ρ i) j)) ≤ Real.exp (8/7*Ur v ρ r) := by
          rw [prod_map]
          refine (prod_le_prod₀ (g := fun i => Real.exp (8/7*(ρ i*v r i))) (fun i _ => ?_) fun i _ => ?_).trans ?_
          · have := mul_nonneg (v0 r i) (r0 i).le
            simp only [ww,wf,Function.Embedding.coeFn_mk,Sym2.lift_mk,Sum.elim_inr]; linarith
          · have := Real.add_one_le_exp (8/7*(ρ i*v r i))
            simp only [ww,wf,Function.Embedding.coeFn_mk,Sym2.lift_mk,Sum.elim_inr]; linarith
          · rw [← Real.exp_sum,Ur,mul_sum]
        have s3 : Q (ww v) V (tw (ww v) x (.inl r)) ≤ Q (ww v) V x*Real.exp (8/7*Ur v ρ r) :=
          (e2.symm.le.trans s2).trans (mul_le_mul_of_nonneg_left e3 pV.le)
        have c := Q_erase (w := ww v) jT x
        change Q (ww v) T x = Q (ww v) V x-x (.inl r)*Q (ww v) V (tw (ww v) x (.inl r)) at c
        have x5 : x (.inl r) ≤ 1/5 := xz (.inl r)
        have f := fifth (U0 r) (hU r)
        have pe := Real.exp_pos (8/7*Ur v ρ r)
        have u := U0 r
        rw [c]
        have g : x (.inl r)*Q (ww v) V (tw (ww v) x (.inl r)) ≤
            1/5*(Q (ww v) V x*Real.exp (8/7*Ur v ρ r)) :=
          (mul_le_mul_of_nonneg_left s3 (x0 _)).trans (mul_le_mul_of_nonneg_right x5 (by positivity))
        have g1 := mul_le_mul_of_nonneg_right g (by linarith : 0 ≤ 5/4+4*Ur v ρ r)
        have g2 := mul_le_mul_of_nonneg_left f pV.le
        linarith)
      have e2 : Q (ww v) T (fun k => if k ∈ (range n).map ⟨(.inl : ℕ → ℕ ⊕ ι),Sum.inl_injective⟩ then
          y k*(1-(1-ww v s(.inr i,k))) else y k) = Q (ww v) T (tw (ww v) y (.inr i)) := by
        refine Q_congr fun k hk => ?_
        unfold tw
        rcases k with k | k
        · have : Sum.inl k ∈ (range n).map ⟨(.inl : ℕ → ℕ ⊕ ι),Sum.inl_injective⟩ :=
            mem_map.2 ⟨k,by simpa [En] using TS hk,rfl⟩
          rw [ite_eq_left this]; ring
        · simp [ww,wf]
      set p := ∏ r ∈ range n, (1+v r i/4) with hp
      set x := 4*∑ r ∈ range n, v r i*Ur v ρ r with hx
      have p0 : 0 < p := prod_pos fun r _ => by linarith [v0 r i]
      have e3 : ∏ j ∈ (range n).map ⟨(.inl : ℕ → ℕ ⊕ ι),Sum.inl_injective⟩, (1+(1-ww v s(.inr i,j))*
          (Sum.elim (fun r => 1/4+4*Ur v ρ r) (fun _ => 0) j)) ≤ p*Real.exp x := by
        rw [prod_map,hx,mul_sum,Real.exp_sum,← prod_mul_distrib]
        refine prod_le_prod₀ (fun r _ => ?_) fun r _ => ?_
        · have := mul_nonneg (v0 r i) (U0 r)
          have := v0 r i
          simp only [ww,wf,Function.Embedding.coeFn_mk,Sym2.lift_mk,Sum.elim_inl]; linarith
        · have a := Real.add_one_le_exp (4*(v r i*Ur v ρ r))
          have := mul_nonneg (v0 r i) (U0 r)
          have b := v0 r i
          have c := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1+v r i/4)
          have := mul_nonneg b this
          simp only [ww,wf,Function.Embedding.coeFn_mk,Sym2.lift_mk,Sum.elim_inl]; linarith
      have pT := (IT y y0 yz).1
      have s3 : Q (ww v) T (tw (ww v) y (.inr i)) ≤ Q (ww v) T y*(p*Real.exp x) :=
        (e2.symm.le.trans sc).trans (mul_le_mul_of_nonneg_left e3 pT.le)
      have yi : y (.inr i) ≤ ρ i*Real.exp (-x)*p⁻¹ := yz (.inr i)
      have g : y (.inr i)*Q (ww v) T (tw (ww v) y (.inr i)) ≤ ρ i*Q (ww v) T y := by
        refine ((mul_le_mul_of_nonneg_left s3 (y0 _)).trans (mul_le_mul_of_nonneg_right yi (by positivity))).trans
          (le_of_eq ?_)
        have a : Real.exp (-x)*Real.exp x = 1 := by rw [← Real.exp_add]; simp
        have b : p⁻¹*p = 1 := inv_mul_cancel₀ p0.ne'
        linear_combination ρ i*Q (ww v) T y*(p⁻¹*p*a+b)
      have c := Q_erase (w := ww v) hi y
      change Q (ww v) S y = Q (ww v) T y-_ at c
      exact ⟨pT,by linarith⟩
    refine ⟨?_,fun i hi => (second i hi).2⟩
    by_cases c : ∃ i, Sum.inr i ∈ S
    · obtain ⟨i,hi⟩ := c
      obtain ⟨a,b⟩ := second i hi
      have := r1 i
      nlinarith
    · push Not at c
      clear second hS hN
      induction S using Finset.induction_on with
      | empty => rw [Q_empty]; exact one_pos
      | insert k S hk is =>
        have a := is fun i hi => c i (mem_insert_of_mem hi)
        rcases k with r | i
        · rw [Q_insert hk,Q_congr (z := tw (ww v) y (.inl r)) (y := y) fun k hS => by
            rcases k with k | i
            · simp [tw,ww,wf]
            · exact absurd (mem_insert_of_mem hS) (c i)]
          have : y (.inl r) ≤ 1/5 := yz (.inl r)
          nlinarith
        · exact absurd (mem_insert_self _ _) (c i)
  intro S hS
  refine (main _ S hS rfl _ (fun k => ?_) fun k => le_rfl).1
  rcases k with k | i
  · simp [zs]
  · have : 0 < ∏ r ∈ range n, (1+v r i/4) := prod_pos fun r _ => by linarith [v0 r i]
    have := r0 i
    simp only [zs,Sum.elim_inr]; positivity

/-! ### The path -/

/-- The sum of u_{v,i} X_v over the path. -/
def ps (p : α → ℝ) (u : α → ι → ℝ) (q : List (α × Bool)) (i : ι) : ℝ :=
  (q.map fun x => u x.1 i*turn p x).sum

lemma En_succ (n : ℕ) : En ι (n+1) = insert (.inl n) (En ι n) := by
  ext e; rcases e with e | e
  · simp [En]; omega
  · simp [En]

lemma walk {b : ℕ → ι → ℝ} (b0 : ∀ r i, 0 ≤ b r i) (b1 : ∀ r i, 16*b r i ≤ 1) {lab : α → ℕ} {p : α → ℝ}
    {u : α → ι → ℝ} (n : ℕ) : ∀ (t : BT α β) (z : ℕ ⊕ ι → ℝ),
    t.Ok (fun a => 0 < p a ∧ p a < 1 ∧ ∀ i, |u a i| ≤ b (lab a) i) lab n →
    Gd (ww fun r i => 16*b r i) (En ι n) z → (∀ k, 0 ≤ z k) → (∀ r, z (.inl r) = 1/5) →
    ∃ q c, t.Path q c ∧ ∀ i, z (.inr i)*(∏ r ∈ range n, (1+16*b r i/4))*
      Real.exp (ps p u q i-∑ r ∈ range n, b r i^2) < 1 := by
  have w0 := ww_nonneg (v := fun r i => 16*b r i) b1
  have w1 := ww_le (v := fun r i => 16*b r i) fun r i => by linarith [b0 r i]
  induction n with
  | zero =>
    intro t z ok g z0 _
    cases t with
    | node a l r => exact absurd ok.2.1 (Nat.not_lt_zero _)
    | leaf c =>
      refine ⟨[],c,⟨rfl,rfl⟩,fun i => ?_⟩
      have := g {.inr i} (by simp [En])
      rw [← insert_empty_eq,Q_insert (notMem_empty _),Q_empty,Q_empty] at this
      simp [ps]; linarith
  | succ n ih =>
    intro t z ok g z0 z5
    rw [En_succ] at g
    have hn : Sum.inl n ∉ En ι n := by simp [En]
    -- one label: a vector u' of the node and the value X of the turn
    have go : ∀ (t' : BT α β) (u' : ι → ℝ) (X : ℝ), t'.Ok (fun a => 0 < p a ∧ p a < 1 ∧ ∀ i, |u a i| ≤ b (lab a) i)
        lab n → (∀ i, |u' i| ≤ b n i) → |X| ≤ 1 →
        (∑ k ∈ En ι n, RJ (ww fun r i => 16*b r i) (En ι n) z {k}*
          ((1+(1-ww (fun r i => 16*b r i) s(.inl n,k))/4)*Sum.elim (fun _ => 0) u' k))*X ≤ 0 →
        ∃ q c, t'.Path q c ∧ ∀ i, z (.inr i)*(∏ r ∈ range (n+1), (1+16*b r i/4))*
          Real.exp (u' i*X+ps p u q i-∑ r ∈ range (n+1), b r i^2) < 1 := by
      intro t' u' X ok' hu hX c
      have ch := choice w0 w1 hn g z0 (z5 n) (u := Sum.elim (fun _ => 0) u') (by
        rintro (k | k)
        · simp [ww,wf]
        · have := hu k; simp only [ww,wf,Sym2.lift_mk,Sum.elim_inr]; linarith) hX c
      obtain ⟨q,c,hq,h⟩ := ih t' _ ok' ch (fun k => mul_nonneg (z0 k) (mul_nonneg
        (by linarith [w1 s(.inl n,k)]) (Real.exp_pos _).le)) (fun r => by simp [ww,wf,z5])
      refine ⟨q,c,hq,fun i => ?_⟩
      have := h i
      simp only [ww,wf,Sym2.lift_mk,Sum.elim_inr] at this
      rw [prod_range_succ,sum_range_succ]
      have e : Real.exp (u' i*X+ps p u q i-(∑ r ∈ range n, b r i^2+b n i^2)) =
          Real.exp (u' i*X-((1-(1-16*b n i))/16)^2)*Real.exp (ps p u q i-∑ r ∈ range n, b r i^2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      refine lt_of_eq_of_lt ?_ this
      ring
    have still : ∀ t' : BT α β, t'.Ok (fun a => 0 < p a ∧ p a < 1 ∧ ∀ i, |u a i| ≤ b (lab a) i) lab n →
        ∃ q c, t'.Path q c ∧ ∀ i, z (.inr i)*(∏ r ∈ range (n+1), (1+16*b r i/4))*
          Real.exp (ps p u q i-∑ r ∈ range (n+1), b r i^2) < 1 := by
      intro t' ok'
      obtain ⟨q,c,hq,h⟩ := go t' (fun _ => 0) 0 ok' (fun i => by simpa using b0 n i) (by simp) (by simp)
      exact ⟨q,c,hq,fun i => by simpa using h i⟩
    cases t with
    | leaf c => exact still _ trivial
    | node a l r =>
      obtain ⟨⟨p0,p1,hu⟩,o1,o2,o3⟩ := ok
      rcases Nat.lt_succ_iff_lt_or_eq.1 o1 with o1 | o1
      · exact still _ ⟨⟨p0,p1,hu⟩,o1,o2,o3⟩
      rw [o1] at o2 o3 hu
      rcases le_total (∑ k ∈ En ι n, RJ (ww fun r i => 16*b r i) (En ι n) z {k}*
          ((1+(1-ww (fun r i => 16*b r i) s(.inl n,k))/4)*Sum.elim (fun _ => 0) (u a) k)) 0 with s | s
      · obtain ⟨q,c,hq,h⟩ := go l (u a) (1-p a) o2 hu (by rw [abs_le]; constructor <;> linarith)
          (mul_nonpos_of_nonpos_of_nonneg s (by linarith))
        refine ⟨(a,true) :: q,c,Or.inl ⟨q,rfl,hq⟩,fun i => ?_⟩
        simpa [ps,turn] using h i
      · obtain ⟨q,c,hq,h⟩ := go r (u a) (-p a) o3 hu (by rw [abs_le]; constructor <;> linarith)
          (mul_nonpos_of_nonneg_of_nonpos s (by linarith))
        refine ⟨(a,false) :: q,c,Or.inr ⟨q,rfl,hq⟩,fun i => ?_⟩
        simpa [ps,turn] using h i

/-- Lemma 5. The labels are the numbers below n (put b_r = 0 for unused r), v_{ri} = 16b_{ri}. There is a path
on which every test i satisfies (4.2). -/
theorem lemma_five {b : ℕ → ι → ℝ} (b0 : ∀ r i, 0 ≤ b r i) (b1 : ∀ r i, 16*b r i ≤ 1)
    (r0 : ∀ i, 0 < ρ i) (r1 : ∀ i, ρ i ≤ 1/8) (hU : ∀ r, Ur (fun r i => 16*b r i) ρ r ≤ 1/100)
    {lab : α → ℕ} {p : α → ℝ} {u : α → ι → ℝ} {n : ℕ} (t : BT α β)
    (ok : t.Ok (fun a => 0 < p a ∧ p a < 1 ∧ ∀ i, |u a i| ≤ b (lab a) i) lab n) :
    ∃ q c, t.Path q c ∧ ∀ i, ps p u q i ≤ Real.log (1/ρ i)+
      4*∑ r ∈ range n, 16*b r i*Ur (fun r i => 16*b r i) ρ r+∑ r ∈ range n, b r i^2 := by
  have v0 : ∀ r i, 0 ≤ 16*b r i := fun r i => by linarith [b0 r i]
  have pp : ∀ i, 0 < ∏ r ∈ range n, (1+16*b r i/4) := fun i => prod_pos fun r _ => by linarith [v0 r i]
  obtain ⟨q,c,hq,h⟩ := walk b0 b1 (lab := lab) (p := p) (u := u) n t (zs (fun r i => 16*b r i) ρ n) ok
    (start v0 b1 r0 r1 hU n) (by
      rintro (k | i)
      · simp [zs]
      · have := pp i
        have := r0 i
        simp only [zs,Sum.elim_inr]; positivity) fun _ => rfl
  refine ⟨q,c,hq,fun i => ?_⟩
  have h := h i
  simp only [zs,Sum.elim_inr] at h
  rw [mul_assoc (ρ i*_) _ _,inv_mul_cancel₀ (pp i).ne',mul_one,mul_assoc,← Real.exp_add] at h
  have l := Real.log_lt_log (mul_pos (r0 i) (Real.exp_pos _)) h
  rw [Real.log_mul (r0 i).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_one] at l
  rw [one_div,Real.log_inv]
  linarith

end Kol.Op
