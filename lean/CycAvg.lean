import Mathlib

/-! different-means: averages over blocks that are made of blocks one level below. The ratios
"count / length" of all blocks of level m have one common limit, and every window of a sequence
that is tiled by the blocks of every level has the same limit, uniformly in the place. -/
namespace Kol.Cy
open Finset
variable {ι : Type*} {A : Finset ι} {T : ℕ → ι → List ι} {L : ℕ → ι → ℕ} {c : ℕ → ι → ℝ}
  {l m n : ℕ} {C a b f g : ℝ} {x y : ι}

/-- Blocks of level m+1 with the label x are made of the blocks of level m with the labels T m x.
L is the length and c an additive count, up to an error C at every joint. -/
structure Avg (A : Finset ι) (T : ℕ → ι → List ι) (L : ℕ → ι → ℕ) (c : ℕ → ι → ℝ) (l : ℕ)
    (C : ℝ) : Prop where
  two : 2 ≤ A.card
  mem : ∀ m, ∀ x ∈ A, ∀ y ∈ T m x, y ∈ A
  all : ∀ m, ∀ x ∈ A, ∀ y ∈ A, y ∈ T m x
  len : ∀ m, ∀ x ∈ A, (T m x).length ≤ l
  L0 : ∀ x ∈ A, 1 ≤ L 0 x
  Ls : ∀ m, ∀ x ∈ A, L (m+1) x = ((T m x).map (L m)).sum
  cs : ∀ m, ∀ x ∈ A, |c (m+1) x-((T m x).map (c m)).sum| ≤ C*(T m x).length
  C0 : 0 ≤ C

lemma Avg.ne (h : Avg A T L c l C) : A.Nonempty := card_pos.mp (by have := h.two; omega)

lemma Avg.long (h : Avg A T L c l C) (m : ℕ) (hx : x ∈ A) : 2 ≤ (T m x).length := by
  classical
  calc 2 ≤ A.card := h.two
    _ ≤ (T m x).toFinset.card := card_le_card fun y hy => List.mem_toFinset.mpr (h.all m x hx y hy)
    _ ≤ _ := List.toFinset_card_le _

lemma sum_ge {l : List ι} {f : ι → ℕ} {B : ℕ} (h : ∀ y ∈ l, B ≤ f y) : l.length*B ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    omega

lemma sum_le {l : List ι} {f : ι → ℕ} {B : ℕ} (h : ∀ y ∈ l, f y ≤ B) : (l.map f).sum ≤ l.length*B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    omega

lemma Avg.big (h : Avg A T L c l C) (m : ℕ) : ∀ x ∈ A, 2^m ≤ L m x := by
  induction m with
  | zero => exact h.L0
  | succ m ih =>
    intro x hx
    rw [h.Ls m x hx,pow_succ,mul_comm]
    exact (Nat.mul_le_mul_right _ (h.long m hx)).trans (sum_ge fun y hy => ih y (h.mem m x hx y hy))

lemma Avg.pos (h : Avg A T L c l C) (m : ℕ) (hx : x ∈ A) : (0:ℝ) < L m x := by
  have := h.big m x hx
  have : 0 < L m x := (Nat.two_pow_pos m).trans_le this
  exact_mod_cast this

/-- All ratios of level m, with the reserve 2C, lie between a and b. -/
def Bd (A : Finset ι) (L : ℕ → ι → ℕ) (c : ℕ → ι → ℝ) (C : ℝ) (m : ℕ) (a b : ℝ) : Prop :=
  ∀ x ∈ A, a*L m x ≤ c m x-2*C ∧ c m x+2*C ≤ b*L m x

/-- One term is at most the sum of nonnegative terms. -/
lemma one_term {l : List ι} {p q : ι → ℝ} (h : ∀ z ∈ l, p z ≤ q z) (hy : y ∈ l) :
    (l.map p).sum+(q y-p y) ≤ (l.map q).sum := by
  induction l with
  | nil => simp at hy
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    have hx := h x List.mem_cons_self
    have hl : ∀ z ∈ l, p z ≤ q z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hy with rfl | hy
    · have := List.sum_le_sum hl
      linarith
    · have := ih hl hy
      linarith

lemma sum_lin (l : List ι) (L : ι → ℕ) (a d : ℝ) :
    (l.map fun z => a*L z+d).sum = a*((l.map L).sum : ℕ)+d*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; push_cast; ring

lemma Avg.step (h : Avg A T L c l C) (B : Bd A L c C m a b) (hx : x ∈ A) (hy : y ∈ A) :
    a*L (m+1) x+(c m y-2*C-a*L m y) ≤ c (m+1) x-2*C ∧
    c (m+1) x+2*C ≤ b*L (m+1) x-(b*L m y-(c m y+2*C)) := by
  have e := abs_le.mp (h.cs m x hx)
  have t : (2:ℝ) ≤ (T m x).length := by exact_mod_cast h.long m hx
  have C0 := h.C0
  have hy' := h.all m x hx y hy
  have u := one_term (p := fun z => a*L m z+2*C) (q := c m)
    (fun z hz => by have := (B z (h.mem m x hx z hz)).1; linarith) hy'
  have v := one_term (p := c m) (q := fun z => b*L m z+(-(2*C)))
    (fun z hz => by have := (B z (h.mem m x hx z hz)).2; linarith) hy'
  rw [sum_lin,← h.Ls m x hx] at u v
  constructor <;> nlinarith

lemma Avg.keep (h : Avg A T L c l C) (B : Bd A L c C m a b) : Bd A L c C (m+1) a b := fun x hx => by
  have := h.step B hx hx
  have := B x hx
  constructor <;> linarith

lemma Avg.mono (h : Avg A T L c l C) (B : Bd A L c C m a b) (e : m ≤ n) : Bd A L c C n a b := by
  induction n, e using Nat.le_induction with
  | base => exact B
  | succ n _ ih => exact h.keep ih

lemma Avg.l1 (h : Avg A T L c l C) : (1:ℝ) ≤ l := by
  obtain ⟨x,hx⟩ := h.ne
  have := h.long 0 hx
  have := h.len 0 x hx
  exact_mod_cast (show 1 ≤ l by omega)

lemma Avg.shrink (h : Avg A T L c l C) (B : Bd A L c C m a b) : ∃ a' b', Bd A L c C (m+1) a' b' ∧
    b'-a' ≤ (1-1/(l:ℝ))*(b-a)+4*C*(1/2)^m := by
  obtain ⟨y,hy,my⟩ := exists_max_image A (L m) h.ne
  have l1 := h.l1
  have Ly := h.pos m hy
  obtain ⟨By,By'⟩ := B y hy
  obtain ⟨v,hv⟩ : ∃ v, c m y-2*C = v*L m y := ⟨(c m y-2*C)/L m y,by field_simp⟩
  obtain ⟨w,hw⟩ : ∃ w, c m y+2*C = w*L m y := ⟨(c m y+2*C)/L m y,by field_simp⟩
  have av : a ≤ v := by rw [hv] at By; exact le_of_mul_le_mul_right By Ly
  have wb : w ≤ b := by rw [hw] at By'; exact le_of_mul_le_mul_right By' Ly
  have C0 := h.C0
  have d : (w-v)*L m y = 4*C := by linarith
  have vw : v ≤ w := by by_contra! q; nlinarith
  have big : (2:ℝ)^m ≤ L m y := by exact_mod_cast h.big m y hy
  have p2 : (0:ℝ) < 2^m := by positivity
  have wv : w-v ≤ 4*C*(1/2)^m := by
    rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ p2]
    nlinarith
  refine ⟨a+(v-a)/l,b-(b-w)/l,fun x hx => ?_,?_⟩
  · obtain ⟨s,t⟩ := h.step B hx hy
    have up : (L (m+1) x:ℝ) ≤ l*L m y := by
      rw [h.Ls m x hx]
      exact_mod_cast (sum_le fun z hz => my z (h.mem m x hx z hz)).trans
        (Nat.mul_le_mul_right _ (h.len m x hx))
    have up' : (L (m+1) x:ℝ)/l ≤ L m y := by rw [div_le_iff₀ (by linarith)]; linarith
    have k1 := mul_le_mul_of_nonneg_left up' (sub_nonneg.mpr av)
    have k2 := mul_le_mul_of_nonneg_left up' (sub_nonneg.mpr wb)
    have e1 : (a+(v-a)/l)*L (m+1) x = a*L (m+1) x+(v-a)*(L (m+1) x/l) := by ring
    have e2 : (b-(b-w)/l)*L (m+1) x = b*L (m+1) x-(b-w)*(L (m+1) x/l) := by ring
    rw [e1,e2]
    constructor <;> linarith
  · have : (w-v)/l ≤ w-v := div_le_self (by linarith) l1
    have e : b-(b-w)/l-(a+(v-a)/l) = (1-1/(l:ℝ))*(b-a)+(w-v)/l := by ring
    linarith

lemma Avg.start (h : Avg A T L c l C) : ∃ a b, Bd A L c C 0 a b := by
  obtain ⟨y,hy,my⟩ := exists_max_image A (fun x => |c 0 x|+2*C) h.ne
  have C0 := h.C0
  refine ⟨-(|c 0 y|+2*C),|c 0 y|+2*C,fun x hx => ?_⟩
  have k : (1:ℝ) ≤ L 0 x := by exact_mod_cast h.L0 x hx
  have m := my x hx
  have := abs_nonneg (c 0 y)
  have u := abs_le.mp (le_refl |c 0 x|)
  constructor <;> nlinarith

lemma Avg.small (h : Avg A T L c l C) : ∃ K q : ℝ, 0 < q ∧ q < 1 ∧ ∀ m, ∃ a b, Bd A L c C m a b ∧
    b-a ≤ K*q^m := by
  obtain ⟨a,b,B⟩ := h.start
  have l1 := h.l1
  have C0 := h.C0
  have i1 : 1/(l:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact l1
  have i0 : 0 < 1/(l:ℝ) := by positivity
  refine ⟨max (b-a) (8*C*l),1-1/(l:ℝ)/2,by linarith,by linarith,fun m => ?_⟩
  induction m with
  | zero => exact ⟨a,b,B,by rw [pow_zero,mul_one]; exact le_max_left _ _⟩
  | succ m ih =>
    obtain ⟨a,b,B,w⟩ := ih
    obtain ⟨a',b',B',w'⟩ := h.shrink B
    refine ⟨a',b',B',w'.trans ?_⟩
    set K := max _ (8*C*l) with hK
    have K8 : 8*C*l ≤ K := le_max_right _ _
    have q2 : ((1:ℝ)/2)^m ≤ (1-1/(l:ℝ)/2)^m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have q0 : (0:ℝ) < (1-1/(l:ℝ)/2)^m := pow_pos (by linarith) m
    have k1 := mul_le_mul_of_nonneg_left w (show 0 ≤ 1-1/(l:ℝ) by linarith)
    have k2 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 4*C by linarith)
    have k3 : 4*C ≤ K*(1/(l:ℝ)/2) := by
      have := mul_le_mul_of_nonneg_right K8 (show 0 ≤ 1/(l:ℝ)/2 by linarith)
      have e : 8*C*l*(1/(l:ℝ)/2) = 4*C := by field_simp; ring
      linarith
    have k4 := mul_le_mul_of_nonneg_right k3 q0.le
    rw [pow_succ]
    nlinarith

lemma Avg.cross {a' b' : ℝ} (h : Avg A T L c l C) (B : Bd A L c C m a b)
    (B' : Bd A L c C n a' b') : a ≤ b' := by
  obtain ⟨x,hx⟩ := h.ne
  have u := (h.mono B (le_max_left m n) x hx).1
  have v := (h.mono B' (le_max_right m n) x hx).2
  have := h.C0
  exact le_of_mul_le_mul_right (by linarith) (h.pos (max m n) hx)

/-- f is the common limit of the ratios. -/
def Lm (A : Finset ι) (L : ℕ → ι → ℕ) (c : ℕ → ι → ℝ) (f : ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ m ≥ N,
  ∀ x ∈ A, |c m x-f*L m x| ≤ ε*L m x

theorem Avg.lim (h : Avg A T L c l C) : ∃ f, Lm A L c f := by
  obtain ⟨K,q,q0,q1,s⟩ := h.small
  let Q := {a | ∃ m b, Bd A L c C m a b}
  refine ⟨sSup Q,fun ε he => ?_⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(|K|+1) by positivity) q1
  obtain ⟨a,b,B,w⟩ := s n
  have w' : b-a ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at hn
    have := le_abs_self K
    have : 0 < q^n := pow_pos q0 n
    nlinarith
  have bd : BddAbove Q := ⟨b,by rintro a' ⟨m,b',B'⟩; exact h.cross B' B⟩
  have ha : a ≤ sSup Q := le_csSup bd ⟨n,b,B⟩
  have hb : sSup Q ≤ b := csSup_le ⟨a,n,b,B⟩ (by rintro a' ⟨m,b',B'⟩; exact h.cross B' B)
  refine ⟨n,fun m hm x hx => ?_⟩
  obtain ⟨u,v⟩ := h.mono B hm x hx
  have Lx := h.pos m hx
  have := h.C0
  rw [abs_le]
  constructor <;> nlinarith

/-- A bound of all ratios of one level holds for the limit. -/
lemma Avg.le_of (h : Avg A T L c l 0) (F : Lm A L c f) (n : ℕ)
    (u : ∀ x ∈ A, c n x ≤ g*L n x) : f ≤ g := by
  have up : ∀ m ≥ n, ∀ x ∈ A, c m x ≤ g*L m x := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact u
    | succ m _ ih =>
      intro x hx
      have e := h.cs m x hx
      rw [zero_mul] at e
      have e := sub_eq_zero.mp (abs_nonpos_iff.mp e)
      rw [e,h.Ls m x hx]
      have := List.sum_le_sum (l := T m x) (f := c m) (g := fun z => g*L m z+0)
        fun z hz => by have := ih z (h.mem m x hx z hz); linarith
      rwa [sum_lin,zero_mul,add_zero] at this
  by_contra! w
  obtain ⟨N,hN⟩ := F ((f-g)/2) (by linarith)
  obtain ⟨x,hx⟩ := h.ne
  have a := (abs_le.mp (hN (max N n) (le_max_left _ _) x hx)).1
  have b := up (max N n) (le_max_right _ _) x hx
  have := h.pos (max N n) hx
  nlinarith

lemma Avg.ge_of (h : Avg A T L c l 0) (F : Lm A L c f) (n : ℕ)
    (u : ∀ x ∈ A, g*L n x ≤ c n x) : g ≤ f := by
  have h' : Avg A T L (fun m x => -c m x) l 0 := { h with
    cs := fun m x hx => by
      have e := h.cs m x hx
      have : ((T m x).map fun y => -c m y).sum = -((T m x).map (c m)).sum := by
        induction T m x with
        | nil => simp
        | cons z l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
      rwa [this,sub_neg_eq_add,neg_add_eq_sub,abs_sub_comm] }
  have := h'.le_of (f := -f) (g := -g) (fun ε he => by
    obtain ⟨N,hN⟩ := F ε he
    refine ⟨N,fun m hm x hx => ?_⟩
    have := hN m hm x hx
    rwa [← abs_neg,show -(-c m x- -f*L m x) = c m x-f*L m x by ring]) n fun x hx => by
      have := u x hx; linarith
  linarith

/-- g is tiled by blocks of level m, from a place at most K on. -/
def Tl (A : Finset ι) (L : ℕ → ι → ℕ) (c : ℕ → ι → ℝ) (D : ℝ) (K : ℕ) (g : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ e : ℕ → ℕ, e 0 ≤ K ∧ ∀ i, ∃ x ∈ A, e (i+1) = e i+L m x ∧
    |∑ j ∈ range (L m x), g (e i+j)-c m x| ≤ D

theorem Avg.window (h : Avg A T L c l C) (F : Lm A L c f) (K : ℕ → ℕ) (D : ℝ) {ε : ℝ}
    (he : 0 < ε) : ∃ N : ℕ, ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j ∧ g j ≤ 1) → (∀ m, Tl A L c D (K m) g m) →
    ∀ n ≥ N, |∑ j ∈ range n, g j-f*n| ≤ ε*n := by
  obtain ⟨N,hN⟩ := F (ε/4) (by linarith)
  obtain ⟨d,hd⟩ := exists_nat_ge (4*D/ε)
  let m := N+d
  have Dm : ∀ x ∈ A, D ≤ ε/4*L m x := fun x hx => by
    have a : (d:ℝ) ≤ L m x := by
      exact_mod_cast (Nat.le_add_left d N).trans (Nat.lt_two_pow_self.le.trans (h.big m x hx))
    rw [div_le_iff₀ he] at hd
    nlinarith
  obtain ⟨y,hy,my⟩ := exists_max_image A (L m) h.ne
  obtain ⟨M,hM⟩ := exists_nat_ge ((K m+L m y)*(1+|f|)*2/ε)
  refine ⟨M+K m+1,fun g hg ht n hn => ?_⟩
  obtain ⟨e,e0,he'⟩ := ht m
  have f0 := abs_nonneg f
  have part : ∀ (s r : ℕ), |∑ j ∈ range r, g (s+j)-f*r| ≤ (1+|f|)*r := by
    intro s r
    have a : 0 ≤ ∑ j ∈ range r, g (s+j) := sum_nonneg fun j _ => (hg _).1
    have b : ∑ j ∈ range r, g (s+j) ≤ r := by
      calc _ ≤ ∑ _j ∈ range r, (1:ℝ) := sum_le_sum fun j _ => (hg _).2
        _ = _ := by simp
    have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    have u := abs_le.mp (le_refl |f|)
    rw [abs_le]
    constructor <;> nlinarith
  have go : ∀ i, |∑ j ∈ range (e i), g j-f*e i| ≤ (1+|f|)*K m+ε/2*e i := by
    intro i
    induction i with
    | zero =>
      have := part 0 (e 0)
      simp only [Nat.zero_add] at this
      have k : (e 0:ℝ) ≤ K m := by exact_mod_cast e0
      have : (0:ℝ) ≤ e 0 := Nat.cast_nonneg _
      nlinarith
    | succ i ih =>
      obtain ⟨x,hx,e1,e2⟩ := he' i
      have a := hN m (Nat.le_add_right _ _) x hx
      have b := Dm x hx
      rw [e1,sum_range_add]
      push_cast
      rw [abs_le] at a e2 ih ⊢
      constructor <;> nlinarith
  have grow : ∀ i, i ≤ e i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨x,hx,e1,-⟩ := he' i
      have := h.pos m hx
      have : 0 < L m x := by exact_mod_cast this
      omega
  obtain ⟨i,i1,i2⟩ : ∃ i, e i ≤ n ∧ n < e (i+1) := by
    have ex : ∃ i, n < e i := ⟨n+1,grow (n+1)⟩
    classical
    obtain ⟨q,hq⟩ : ∃ q, Nat.find ex = q+1 := Nat.exists_eq_succ_of_ne_zero fun w => by
      have := Nat.find_spec ex; rw [w] at this; omega
    exact ⟨q,not_lt.mp (Nat.find_min ex (by omega)),by rw [← hq]; exact Nat.find_spec ex⟩
  obtain ⟨x,hx,e1,-⟩ := he' i
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le i1
  have rL : (r:ℝ) ≤ L m y := by exact_mod_cast (show r ≤ L m x by omega).trans (my x hx)
  have a := part (e i) r
  have b := go i
  have nM : (M:ℝ) ≤ (e i+r : ℕ) := by exact_mod_cast (show M ≤ e i+r by omega)
  have q := hM.trans nM
  rw [div_le_iff₀ he] at q
  rw [sum_range_add]
  push_cast at q ⊢
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have k := mul_le_mul_of_nonneg_left rL (show 0 ≤ 1+|f| by linarith)
  rw [abs_le] at a b ⊢
  constructor <;> nlinarith

#print axioms Avg.lim
#print axioms Avg.window
end Kol.Cy
