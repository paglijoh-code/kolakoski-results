import OaLow

/-!
# relatives/odd-alphabet-complexity, §5: following a letter through the expansions

For all 1 ≤ a < b. `ex q x` is the word with run lengths x whose first letter is q, `Ex x u` applies
the expansions with the first letters u₁, u₂, … one after the other, and `Tx x u` does the same with
the maps `Q` of the tree.

* `Good φ`: the map φ on strings of choices keeps every sum over the strings of a given length.
* `split`: the letters b of x grow to disjoint blocks of `Ex x u`, each after a good change of u.
* `key`: so the sum of a power −s over the expansions of x is at most n^(−s) times that of the
  letter b, when x has n letters b.
* `outer`: a long enough word contains, after u, the word `Tx [] u'` with a good change of u.
-/

namespace Kol.Oa
open List

variable {a b : ℕ}

def ex (a b : ℕ) (q : Bool) (x : List Bool) : List Bool := wr q (x.map (vl a b))
def Ex (a b : ℕ) : List Bool → List Bool → List Bool
  | x,[] => x
  | x,q::s => Ex a b (ex a b q x) s
def Tx (a b : ℕ) : List Bool → List Bool → List Bool
  | x,[] => x
  | x,q::s => Tx a b (Q a b q x) s

/-! ### Good maps -/

def Good (φ : List Bool → List Bool) : Prop :=
  ∀ (h : ℕ) (F : List Bool → ℝ), ∑ u ∈ bt h, F (φ u) = ∑ u ∈ bt h, F u

lemma good_rec {α : Type*} (β : α → Bool) (nx : α → Bool → α) (φ : α → List Bool → List Bool)
    (h0 : ∀ x, φ x [] = []) (h1 : ∀ x q s, φ x (q::s) = (q ^^ β x)::φ (nx x q) s) (x : α) :
    Good (φ x) := by
  intro h
  induction h generalizing x with
  | zero => intro F; simp [bt,h0]
  | succ h ih =>
    intro F
    rw [sum_bt,sum_bt]
    simp only [h1,Finset.sum_add_distrib]
    rw [ih _ fun v => F ((true ^^ β x)::v),ih _ fun v => F ((false ^^ β x)::v)]
    cases β x
    · rfl
    · simp only [Bool.xor_true,Bool.not_true,Bool.not_false]; exact add_comm _ _

lemma Good.comp {φ ψ : List Bool → List Bool} (h : Good φ) (k : Good ψ) : Good fun u => φ (ψ u) :=
  fun n F => (k n fun u => F (φ u)).trans (h n F)
lemma good_id : Good fun u => u := fun _ _ => rfl
lemma good_reverse : Good List.reverse := fun h F =>
  Finset.sum_nbij' reverse reverse (fun u hu => by rw [mem_bt] at hu ⊢; simpa using hu)
    (fun u hu => by rw [mem_bt] at hu ⊢; simpa using hu) (by simp) (by simp) (by simp)

/-! ### Words given by their runs -/

lemma wr_app (l l' : List ℕ) : ∀ q, wr q (l++l') = wr q l++wr (q ^^ l.length.bodd) l' := by
  induction l with
  | nil => intro q; simp [wr]
  | cons r l ih =>
    intro q
    rw [cons_append,wr,wr,ih,append_assoc]
    congr 3
    rw [length_cons,Nat.bodd_succ]; cases q <;> cases l.length.bodd <;> rfl

lemma ex_app (q : Bool) (x y : List Bool) :
    ex a b q (x++y) = ex a b q x++ex a b (q ^^ x.length.bodd) y := by
  unfold ex; rw [map_append,wr_app,length_map]

lemma ex_one (q c : Bool) : ex a b q [c] = replicate (vl a b c) q := by simp [ex,wr]

lemma Q_ex (q : Bool) (x : List Bool) : Q a b q x =
    replicate a q++(ex a b (!q) x++replicate a (!q ^^ x.length.bodd)) := by
  unfold Q rr ex; rw [wr,wr_app,length_map]; simp [wr]

lemma length_ex (q : Bool) (x : List Bool) : (ex a b q x).length = su a b x := length_wr q _

lemma su_app (x y : List Bool) : su a b (x++y) = su a b x+su a b y := by simp [su]

lemma su_cnt (hb : a < b) (x : List Bool) : su a b x = a*x.length+(b-a)*x.count true := by
  induction x with
  | nil => simp [su]
  | cons c x ih =>
    have e : su a b (c::x) = vl a b c+su a b x := by simp [su]
    rw [e,ih,length_cons,count_cons]
    cases c
    · simp [vl]; ring
    · have : b = a+(b-a) := by omega
      simp only [vl,ite_true,beq_self_eq_true]
      nth_rewrite 1 [this]; ring

lemma length_Q (q : Bool) (x : List Bool) : (Q a b q x).length = 2*a+su a b x := by
  rw [Q_ex]; simp [length_ex]; ring

lemma cnt_wr (l : List ℕ) (h : ∀ r ∈ l, 1 ≤ r) : ∀ q : Bool,
    (l.length+if q then 1 else 0)/2 ≤ (wr q l).count true := by
  induction l with
  | nil => intro q; cases q <;> simp [wr]
  | cons r l ih =>
    intro q
    have i := ih (fun r hr => h r (by simp [hr])) (!q)
    have hr := h r (by simp)
    rw [wr,count_append,length_cons]
    cases q
    · simp only [Bool.not_false,ite_true] at i
      simp only [Bool.not_false,Bool.false_eq_true,ite_false]; omega
    · simp only [Bool.not_true,Bool.false_eq_true,ite_false] at i
      rw [count_replicate_self]; simp only [Bool.not_true,ite_true]; omega

/-- x has at least two letters, and enough of them are b. -/
def Rn (b : ℕ) (x : List Bool) : Prop := 2 ≤ x.length ∧ x.length ≤ 3*b*x.count true

lemma sum_ge (l : List ℕ) (h : ∀ r ∈ l, 1 ≤ r) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have := ih fun r hr => h r (by simp [hr])
    have := h r (by simp)
    simp; omega

lemma Rn_wr (q : Bool) {l : List ℕ} (h : ∀ r ∈ l, 1 ≤ r) (h' : ∀ r ∈ l, r ≤ b)
    (h2 : 2 ≤ l.length) : Rn b (wr q l) := by
  have c := cnt_wr l h q
  have e := sum_ge l h
  have f : l.sum ≤ l.length*b := by simpa using sum_le_length_nsmul l b h'
  refine ⟨by rw [length_wr]; omega,?_⟩
  rw [length_wr]
  have : l.length ≤ 3*(wr q l).count true := by
    have : l.length/2 ≤ (l.length+if q then 1 else 0)/2 := Nat.div_le_div_right (Nat.le_add_right _ _)
    omega
  calc l.sum ≤ l.length*b := f
    _ ≤ 3*(wr q l).count true*b := Nat.mul_le_mul_right b this
    _ = _ := by ring

lemma vl_le (hb : a < b) (x : Bool) : vl a b x ≤ b := by cases x <;> simp [vl]; omega

lemma Rn_ex (ha : 1 ≤ a) (hb : a < b) (q : Bool) {x : List Bool} (h : 2 ≤ x.length) :
    Rn b (ex a b q x) := by
  refine Rn_wr q ?_ ?_ (by simpa using h) <;> intro r hr <;> obtain ⟨c,-,rfl⟩ := mem_map.1 hr
  · exact vl_pos ha hb c
  · exact vl_le hb c

lemma Rn_Q (ha : 1 ≤ a) (hb : a < b) (q : Bool) (x : List Bool) : Rn b (Q a b q x) := by
  refine Rn_wr q (rr_pos ha hb x) (fun r hr => ?_) (by simp [rr])
  simp only [rr,mem_cons,mem_append,mem_map,not_mem_nil,or_false] at hr
  rcases hr with rfl | ⟨c,-,rfl⟩ | rfl
  · exact hb.le
  · exact vl_le hb c
  · exact hb.le

lemma Rn.pos {x : List Bool} (h : Rn b x) : 1 ≤ x.count true := by
  by_contra q
  have : x.count true = 0 := by omega
  have := h.2; rw [‹x.count true = 0›] at this; have := h.1; omega

lemma su_mono (ha : 1 ≤ a) (hb : a < b) (x : List Bool) : x.length ≤ su a b x := by
  rw [su_cnt hb]; nlinarith [Nat.zero_le ((b-a)*x.count true),Nat.mul_le_mul_right x.length ha]

lemma su_up (ha : 1 ≤ a) (hb : a < b) (x : List Bool) : x.length+x.count true ≤ su a b x := by
  rw [su_cnt hb]
  have := Nat.mul_le_mul_right x.length ha
  have := Nat.mul_le_mul_right (x.count true) (show 1 ≤ b-a by omega)
  omega

/-! ### Following a factor -/

lemma Ex_append (x u v : List Bool) : Ex a b x (u++v) = Ex a b (Ex a b x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons q u ih => exact ih _
lemma Tx_append (x u v : List Bool) : Tx a b x (u++v) = Tx a b (Tx a b x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons q u ih => exact ih _

lemma rn_eq_Tx (s : List Bool) : rn a b s = Tx a b [] s.reverse := by
  induction s with
  | nil => rfl
  | cons q s ih => rw [reverse_cons,Tx_append,← ih]; rfl

/-- The choices seen by a factor that starts after x. -/
def sh (a b : ℕ) : List Bool → List Bool → List Bool
  | _,[] => []
  | x,q::s => (q ^^ x.length.bodd)::sh a b (ex a b q x) s
lemma good_sh (x : List Bool) : Good (sh a b x) :=
  good_rec (fun x => x.length.bodd) (fun x q => ex a b q x) (sh a b) (fun _ => rfl)
    (fun _ _ _ => rfl) x

lemma Ex_app (x y u : List Bool) : Ex a b (x++y) u = Ex a b x u++Ex a b y (sh a b x u) := by
  induction u generalizing x y with
  | nil => rfl
  | cons q u ih => rw [Ex,ex_app,ih]; rfl

theorem split (x : List Bool) : ∃ Φ : ℕ → List Bool → List Bool, (∀ i, Good (Φ i)) ∧
    ∀ u, ∑ i ∈ Finset.range (x.count true), (Ex a b [true] (Φ i u)).length ≤ (Ex a b x u).length := by
  induction x with
  | nil => exact ⟨fun _ u => u,fun _ => good_id,fun u => by simp⟩
  | cons c x ih =>
    obtain ⟨Φ,g,h⟩ := ih
    have e (u) : Ex a b (c::x) u = Ex a b [c] u++Ex a b x (sh a b [c] u) := Ex_app [c] x u
    cases c with
    | false =>
      refine ⟨fun i u => Φ i (sh a b [false] u),fun i => (g i).comp (good_sh _),fun u => ?_⟩
      rw [e,length_append]
      have := h (sh a b [false] u)
      simp only [count_cons]
      exact (show _ = _ by simp).trans_le (this.trans (Nat.le_add_left _ _))
    | true =>
      refine ⟨fun i u => Nat.casesOn i u fun i => Φ i (sh a b [true] u),fun i => ?_,fun u => ?_⟩
      · cases i with
        | zero => exact good_id
        | succ i => exact (g i).comp (good_sh _)
      · rw [e,length_append,count_cons_self,Finset.sum_range_succ',add_comm]
        exact Nat.add_le_add_left (h _) _

/-- The choices seen by a factor of a word of the tree that starts after x. -/
def st (a b : ℕ) : List Bool → List Bool → List Bool
  | _,[] => []
  | x,q::s => (q ^^ !x.length.bodd)::st a b (replicate a q++ex a b (!q) x) s
lemma good_st (x : List Bool) : Good (st a b x) :=
  good_rec (fun x => !x.length.bodd) (fun x q => replicate a q++ex a b (!q) x) (st a b)
    (fun _ => rfl) (fun _ _ _ => rfl) x

lemma Tx_ge (u : List Bool) : ∀ x y z, (Ex a b y (st a b x u)).length ≤ (Tx a b (x++(y++z)) u).length := by
  induction u with
  | nil => intro x y z; simp only [st,Ex,Tx,length_append]; omega
  | cons q u ih =>
    intro x y z
    have e : Q a b q (x++(y++z)) = (replicate a q++ex a b (!q) x)++(ex a b (!q ^^ x.length.bodd) y++
        (ex a b (!q ^^ x.length.bodd ^^ y.length.bodd) z++
          replicate a (!q ^^ (x++(y++z)).length.bodd))) := by
      rw [Q_ex,ex_app,ex_app]; simp only [append_assoc]
    rw [Tx,e,st,Ex,show (q ^^ !x.length.bodd) = (!q ^^ x.length.bodd) by
      cases q <;> cases x.length.bodd <;> rfl]
    exact ih _ _ _

theorem split_tree (x : List Bool) : ∃ Φ : ℕ → List Bool → List Bool, (∀ i, Good (Φ i)) ∧
    ∀ u, ∑ i ∈ Finset.range (x.count true), (Ex a b [true] (Φ i u)).length ≤ (Tx a b x u).length := by
  obtain ⟨Φ,g,h⟩ := split (a := a) (b := b) x
  refine ⟨fun i u => Φ i (st a b [] u),fun i => (g i).comp (good_st _),fun u => (h _).trans ?_⟩
  simpa using Tx_ge (a := a) (b := b) u [] x []

/-! ### Sums of negative powers -/

/-- The sum of the powers t of the lengths after k expansions of the letter b. -/
noncomputable def Mk (a b : ℕ) (t : ℝ) (k : ℕ) : ℝ := ∑ v ∈ bt k, ((Ex a b [true] v).length : ℝ)^t

lemma tangent {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) : 1+s-s*x ≤ x^(-s) := by
  rw [Real.rpow_def_of_pos hx]
  have h1 := Real.add_one_le_exp (Real.log x*(-s))
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hs
  nlinarith

lemma power_mean {n : ℕ} (hn : 1 ≤ n) {D : ℕ → ℝ} (hD : ∀ i, 0 < D i) {W s : ℝ} (hs : 0 ≤ s)
    (h : ∑ i ∈ Finset.range n, D i ≤ W) :
    W^(-s) ≤ (n : ℝ)^(-s-1)*∑ i ∈ Finset.range n, D i^(-s) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have W0 : 0 < W := (Finset.sum_pos (fun i _ => hD i) ⟨0,by simp; omega⟩).trans_le h
  have m0 : 0 < W/n := by positivity
  have p (i : ℕ) : (W/n)^(-s)*(1+s-s*(D i/(W/n))) ≤ D i^(-s) := by
    have t := mul_le_mul_of_nonneg_left (tangent (div_pos (hD i) m0) hs) (Real.rpow_pos_of_pos m0 (-s)).le
    rwa [← Real.mul_rpow m0.le (div_pos (hD i) m0).le,mul_div_cancel₀ _ m0.ne'] at t
  have q := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => p i
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_div] at q
  have r : (∑ i ∈ Finset.range n, D i)/(W/n) ≤ n := by
    rw [div_le_iff₀ m0,mul_div_cancel₀ _ n0.ne']; exact h
  have q' : (W/n)^(-s)*n ≤ ∑ i ∈ Finset.range n, D i^(-s) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos m0 (-s)).le) q
    nlinarith [mul_le_mul_of_nonneg_left r hs]
  calc W^(-s) = (n : ℝ)^(-s-1)*((W/n)^(-s)*n) := by
        rw [Real.div_rpow W0.le n0.le,Real.rpow_sub n0,Real.rpow_one]
        have := (Real.rpow_pos_of_pos n0 (-s)).ne'
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left q' (Real.rpow_pos_of_pos n0 _).le

lemma Ex_len (ha : 1 ≤ a) (hb : a < b) (x u : List Bool) : x.length ≤ (Ex a b x u).length := by
  induction u generalizing x with
  | nil => exact le_rfl
  | cons q u ih => exact ((su_mono ha hb x).trans_eq (length_ex q x).symm).trans (ih _)
lemma Ex_pos (ha : 1 ≤ a) (hb : a < b) (u : List Bool) : (0 : ℝ) < (Ex a b [true] u).length := by
  exact_mod_cast (Ex_len ha hb [true] u)

theorem key (ha : 1 ≤ a) (hb : a < b) {n : ℕ} (hn : 1 ≤ n) {Φ : ℕ → List Bool → List Bool}
    (g : ∀ i, Good (Φ i)) {W : List Bool → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ u, ((∑ i ∈ Finset.range n, (Ex a b [true] (Φ i u)).length : ℕ) : ℝ) ≤ W u) (k : ℕ) :
    ∑ u ∈ bt k, W u^(-s) ≤ (n : ℝ)^(-s)*Mk a b (-s) k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ u ∈ bt k, W u^(-s) ≤ ∑ u ∈ bt k, (n : ℝ)^(-s-1)*∑ i ∈ Finset.range n,
        ((Ex a b [true] (Φ i u)).length : ℝ)^(-s) := Finset.sum_le_sum fun u _ =>
        power_mean hn (fun i => Ex_pos ha hb (Φ i u)) hs (by exact_mod_cast h u)
    _ = (n : ℝ)^(-s-1)*∑ i ∈ Finset.range n, Mk a b (-s) k := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => g i k fun v => ((Ex a b [true] v).length : ℝ)^(-s)
    _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Real.rpow_sub n0,Real.rpow_one]
        field_simp

/-- Expansions of a word with enough letters b. -/
lemma key_Rn (ha : 1 ≤ a) (hb : a < b) {x : List Bool} (r : Rn b x) {W : List Bool → ℝ} {s : ℝ}
    (hs : 0 ≤ s) {Φ : ℕ → List Bool → List Bool} (g : ∀ i, Good (Φ i))
    (h : ∀ u, ((∑ i ∈ Finset.range (x.count true), (Ex a b [true] (Φ i u)).length : ℕ) : ℝ) ≤ W u)
    (k : ℕ) : ∑ u ∈ bt k, W u^(-s) ≤ (3*b : ℝ)^s*(x.length : ℝ)^(-s)*Mk a b (-s) k := by
  refine (key ha hb r.pos g hs h k).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun v _ => (Real.rpow_pos_of_pos (Ex_pos ha hb v) _).le))
  have b0 : (0 : ℝ) < 3*b := by have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
                                positivity
  have x0 : (0 : ℝ) < x.length := by exact_mod_cast (by have := r.1; omega : 0 < x.length)
  have e : (x.length : ℝ) ≤ 3*b*x.count true := by exact_mod_cast r.2
  have c0 : (0 : ℝ) < x.count true := by exact_mod_cast r.pos
  calc (x.count true : ℝ)^(-s) = (3*b : ℝ)^s*(3*b*x.count true : ℝ)^(-s) := by
        rw [Real.mul_rpow b0.le c0.le,← mul_assoc,← Real.rpow_add b0,add_neg_cancel,Real.rpow_zero,
          one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos x0 e (by linarith)) (Real.rpow_pos_of_pos b0 s).le

/-! ### The tree inside the plain expansions -/

def cr (a b : ℕ) : List Bool → List Bool → List Bool
  | _,[] => []
  | f,q::s => (q ^^ !f.length.bodd)::cr a b ((ex a b q f).take (su a b f-a)) s
lemma good_cr (f : List Bool) : Good (cr a b f) :=
  good_rec (fun f => !f.length.bodd) (fun f q => (ex a b q f).take (su a b f-a)) (cr a b)
    (fun _ => rfl) (fun _ _ _ => rfl) f

lemma vl_ge (hb : a < b) (x : Bool) : a ≤ vl a b x := by cases x <;> simp [vl]; omega

lemma true_mem_ex (ha : 1 ≤ a) (hb : a < b) (q : Bool) {x : List Bool} (h : 2 ≤ x.length) :
    true ∈ ex a b q x := count_pos_iff.1 (Rn_ex ha hb q h).pos

lemma grow (ha : 1 ≤ a) (hb : a < b) {f : List Bool} (t : true ∈ f) (l : a ≤ f.length) :
    f.length+a ≤ su a b f := by
  have c : 1 ≤ f.count true := count_pos_iff.2 t
  rcases Nat.lt_or_ge a 2 with h | h
  · have := su_up ha hb f; omega
  · rw [su_cnt hb]; have := Nat.mul_le_mul_right f.length h
    have := Nat.zero_le ((b-a)*f.count true); omega

/-- The left part after one step: the last a letters are given away. -/
lemma left_step (ha : 1 ≤ a) (hb : a < b) (q : Bool) {f : List Bool} (l3 : 3 ≤ f.length) :
    ∃ f', f' = (ex a b q f).take (su a b f-a) ∧ true ∈ f' ∧
      ex a b q f = f'++replicate a (q ^^ !f.length.bodd) := by
  obtain ⟨f1,c,rfl⟩ : ∃ f1 c, f = f1++[c] := ⟨f.dropLast,f.getLast (by intro h; simp [h] at l3),
    (dropLast_append_getLast _).symm⟩
  have e : ex a b q (f1++[c]) = (ex a b q f1++replicate (vl a b c-a) (q ^^ f1.length.bodd))++
      replicate a (q ^^ f1.length.bodd) := by
    rw [ex_app,ex_one,append_assoc,replicate_append_replicate,Nat.sub_add_cancel (vl_ge hb c)]
  have o : (!(f1++[c]).length.bodd) = f1.length.bodd := by
    rw [length_append,length_singleton,Nat.bodd_succ,Bool.not_not]
  refine ⟨_,?_,mem_append_left _ (true_mem_ex ha hb q (x := f1) (by simp at l3; omega)),by rw [o]; exact e⟩
  rw [e]
  have : su a b (f1++[c])-a = (ex a b q f1++replicate (vl a b c-a) (q ^^ f1.length.bodd)).length := by
    rw [length_append,length_ex,length_replicate,su_app]
    have := vl_ge hb c
    simp only [su,map_cons,map_nil,sum_cons,sum_nil]; omega
  rw [this,take_left]

lemma right_step (ha : 1 ≤ a) (hb : a < b) (q : Bool) {g : List Bool} (l3 : 3 ≤ g.length) :
    ∃ g', true ∈ g' ∧ ex a b q g = replicate a q++g' := by
  obtain ⟨c,g1,rfl⟩ : ∃ c g1, g = c::g1 := by
    cases g with
    | nil => simp at l3
    | cons c g1 => exact ⟨c,g1,rfl⟩
  refine ⟨replicate (vl a b c-a) q++ex a b (!q) g1,
    mem_append_right _ (true_mem_ex ha hb _ (by simp at l3; omega)),?_⟩
  rw [← append_assoc,replicate_append_replicate,Nat.add_sub_cancel' (vl_ge hb c)]; rfl

theorem outer (ha : 1 ≤ a) (hb : a < b) {B : ℕ} (B3 : 3 ≤ B) (Ba : a ≤ B) (u : List Bool) :
    ∀ f z g : List Bool, true ∈ f → B ≤ f.length → true ∈ g → B ≤ g.length →
      (Tx a b z (cr a b f u)).length+2*B ≤ (Ex a b (f++(z++g)) u).length := by
  induction u with
  | nil => intro f z g _ h1 _ h2; simp only [cr,Tx,Ex,length_append]; omega
  | cons q u ih =>
    intro f z g tf lf tg lg
    obtain ⟨f',ef,tf',e1⟩ := left_step ha hb q (f := f) (by omega)
    obtain ⟨g',tg',e2⟩ := right_step ha hb (q ^^ f.length.bodd ^^ z.length.bodd) (g := g) (by omega)
    have l1 := congrArg List.length e1
    have l2 := congrArg List.length e2
    simp only [length_ex,length_append,length_replicate] at l1 l2
    have := grow ha hb tf (Ba.trans lf)
    have := grow ha hb tg (Ba.trans lg)
    have e : ex a b q (f++(z++g)) = f'++(Q a b (q ^^ !f.length.bodd) z++g') := by
      rw [ex_app,ex_app,e1,e2,Q_ex]
      simp only [append_assoc]
      rw [show (!(q ^^ !f.length.bodd)) = (q ^^ f.length.bodd) by
        cases q <;> cases f.length.bodd <;> rfl]
    rw [Ex,e,cr,← ef,Tx]
    exact ih _ _ _ tf' (by omega) tg' (by omega)

end Kol.Oa
#print axioms Kol.Oa.key
#print axioms Kol.Oa.outer
#print axioms Kol.Oa.split_tree
