import TwoRet

/-!
# relatives/two-adic: the example of §1, Remark 1 and Theorem 2(i) "if"

* `example_K`: the example of §1. `remark_one`: **Remark 1**.
* `tb p t`: the word of the 24-symbol table below the symbol t (p = false: a symbol of the row x,
  p = true: of the row 𝒟(x), where the word is read backwards). `cl p t`: the column of t.
* `cl_step`: crossing a symbol leads to the column of the next symbol. `returning_tab`: the 48 types
  are a returning set. `two_i_if`: the types of x are a finite returning set.
* `two_i`: **Theorem 2(i)**.
-/

namespace Kol.Tw
open List Function

variable {b : ℕ}

/-- The example of §1 (b = 2). -/
theorem example_K : cr 2 [false] [true,true,true,false] = [false,false,true,false] ∧
    cr 2 [false] [false,false,true,false] = [true,true,false,true] := by decide

section one

/-- The finite tower 𝒟ⁿ(x), …, 𝒟(x), x; r i is the sequence 𝒟^i(x). -/
def tw (r : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool := fun k => r (n-k)

lemma tw_sh (r : ℕ → ℕ → Bool) (n : ℕ) : sh 1 (tw r (n+1)) = tw r n := by
  funext k; unfold sh tw; congr 1; omega

lemma D_true {x y : ℕ → Bool} (h : D b x y) : ∃ s, y s = true := by
  have a := (h 0).2.2
  by_cases e : y (MA.Su (fun j => vl b (x j)) 0) = true
  · exact ⟨_,e⟩
  · refine ⟨MA.Su (fun j => vl b (x j)) 1,?_⟩
    rw [zero_add] at a
    revert a e
    cases y (MA.Su (fun j => vl b (x j)) 1) <;>
      cases y (MA.Su (fun j => vl b (x j)) 0) <;> simp

/-- **Remark 1**. x = r 0 is smooth, r i = 𝒟^i(x). If in all finite towers 𝒟^{n+1}(x), …, x the run
below each letter b returns on the n digits that exist, then 8 | b. -/
theorem remark_one (hb : b.bodd = false) (h2 : 2 ≤ b) (r : ℕ → ℕ → Bool)
    (hr : ∀ i, D b (r (i+1)) (r i))
    (ret : ∀ n s, r (n+1) s = true →
      pr n ((G b (r n (dn b (r (n+1)) s)))^[b] (col b (tw r n) (dn b (r (n+1)) s))) =
        pr n (col b (tw r n) (dn b (r (n+1)) s))) : 8 ∣ b := by
  by_contra h8
  -- a letter b whose column begins with 1 gives a contradiction
  have bad : ∀ n s, 7 ≤ n → r (n+1) s = true → r n (dn b (r (n+1)) s) = true := by
    intro n s hn hs
    by_contra q
    have q : r n (dn b (r (n+1)) s) = false := by simpa using q
    have a := ret n s hs
    rw [q,G,← cri_rep] at a
    obtain ⟨m,hm,f⟩ := ones_first hb h8 (col b (tw r n) (dn b (r (n+1)) s))
    exact f.2 (pr_eq_iff.1 a m (by omega))
  obtain ⟨s,hs⟩ := D_true (hr 9)
  have e := bad 8 s (by omega) hs
  have run := hr 8 s
  have e1 : r 8 (dn b (r 9) s+1) = true :=
    (run.2.1 1 (by change 1 < vl b (r 9 s); rw [hs]; simp [vl]; omega)).trans e
  have f0 := bad 7 _ (by omega) e
  have f1 := bad 7 _ (by omega) e1
  have c := cross_n (b := b) 1 (tw r 8) (dn b (r 9) s) (fun k hk => by
    have := hr (7-k)
    unfold tw
    rwa [show 8-k = 7-k+1 by omega,show 8-(k+1) = 7-k by omega])
  have c := pr_eq_iff.1 c 0 (by omega)
  have t0 : tw r 8 0 (dn b (r 9) s) = true := e
  rw [t0,col_co (tw r 8) (dn b (r 9) s),g_t,col_co] at c
  change r 7 _ = !r 7 _ at c
  change r 7 (dn b (r 8) (dn b (r 9) s+1)) = !r 7 (dn b (r 8) (dn b (r 9) s)) at c
  rw [f0,f1] at c
  exact absurd c (by decide)

end one

section table
open MA

/-- The word of the table below a symbol, in reading order. -/
def tb (p : Bool) (t : Symb) : List Symb := if p then (w t).reverse else w t

/-- The symbol at the place j of the block below t. -/
def at' (p : Bool) (t : Symb) (j : ℕ) : Symb := (tb p t).getD (j%(w t).length) .A

/-- Neighbours in the row x (p = false) or in the row 𝒟(x) (p = true). -/
def Nb (p : Bool) (s s' : Symb) : Prop := if p then Rv s s' else Ru s s'

instance (p : Bool) (s s' : Symb) : Decidable (Nb p s s') := by unfold Nb; infer_instance

/-- The column of a symbol. -/
def cl : ℕ → Bool → Symb → Bool
  | 0,_,t => hB t
  | n+1,p,t => cl n (!p) (at' p t 0)

/-- The column of the symbol t, as a sequence. -/
def cu (p : Bool) (t : Symb) : ℕ → Bool := fun n => cl n p t

lemma cu_co (p : Bool) (t : Symb) : cu p t = co (hB t) (cu (!p) (at' p t 0)) := by
  funext n; cases n <;> rfl

lemma in_block : ∀ p t, isCap t = true → ∀ j < 8, Nb (!p) (at' p t j) (at' p t ((j+1)%8)) := by
  decide
lemma out_cap : ∀ p s s', isCap s = true → Nb p s s' → Nb (!p) (at' p s 7) (at' p s' 0) := by
  decide
lemma out_small : ∀ p s s', isCap s = false → Nb p s s' → Nb (!p) (at' p s 0) (at' p s' 0) := by
  decide
lemma at_h : ∀ p t, ∀ j < 8, isCap (at' p t j) = hB t := by decide
lemma nb_h : ∀ p s s', Nb p s s' → hB s' = !hB s := by decide

lemma at_mod (p : Bool) {t : Symb} (h : isCap t = true) (j : ℕ) : at' p t (j%8) = at' p t j := by
  unfold at'; rw [tab_len,h]; simp

/-- Crossing a symbol leads to the column of the next symbol. -/
lemma cl_step (h8 : 8 ∣ b) (h0 : 0 < b) (n : ℕ) : ∀ p s s', Nb p s s' →
    E n (G b (isCap s) (cu p s)) (cu p s') := by
  induction n with
  | zero => intro p s s' _; rfl
  | succ n ih =>
    intro p s s' h
    rw [cu_co p s,cu_co p s',G,cri_co,nb_h p s s' h]
    refine E.co ?_ _
    cases c : isCap s
    · have a := ih _ _ _ (out_small p s s' c h)
      rw [at_h p s 0 (by omega)] at a
      exact a
    · have walk : ∀ r, E n ((G b (hB s))^[r] (cu (!p) (at' p s 0))) (cu (!p) (at' p s r)) := by
        intro r
        induction r with
        | zero => rfl
        | succ r ir =>
          rw [iterate_succ_apply']
          have a := ih _ _ _ (in_block p s c (r%8) (Nat.mod_lt _ (by omega)))
          rw [at_h p s _ (Nat.mod_lt _ (by omega)),at_mod p c,
            show (r%8+1)%8 = (r+1)%8 by omega,at_mod p c] at a
          exact (ir.g _).trans a
      obtain ⟨m,rfl⟩ : ∃ m, b = m+1 := ⟨b-1,by omega⟩
      change E n ((G (m+1) (hB s))^[m+1] _) _
      rw [iterate_succ_apply']
      have a := ih _ _ _ (out_cap p s s' c h)
      rw [at_h p s 7 (by omega)] at a
      refine ((walk m).g _).trans ?_
      rw [← at_mod p c m,show m%8 = 7 by omega]
      exact a

lemma walk_in (h8 : 8 ∣ b) (h0 : 0 < b) (p : Bool) {s : Symb} (c : isCap s = true) (r : ℕ) :
    (G b (hB s))^[r] (cu (!p) (at' p s 0)) = cu (!p) (at' p s r) := by
  induction r with
  | zero => rfl
  | succ r ir =>
    rw [iterate_succ_apply',ir]
    have a := fun n => cl_step h8 h0 n _ _ _ (in_block p s c (r%8) (Nat.mod_lt _ (by omega)))
    rw [at_h p s _ (Nat.mod_lt _ (by omega)),at_mod p c,
      show (r%8+1)%8 = (r+1)%8 by omega,at_mod p c] at a
    exact pr_ext a

/-- The 48 types of the table. -/
def Tab : Set (Bool × (ℕ → Bool)) := Set.range fun x : Bool × Symb => (isCap x.2,cu x.1 x.2)

lemma tab_finite : Tab.Finite ∧ Tab.ncard ≤ 48 := by
  refine ⟨Set.finite_range _,?_⟩
  have := Set.ncard_image_le (s := (Set.univ : Set (Bool × Symb)))
    (f := fun x : Bool × Symb => (isCap x.2,cu x.1 x.2)) Set.finite_univ
  rw [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card] at this
  exact this.trans (by decide)

/-- The 48 types of the table are a returning set for every b divisible by 8. -/
theorem returning_tab (h8 : 8 ∣ b) (h0 : 0 < b) : Returning b Tab where
  closed := by
    rintro c i u ⟨⟨p,t⟩,e⟩ k hk
    obtain ⟨rfl,e'⟩ := Prod.mk.inj e
    clear e
    rw [cu_co] at e'
    obtain ⟨rfl,rfl⟩ := co_inj e'
    cases c : isCap t
    · rw [c] at hk
      obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      exact ⟨(!p,at' p t 0),Prod.ext (at_h p t 0 (by omega)) rfl⟩
    · refine ⟨(!p,at' p t k),Prod.ext ?_ (walk_in h8 h0 p c k).symm⟩
      change isCap (at' p t k) = hB t
      rw [← at_mod p c]; exact at_h p t _ (Nat.mod_lt _ (by omega))
  has := ⟨_,⟨(false,.A),rfl⟩⟩
  ret := by
    rintro i u ⟨⟨p,t⟩,e⟩
    obtain ⟨c,e'⟩ := Prod.mk.inj e
    clear e
    rw [cu_co] at e'
    obtain ⟨rfl,rfl⟩ := co_inj e'
    rw [walk_in h8 h0 p c,← at_mod p c,Nat.mod_eq_zero_of_dvd h8]

/-- The two rows x and 𝒟(x) of the table, as sequences of symbols. -/
def sy (k : ℕ) (p : Bool) : ℕ → Symb := if p then v k else u k

/-- The infinite tower x, 𝒟(x), x, 𝒟(x), … for two sequences. -/
def alt2 (x y : ℕ → Bool) : ℕ → ℕ → Bool := fun i => if i.bodd then y else x

lemma vl_pi (k : ℕ) (t : Symb) : vl (8*k) (isCap t) = MA.pi k t := by
  unfold vl MA.pi lt; cases isCap t <;> rfl

lemma vl_inj (h : b ≠ 1) {c d : Bool} (e : vl b c = vl b d) : c = d := by
  revert e; cases c <;> cases d <;> simp [vl] <;> omega

lemma D_iff (h : b ≠ 1) (x y : ℕ → Bool) :
    D b x y ↔ IsD (fun n => vl b (y n)) (fun n => vl b (x n)) := by
  unfold D IsD
  refine forall_congr' fun n => and_congr Iff.rfl (and_congr ?_ ?_)
  · exact forall₂_congr fun j _ => ⟨fun e => congrArg (vl b) e,fun e => vl_inj h e⟩
  · exact not_congr ⟨fun e => congrArg (vl b) e,fun e => vl_inj h e⟩

lemma sy_block {k : ℕ} (hk : 1 ≤ k) (p : Bool) (s : ℕ) :
    sy k (!p) (dn (8*k) (fun n => isCap (sy k p n)) s) = at' p (sy k p s) 0 := by
  unfold dn
  simp only [vl_pi]
  have q : ∀ t : Symb, (w t).head? = some (at' false t 0) ∧
      (w t).getLast? = some (at' true t 0) := by decide
  cases p
  · have a := v_block hk s 0 (pi_pos hk _)
    rw [← List.head?_eq_getElem?,sigma_head? hk,(q _).1] at a
    exact (Option.some.inj a).symm
  · have a := u_block hk s 0 (pi_pos hk _)
    rw [← List.head?_eq_getElem?,tau,List.head?_reverse,sigma_getLast? hk,(q _).2] at a
    exact (Option.some.inj a).symm

lemma sh_alt (x y : ℕ → Bool) (i : ℕ) : sh 1 (sh i (alt2 x y)) = sh (i+1) (alt2 x y) := by
  funext k; unfold sh; congr 1; omega

lemma alt_row (k i : ℕ) : alt2 (fun n => isCap (u k n)) (fun n => isCap (v k n)) i =
    fun n => isCap (sy k i.bodd n) := by
  unfold alt2 sy; cases i.bodd <;> rfl

/-- The column of a letter depends only on its symbol and on the row. -/
lemma col_sy {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : ∀ i s,
    E m (col (8*k) (sh i (alt2 (fun n => isCap (u k n)) fun n => isCap (v k n))) s)
      (cu i.bodd (sy k i.bodd s)) := by
  induction m with
  | zero => intro i s; rfl
  | succ m ih =>
    intro i s
    have r0 : sh i (alt2 (fun n => isCap (u k n)) fun n => isCap (v k n)) 0 =
        fun n => isCap (sy k i.bodd n) := by unfold sh; rw [zero_add,alt_row]
    have r1 : sh i (alt2 (fun n => isCap (u k n)) fun n => isCap (v k n)) 1 =
        fun n => isCap (sy k (!i.bodd) n) := by
      unfold sh; rw [add_comm,alt_row,Nat.bodd_succ]
    have a := ih (i+1) (dn (8*k) (fun n => isCap (sy k i.bodd n)) s)
    rw [Nat.bodd_succ,sy_block hk] at a
    rw [col_co,cu_co,sh_alt,r0,r1]
    dsimp only
    rw [sy_block hk,at_h _ _ 0 (by omega)]
    exact a.co _

/-- **Theorem 2(i)**, "if": let 8 | b. There are sequences x, y with x₀ = b, y₀ = 1, y = 𝒟(x),
x = 𝒟(y); they are unique; and the types of the tower x, y, x, y, … are a returning set with at most
48 elements. -/
theorem two_i_if (h8 : 8 ∣ b) (h0 : 0 < b) : ∃ x y : ℕ → Bool, x 0 = true ∧ y 0 = false ∧
    D b y x ∧ D b x y ∧ Tower b (alt2 x y) ∧ Returning b (types b (alt2 x y)) ∧
    (types b (alt2 x y)).Finite ∧ (types b (alt2 x y)).ncard ≤ 48 ∧
    ∀ x' y' : ℕ → Bool, x' 0 = true → y' 0 = false → D b y' x' → D b x' y' → x' = x ∧ y' = y := by
  obtain ⟨k,rfl⟩ := h8
  have hk : 1 ≤ k := by omega
  have h1 : 8*k ≠ 1 := by omega
  let x : ℕ → Bool := fun n => isCap (u k n)
  let y : ℕ → Bool := fun n => isCap (v k n)
  have ex : (fun n => vl (8*k) (x n)) = xs k := funext fun n => vl_pi k _
  have ey : (fun n => vl (8*k) (y n)) = ys k := funext fun n => vl_pi k _
  have dx : D (8*k) y x := by rw [D_iff h1,ex,ey]; exact x_D hk
  have dy : D (8*k) x y := by rw [D_iff h1,ex,ey]; exact y_D hk
  have x0 : x 0 = true := by change isCap (u k 0) = _; rw [u_zero hk]; rfl
  have y0 : y 0 = false := by change isCap (v k 0) = _; rw [v_zero hk]; rfl
  have T : Tower (8*k) (alt2 x y) := fun i => by
    unfold alt2; rw [Nat.bodd_succ]
    cases i.bodd
    · exact dy
    · exact dx
  have sub : types (8*k) (alt2 x y) ⊆ Tab := by
    rintro _ ⟨i,s,rfl⟩
    exact ⟨(i.bodd,sy k i.bodd s),Prod.ext (congrFun (alt_row k i) s).symm
      (pr_ext fun m => (col_sy hk m i s).symm)⟩
  obtain ⟨cl,has⟩ := types_closed T
  have R := returning_tab (b := 8*k) ⟨k,rfl⟩ h0
  refine ⟨x,y,x0,y0,dx,dy,T,⟨cl,has,fun i u m => R.ret i u (sub m)⟩,tab_finite.1.subset sub,
    (Set.ncard_le_ncard sub tab_finite.1).trans tab_finite.2,fun x' y' a a' d d' => ?_⟩
  have two : ∀ z : ℕ → Bool, ∀ n, vl (8*k) (z n) = 1 ∨ vl (8*k) (z n) = 8*k := fun z n => by
    cases z n <;> simp [vl]
  have := pair_unique ((D_iff h1 _ _).1 d) ((D_iff h1 _ _).1 d') ((D_iff h1 _ _).1 dx)
    ((D_iff h1 _ _).1 dy) (two x') (two x) (two y') (two y) (by simp only [a,x0])
    (by simp only [a',y0])
  exact ⟨funext fun n => vl_inj h1 (congrFun this.1 n),
    funext fun n => vl_inj h1 (congrFun this.2 n)⟩

/-- **Theorem 2(i)**: over {1,b}, b even, a returning set exists if and only if 8 | b, and then there
is a finite one. -/
theorem two_i (hb : b.bodd = false) (h2 : 2 ≤ b) :
    ((∃ Θ, Returning b Θ) ↔ 8 ∣ b) ∧ (8 ∣ b → ∃ Θ : Set _, Θ.Finite ∧ Returning b Θ) :=
  ⟨⟨fun ⟨_,h⟩ => two_i_only hb h2 h,fun h => ⟨_,returning_tab h (by omega)⟩⟩,
    fun h => ⟨_,tab_finite.1,returning_tab h (by omega)⟩⟩

end table

end Kol.Tw
