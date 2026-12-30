import TwoOne

/-!
# relatives/two-adic, §6: Theorem 1(c)

* `z` is the column 1b1b…, `zh` = bbz (z with the first digit changed), `p 0, …, p 3` as in the note.
* `ne x` exchanges the letters 1 and b in the column x. `conj`: the exchange turns g_d into its
  inverse. `lemma_three`: **Lemma 3** (A)–(D); `lemma_three'` the statements with exchanged letters.
* `one_c`, `one_c_orbit`, `one_c_orbits`: **Theorem 1(c)**.
-/

namespace Kol.Tw
open List

variable {b : ℕ}

/-- The map g_c on infinite columns. -/
abbrev G (b : ℕ) (c : Bool) : (ℕ → Bool) → ℕ → Bool := cri b [c]

/-- Equal in the first n digits. -/
def E (n : ℕ) (x y : ℕ → Bool) : Prop := pr n x = pr n y

lemma E.refl (n : ℕ) (x : ℕ → Bool) : E n x x := rfl
lemma E.symm {n : ℕ} {x y : ℕ → Bool} (h : E n x y) : E n y x := Eq.symm h
lemma E.trans {n : ℕ} {x y w : ℕ → Bool} (h : E n x y) (k : E n y w) : E n x w := Eq.trans h k
lemma E.g {n : ℕ} {x y : ℕ → Bool} (h : E n x y) (c : Bool) : E n (G b c x) (G b c y) := by
  unfold E at *; rw [pr_cri,pr_cri,h]
lemma E.it {n : ℕ} {x y : ℕ → Bool} (h : E n x y) (c : Bool) (r : ℕ) :
    E n ((G b c)^[r] x) ((G b c)^[r] y) := by
  rw [← cri_rep,← cri_rep]; unfold E at *; rw [pr_cri,pr_cri,h]
lemma E.co {n : ℕ} {x y : ℕ → Bool} (h : E n x y) (i : Bool) : E (n+1) (co i x) (co i y) := by
  unfold E at *; rw [pr_co,pr_co,h]
lemma E.down {n : ℕ} {x y : ℕ → Bool} (h : E (n+1) x y) : E n x y :=
  pr_eq_iff.2 fun k hk => pr_eq_iff.1 h k (by omega)

/-- A column fixed up to n digits by a map stays so under its powers. -/
lemma E.pow {n r : ℕ} {c : Bool} {x : ℕ → Bool} (h : E n ((G b c)^[r] x) x) (m : ℕ) :
    E n ((G b c)^[r*m] x) x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,Function.iterate_add_apply]; exact (h.it c _).trans ih

lemma fixpow {α : Type*} {f : α → α} {x : α} {r s : ℕ} (h : f^[r] x = x) (d : r ∣ s) :
    f^[s] x = x := by
  obtain ⟨m,rfl⟩ := d
  rw [Function.iterate_mul]; exact Function.iterate_fixed h m

lemma j4 (j : Fin 4) : j+1+1+1+1 = j := by revert j; decide

/-- The exchange of the letters 1 and b. -/
def ne (x : ℕ → Bool) : ℕ → Bool := fun n => !x n

lemma pr_ne (n : ℕ) (x : ℕ → Bool) : pr n (ne x) = (pr n x).map not := by
  simp [pr,ne]
lemma ne_co (i : Bool) (x : ℕ → Bool) : ne (co i x) = co (!i) (ne x) := by
  funext n; cases n <;> rfl
lemma ne_ne (x : ℕ → Bool) : ne (ne x) = x := by funext n; simp [ne]

lemma conj_list (n : ℕ) : ∀ (c : Bool) (y : List Bool), y.length = n →
    cr b [c] ((cr b [c] y).map not) = y.map not := by
  induction n with
  | zero => intro c y h; rw [length_eq_zero_iff.1 h]; rfl
  | succ n ih =>
    intro c y h
    match y,h with
    | i::u,h =>
      have hu : u.length = n := by simpa using h
      rw [cr_cons_one,map_cons,cr_cons_one,map_cons]
      simp only [Bool.not_not]
      congr 1
      have : ∀ (r : ℕ) (u : List Bool), u.length = n →
          (cr b [i])^[r] (((cr b [i])^[r] u).map not) = u.map not := by
        intro r
        induction r with
        | zero => intro u _; rfl
        | succ r ir =>
          intro u hu
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply (n := r) (x := u),
            ir _ (by rw [length_cr]; exact hu),ih _ _ hu]
      exact this _ _ hu

/-- C g_d C = g_d^{−1}: if g_d(x) = y then g_d(Cy) = Cx. -/
theorem conj (c : Bool) (x : ℕ → Bool) : G b c (ne (G b c x)) = ne x :=
  cri_eq fun n => by rw [pr_ne,pr_cri,conj_list n c _ (length_pr _ _),pr_ne]

lemma E.ne {n : ℕ} {x y : ℕ → Bool} (h : E n x y) : E n (ne x) (ne y) := by
  unfold E at *; rw [pr_ne,pr_ne,h]

lemma conj_it (c : Bool) (r : ℕ) : ∀ x : ℕ → Bool,
    (G b c)^[r] (ne ((G b c)^[r] x)) = ne x := by
  induction r with
  | zero => intro x; rfl
  | succ r ih =>
    intro x
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply (n := r) (x := x),ih,conj]

lemma E.conj {n r : ℕ} {c : Bool} {x y : ℕ → Bool} (h : E n ((G b c)^[r] x) y) :
    E n ((G b c)^[r] (Tw.ne y)) (Tw.ne x) := by
  have := (h.ne.it (b := b) c r).symm
  rwa [conj_it] at this

/-- The column 1b1b…. -/
def z : ℕ → Bool := fun n => n.bodd
lemma z_eq : z = co false (co true z) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 => simp [z,co]
lemma ne_z : ne z = co true z := by
  funext n
  match n with
  | 0 => rfl
  | n+1 => simp [ne,z,co]
/-- The column bbz: z with the first digit changed. -/
def zh : ℕ → Bool := co true (co true z)

/-- The columns p₀, p₁, p₂, p₃. -/
def p : Fin 4 → ℕ → Bool := ![z,co true (co false zh),co false (co true zh),co true (co false z)]

/-- **Lemma 3** for the first n digits. -/
def Three (b n : ℕ) : Prop :=
  (E n (G b true z) zh ∧ E n (G b true zh) z) ∧ (∀ j, E n (G b false (p j)) (p (j+1))) ∧
  (∀ j, E n ((G b false)^[8] (co false (co false (p j)))) (co false (co false (p j))) ∧
    E n ((G b false)^[8] (co true (co true (p j)))) (co true (co true (p j)))) ∧
  ∀ j, E n ((G b true)^[b] (p j)) (p j)

lemma g_ff (u : ℕ → Bool) :
    G b false (co false (co false u)) = co true (co true (G b false u)) := by
  simp [G,cri_co,vl]
lemma g_tt (u : ℕ → Bool) :
    G b false (co true (co true u)) = co false (co false ((G b true)^[b] u)) := by
  simp [G,cri_co,vl]
lemma g_ft (u : ℕ → Bool) :
    G b false (co false (co true u)) = co true (co false (G b true u)) := by
  simp [G,cri_co,vl]
lemma g_tf (u : ℕ → Bool) :
    G b false (co true (co false u)) = co false (co true ((G b false)^[b] u)) := by
  simp [G,cri_co,vl]
lemma g_t (i : Bool) (u : ℕ → Bool) : G b true (co i u) = co (!i) ((G b i)^[b] u) := by
  simp [G,cri_co,vl]

/-- g₁^b and g_b^b fix the first n digits. -/
def Fx (b n : ℕ) (u : ℕ → Bool) : Prop := ∀ c, E n ((G b c)^[b] u) u

lemma Fx.ne {n : ℕ} {u : ℕ → Bool} (h : Fx b n u) : Fx b n (ne u) := fun c => (h c).conj

lemma Fx.up (h2 : 2 ∣ b) {n : ℕ} {u : ℕ → Bool} (h : Fx b n u) (i : Bool) :
    E (n+1) ((G b true)^[b] (co i u)) (co i u) := by
  have two : E (n+1) ((G b true)^[2] (co i u)) (co i u) := by
    change E (n+1) (G b true (G b true (co i u))) _
    rw [g_t,g_t,Bool.not_not]
    exact (((h i).it _ _).trans (h _)).co i
  obtain ⟨m,hm⟩ := h2
  have := two.pow m
  rwa [← hm] at this

lemma three_step (h8 : 8 ∣ b) {n : ℕ} (h : Three b n) : Three b (n+1) := by
  obtain ⟨⟨A1,A2⟩,B,C,D⟩ := h
  have h2 : 2 ∣ b := (by decide : 2 ∣ 8).trans h8
  have four : ∀ j, E n ((G b false)^[4] (p j)) (p j) := fun j => by
    have := ((((B j).g (b := b) false).trans (B _)).g (b := b) false |>.trans (B _)).g
      (b := b) false |>.trans (B _)
    rwa [j4] at this
  have four' : ∀ j, E n ((G b false)^[b] (p j)) (p j) := fun j => by
    obtain ⟨m,hm⟩ := (by decide : 4 ∣ 8).trans h8
    have := (four j).pow m
    rwa [← hm] at this
  obtain ⟨m8,hm8⟩ := h8
  have C1 : ∀ j, E n ((G b false)^[b] (co false (co false (p j)))) (co false (co false (p j))) :=
    fun j => by have := (C j).1.pow m8; rwa [← hm8] at this
  have C2 : ∀ j, E n ((G b false)^[b] (co true (co true (p j)))) (co true (co true (p j))) :=
    fun j => by have := (C j).2.pow m8; rwa [← hm8] at this
  have fz : Fx b n z := fun c => by
    cases c
    · exact four' 0
    · exact D 0
  have fzh : Fx b n zh := fun c => by
    cases c
    · exact C2 0
    · have : E n (G b true (G b true zh)) zh := (A2.g true).trans A1
      have this : E n ((G b true)^[2] zh) zh := this
      obtain ⟨m,hm⟩ := h2
      have := this.pow m
      rwa [← hm] at this
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · have := (fz.ne false).co true
    rw [z_eq,g_t,← ne_z]
    rw [ne_z] at this ⊢; exact this
  · rw [zh,g_t,← ne_z]
    have := (fz.ne true).co false
    rw [ne_z] at this ⊢
    exact this.trans (by rw [← z_eq]; exact .refl _ _)
  · intro j
    refine E.down ?_
    match j with
    | 0 =>
      change E (n+2) (G b false z) (co true (co false zh))
      rw [z_eq,g_ft]; exact (A1.co _).co _
    | 1 =>
      change E (n+2) (G b false (co true (co false zh))) (co false (co true zh))
      rw [g_tf]; exact ((fzh false).co _).co _
    | 2 =>
      change E (n+2) (G b false (co false (co true zh))) (co true (co false z))
      rw [g_ft]; exact (A2.co _).co _
    | 3 =>
      change E (n+2) (G b false (co true (co false z))) z
      rw [g_tf]
      have := ((fz false).co true).co false
      rwa [← z_eq] at this
  · have s1 : ∀ j, E (n+2) (G b false (co false (co false (p j)))) (co true (co true (p (j+1)))) :=
      fun j => by rw [g_ff]; exact ((B j).co _).co _
    have s2 : ∀ j, E (n+2) (G b false (co true (co true (p j)))) (co false (co false (p j))) :=
      fun j => by rw [g_tt]; exact ((D j).co _).co _
    have s3 : ∀ j, E (n+2) ((G b false)^[2] (co false (co false (p j))))
        (co false (co false (p (j+1)))) := fun j => ((s1 j).g false).trans (s2 _)
    have s4 : ∀ j, E (n+2) ((G b false)^[8] (co false (co false (p j))))
        (co false (co false (p j))) := fun j => by
      have := (((((s3 j).it (b := b) false 2).trans (s3 _)).it (b := b) false 2).trans
        (s3 _)).it (b := b) false 2 |>.trans (s3 _)
      rwa [j4] at this
    intro j
    refine ⟨(s4 j).down,E.down ?_⟩
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by simp⟩
    have := (s4 i).g (b := b) false
    have comm : ∀ x, G b false ((G b false)^[8] x) = (G b false)^[8] (G b false x) := fun x => by
      rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply' (f := G b false)]
    rw [comm] at this
    exact ((s1 i).symm.it false 8).trans (this.trans (s1 i))
  · intro j
    match j with
    | 0 =>
      change E (n+1) ((G b true)^[b] z) z
      have := fz.ne.up h2 false
      rwa [ne_z,← z_eq] at this
    | 1 =>
      refine Fx.up h2 (fun c => ?_) true
      cases c
      · have := (four' 3).conj
        have e : ne (p 3) = co false zh := by
          change ne (co true (co false z)) = _
          rw [ne_co,ne_co,ne_z]; rfl
        rwa [e] at this
      · exact (fzh.up h2 false).down
    | 2 =>
      refine Fx.up h2 (fun c => ?_) false
      cases c
      · have := (C1 0).conj
        have e : ne (co false (co false (p 0))) = co true zh := by
          change ne (co false (co false z)) = _
          rw [ne_co,ne_co,ne_z]; rfl
        rwa [e] at this
      · exact (fzh.up h2 true).down
    | 3 =>
      refine Fx.up h2 (fun c => ?_) true
      cases c
      · have := (C2 0).conj
        have e : ne (co true (co true (p 0))) = co false z := by
          change ne (co true (co true z)) = _
          rw [ne_co,ne_co,ne_z]; conv_rhs => rw [z_eq]
          rfl
        rwa [e] at this
      · exact (fz.up h2 false).down

lemma three (h8 : 8 ∣ b) (n : ℕ) : Three b n := by
  induction n with
  | zero => exact ⟨⟨rfl,rfl⟩,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  | succ n ih => exact three_step h8 ih

/-- **Lemma 3**: (A) g_b exchanges z and ẑ; (B) g₁ maps p₀ → p₁ → p₂ → p₃ → p₀; (C) g₁⁸ fixes
11p_j and bbp_j; (D) g_b^b fixes all p_j. -/
theorem lemma_three (h8 : 8 ∣ b) : (G b true z = zh ∧ G b true zh = z) ∧
    (∀ j, G b false (p j) = p (j+1)) ∧
    (∀ j, (G b false)^[8] (co false (co false (p j))) = co false (co false (p j)) ∧
      (G b false)^[8] (co true (co true (p j))) = co true (co true (p j))) ∧
    ∀ j, (G b true)^[b] (p j) = p j := by
  have T := three h8
  exact ⟨⟨pr_ext fun n => (T n).1.1,pr_ext fun n => (T n).1.2⟩,
    fun j => pr_ext fun n => (T n).2.1 j,
    fun j => ⟨pr_ext fun n => ((T n).2.2.1 j).1,pr_ext fun n => ((T n).2.2.1 j).2⟩,
    fun j => pr_ext fun n => (T n).2.2.2 j⟩

lemma conj_eq {c : Bool} {r : ℕ} {x y : ℕ → Bool} (h : (G b c)^[r] x = y) :
    (G b c)^[r] (ne y) = ne x := by rw [← h,conj_it]

/-- **Lemma 3** with the letters exchanged; in (B) the arrows are reversed. -/
theorem lemma_three' (h8 : 8 ∣ b) : (G b true (ne z) = ne zh ∧ G b true (ne zh) = ne z) ∧
    (∀ j, G b false (ne (p (j+1))) = ne (p j)) ∧
    (∀ j, (G b false)^[8] (ne (co false (co false (p j)))) = ne (co false (co false (p j))) ∧
      (G b false)^[8] (ne (co true (co true (p j)))) = ne (co true (co true (p j)))) ∧
    ∀ j, (G b true)^[b] (ne (p j)) = ne (p j) := by
  obtain ⟨⟨A1,A2⟩,B,C,D⟩ := lemma_three h8
  exact ⟨⟨conj_eq (r := 1) A2,conj_eq (r := 1) A1⟩,fun j => conj_eq (r := 1) (B j),
    fun j => ⟨conj_eq (C j).1,conj_eq (C j).2⟩,fun j => conj_eq (D j)⟩

/-- **Theorem 1(c)**: if 8 | b then z = 1b1b… returns over 1^b and over b^b, and crossing b from z
changes only the first digit. -/
theorem one_c (h8 : 8 ∣ b) : cri b (replicate b false) z = z ∧ cri b (replicate b true) z = z ∧
    cri b [true] z 0 ≠ z 0 ∧ ∀ k, 1 ≤ k → cri b [true] z k = z k := by
  obtain ⟨⟨A1,_⟩,B,_,D⟩ := lemma_three h8
  refine ⟨?_,by rw [cri_rep]; exact D 0,?_,?_⟩
  · rw [cri_rep]
    have f : (G b false)^[4] z = z := by
      change G b false (G b false (G b false (G b false (p 0)))) = p 0
      rw [B,B,B,B]; rfl
    exact fixpow f ((by decide : 4 ∣ 8).trans h8)
  · rw [show cri b [true] z = zh from A1]; decide
  · intro k hk
    rw [show cri b [true] z = zh from A1]
    match k,hk with
    | 1,_ => rfl
    | k+2,_ => simp [zh,co,z]

/-- An alternating column with a free first digit: z, ẑ and their exchanges. -/
def td (e d : Bool) : ℕ → Bool := co d fun n => n.bodd ^^ e

lemma td_true (d : Bool) : td true d = co d (ne z) := by
  unfold td; congr 1
lemma td_false (d : Bool) : td false d = co d z := by
  unfold td; congr 1; funext n; simp [z]
lemma td_z : td true false = z := by rw [td_true,ne_z,← z_eq]
lemma td_zh : td true true = zh := by rw [td_true,ne_z]; rfl
lemma td_nz : td false true = ne z := by rw [td_false,ne_z]
lemma td_nzh : td false false = ne zh := by rw [td_false,zh,← ne_z,ne_co,ne_ne]; rfl

lemma fix_ones (h8 : 8 ∣ b) (e d : Bool) : cri b (ones b) (td e d) = td e d := by
  have a1 : (G b false)^[b] z = z := by rw [← cri_rep]; exact (one_c h8).1
  have a2 : (G b false)^[b] zh = zh := fixpow (x := zh) ((lemma_three h8).2.2.1 0).2 h8
  rw [ones,cri_rep]
  cases e <;> cases d
  · rw [td_nzh]; exact conj_eq a2
  · rw [td_nz]; exact conj_eq a1
  · rw [td_z]; exact a1
  · rw [td_zh]; exact a2

lemma step_b (h8 : 8 ∣ b) (e d : Bool) : cri b [true] (td e d) = td e (!d) := by
  obtain ⟨A1,A2⟩ := (lemma_three h8).1
  obtain ⟨A3,A4⟩ := (lemma_three' h8).1
  cases e <;> cases d
  · rw [td_nzh]; exact A4.trans td_nz.symm
  · rw [td_nz]; exact A3.trans td_nzh.symm
  · rw [td_z]; exact A1.trans td_zh.symm
  · rw [td_zh]; exact A2.trans td_z.symm

/-- H keeps the pairs {z, ẑ} and {Cz, Cẑ}. -/
lemma mon_td (h8 : 8 ∣ b) (e : Bool) {w : List Bool} (hw : Mon (A b) w) :
    ∀ d, ∃ d', cri b w (td e d) = td e d' := by
  induction hw with
  | nil => exact fun d => ⟨d,cri_nil _⟩
  | cons ha _ ih =>
    intro d
    rw [cri_app]
    rcases ha with rfl | rfl
    · rw [fix_ones h8]; exact ih d
    · rw [step_b h8]; exact ih _

/-- **Theorem 1(c)**, the orbit of z on the columns of length n. -/
theorem one_c_orbit (h8 : 8 ∣ b) (n : ℕ) :
    {v | Same b (pr n z) v} = {pr n z,pr n zh} ∧
      (1 ≤ n → {v | Same b (pr n z) v}.ncard = 2) := by
  have e : {v | Same b (pr n z) v} = {pr n z,pr n zh} := by
    ext v
    constructor
    · rintro ⟨w,mw,rfl⟩
      obtain ⟨d,hd⟩ := mon_td h8 true mw false
      rw [← pr_cri,← td_z,hd]
      cases d
      · left; rfl
      · right; rw [td_zh]; rfl
    · rintro (rfl | rfl)
      · exact .refl _
      · exact ⟨_,mon_b,by
        rw [← pr_cri]; exact congrArg (pr n) (lemma_three h8).1.1⟩
  refine ⟨e,fun hn => ?_⟩
  rw [e,Set.ncard_pair]
  intro h
  exact absurd (pr_eq_iff.1 h 0 hn) (by decide)

/-- Alternating columns with a change after the digit y_{m+1}. -/
def wc (c : Bool) (m : ℕ) : ℕ → Bool := fun k => (c ^^ k.bodd) ^^ decide (m+2 ≤ k)

lemma wc_same (h8 : 8 ∣ b) {n m k : ℕ} {c : Bool} {y : ℕ → Bool} (h : Same b (pr n (wc c m)) (pr n y))
    (k1 : 1 ≤ k) (km : k ≤ m+1) (kn : k < n) : y k = (c ^^ k.bodd) := by
  obtain ⟨w,mw,e⟩ := h
  have e' := congrArg (take (k+1)) e
  rw [cr_take,take_pr (by omega),take_pr (by omega)] at e'
  have a : pr (k+1) (wc c m) = pr (k+1) (td (!c) c) := by
    refine pr_eq_iff.2 fun j hj => ?_
    have : ¬ m+2 ≤ j := by omega
    match j with
    | 0 => simp [wc,td,co]
    | j+1 => simp only [wc,this,td,co,Nat.bodd_succ]; cases c <;> cases j.bodd <;> rfl
  obtain ⟨d,hd⟩ := mon_td h8 (!c) mw c
  rw [a,← pr_cri,hd] at e'
  rw [← pr_eq_iff.1 e' k (by omega)]
  match k,k1 with
  | k+1,_ => simp only [td,co,Nat.bodd_succ]; cases c <;> cases k.bodd <;> rfl

lemma wc_inj (h8 : 8 ∣ b) {n m m' : ℕ} {c c' : Bool} (hm' : m'+1 < n)
    (h : Same b (pr n (wc c m)) (pr n (wc c' m'))) : c = c' ∧ ¬ m < m' := by
  have hb : b.bodd = false := bodd_of (by omega)
  have a := wc_same h8 h (k := 1) (by omega) (by omega) (by omega)
  have : c = c' := by
    simp only [wc,show ¬ m'+2 ≤ 1 by omega] at a
    revert a; cases c <;> cases c' <;> simp
  refine ⟨this,fun l => ?_⟩
  have a := wc_same h8 (h.symm hb) (k := m+2) (by omega) (by omega) (by omega)
  subst this
  simp only [wc,le_refl] at a
  revert a; cases c <;> cases (m+2).bodd <;> simp

/-- **Theorem 1(c)**, the number of orbits: at least 2(n−1) for n ≥ 2. (The bound 2(n−1) also holds
for n ≤ 1.) -/
theorem one_c_orbits (h8 : 8 ∣ b) (n : ℕ) : 2*(n-1) ≤ orbits b n := by
  have hb : b.bodd = false := bodd_of (by omega)
  have fin : Finite {u : List Bool // u.length = n} := (List.finite_length_eq Bool n).to_subtype
  let f : Bool × Fin (n-1) →
      MulAction.orbitRel.Quotient (HH b n) {u : List Bool // u.length = n} :=
    fun x => Quotient.mk'' ⟨pr n (wc x.1 x.2),length_pr _ _⟩
  have inj : Function.Injective f := by
    rintro ⟨c,m,hm⟩ ⟨c',m',hm'⟩ e
    have e := (orbit_iff hb _ _).1 (MulAction.orbitRel_apply.1 (Quotient.exact' e))
    have i : c' = c ∧ ¬ m' < m := wc_inj h8 (by omega) e
    have j : c = c' ∧ ¬ m < m' := wc_inj h8 (by omega) (e.symm hb)
    obtain rfl : m = m' := by have := i.2; have := j.2; omega
    rw [j.1]
  have := Nat.card_le_card_of_injective f inj
  simpa [orbits] using this

/-- **Corollary**: for even b there is a finite nonempty set of infinite columns that g₁^b and g_b map
into itself if and only if 8 | b. -/
theorem corollary_finite (hb : b.bodd = false) :
    (∃ S : Set (ℕ → Bool), S.Finite ∧ S.Nonempty ∧
      ∀ y ∈ S, cri b (replicate b false) y ∈ S ∧ cri b [true] y ∈ S) ↔ 8 ∣ b := by
  constructor
  · rintro ⟨S,fS,⟨y,hy⟩,cl⟩
    by_contra h8
    have cl' : ∀ w, Mon (A b) w → ∀ y ∈ S, cri b w y ∈ S := by
      intro w mw
      induction mw with
      | nil => intro y hy; rwa [cri_nil]
      | cons ha _ ih =>
        intro y hy
        rw [cri_app]
        rcases ha with rfl | rfl
        · exact ih _ (cl y hy).1
        · exact ih _ (cl y hy).2
    obtain ⟨m,hm⟩ : ∃ m, S.ncard < 2^m := ⟨_,Nat.lt_two_pow_self⟩
    have sub : (fun u => pr 6 y++u) '' {u : List Bool | u.length = m} ⊆ pr (6+m) '' S := by
      rintro _ ⟨u,hu,rfl⟩
      have hu : u.length = m := hu
      have e : pr (6+m) y = pr 6 y++(pr (6+m) y).drop 6 := by
        rw [← take_pr (show 6 ≤ 6+m by omega) y,take_append_drop]
      obtain ⟨w,mw,ew⟩ := same_six hb h8 (pr 6 y) ((pr (6+m) y).drop 6) u (length_pr _ _)
        (by simp [hu])
      exact ⟨_,cl' w mw y hy,by rw [pr_cri,e,ew]⟩
    have c1 := Set.ncard_le_ncard sub (fS.image _)
    rw [Set.ncard_image_of_injective _ (fun u v h => by simpa using h)] at c1
    have c2 := Set.ncard_image_le (f := pr (6+m)) fS
    have c3 : {u : List Bool | u.length = m}.ncard = 2^m := by
      rw [← Nat.card_coe_set_eq]
      change Nat.card (List.Vector Bool m) = _
      rw [Nat.card_eq_fintype_card,card_vector]; rfl
    omega
  · intro h8
    refine ⟨{td true false,td true true},by simp,by simp,?_⟩
    rintro y (rfl | rfl)
    · exact ⟨by left; exact fix_ones h8 _ _,by right; exact step_b h8 _ _⟩
    · exact ⟨by right; exact fix_ones h8 _ _,by left; exact step_b h8 _ _⟩

end Kol.Tw
