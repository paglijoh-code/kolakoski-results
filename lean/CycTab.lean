import CycSub
import CycProg

/-! different-means: cycles given by a finite table with a parameter u. The image of the symbol x is
U(x) T(x)^u, where T(x) is empty for the letter 1. Lengths and counts of letters are polynomials
in u, which the kernel computes. -/
namespace Kol.Cy
open Finset
universe v

namespace Tr
variable {α β : Type}

lemma get_map (f : α → β) (t : Tr α) : ∀ i, (t.map f).get i = f (t.get i) := by
  induction t with
  | leaf a => intro i; rfl
  | node l r hl hr =>
    intro i
    show (bif _ then _ else _) = f (bif _ then _ else _)
    rw [hl,hr]
    cases Nat.beq (Nat.mod i 2) 0 <;> rfl

end Tr

lemma fN_eq {γ : Type v} (x : ℕ) (k : ℕ → γ) : fN x k = k x := by cases x <;> rfl

lemma fL_eq {γ : Type v} (l : List ℕ) : ∀ k : List ℕ → γ, fL l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; unfold fL; rw [fN_eq,ih]

variable {u : ℕ}

lemma ev_pa (l : List ℕ) : ∀ m, ev u (pa l m) = ev u l+ev u m := by
  induction l with
  | nil => intro m; unfold pa ev; simp
  | cons a l ih =>
    intro m
    cases m with
    | nil => rfl
    | cons b m => simp only [pa,ev,ih]; ring

lemma ev_ps (c : ℕ) (l : List ℕ) : ev u (ps c l) = c*ev u l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [ps,ev,ih]; ring

lemma ev_pm (l m : List ℕ) : ev u (pm l m) = ev u l*ev u m := by
  induction l with
  | nil => simp [pm,ev]
  | cons a l ih => simp only [pm,ev_pa,ev_ps,ev,ih]; ring

lemma ev_ple (l : List ℕ) : ∀ m, ple l m = true → ev u l ≤ ev u m := by
  induction l with
  | nil => intro m _; exact Nat.zero_le _
  | cons a l ih =>
    intro m h
    cases m with
    | nil =>
      simp only [ple,Bool.and_eq_true,Nat.beq_eq] at h
      have := ih [] h.2
      simp only [ev] at this ⊢
      rw [h.1,Nat.le_zero.mp this]; simp
    | cons b m =>
      simp only [ple,Bool.and_eq_true,Nat.ble_eq] at h
      exact Nat.add_le_add h.1 (Nat.mul_le_mul_left _ (ih m h.2))

lemma ev_plt (l m : List ℕ) (h : plt l m = true) : ev u l < ev u m := by
  cases l with
  | nil =>
    cases m with
    | nil => simp [plt] at h
    | cons b m =>
      have : 0 < b := by simpa [plt,Nat.blt_eq] using h
      simp only [ev]; omega
  | cons a l =>
    cases m with
    | nil => simp [plt] at h
    | cons b m =>
      simp only [plt,Bool.and_eq_true,Nat.blt_eq] at h
      exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_left _ (ev_ple l m h.2))

namespace Dat
variable {n : ℕ} [NeZero n] (d : Dat)

def p (u : ℕ) (x : Fin n) : ℕ := if d.big x.val then d.a+d.t*u else 1

def h (u : ℕ) (x : Fin n) : ℕ := if d.hb.get x.val then d.a+d.t*u else 1

def A (n : ℕ) (d : Dat) (i : ℕ) : Finset (Fin n) := univ.filter fun x => d.ph.get x.val = i % d.c

/-- The sum of q over the word after m steps. -/
def ct (n : ℕ) [NeZero n] (d : Dat) (u : ℕ) (q : Fin n → ℕ) (m : ℕ) (x : Fin n) : ℕ :=
  ((W (d.sg u) m x).map q).sum

lemma map_sum_flat {S : Type} (g : S → List S) (q : S → ℕ) (l : List S) :
    ((l.flatMap g).map q).sum = (l.map fun x => ((g x).map q).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,
      List.sum_cons]

omit [NeZero n] in
lemma sum_rep (g : Fin n → ℕ) (w : List (Fin n)) (u : ℕ) :
    (((List.replicate u w).flatten).map g).sum = u*(w.map g).sum := by
  induction u with
  | zero => simp
  | succ u ih => rw [List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append,ih]; ring

lemma ev_psum {t : Tr (List ℕ)} {g : Fin n → ℕ} (h : ∀ x : Fin n, ev u (t.get x.val) = g x)
    (l : List ℕ) : ev u (psum n t l) = ((wd n l).map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold psum wd
    rw [ev_pa,ih,List.map_cons,List.map_cons,List.sum_cons]
    exact congrArg (·+_) (h (Fin.ofNat n i))

lemma ev_stp {t : Tr (List ℕ)} {g : Fin n → ℕ} (h : ∀ x : Fin n, ev u (t.get x.val) = g x)
    (x : Fin n) : ev u ((stp n d t).get x.val) = ((d.sg u x).map g).sum := by
  unfold stp
  rw [Tr.get_map]
  unfold sg
  rw [List.map_append,List.sum_append,sum_rep]
  unfold U T
  rcases e : (d.D.get x.val).2 with _ | ⟨i,l⟩
  · simp only [ev_psum h]
    simp [wd]
  · simp only [ev_pa,ev_psum h,ev,Nat.zero_add]

theorem ev_run {t : Tr (List ℕ)} {q : Fin n → ℕ} (h : ∀ x : Fin n, ev u (t.get x.val) = q x)
    (m : ℕ) : ∀ x : Fin n, ev u (((stp n d)^[m] t).get x.val) = ct n d u q m x := by
  induction m with
  | zero => intro x; rw [Function.iterate_zero_apply,h]; unfold ct; rw [W_zero]; simp
  | succ m ih =>
    intro x
    rw [Function.iterate_succ_apply',ev_stp d ih]
    unfold ct
    rw [W_succ,map_sum_flat]

lemma ev_one (m : ℕ) (x : Fin n) :
    ev u (((stp n d)^[m] d.one).get x.val) = (W (d.sg u) m x).length := by
  rw [ev_run d (q := fun _ => 1) (fun x => by unfold one; rw [Tr.get_map]; simp [ev])]
  unfold ct
  simp

lemma ev_bs (ab : d.a+d.t*u ≠ 1) (m : ℕ) (x : Fin n) :
    ev u (((stp n d)^[m] d.bs).get x.val) =
      Z (d.p u) (d.a+d.t*u) (W (d.sg u) m x) := by
  rw [ev_run d (q := fun x => if d.p u x = d.a+d.t*u then 1 else 0) (fun x => by
    unfold bs p big
    rw [Tr.get_map]
    cases (d.D.get x.val).2.isEmpty <;> simp [ev,ab.symm])]
  rfl

/-! Which symbols occur after m steps. -/

lemma fM_eq {γ : Type v} (t : Tr ℕ) : ∀ k : Tr ℕ → γ, fM t k = k t := by
  induction t with
  | leaf a => intro k; unfold fM; rw [fN_eq]
  | node l r hl hr => intro k; unfold fM; rw [hl,hr]

lemma orl_mem {t : Tr ℕ} {y : ℕ} (l : List ℕ) (h : (orl t l).testBit y = true) :
    ∃ i ∈ l, (t.get i).testBit y = true := by
  induction l with
  | nil => simp [orl] at h
  | cons i l ih =>
    change (t.get i ||| orl t l).testBit y = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨i,List.mem_cons_self,h⟩
    · obtain ⟨x,a,b⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ a,b⟩

lemma gm_sound (u : ℕ) {su : Tr (List ℕ)}
    (hs : ∀ x : Fin n, ∀ i ∈ su.get x.val, ∃ y ∈ d.U x, y.val = i) {γ : Type v} (m : ℕ) :
    ∀ (j : ℕ) (t : Tr ℕ) (k : Tr ℕ → γ)
    (_ : ∀ x y : Fin n, (t.get x.val).testBit y.val = true → y ∈ W (d.sg u) j x),
    ∃ t', gm su m t k = k t' ∧
      ∀ x y : Fin n, (t'.get x.val).testBit y.val = true → y ∈ W (d.sg u) (j+m) x := by
  induction m with
  | zero => intro j t k h; exact ⟨t,rfl,h⟩
  | succ m ih =>
    intro j t k h
    unfold gm
    rw [fM_eq]
    obtain ⟨t',e,g⟩ := ih (j+1) (su.map (orl t)) k fun x y hxy => by
      rw [Tr.get_map] at hxy
      obtain ⟨i,a,b⟩ := orl_mem _ hxy
      obtain ⟨v,c,rfl⟩ := hs x i a
      rw [W_succ,List.mem_flatMap]
      exact ⟨v,List.mem_append_left _ c,h v y b⟩
    exact ⟨t',e,by rwa [show j+1+m = j+(m+1) by omega] at g⟩

lemma reach_sound (u P : ℕ) {su : Tr (List ℕ)}
    (hs : ∀ x : Fin n, ∀ i ∈ su.get x.val, ∃ y ∈ d.U x, y.val = i) {t : Tr ℕ} (i : ids n t)
    (r : reach n d su P t = true) (x y : Fin n) (e : d.ph.get x.val = d.ph.get y.val) :
    y ∈ W (d.sg u) P x := by
  obtain ⟨t',a,b⟩ := gm_sound d u hs P 0 t (fun t => decide (∀ x y : Fin n,
    d.ph.get x.val = d.ph.get y.val → (t.get x.val).testBit y.val = true)) fun x y h => by
      rw [i,Nat.testBit_two_pow] at h
      rw [W_zero,List.mem_singleton]
      exact Fin.ext (of_decide_eq_true h).symm
  unfold reach at r
  rw [a] at r
  rw [Nat.zero_add] at b
  exact b x y (of_decide_eq_true r x y e)

/-! The conditions on the table. -/

/-- What the program checks. -/
structure Ok (n : ℕ) [NeZero n] (d : Dat) (P : ℕ) : Prop where
  c0 : 0 < d.c
  P0 : 0 < P
  cP : d.c ∣ P
  a2 : 2 ≤ d.a
  len : ∀ x : Fin n, if d.big x.val then (d.D.get x.val).1.length = d.a ∧
    (d.D.get x.val).2.length = d.t else (d.D.get x.val).1.length = 1
  letter : ∀ x : Fin n, ∀ y ∈ d.U x++d.T x, d.big y.val = d.hb.get x.val
  phase : ∀ x : Fin n, ∀ y ∈ d.U x++d.T x, d.ph.get y.val = (d.ph.get x.val+1) % d.c
  last : ∀ x : Fin n, d.big x.val = true → (d.T x).getLast? = (d.U x).getLast?
  chain : ∀ x : Fin n, (d.U x++d.T x).IsChain d.R
  round : ∀ x : Fin n, ∀ v ∈ (d.T x).getLast?, ∀ w ∈ (d.T x).head?, d.R v w
  joint : ∀ x : Fin n, ∀ y ∈ wd n (d.adj.get x.val), ∀ v ∈ (d.U x).getLast?, ∀ w ∈ (d.U y).head?, d.R v w
  alt : ∀ x : Fin n, ∀ y ∈ wd n (d.adj.get x.val), d.hb.get x.val ≠ d.hb.get y.val
  seed : ∀ i < d.c, d.ph.get (z n d i).val = i ∧
    (d.U (z n d i)).head? = some (z n d (i+1))
  two : ∀ i < d.c, 2 ≤ (univ.filter fun x : Fin n => d.ph.get x.val = i).card
  all : ∀ u : ℕ, ∀ x y : Fin n, d.ph.get x.val = d.ph.get y.val → y ∈ W (d.sg u) P x

variable {d} {P : ℕ}

lemma R_wd {x y : Fin n} (r : d.R x y) : y ∈ wd n (d.adj.get x.val) :=
  List.mem_map.mpr ⟨y.val,r,Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩

lemma T_nil {x : Fin n} (h : d.big x.val = false) : d.T x = [] := by
  unfold big at h
  unfold T wd
  rw [Bool.not_eq_false',List.isEmpty_iff] at h
  rw [h]; rfl

omit [NeZero n] in
lemma flat_nil (u : ℕ) : (List.replicate u ([] : List (Fin n))).flatten = [] := by
  induction u with
  | zero => rfl
  | succ u ih => rw [List.replicate_succ,List.flatten_cons,ih]; rfl

lemma mem_sg {u : ℕ} {x y : Fin n} (h : y ∈ d.sg u x) : y ∈ d.U x++d.T x := by
  unfold sg at h
  rcases List.mem_append.mp h with a | a
  · exact List.mem_append_left _ a
  · obtain ⟨l,b,c⟩ := List.mem_flatten.mp a
    rw [List.eq_of_mem_replicate b] at c
    exact List.mem_append_right _ c

lemma Ok.lenU (H : Ok n d P) (x : Fin n) : (d.U x).length ≠ 0 := by
  have a := H.len x
  have := H.a2
  unfold U wd
  rw [List.length_map]
  split at a <;> omega

lemma Ok.last' (H : Ok n d P) (u : ℕ) (x : Fin n) : (d.sg u x).getLast? = (d.U x).getLast? := by
  cases b : d.big x.val
  · unfold sg; rw [T_nil b,flat_nil,List.append_nil]
  · unfold sg
    induction u with
    | zero => simp
    | succ u ih =>
      rw [List.replicate_succ',List.flatten_append,← List.append_assoc,List.getLast?_append]
      have := H.last x b
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
      rw [this]
      rcases q : (d.U x).getLast? with _ | v
      · rw [List.getLast?_eq_none_iff] at q
        exact absurd (by rw [q]; rfl) (H.lenU x)
      · rfl

lemma Ok.head' (H : Ok n d P) (u : ℕ) (x : Fin n) : (d.sg u x).head? = (d.U x).head? := by
  unfold sg
  have := H.lenU x
  cases q : d.U x with
  | nil => rw [q] at this; exact absurd rfl this
  | cons v l => rfl

lemma Ok.chain' (H : Ok n d P) (u : ℕ) (x : Fin n) : (d.sg u x).IsChain d.R := by
  cases b : d.big x.val
  · unfold sg; rw [T_nil b,flat_nil]
    have := H.chain x
    rwa [T_nil b] at this
  · obtain ⟨c1,c2,c3⟩ := List.isChain_append.mp (H.chain x)
    induction u with
    | zero => unfold sg; simpa using c1
    | succ u ih =>
      have e : d.sg (u+1) x = d.sg u x++d.T x := by
        unfold sg
        rw [List.replicate_succ',List.flatten_append,List.append_assoc]
        simp
      rw [e]
      refine List.isChain_append.mpr ⟨ih,c2,?_⟩
      rw [H.last']
      exact c3

lemma z_mod (i : ℕ) : z n d (i % d.c) = z n d i := by unfold z; rw [Nat.mod_mod]

theorem Ok.cyc (H : Ok n d P) (u : ℕ) : Cyc (d.sg u) (d.p u) (d.h u) P (A n d) (z n d) d.R := by
  have c0 := H.c0
  have ml : ∀ i, i % d.c < d.c := fun i => Nat.mod_lt _ c0
  have per : ∀ i, (i+P) % d.c = i % d.c := fun i => by
    obtain ⟨k,hk⟩ := H.cP
    rw [hk,Nat.add_mul_mod_self_left]
  have a2 := H.a2
  refine ⟨H.P0,fun i => ?_,fun i => ?_,fun i => ?_,fun i x hx y hy => ?_,fun x => ?_,fun x => ?_,
    fun x y hy => ?_,fun i => ?_,H.chain' u,fun x y r => ?_,fun x y r => ?_,fun i => ?_,
    fun i x hx y hy => ?_⟩
  · have := (H.seed _ (ml i)).1
    rw [z_mod] at this
    exact mem_filter.mpr ⟨mem_univ _,this⟩
  · unfold z; rw [per]
  · unfold A; rw [per]
  · have := H.phase x y (mem_sg hy)
    rw [(mem_filter.mp hx).2,Nat.mod_add_mod] at this
    exact mem_filter.mpr ⟨mem_univ _,this⟩
  · have a := H.len x
    unfold sg p U T wd
    rw [List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate]
    simp only [List.length_map]
    cases b : d.big x.val
    · have t := T_nil b
      rw [b] at a
      have : (d.D.get x.val).2.length = 0 := by
        have := congrArg List.length t
        unfold T wd at this
        simpa using this
      rw [this]
      simpa using a
    · rw [b] at a
      simp only [ite_true] at a ⊢
      rw [a.1,a.2,smul_eq_mul]; ring
  · unfold p; split <;> omega
  · unfold p h; rw [H.letter x y (mem_sg hy)]
  · have s := (H.seed _ (ml i)).2
    have k : z n d (i % d.c+1) = z n d (i+1) := by
      rw [← z_mod,Nat.mod_add_mod,z_mod]
    rw [z_mod,k,← H.head' u] at s
    obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp s
    rw [hl]
    exact ⟨l,rfl⟩
  · rw [H.last',H.head']
    exact H.joint x y (R_wd r)
  · have := H.alt x y (R_wd r)
    unfold h
    revert this
    cases d.hb.get x.val <;> cases d.hb.get y.val <;> simp <;> omega
  · exact H.two _ (ml i)
  · exact H.all u x y
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

omit [NeZero n] in
lemma p_two (u : ℕ) (x : Fin n) : d.p u x = 1 ∨ d.p u x = d.a+d.t*u := by
  unfold p; split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! Frequencies of the letter b. -/

/-- The mean share of the letter b in the rows of the phase i. -/
def Fr (n : ℕ) [NeZero n] (d : Dat) (u P i : ℕ) (f : ℝ) : Prop :=
  Mean (d.sg u) P (A n d) i (ib (d.p u) (d.a+d.t*u)) f

lemma Ok.fr (H : Ok n d P) (u i : ℕ) : ∃ f, Fr n d u P i f := (H.cyc u).mean_ex i _

/-! Classes. -/

variable {q : Cl} {cl : Tr ℕ} {r : ℕ}

omit [NeZero n] in
lemma qgo_eq {γ : Type v} (u : ℕ) (m : ℕ) : ∀ t (k : Tr ℕ → γ),
    qgo u q m t k = k ((qst u q)^[m] t) := by
  induction m with
  | zero => intro t k; rfl
  | succ m ih => intro t k; unfold qgo; rw [fM_eq,ih]; rfl

omit [NeZero n] in
lemma of_allN {p : ℕ → Bool} {m : ℕ} (h : allN p m = true) : ∀ i < m, p i = true := by
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    unfold allN at h
    cases e : p m with
    | false => rw [e] at h; exact absurd h (by simp)
    | true =>
      rw [e] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | rfl
      · exact ih h i q
      · exact e

lemma rm_sum (t : ℕ → ℕ) (c : ℕ) (l : List ℕ) : (rm c l).length ≤ l.length ∧
    (l.map t).sum = (l.length-(rm c l).length)*t c+((rm c l).map t).sum := by
  induction l with
  | nil => exact ⟨le_rfl,by simp [rm]⟩
  | cons x l ih =>
    obtain ⟨a,b⟩ := ih
    unfold rm
    cases e : Nat.beq x c with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true e
      refine ⟨a.trans (Nat.le_succ _),?_⟩
      rw [List.map_cons,List.sum_cons,b,List.length_cons,Bool.cond_true,Nat.succ_sub a,Nat.succ_eq_add_one]
      ring
    | false =>
      refine ⟨Nat.succ_le_succ a,?_⟩
      rw [List.map_cons,List.sum_cons,b,Bool.cond_false,List.length_cons,List.length_cons,
        Nat.succ_sub_succ,List.map_cons,List.sum_cons]
      ring

lemma cnt_sum (t : Tr ℕ) (e : List (ℕ × ℕ)) : ∀ l, cnt e l = true →
    qsum t e = (l.map t.get).sum := by
  induction e with
  | nil => intro l h; rw [List.isEmpty_iff.mp h]; rfl
  | cons a e ih =>
    intro l h
    unfold cnt at h
    rw [fL_eq] at h
    cases k : Nat.beq l.length (Nat.add a.2 (rm a.1 l).length) with
    | false => rw [k] at h; exact absurd h (by simp)
    | true =>
      rw [k] at h
      have k : l.length = a.2+(rm a.1 l).length := Nat.eq_of_beq_eq_true k
      show a.2*t.get a.1+qsum t e = _
      rw [ih _ h,(rm_sum t.get a.1 l).2,k,Nat.add_sub_cancel]

omit [NeZero n] in
/-- What the check of the classes says. -/
lemma okq_iff (H : okq n r d q cl = true) (x : Fin n) : cl.get x.val < r ∧
    ((d.D.get x.val).2.isEmpty = (q.get (cl.get x.val)).2.isEmpty) ∧
    cnt (q.get (cl.get x.val)).1 ((d.D.get x.val).1.map fun i => cl.get (i%n)) = true ∧
    cnt (q.get (cl.get x.val)).2 ((d.D.get x.val).2.map fun i => cl.get (i%n)) = true := by
  have a := of_allN H x.val x.isLt
  generalize d.D.get x.val = A at a ⊢
  generalize q.get (cl.get x.val) = Q at a ⊢
  simp only [Bool.cond_false_right,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at a
  exact a

lemma qst_eq (H : okq n r d q cl = true) {u : ℕ} {t : Tr ℕ} {g : Fin n → ℕ}
    (h : ∀ x : Fin n, t.get (cl.get x.val) = g x) (x : Fin n) :
    (qst u q t).get (cl.get x.val) = ((d.sg u x).map g).sum := by
  obtain ⟨-,-,a,b⟩ := okq_iff H x
  have k : ∀ l : List ℕ, ((l.map fun i => cl.get (i%n)).map t.get).sum =
      ((wd n l).map g).sum := by
    intro l
    unfold wd
    rw [List.map_map,List.map_map]
    congr 1
    exact List.map_congr_left fun y _ => h (Fin.ofNat n y)
  unfold qst
  rw [Tr.get_map]
  show qsum t _+u*qsum t _ = _
  rw [cnt_sum t _ _ a,cnt_sum t _ _ b,k,k]
  unfold sg
  rw [List.map_append,List.sum_append,sum_rep]
  rfl

theorem q_run (H : okq n r d q cl = true) (u : ℕ) {t : Tr ℕ} {g : Fin n → ℕ}
    (h : ∀ x : Fin n, t.get (cl.get x.val) = g x) (m : ℕ) :
    ∀ x : Fin n, ((qst u q)^[m] t).get (cl.get x.val) = ct n d u g m x := by
  induction m with
  | zero => intro x; rw [Function.iterate_zero_apply,h]; unfold ct; rw [W_zero]; simp
  | succ m ih =>
    intro x
    rw [Function.iterate_succ_apply',qst_eq H ih]
    unfold ct
    rw [W_succ,map_sum_flat]

/-- 1 for a symbol with the letter b. -/
def isb (d : Dat) (x : Fin n) : ℕ := if d.big x.val then 1 else 0

lemma q_one (H : okq n r d q cl = true) (u m : ℕ) (x : Fin n) :
    ((qst u q)^[m] (qone q)).get (cl.get x.val) = ct n d u (fun _ => 1) m x :=
  q_run H u (fun x => by unfold qone; rw [Tr.get_map]) m x

lemma q_bs (H : okq n r d q cl = true) (u m : ℕ) (x : Fin n) :
    ((qst u q)^[m] (qbs q)).get (cl.get x.val) = ct n d u (isb d) m x := by
  refine q_run H u (fun x => ?_) m x
  unfold qbs isb big
  rw [Tr.get_map,← (okq_iff H x).2.1]
  cases (d.D.get x.val).2.isEmpty <;> rfl

omit [NeZero n] in
lemma q_lt (H : okq n r d q cl = true) (x : Fin n) : cl.get x.val < r := (okq_iff H x).1

/-! Digits. -/

lemma ev_zero {B : ℕ} (b0 : 0 < B) (l : List ℕ) (h : ev B l = 0) : ev u l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold ev at h ⊢
    have h2 : B*ev B l = 0 := by omega
    rw [ih ((Nat.mul_eq_zero.mp h2).resolve_left b0.ne')]
    omega

lemma dg_zero (B f : ℕ) : ev u (dg f B 0) = 0 := by
  induction f with
  | zero => rfl
  | succ f ih =>
    show 0%B+u*ev u (dg f B (0/B)) = 0
    rw [Nat.zero_div,ih,Nat.zero_mod]; simp

lemma dg_ev {B : ℕ} (b0 : 0 < B) (l : List ℕ) (h : ∀ a ∈ l, a < B) :
    ∀ f, ev B l < B^f → ev u (dg f B (ev B l)) = ev u l := by
  induction l with
  | nil => intro f _; exact dg_zero B f
  | cons a l ih =>
    intro f hf
    have ha := h a List.mem_cons_self
    cases f with
    | zero => exact (ev_zero b0 _ (Nat.lt_one_iff.mp hf)).symm
    | succ f =>
      have m : ev B (a::l)%B = a := by
        show (a+B*ev B l)%B = a
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
      have v : ev B (a::l)/B = ev B l := by
        show (a+B*ev B l)/B = _
        rw [Nat.add_mul_div_left _ _ b0,Nat.div_eq_of_lt ha,Nat.zero_add]
      show ev B (a::l)%B+u*ev u (dg f B (ev B (a::l)/B)) = a+u*ev u l
      rw [m,v,ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
      rw [← v,Nat.div_lt_iff_lt_mul b0]
      rwa [pow_succ] at hf

lemma coef_le (l : List ℕ) : ∀ a ∈ l, a ≤ ev 1 l := by
  induction l with
  | nil => intro a h; exact absurd h List.not_mem_nil
  | cons c l ih =>
    intro a h
    unfold ev
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih a h; omega

/-- The digits of the count for u = B are the coefficients of a polynomial that gives it for all u. -/
lemma digits {g : Fin n → ℕ} (hg : ∀ x, g x ≤ 1) {f B P m : ℕ} (H : okq n m d q cl = true)
    (s : small m f B P q = true) (x : Fin n) (hp : ∃ l, ∀ u, ev u l = ct n d u g P x) (u : ℕ) :
    ev u (dg f B (ct n d B g P x)) = ct n d u g P x := by
  unfold small at s
  rw [qgo_eq,Bool.and_eq_true,qgo_eq,fN_eq] at s
  have s1 := of_allN s.1 _ (q_lt H x)
  have s2 := of_allN s.2 _ (q_lt H x)
  rw [Nat.blt_eq,q_one H] at s1 s2
  have le : ∀ u, ct n d u g P x ≤ ct n d u (fun _ => 1) P x := fun u => by
    unfold ct
    exact List.sum_le_sum fun y _ => hg y
  obtain ⟨l,hl⟩ := hp
  rw [← hl B,← hl u]
  refine dg_ev (by omega) l (fun a ha => ?_) f ?_
  · exact ((coef_le l a ha).trans ((hl 1).trans_le (le 1))).trans_lt s1
  · rw [hl]; exact (le B).trans_lt s2

lemma len_ct (u P : ℕ) (x : Fin n) : (W (d.sg u) P x).length = ct n d u (fun _ => 1) P x := by
  unfold ct; simp

lemma Z_ct (ab : d.a+d.t*u ≠ 1) (P : ℕ) (x : Fin n) :
    Z (d.p u) (d.a+d.t*u) (W (d.sg u) P x) = ct n d u (isb d) P x := by
  unfold Z ct isb p
  congr 1
  refine List.map_congr_left fun y _ => ?_
  cases d.big y.val <;> simp [ab.symm]

omit [NeZero n] in
lemma isb_le (x : Fin n) : isb d x ≤ 1 := by unfold isb; split <;> omega

lemma dig_one {f B P m : ℕ} (H : okq n m d q cl = true) (s : small m f B P q = true) (x : Fin n)
    (u : ℕ) : ev u (dg f B (((qst B q)^[P] (qone q)).get (cl.get x.val))) =
      ct n d u (fun _ => 1) P x := by
  rw [q_one H]
  exact digits (fun _ => le_rfl) H s x ⟨_,fun u => (ev_one d P x).trans (len_ct u P x)⟩ u

lemma dig_bs {f B P m : ℕ} (H : okq n m d q cl = true) (s : small m f B P q = true) (x : Fin n)
    (u : ℕ) : ev u (dg f B (((qst B q)^[P] (qbs q)).get (cl.get x.val))) = ct n d u (isb d) P x := by
  rw [q_bs H]
  exact digits isb_le H s x ⟨_,fun u => ev_run d (t := d.bs) (q := isb d) (fun x => by
    unfold bs isb big
    rw [Tr.get_map]
    cases (d.D.get x.val).2.isEmpty <;> simp [ev]) P x⟩ u

variable {cp : Tr ℕ} {i m f B : ℕ} {V V' : List ℕ} {g : ℝ}

omit [NeZero n] in
lemma both_eq (k : Tr ℕ → Tr ℕ → Bool) :
    both B P q k = k ((qst B q)^[P] (qone q)) ((qst B q)^[P] (qbs q)) := by
  unfold both; rw [qgo_eq,qgo_eq]

/-- The share of b in the phase i is less than V/V'. -/
theorem Ok.lo (H : Ok n d P) (K : okq n m d q cl = true) (s : small m f B P q = true)
    (hp : ∀ x : Fin n, cp.get (cl.get x.val) = d.ph.get x.val) (F : Fr n d u P i g)
    (c : lo m f B cp (i%d.c) V V' ((qst B q)^[P] (qone q)) ((qst B q)^[P] (qbs q)) = true) :
    g*ev u V' < ev u V := by
  have ab : d.a+d.t*u ≠ 1 := by have := H.a2; omega
  have C := H.cyc u
  have pos : ∀ x, (0:ℝ) < (W (d.sg u) P x).length := fun x => by exact_mod_cast C.W_ne P x
  obtain ⟨x,hx,mx⟩ := exists_max_image (A n d i)
    (fun x => (Z (d.p u) (d.a+d.t*u) (W (d.sg u) P x) : ℝ)/(W (d.sg u) P x).length) ⟨_,C.zA i⟩
  have a := C.mean_le F fun v hv => (div_le_iff₀ (pos v)).mp (mx v hv)
  rw [le_div_iff₀ (pos x)] at a
  have b := ev_plt (u := u) _ _ (by
    have := of_allN c _ (q_lt K x)
    rwa [Nat.beq_eq.mpr ((hp x).trans (mem_filter.mp hx).2),Bool.cond_true] at this)
  rw [ev_pm,ev_pm,dig_one K s,dig_bs K s,← len_ct,← Z_ct ab] at b
  have b' : (Z (d.p u) (d.a+d.t*u) (W (d.sg u) P x) : ℝ)*ev u V' <
      ev u V*(W (d.sg u) P x).length := by exact_mod_cast b
  have z := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (ev u V'))
  refine lt_of_mul_lt_mul_right ?_ (pos x).le
  calc _ = g*(W (d.sg u) P x).length*ev u V' := by ring
    _ < _ := z.trans_lt b'

/-- The share of b in the phase i is greater than V/V'. -/
theorem Ok.up (H : Ok n d P) (K : okq n m d q cl = true) (s : small m f B P q = true)
    (hp : ∀ x : Fin n, cp.get (cl.get x.val) = d.ph.get x.val) (F : Fr n d u P i g)
    (c : up m f B cp (i%d.c) V V' ((qst B q)^[P] (qone q)) ((qst B q)^[P] (qbs q)) = true) :
    ev u V < g*ev u V' := by
  have ab : d.a+d.t*u ≠ 1 := by have := H.a2; omega
  have C := H.cyc u
  have pos : ∀ x, (0:ℝ) < (W (d.sg u) P x).length := fun x => by exact_mod_cast C.W_ne P x
  obtain ⟨x,hx,mx⟩ := exists_min_image (A n d i)
    (fun x => (Z (d.p u) (d.a+d.t*u) (W (d.sg u) P x) : ℝ)/(W (d.sg u) P x).length) ⟨_,C.zA i⟩
  have a := C.le_mean F fun v hv => (le_div_iff₀ (pos v)).mp (mx v hv)
  rw [div_le_iff₀ (pos x)] at a
  have b := ev_plt (u := u) _ _ (by
    have := of_allN c _ (q_lt K x)
    rwa [Nat.beq_eq.mpr ((hp x).trans (mem_filter.mp hx).2),Bool.cond_true] at this)
  rw [ev_pm,ev_pm,dig_one K s,dig_bs K s,← len_ct,← Z_ct ab] at b
  have b' : (ev u V : ℝ)*(W (d.sg u) P x).length <
      Z (d.p u) (d.a+d.t*u) (W (d.sg u) P x)*ev u V' := by exact_mod_cast b
  have z := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (ev u V'))
  refine lt_of_mul_lt_mul_right ?_ (pos x).le
  calc _ < _ := b'.trans_le z
    _ = _ := by ring

omit [NeZero n] in
lemma lt_of_sep {f g : ℝ} (a : f*ev u V' < ev u V) (b : ev u V < g*ev u V') : f < g :=
  lt_of_mul_lt_mul_right (a.trans b) (Nat.cast_nonneg _)

#print axioms Ok.cyc
#print axioms Ok.lo
#print axioms Ok.up
end Dat
end Kol.Cy
