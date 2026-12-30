import AerTwo
import AerFin
import XbRuns

/-! One-sided rows (`results/measures/almost-every-row`, Section 3). A row is a one-sided sequence in
which every beginning occurs again and again. Its words are the words of a subshift `Os y`, and an
expansion of a row corresponds to an inverse image under `T`. -/
namespace Kol.Aer
open Kol.TT Kol.TZ Kol.DZ List
open Kol.OM (Lg Fr Fx Ret dv Directed wd_mem_Lg)

variable {x y : ℕ → Bool} {l : Bool × Bool → Bool} {u v w : List Bool} {c e : Bool}

/-- `w` occurs in `y`. -/
def Oy (y : ℕ → Bool) (w : List Bool) : Prop := ∃ i, sg y i w.length = w

/-- Every beginning occurs again and again. -/
def Row (y : ℕ → Bool) : Prop := ∀ K N, ∃ i ≥ N, Rt K y i

/-- All words are smooth. -/
def Smy (y : ℕ → Bool) : Prop := ∀ n, DB.Smooth (pr n y)

/-- `l` has a marker: some beginning of `y` has only returns on which `l` vanishes. -/
def Lk (l : Bool × Bool → Bool) (y : ℕ → Bool) : Prop :=
  ∃ K, ∀ i, Rt K y i → l (dv (pr i y)) = false

lemma len_pr (n : ℕ) (y : ℕ → Bool) : (pr n y).length = n := by simp [pr, DZ.Ray.pre]
lemma len_sg (y : ℕ → Bool) (i n : ℕ) : (sg y i n).length = n := by rw [sg, len_pr]
lemma get_pr {n k : ℕ} (h : k < (pr n y).length) : (pr n y)[k] = y k := by simp [pr, DZ.Ray.pre]

lemma sg_add (y : ℕ → Bool) (i a b : ℕ) : sg y i (a + b) = sg y i a ++ sg y (i + a) b := by
  rw [sg, pr_add]; congr 1; simp only [sg, add_assoc]

lemma sg_ext {x y : ℕ → Bool} {i j n : ℕ} : sg x i n = sg y j n ↔ ∀ k < n, x (i + k) = y (j + k) := by
  simp [pr, sg, DZ.Ray.pre, funext_iff, Fin.forall_iff]

lemma pr_infix (y : ℕ → Bool) {i n m : ℕ} (h : i + n ≤ m) : sg y i n <:+: pr m y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc, pr_add, sg_add]; exact ⟨pr i y, _, by rw [append_assoc]⟩

lemma pr_prefix (y : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : pr n y <+: pr m y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pr_add]; exact prefix_append _ _

lemma oy_iff : Oy y w ↔ ∃ n, w <:+: pr n y := by
  constructor
  · rintro ⟨i, h⟩; exact ⟨i + w.length, by rw [← h, len_sg]; exact pr_infix y le_rfl⟩
  · rintro ⟨n, s, t, h⟩
    refine ⟨s.length, ?_⟩
    have hn : n = s.length + (w.length + t.length) := by
      have := congrArg length h
      rw [len_pr, length_append, length_append] at this; omega
    rw [hn, pr_add, sg_add, append_assoc] at h
    have := (append_inj h (by rw [len_pr])).2
    exact ((append_inj this (by rw [len_sg])).1).symm

lemma Oy.infix (h : Oy y w) (hu : u <:+: w) : Oy y u := by
  obtain ⟨n, h⟩ := oy_iff.1 h; exact oy_iff.2 ⟨n, hu.trans h⟩

lemma oy_pr (n : ℕ) (y : ℕ → Bool) : Oy y (pr n y) := oy_iff.2 ⟨n, infix_rfl⟩

/-- Every word of a row occurs beyond every site. -/
lemma Row.late (h : Row y) (hw : Oy y w) (N : ℕ) : ∃ i ≥ N, sg y i w.length = w := by
  obtain ⟨i, hi⟩ := hw
  obtain ⟨j, hj, r⟩ := h (i + w.length) N
  refine ⟨j + i, by omega, ?_⟩
  nth_rw 2 [← hi]
  rw [sg_ext]
  intro k hk
  rw [add_assoc]; exact r _ (by omega)

/-! ### The subshift of a row -/

/-- The two-sided sequences all of whose words occur in `y`. -/
def Os (y : ℕ → Bool) : Set (ℤ → Bool) := {z | ∀ (a : ℤ) (n : ℕ), Oy y (wd z a n)}

lemma exists_point (h : Row y) : ∃ z ∈ Os y, ∀ n, ∃ a, wd z a n = pr n y := by
  choose r h1 h2 using fun K => h K 1
  obtain ⟨s, s1⟩ : ∃ s : ℕ → ℕ, ∀ n, s (n + 1) = s n + r (s n + n + 1) :=
    ⟨fun n => Nat.rec 0 (fun n c => c + r (c + n + 1)) n, fun _ => rfl⟩
  have ge (n) : n ≤ s n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := h1 (s n + n + 1); rw [s1]; omega
  have st (n) : ∀ m ≥ n, s n ≤ s m ∧ ∀ k ≤ s n + n, y (s m - s n + k) = y k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨le_rfl, fun k _ => by rw [Nat.sub_self, zero_add]⟩
    | succ m hm ih =>
      refine ⟨by rw [s1]; omega, fun k hk => ?_⟩
      rw [← ih.2 k hk, s1, show s m + r (s m + m + 1) - s n + k = r (s m + m + 1) + (s m - s n + k) by
        have := ih.1; omega]
      exact h2 _ _ (by have := ih.1; omega)
  let z : ℤ → Bool := fun k => y ((s k.natAbs : ℤ) + k).toNat
  have hz (n : ℕ) (k : ℤ) (a : -(s n : ℤ) ≤ k) (b : k ≤ n) : z k = y ((s n : ℤ) + k).toNat := by
    have g := ge k.natAbs
    rcases le_total n k.natAbs with t | t
    · have := st n _ t
      rw [← this.2 _ (show ((s n : ℤ) + k).toNat ≤ s n + n by omega)]
      change y _ = _
      congr 1; have := this.1; omega
    · have := st k.natAbs _ t
      change y _ = _
      rw [← this.2 _ (show ((s k.natAbs : ℤ) + k).toNat ≤ s k.natAbs + k.natAbs by omega)]
      congr 1; have := this.1; omega
  have hw (n : ℕ) (a : ℤ) (m : ℕ) (h : -(s n : ℤ) ≤ a) (h' : a + m ≤ n + 1) :
      wd z a m = sg y ((s n : ℤ) + a).toNat m := by
    simp only [wd, sg, pr, DZ.Ray.pre]
    congr 1; funext i
    have := i.2
    rw [hz n _ (by omega) (by omega)]; congr 1; omega
  refine ⟨z, fun a n => ?_, fun n => ?_⟩
  · have := ge (a.natAbs + n)
    rw [hw (a.natAbs + n) a n (by omega) (by omega)]
    exact ⟨_, by rw [len_sg]⟩
  · refine ⟨-(s n : ℤ), ?_⟩
    have := ge n
    rw [hw n _ n le_rfl (by omega), show ((s n : ℤ) + -(s n : ℤ)).toNat = 0 by omega]
    simp [sg]

lemma mem_Lg_Os (h : Row y) : w ∈ Lg (Os y) ↔ Oy y w := by
  constructor
  · rintro ⟨z, hz, a, e⟩; rw [← e]; exact hz _ _
  · intro hw
    obtain ⟨n, hn⟩ := oy_iff.1 hw
    obtain ⟨z, hz, H⟩ := exists_point h
    obtain ⟨a, e⟩ := H n
    exact DZ.Lg_infix hn ⟨z, hz, a, by rw [len_pr, e]⟩

/-- The subshift of a smooth row. -/
lemma isSub_Os (h : Row y) (hs : Smy y) : IsSub BX (Os y) where
  ne := let ⟨z, hz, _⟩ := exists_point h; ⟨z, hz⟩
  closed := by
    have : Os y = ⋂ (a : ℤ) (n : ℕ), {z | Oy y (wd z a n)} := by ext z; simp [Os]
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun n => (OM.isClosed_wd a n (Oy y)).1
  inv := fun z => by
    constructor
    · intro hz a n
      have := hz (a - 1) n
      rwa [wd_zsh, sub_add_cancel] at this
    · intro hz a n; rw [wd_zsh]; exact hz _ _
  sub := fun z hz a n => by
    obtain ⟨m, hm⟩ := oy_iff.1 (hz a n)
    exact DB.smooth_infix hm (hs m)

/-- The subshift of a smooth row, as a point of the space of subshifts. -/
def So (h : Row y) (hs : Smy y) : Sh BX := ⟨Os y, isSub_Os h hs⟩

lemma directed_So (h : Row y) (hs : Smy y) : Directed (So h hs).1 := by
  intro u hu v hv
  obtain ⟨n, a⟩ := oy_iff.1 ((mem_Lg_Os h).1 hu)
  obtain ⟨m, b⟩ := oy_iff.1 ((mem_Lg_Os h).1 hv)
  exact ⟨pr (n + m) y, (mem_Lg_Os h).2 (oy_pr _ _), a.trans (pr_prefix y (by omega)).isInfix,
    b.trans (pr_prefix y (by omega)).isInfix⟩

lemma xr_can (r s : Bool × Bool) : xr r (xr r s) = s := by
  obtain ⟨a, b⟩ := r
  obtain ⟨c, d⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma xr_comm (r s : Bool × Bool) : xr r s = xr s r := by
  simp only [xr, Bool.xor_comm]

/-- The label difference of two copies of a beginning. -/
lemma dv_sg (y : ℕ → Bool) (i n : ℕ) : dv (sg y i n) = xr (dv (pr i y)) (dv (pr (i + n) y)) := by
  rw [pr_add, dv_app, xr_can]

lemma hasM_iff (h : Row y) (hl : Lin l) : HasM l (Os y) ↔ Lk l y := by
  constructor
  · rintro ⟨v, hv, H⟩
    obtain ⟨p, hp⟩ := (mem_Lg_Os h).1 hv
    refine ⟨p + v.length, fun i hi => ?_⟩
    have a : sg y i p = pr p y := sg_eq.2 (hi.mono (by omega))
    have b : sg y (p + i) v.length = v := by
      nth_rw 2 [← hp]
      rw [sg_ext]; intro k hk
      rw [add_comm p i, add_assoc]; exact hi _ (by omega)
    have d : dv (sg y p i) = dv (pr i y) := by
      rw [dv_sg, add_comm p i, pr_add, dv_app, a, xr_comm (dv (pr i y)), xr_can]
    rw [← d]
    apply H
    obtain ⟨z, hz, q, e⟩ := (mem_Lg_Os (w := sg y p (i + v.length)) h).2 ⟨p, by rw [len_sg]⟩
    rw [len_sg, wd_add, sg_add, b] at e
    obtain ⟨e1, e2⟩ := append_inj e (by simp [len_sg])
    refine ⟨z, hz, q, i, ?_, e2, by rw [e1]⟩
    have f : wd z q (i + v.length) = sg y p (i + v.length) := by rw [wd_add, sg_add, b, e1, e2]
    rw [add_comm i, wd_add, sg_add, hp] at f
    exact (append_inj f (by simp)).1
  · rintro ⟨K, H⟩
    refine ⟨pr K y, (mem_Lg_Os h).2 (oy_pr _ _), ?_⟩
    rintro _ ⟨z, hz, a, n, h1, h2, rfl⟩
    rw [len_pr] at h1 h2
    obtain ⟨q, hq⟩ := hz a (n + K)
    rw [length_wd, wd_add, sg_add, h2] at hq
    obtain ⟨e1, e2⟩ := append_inj hq (by simp [len_sg])
    have f : sg y q (n + K) = wd z a (n + K) := by rw [wd_add, sg_add, h2, e1, e2]
    rw [add_comm n, wd_add, sg_add, h1] at f
    have g := (append_inj f (by simp [len_sg])).1
    rw [← e1, dv_sg, hl.add, H _ (sg_eq.1 g), H _ (sg_eq.1 e2)]; rfl

/-! ### Expansions -/

/-- The expansion of a one-sided sequence, with first letter `c`. -/
def Ex (c : Bool) (y : ℕ → Bool) (n : ℕ) : Bool := (E c (pr (n + 1) y)).getD n false

lemma le_length_E (c : Bool) (v : List Bool) : v.length ≤ (E c v).length := by
  induction v generalizing c with
  | nil => exact Nat.zero_le _
  | cons b v ih =>
    rw [show b :: v = [b] ++ v from rfl, E_append, length_append, length_append]
    exact Nat.add_le_add (by cases b <;> decide +revert) (by exact ih _)

lemma pr_of_prefix {N : ℕ} (h : ∀ k (hk : k < w.length), w[k] = x k) (hN : N = w.length) :
    pr N x = w := by
  subst hN
  exact List.ext_getElem (len_pr _ _) fun k a b => by rw [get_pr, h]

/-- The beginnings of the expansion are the expansions of the beginnings. -/
lemma pr_Ex (c : Bool) (y : ℕ → Bool) (i : ℕ) :
    pr (E c (pr i y)).length (Ex c y) = E c (pr i y) := by
  refine pr_of_prefix (fun k hk => ?_) rfl
  have lt : k < (E c (pr (k + 1) y)).length :=
    lt_of_lt_of_le (show k < (pr (k + 1) y).length by rw [len_pr]; omega) (le_length_E c _)
  rw [Ex, List.getD_eq_getElem _ _ lt]
  have a := (E_prefix (pr_prefix y (show i ≤ i + k + 1 by omega)) c).getElem hk
  have b := (E_prefix (pr_prefix y (show k + 1 ≤ i + k + 1 by omega)) c).getElem lt
  rw [a, b]

lemma oy_Ex : Oy (Ex c y) w ↔ ∃ n, w <:+: E c (pr n y) := by
  rw [oy_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, h.trans ?_⟩
    rw [← pr_Ex]
    exact (pr_prefix _ ((len_pr n y).ge.trans (le_length_E c _))).isInfix
  · rintro ⟨n, h⟩; exact ⟨_, by rw [pr_Ex]; exact h⟩

lemma Fr_as_E (c : Bool) (v : List Bool) : Fr c v = E (!c) (false :: v ++ [false]) := by
  rw [E_append]
  change (!c) :: (E c v ++ [c ^^ v.length.bodd]) = ((!c) :: E (!!c) v) ++ [(!c) ^^ (v.length + 1).bodd]
  rw [Nat.bodd_succ, Bool.not_not]; simp

lemma inn_Fr (c : Bool) (v : List Bool) : Xb.inn (Fr c v) = v := by
  rw [Fr_as_E, Xb.inn_E]; simp

/-- The words of `y` are the words whose framed expansions occur in an expansion of `y`. -/
lemma oy_up (h : Row y) : (∃ e, Oy (Ex c y) (Fr e v)) ↔ Oy y v := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨n, hn⟩ := oy_Ex.1 he
    have := Xb.inn_up hn
    rw [inn_Fr] at this
    exact oy_iff.2 ⟨n, this⟩
  · intro hv
    obtain ⟨i, hi, e⟩ := h.late hv 1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    refine ⟨c ^^ (j + 1).bodd, oy_Ex.2 ⟨j + 1 + v.length + 1, ?_⟩⟩
    have a : pr (j + 1 + v.length + 1) y = pr j y ++ ([y j] ++ (v ++ [y (j + 1 + v.length)])) := by
      rw [pr_add _ _ 1, pr_add, e, pr_add _ j 1]; simp [sg, pr, DZ.Ray.pre]
    rw [a, E_append, E_append, E_append, len_pr]
    have b (d t : Bool) : ∃ s, E d [t] = s ++ [d] ∧ ∃ s, E d [t] = d :: s := by
      cases t
      · exact ⟨[], rfl, [], rfl⟩
      · exact ⟨[d], rfl, [d], rfl⟩
    obtain ⟨s, hs, -⟩ := b (c ^^ j.bodd) (y j)
    obtain ⟨-, -, t, ht⟩ := b (c ^^ j.bodd ^^ [y j].length.bodd ^^ v.length.bodd) (y (j + 1 + v.length))
    rw [hs, ht]
    refine ⟨E c (pr j y) ++ s, t, ?_⟩
    have q : (c ^^ j.bodd ^^ [y j].length.bodd) = (c ^^ (j + 1).bodd) := by
      rw [length_singleton, show Nat.bodd 1 = true from rfl, Nat.bodd_succ]
      cases c <;> cases j.bodd <;> rfl
    rw [q, Fr, Fx]
    have q' : (!(c ^^ (j + 1).bodd)) = (c ^^ j.bodd) := by
      rw [Nat.bodd_succ]; cases c <;> cases j.bodd <;> rfl
    rw [q']; simp [append_assoc]

/-- **An expansion of a row lies over the row.** -/
theorem T_So (h : Row y) (hs : Smy y) (h' : Row (Ex c y)) (hs' : Smy (Ex c y)) :
    T (So h' hs') = So h hs := by
  have key (v) : v ∈ Lg (T (So h' hs')).1 ↔ v ∈ Lg (So h hs).1 := by
    rw [DZ.mem_Lg_T, show v ∈ Lg (So h hs).1 ↔ _ from mem_Lg_Os h, ← oy_up (c := c) h]
    exact exists_congr fun e => mem_Lg_Os h'
  exact Subtype.ext (subset_antisymm (le_of_lang fun v => (key v).1) (le_of_lang fun v => (key v).2))

/-- An expansion of a row is a row (note, Section 3, needs a label argument); here only the
beginnings of the expansion that end with a run are compared. -/
lemma Rt.down {K i : ℕ} (h : Rt K y i) (hi : i.bodd = false) :
    Rt (E c (pr K y)).length (Ex c y) (E c (pr i y)).length := by
  rw [← sg_eq, pr_Ex]
  have := pr_Ex c y (i + K)
  rw [pr_add, sg_eq.2 h, E_append, len_pr, hi, Bool.xor_false, length_append, pr_add, pr_Ex] at this
  exact append_cancel_left this

end Kol.Aer
