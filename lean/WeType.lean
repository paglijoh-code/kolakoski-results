import WeMor
import TrType

/-! entropy/window-entropy, §4.2: weights on the types of the pieces. The letters of a column are given one
after the other; at each height the letter that gives the bias the sign of σ is the expected one. -/
namespace Kol.We
open Finset Kol.Tr Kol.Hist
variable {v w : ℕ × ℕ} {h i D : ℕ} {σ : ℝ}

/-- Weights along a binary tree: if two different next letters have factors with sum at most 1, the products
over different sequences of letters have sum at most 1. -/
theorem prefix_sum {X : Type*} (c : X → ℕ → Bool) (f : ℕ → X → ℝ) (p : X → Prop)
    (f0 : ∀ i x, 0 ≤ f i x) (f1 : ∀ i x, f i x ≤ 1)
    (cong : ∀ i x y, p x → p y → (∀ j ≤ i, c x j = c y j) → f i x = f i y)
    (two : ∀ i x y, p x → p y → (∀ j < i, c x j = c y j) → c x i ≠ c y i → f i x+f i y ≤ 1)
    (h : ℕ) : ∀ (i : ℕ) (S : Finset X), (∀ x ∈ S, p x) → (∀ x ∈ S, ∀ y ∈ S, ∀ j < i, c x j = c y j) →
      (∀ x ∈ S, ∀ y ∈ S, (∀ j < i+h, c x j = c y j) → x = y) → ∑ x ∈ S, ∏ r ∈ range h, f (i+r) x ≤ 1 := by
  induction h with
  | zero =>
    intro i S _ ag inj
    simp only [range_zero,prod_empty,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_one.2 fun x hx y hy => inj x hx y hy (ag x hx y hy)
  | succ h ih =>
    intro i S hp ag inj
    have e (x : X) : ∏ r ∈ range (h+1), f (i+r) x = f i x*∏ r ∈ range h, f (i+1+r) x := by
      rw [prod_range_succ',mul_comm]
      congr 1
      exact prod_congr rfl fun r _ => by rw [show i+(r+1) = i+1+r by omega]
    have part (b : Bool) : ∀ x₀ ∈ S.filter fun x => c x i = b,
        ∑ x ∈ S with c x i = b, ∏ r ∈ range (h+1), f (i+r) x ≤ f i x₀ := by
      intro x₀ h₀
      obtain ⟨m₀,c₀⟩ := mem_filter.1 h₀
      have ag' : ∀ x ∈ S.filter (fun x => c x i = b), ∀ y ∈ S.filter (fun x => c x i = b),
          ∀ j < i+1, c x j = c y j := fun x hx y hy j hj => by
        obtain ⟨a1,a2⟩ := mem_filter.1 hx
        obtain ⟨b1,b2⟩ := mem_filter.1 hy
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
        · exact ag x a1 y b1 j l
        · rw [a2,b2]
      have := ih (i+1) (S.filter fun x => c x i = b) (fun x hx => hp x (mem_filter.1 hx).1) ag'
        fun x hx y hy q => inj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 fun j hj => q j (by omega)
      calc _ = ∑ x ∈ S with c x i = b, f i x₀*∏ r ∈ range h, f (i+1+r) x := by
            refine sum_congr rfl fun x hx => ?_
            rw [e,cong i x x₀ (hp x (mem_filter.1 hx).1) (hp _ m₀) fun j hj =>
              ag' x hx x₀ h₀ j (by omega)]
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (f0 _ _) this
    rw [← sum_filter_add_sum_filter_not S fun x => c x i = true]
    simp only [Bool.not_eq_true]
    rcases (S.filter fun x => c x i = true).eq_empty_or_nonempty with e1 | ⟨x,hx⟩
    · rw [e1,sum_empty,zero_add]
      rcases (S.filter fun x => c x i = false).eq_empty_or_nonempty with e2 | ⟨y,hy⟩
      · rw [e2,sum_empty]; exact zero_le_one
      · exact (part false y hy).trans (f1 _ _)
    · rcases (S.filter fun x => c x i = false).eq_empty_or_nonempty with e2 | ⟨y,hy⟩
      · rw [e2,sum_empty,add_zero]; exact (part true x hx).trans (f1 _ _)
      · obtain ⟨a1,a2⟩ := mem_filter.1 hx
        obtain ⟨b1,b2⟩ := mem_filter.1 hy
        exact (add_le_add (part true x hx) (part false y hy)).trans
          (two i x y (hp x a1) (hp y b1) (ag x a1 y b1 ·) (by rw [a2,b2]; decide))

/-- The h-type: the word of a piece and the first h letters of its column. -/
def ht (h : ℕ) (v : ℕ × ℕ) : List Bool × (Fin h → Bool) := (seg v.1 v.2,fun i => Col v.1 i)

lemma ht_word (e : ht h v = ht h w) : seg v.1 v.2 = seg w.1 w.2 := congrArg Prod.fst e
lemma ht_col (e : ht h v = ht h w) (i : ℕ) (hi : i < h) : Col v.1 i = Col w.1 i :=
  congrFun (congrArg Prod.snd e) ⟨i,hi⟩

/-- The h-type determines the h-th image. -/
lemma pre_img (hv : Pc v) (hw : Pc w) (e1 : seg v.1 v.2 = seg w.1 w.2)
    (c : ∀ i < h, Col v.1 i = Col w.1 i) :
    seg (P^[h] v.1) (P^[h] v.2) = seg (P^[h] w.1) (P^[h] w.2) ∧ F h v = F h w := by
  have l : v.2-v.1 = w.2-w.1 := by simpa only [length_seg] using congrArg List.length e1
  have v2 : v.2 = v.1+(v.2-v.1) := by have := hv.lt; omega
  have w2 : w.2 = w.1+(v.2-v.1) := by have := hw.lt; omega
  rw [v2,w2] at e1
  obtain ⟨m,m1,m2,g⟩ := images e1 h c
  rw [← v2] at m1; rw [← w2] at m2
  unfold F Tr.D L
  rw [m1,m2,dd_seg (by omega),dd_seg (by omega),g]
  refine ⟨rfl,?_⟩
  push_cast
  rw [add_sub_cancel_left,add_sub_cancel_left]

/-- The factor of the letter i of the column: 1/2 below D; then 1−ε if the bias at the height i+1 has the
sign of σ, and ε if not, with ε = e^{−V}/(1+e^{−V}). -/
noncomputable def fac (σ : ℝ) (D : ℕ) (V : ℕ → ℝ) (i : ℕ) (v : ℕ × ℕ) : ℝ :=
  if i < D then 1/2 else if 0 < σ*F (i+1) v then 1/(1+Real.exp (-V i))
    else Real.exp (-V i)/(1+Real.exp (-V i))

variable {V : ℕ → ℝ}

lemma fac_pos (i : ℕ) (v : ℕ × ℕ) : 0 < fac σ D V i v := by
  have := Real.exp_pos (-V i)
  unfold fac; split_ifs <;> positivity

lemma fac_one (i : ℕ) (v : ℕ × ℕ) : fac σ D V i v ≤ 1 := by
  have := Real.exp_pos (-V i)
  unfold fac; split_ifs
  · norm_num
  · rw [div_le_one (by positivity)]; linarith
  · rw [div_le_one (by positivity)]; linarith

lemma fac_log (i : ℕ) (v : ℕ × ℕ) : -Real.log (fac σ D V i v) ≤ if i < D then Real.log 2 else
    (if 0 < σ*F (i+1) v then 0 else V i)+Real.exp (-V i) := by
  have p := Real.exp_pos (-V i)
  have l : Real.log (1+Real.exp (-V i)) ≤ Real.exp (-V i) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-V i) by positivity)
    linarith
  unfold fac; split_ifs
  · rw [one_div,Real.log_inv,neg_neg]
  · rw [one_div,Real.log_inv,neg_neg,zero_add]; exact l
  · rw [Real.log_div p.ne' (by positivity),Real.log_exp]; linarith

lemma fac_two (V0 : ∀ i, 0 ≤ V i) (hv : Pc v) (hw : Pc w) (e : seg v.1 v.2 = seg w.1 w.2)
    (c : ∀ j < i, Col v.1 j = Col w.1 j) (ne : Col v.1 i ≠ Col w.1 i) :
    fac σ D V i v+fac σ D V i w ≤ 1 := by
  have o := opposite hv hw e c ne
  have p := L_pos hv (i+1)
  have q := L_pos hw (i+1)
  have x := Real.exp_pos (-V i)
  have y : Real.exp (-V i) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [V0 i])
  have no : ¬ (0 < σ*F (i+1) v ∧ 0 < σ*F (i+1) w) := fun ⟨a,b⟩ => by
    rw [F,mul_div_assoc',lt_div_iff₀ (by linarith),zero_mul] at a b
    rw [o] at a
    linarith
  unfold fac
  split_ifs with h1 h2 h3 h3
  · norm_num
  · exact (no ⟨h2,h3⟩).elim
  all_goals rw [← add_div]; exact (div_le_one (by positivity)).2 (by linarith)

/-- The product of the factors of the first h letters. -/
noncomputable def pw (σ : ℝ) (D : ℕ) (V : ℕ → ℝ) (h : ℕ) (v : ℕ × ℕ) : ℝ := ∏ i ∈ range h, fac σ D V i v

lemma pw_congr (hv : Pc v) (hw : Pc w) (e : ht h v = ht h w) : pw σ D V h v = pw σ D V h w := by
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  unfold fac
  rw [(pre_img hv hw (ht_word e) fun j hj => ht_col e j (by omega)).2]

/-- A piece with a given h-type. -/
noncomputable def rep (h : ℕ) (t : List Bool × (Fin h → Bool)) : ℕ × ℕ := by
  classical exact if e : ∃ v, Pc v ∧ ht h v = t then e.choose else root

lemma rep_spec {t : List Bool × (Fin h → Bool)} (e : ∃ v, Pc v ∧ ht h v = t) :
    Pc (rep h t) ∧ ht h (rep h t) = t := by
  unfold rep; rw [dite_eq_left e]; exact e.choose_spec

/-- The weight of an h-type. -/
noncomputable def qw (σ : ℝ) (D : ℕ) (V : ℕ → ℝ) (h : ℕ) (t : List Bool × (Fin h → Bool)) : ℝ := by
  classical exact if ∃ v, Pc v ∧ ht h v = t then 1/4*pw σ D V h (rep h t) else 0

lemma qw_ht (hv : Pc v) : qw σ D V h (ht h v) = 1/4*pw σ D V h v := by
  have e : ∃ w, Pc w ∧ ht h w = ht h v := ⟨v,hv,rfl⟩
  obtain ⟨a,b⟩ := rep_spec e
  unfold qw; rw [ite_eq_left e,pw_congr a hv b]

theorem qw_sub (V0 : ∀ i, 0 ≤ V i) : Sub (qw σ D V h) := by
  classical
  have pp (v : ℕ × ℕ) : 0 ≤ pw σ D V h v := prod_nonneg fun i _ => (fac_pos i v).le
  refine ⟨fun t => ?_,fun S => ?_⟩
  · unfold qw; split_ifs
    · linarith [pp (rep h t)]
    · rfl
  · let ex : List Bool × (Fin h → Bool) → Prop := fun t => ∃ v, Pc v ∧ ht h v = t
    have one (u : List Bool) : ∑ t ∈ (S.filter ex) with t.1 = u, pw σ D V h (rep h t) ≤ 1 := by
      have := prefix_sum (X := List Bool × (Fin h → Bool)) (fun t => Col (rep h t).1)
        (fun i t => fac σ D V i (rep h t)) (fun t => Pc (rep h t) ∧ ht h (rep h t) = t ∧ t.1 = u)
        (fun i t => (fac_pos i _).le) (fun i t => fac_one i _)
        (fun i x y hx hy c => by
          have e : seg (rep h x).1 (rep h x).2 = seg (rep h y).1 (rep h y).2 := by
            have a := congrArg Prod.fst hx.2.1
            have b := congrArg Prod.fst hy.2.1
            exact a.trans (hx.2.2.trans (hy.2.2.symm.trans b.symm))
          unfold fac
          rw [(pre_img hx.1 hy.1 e fun j hj => c j (by omega)).2])
        (fun i x y hx hy c ne => by
          have e : seg (rep h x).1 (rep h x).2 = seg (rep h y).1 (rep h y).2 := by
            have a := congrArg Prod.fst hx.2.1
            have b := congrArg Prod.fst hy.2.1
            exact a.trans (hx.2.2.trans (hy.2.2.symm.trans b.symm))
          exact fac_two V0 hx.1 hy.1 e c ne) h 0 ((S.filter ex).filter fun t => t.1 = u)
        (fun t m => by
          obtain ⟨a,b⟩ := mem_filter.1 m
          obtain ⟨c,d⟩ := rep_spec (mem_filter.1 a).2
          exact ⟨c,d,b⟩)
        (fun _ _ _ _ j hj => (Nat.not_lt_zero j hj).elim)
        (fun x hx y hy c => by
          obtain ⟨a,b⟩ := mem_filter.1 hx
          obtain ⟨a',b'⟩ := mem_filter.1 hy
          obtain ⟨_,d⟩ := rep_spec (mem_filter.1 a).2
          obtain ⟨_,d'⟩ := rep_spec (mem_filter.1 a').2
          rw [← d,← d']
          refine Prod.ext ?_ (funext fun i => c i (by have := i.2; omega))
          have r : (ht h (rep h x)).1 = (ht h (rep h y)).1 := by rw [d,d',b,b']
          exact r)
      simpa only [Nat.zero_add,pw] using this
    have e : ∑ t ∈ S, qw σ D V h t = 1/4*∑ t ∈ S.filter ex, pw σ D V h (rep h t) := by
      rw [mul_sum,sum_filter]
      exact sum_congr rfl fun t _ => rfl
    have g : ∑ t ∈ S.filter ex, pw σ D V h (rep h t) =
        ∑ u ∈ words, ∑ t ∈ (S.filter ex) with t.1 = u, pw σ D V h (rep h t) := by
      refine (sum_fiberwise_of_maps_to (g := fun t : List Bool × (Fin h → Bool) => t.1)
        (f := fun t => pw σ D V h (rep h t)) fun t m => ?_).symm
      obtain ⟨_,v,hv,rfl⟩ := mem_filter.1 m
      exact word_mem hv
    have b : ∑ u ∈ words, ∑ t ∈ (S.filter ex) with t.1 = u, pw σ D V h (rep h t) ≤ 4 := by
      refine (sum_le_sum fun u _ => one u).trans ?_
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (by decide : words.card ≤ 4)
    rw [e,g]; linarith

lemma qw_log (hv : Pc v) : -Real.log (qw σ D V h (ht h v)) ≤ Real.log 4+D*Real.log 2+
    ∑ i ∈ Ico D h, ((if 0 < σ*F (i+1) v then 0 else V i)+Real.exp (-V i)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pp : 0 < pw σ D V h v := prod_pos fun i _ => fac_pos i v
  rw [qw_ht hv,Real.log_mul (by norm_num) pp.ne',one_div,Real.log_inv,pw,
    Real.log_prod fun i _ => (fac_pos i v).ne']
  have : ∑ i ∈ range h, -Real.log (fac σ D V i v) ≤ D*Real.log 2+
      ∑ i ∈ Ico D h, ((if 0 < σ*F (i+1) v then 0 else V i)+Real.exp (-V i)) := by
    refine (sum_le_sum fun i _ => fac_log i v).trans ?_
    rw [sum_ite]
    refine add_le_add ?_ (le_of_eq (sum_congr ?_ fun _ _ => rfl))
    · rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) l2.le
      calc _ ≤ (range D).card := card_le_card fun i hi => mem_range.2 (mem_filter.1 hi).2
        _ = D := card_range D
    · ext i; simp only [mem_filter,mem_range,mem_Ico]; omega
  rw [sum_neg_distrib] at this
  linarith

/-- **The weights of §4.2.** For a list V_0, …, V_R of nonnegative sequences there is one weight on the h-types
such that the cost of the type of v is at most the cost for each V_l, and (l+1)·log 2. -/
theorem type_weight (σ : ℝ) (D h R : ℕ) (V : ℕ → ℕ → ℝ) (V0 : ∀ l i, 0 ≤ V l i) :
    ∃ q : List Bool × (Fin h → Bool) → ℝ, Sub q ∧ ∀ v, Pc v → 0 < q (ht h v) ∧ ∀ l ≤ R,
      -Real.log (q (ht h v)) ≤ Real.log 4+D*Real.log 2+(l+1)*Real.log 2+
        ∑ i ∈ Ico D h, ((if 0 < σ*F (i+1) v then 0 else V l i)+Real.exp (-V l i)) := by
  let q : List Bool × (Fin h → Bool) → ℝ := fun t =>
    ∑ l ∈ range (R+1), (1/2:ℝ)^(l+1)*qw σ D (V l) h t
  have s (l : ℕ) : Sub (qw σ D (V l) h) := qw_sub (V0 l)
  have half : ∑ l ∈ range (R+1), (1/2:ℝ)^(l+1) ≤ 1 := by
    have := sum_le_hasSum (range (R+1)) (fun l _ => by positivity) hasSum_geometric_two
    simp_rw [pow_succ]
    rw [← sum_mul]; linarith
  have qp (v : ℕ × ℕ) (hv : Pc v) (l : ℕ) : 0 < qw σ D (V l) h (ht h v) := by
    rw [qw_ht hv]
    exact mul_pos (by norm_num) (prod_pos fun i _ => fac_pos i v)
  have big (v : ℕ × ℕ) (l : ℕ) (hl : l ≤ R) :
      (1/2:ℝ)^(l+1)*qw σ D (V l) h (ht h v) ≤ q (ht h v) :=
    single_le_sum (f := fun l => (1/2:ℝ)^(l+1)*qw σ D (V l) h (ht h v))
      (fun l _ => mul_nonneg (by positivity) ((s l).1 _)) (mem_range.2 (by omega))
  refine ⟨q,⟨fun t => sum_nonneg fun l _ => mul_nonneg (by positivity) ((s l).1 t),fun S => ?_⟩,
    fun v hv => ⟨(mul_pos (by positivity) (qp v hv 0)).trans_le (big v 0 (Nat.zero_le _)),fun l hl => ?_⟩⟩
  · rw [sum_comm]
    refine (sum_le_sum fun l _ => ?_).trans half
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) ((s l).2 S)
  · have := Real.log_le_log (mul_pos (by positivity) (qp v hv l)) (big v l hl)
    rw [Real.log_mul (by positivity) (qp v hv l).ne',Real.log_pow,one_div,Real.log_inv] at this
    have := qw_log (h := h) (σ := σ) (D := D) (V := V l) hv
    push_cast at *
    linarith

end Kol.We
