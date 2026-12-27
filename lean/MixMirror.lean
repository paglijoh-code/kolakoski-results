import MixSub

/-! mixed-alphabets, §3 (v) and Theorem 4(b): B₄ stands in x and its mirror image does not. -/
namespace Kol.MA
open Finset Filter
variable {b k n m D : ℕ} {z : ℤ → ℕ} {p i : ℤ}

/-- The word stands in the sequence. -/
def Fc (w : List ℕ) (x : ℕ → ℕ) : Prop := ∃ e, ∀ i (h : i < w.length), w[i] = x (e+i)

/-- First and last symbol of w(t). -/
def hd (t : Symb) : Symb := (w t).head?.getD .A
def la (t : Symb) : Symb := (w t).getLast?.getD .A

lemma hd_eq : ∀ t, (w t).head? = some (hd t) := by decide
lemma la_eq : ∀ t, (w t).getLast? = some (la t) := by decide

lemma v_first (hk : 1 ≤ k) (n : ℕ) : v k (Su (xs k) n) = hd (u k n) := by
  have h := v_block hk n 0 (pi_pos hk _)
  rw [← List.head?_eq_getElem?,sigma_head? hk,hd_eq,Nat.add_zero] at h
  exact (Option.some.inj h).symm

lemma u_first (hk : 1 ≤ k) (n : ℕ) : u k (Su (ys k) n) = la (v k n) := by
  have h := u_block hk n 0 (pi_pos hk _)
  unfold tau at h
  rw [← List.head?_eq_getElem?,List.head?_reverse,sigma_getLast? hk,la_eq,Nat.add_zero] at h
  exact (Option.some.inj h).symm

lemma v_has (hk : 1 ≤ k) {n : ℕ} {s : Symb} (h : s ∈ w (u k n)) : ∃ m, v k m = s := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem ((sigma_mem hk _ _).mpr h)
  have := v_block hk n j (by rw [sigma_length] at hj; exact hj)
  rw [List.getElem?_eq_getElem hj,e] at this
  exact ⟨_,(Option.some.inj this).symm⟩

lemma u_has (hk : 1 ≤ k) {n : ℕ} {s : Symb} (h : s ∈ w (v k n)) : ∃ m, u k m = s := by
  have h' : s ∈ tau k (v k n) := List.mem_reverse.mpr ((sigma_mem hk _ _).mpr h)
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem h'
  have := u_block hk n j (by rw [tau_length] at hj; exact hj)
  rw [List.getElem?_eq_getElem hj,e] at this
  exact ⟨_,(Option.some.inj this).symm⟩

/-- The symbol H stands in u. -/
lemma has_H (hk : 1 ≤ k) : ∃ n, u k n = .H := by
  obtain ⟨n,h⟩ := v_has hk (n := 0) (s := .d) (by rw [u_zero hk]; decide)
  obtain ⟨n,h⟩ := u_has hk (n := n) (s := .a) (by rw [h]; decide)
  obtain ⟨n,h⟩ := v_has hk (n := n) (s := .A) (by rw [h]; decide)
  obtain ⟨n,h⟩ := u_has hk (n := n) (s := .c) (by rw [h]; decide)
  obtain ⟨n,h⟩ := v_has hk (n := n) (s := .B) (by rw [h]; decide)
  obtain ⟨n,h⟩ := u_has hk (n := n) (s := .i) (by rw [h]; decide)
  obtain ⟨n,h⟩ := v_has hk (n := n) (s := .E) (by rw [h]; decide)
  exact u_has hk (n := n) (s := .H) (by rw [h]; decide)

/-- It stands there arbitrarily late. -/
lemma late_H (hk : 1 ≤ k) (N : ℕ) : ∃ n ≥ N, u k n = .H := by
  obtain ⟨a,ha⟩ := has_H hk
  obtain ⟨L,h⟩ := (Perron.linrec (whole hk) (fam hk) true : Perron.LinRec (u k))
  obtain ⟨e,he,-,ag⟩ := h 1 le_rfl a N
  refine ⟨e,he,?_⟩
  have := ag 0 Nat.one_pos
  rw [Nat.add_zero,Nat.add_zero] at this
  exact Eq.trans this ha

/-- Four rows below a place of u: the letters just right of the place. -/
lemma table_ones : ∀ t, ¬ (isCap (hd t) = false ∧ isCap (la (hd t)) = false ∧
    isCap (hd (la (hd t))) = false ∧ isCap (la (hd (la (hd t)))) = false) := by decide

lemma pi_one (_hk : 1 ≤ k) {t : Symb} (h : pi k t = 1) : isCap t = false := by
  unfold pi lt at h
  cases e : isCap t
  · rfl
  · rw [e] at h; simp only [ite_true] at h; omega

/-- The rows x, y, x, y, … as the right halves of two-sided rows. -/
lemma rows_x (hk : 1 ≤ k) : ∃ R c, Rows (8*k) R c ∧
    (∀ n : ℕ, R 0 n = xs k n ∧ R 1 n = ys k n ∧ R 2 n = xs k n ∧ R 3 n = ys k n) ∧
    ∀ n : ℕ, c 0 n = Su (ys k) n ∧ c 1 n = Su (xs k) n ∧ c 2 n = Su (ys k) n ∧
      c 3 n = Su (xs k) n := by
  obtain ⟨R,c,H,a,e⟩ := embed (b := 8*k) (r := fun i => if i%2 = 0 then xs k else ys k) (by omega)
    (fun i n => by
      split
      · exact lt_two _ _
      · exact lt_two _ _) fun i => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · simp only [h,show (i+1)%2 = 1 by omega,ite_true,one_ne_zero,ite_false]
      exact x_D hk
    · simp only [h,show (i+1)%2 = 0 by omega,ite_true,one_ne_zero,ite_false]
      exact y_D hk
  exact ⟨R,c,H,fun n => ⟨a 0 n,a 1 n,a 2 n,a 3 n⟩,fun n => ⟨e 0 n,e 1 n,e 2 n,e 3 n⟩⟩

lemma four_cut {R : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} {d : ℕ} : Cut R c (List.replicate 4 d) p ↔
    R 0 p = d ∧ ∃ i, c 0 i = p ∧ R 1 i = d ∧ ∃ j, c 1 j = i ∧ R 2 j = d ∧ ∃ l, c 2 l = j ∧
      R 3 l = d ∧ ∃ m, c 3 m = l := by
  simp only [List.replicate,Cut,Nat.zero_add,and_true,Nat.reduceAdd]

/-- The mirror image of B₄ does not stand in x. -/
theorem mirror_absent (hk : 1 ≤ k) : ¬ Fc (BB (8*k) 4).reverse (xs k) := by
  rintro ⟨e,he⟩
  have b1 : 1 < 8*k := by omega
  obtain ⟨R,c,H,a,s⟩ := rows_x hk
  have L := long_R b1 4
  have o : Occ (BB (8*k) 4).reverse (R 0) ((e+(RR (8*k) 4).length : ℕ)-(RR (8*k) 4).length) :=
    fun i hi => by
      rw [he i hi,show ((e+(RR (8*k) 4).length : ℕ):ℤ)-(RR (8*k) 4).length+i = (e+i : ℕ) by
        push_cast; ring,(a _).1]
  obtain ⟨h0,i,hi,h1,j,hj,h2,l,hl,h3,m,hm⟩ := four_cut.mp ((lemma_two b1 H 4 _).2.mpr o)
  have pos (t : ℕ) (e : ∀ n : ℕ, c t n = 0 ∨ 0 < n) {i q : ℤ} (h : c t i = q) (hq : 0 < q) :
      0 < i := by
    have z : c t 0 = 0 := (e 0).resolve_right (Nat.lt_irrefl 0)
    by_contra! w
    have := (H.der t).mono.monotone w
    omega
  have g (x : ℕ → ℕ) (n : ℕ) : ((Su x n : ℕ):ℤ) = 0 ∨ 0 < n := by
    cases n with
    | zero => left; simp [Su]
    | succ n => exact Or.inr n.succ_pos
  have i0 := pos 0 (fun n => by rw [(s n).1]; exact g _ n) hi (by omega)
  have j0 := pos 1 (fun n => by rw [(s n).2.1]; exact g _ n) hj i0
  have l0 := pos 2 (fun n => by rw [(s n).2.2.1]; exact g _ n) hl j0
  have m0 := pos 3 (fun n => by rw [(s n).2.2.2]; exact g _ n) hm l0
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le m0.le
  rw [(s m).2.2.2] at hm; subst hm
  rw [(s _).2.2.1] at hl; subst hl
  rw [(s _).2.1] at hj; subst hj
  rw [(s _).1] at hi; rw [← hi] at h0
  rw [(a _).2.2.2] at h3
  rw [(a _).2.2.1] at h2
  rw [(a _).2.1] at h1
  rw [(a _).1] at h0
  unfold xs at h0 h2
  unfold ys at h1 h3
  rw [show (fun n => pi k (v k n)) = ys k from rfl,show (fun n => pi k (u k n)) = xs k from rfl]
    at *
  rw [v_first hk] at h3
  rw [u_first hk,v_first hk] at h2
  rw [v_first hk,u_first hk,v_first hk] at h1
  rw [u_first hk,v_first hk,u_first hk,v_first hk] at h0
  exact table_ones (u k m) ⟨pi_one hk h3,pi_one hk h2,pi_one hk h1,pi_one hk h0⟩

/-- B₄ stands in x. -/
theorem four_present (hk : 1 ≤ k) : Fc (BB (8*k) 4) (xs k) := by
  have b1 : 1 < 8*k := by omega
  obtain ⟨R,c,H,a,s⟩ := rows_x hk
  obtain ⟨m,hm,e⟩ := late_H hk (LL (8*k) 4).length
  have ge (x : ℕ → ℕ) (h : ∀ n, 0 < x n) (n : ℕ) : n ≤ Su x n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := h n; rw [Su_succ]; omega
  have gx := ge (xs k) fun n => pi_pos hk _
  have gy := ge (ys k) fun n => pi_pos hk _
  let l := Su (xs k) m
  let j := Su (ys k) l
  let i := Su (xs k) j
  let q := Su (ys k) i
  have big : (LL (8*k) 4).length ≤ q :=
    hm.trans ((gx m).trans ((gy l).trans ((gx j).trans (gy i))))
  have vl : v k l = .G := by show v k (Su (xs k) m) = _; rw [v_first hk,e]; rfl
  have uj : u k j = .C := by show u k (Su (ys k) l) = _; rw [u_first hk,vl]; rfl
  have vi : v k i = .C := by show v k (Su (xs k) j) = _; rw [v_first hk,uj]; rfl
  have uq : u k q = .A := by show u k (Su (ys k) i) = _; rw [u_first hk,vi]; rfl
  have cut : Cut R c (List.replicate 4 (8*k)) q := four_cut.mpr
    ⟨by rw [(a _).1]; unfold xs; rw [uq]; rfl,i,(s i).1,by rw [(a _).2.1]; unfold ys; rw [vi]; rfl,
      j,(s j).2.1,by rw [(a _).2.2.1]; unfold xs; rw [uj]; rfl,l,(s l).2.2.1,
      by rw [(a _).2.2.2]; unfold ys; rw [vl]; rfl,m,(s m).2.2.2⟩
  have o := (lemma_two b1 H 4 _).1.mp cut
  refine ⟨q-(LL (8*k) 4).length,fun i hi => ?_⟩
  rw [o i hi,← (a _).1]
  congr 1; omega

lemma sum_pairs (a n m : ℕ) (hb : b ≠ 1) (h : Let b a) (w : List ℕ) :
    (ex b a (List.replicate (2*m) n ++ w)).sum = m*(n*(1+b))+(ex b a w).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by ring,List.replicate_succ,List.replicate_succ]
    simp only [List.cons_append,ex,bar_bar hb h]
    rw [List.sum_append,List.sum_append,ih,List.sum_replicate,List.sum_replicate]
    have : a+bar b a = 1+b := by
      unfold bar
      rcases h with rfl | rfl
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right hb,Nat.add_comm]
    simp only [smul_eq_mul]
    rw [← this]; ring

/-- The length of B₄. -/
theorem length_four (_hm : 1 ≤ m) :
    2*(BB (2*m) 4).length = (2*m)^3+3*(2*m)^2+2*(2*m)+10 := by
  have hb : 2*m ≠ 1 := by omega
  have b1 : bar (2*m) 1 = 2*m := rfl
  have bb : bar (2*m) (2*m) = 1 := by unfold bar; rw [ite_eq_right hb]
  have l3 : Wd (2*m) [1,1,1] = 1 :: (List.replicate (2*m) (2*m) ++ [1]) := by
    simp only [Wd,ex,b1,bb,List.replicate_one,List.singleton_append]
  have r3 : (Wd (2*m) [2*m,2*m,2*m]).sum = m*(2*m*(1+2*m))+(2*m+1) := by
    have : Wd (2*m) [2*m,2*m,2*m] = ex (2*m) (2*m) (List.replicate (2*m) (2*m) ++ [1]) := by
      simp only [Wd,ex,bb]
    rw [this,sum_pairs _ _ _ hb (Or.inr rfl)]
    simp only [ex,bb,List.replicate_one,List.singleton_append,List.sum_cons,List.sum_nil]
    ring
  have L : (LL (2*m) 4).length = 1+(2*m*(2*m)+1)+1 := by
    show (ex (2*m) 1 (Wd (2*m) [1,1,1])).length = _
    rw [length_ex,l3,List.sum_cons,List.sum_append,List.sum_replicate]; rfl
  have R : (RR (2*m) 4).length = m*(2*m*(1+2*m))+(2*m+1)+1 := by
    show (ex (2*m) (2*m) (Wd (2*m) [2*m,2*m,2*m])).length = _
    rw [length_ex,r3]
  unfold BB
  rw [List.length_append,List.length_reverse,L,R]
  ring

theorem length_eight : (BB 8 4).length = 365 := by
  have := length_four (m := 4) (by omega)
  norm_num at this; omega

/-- §3 (v): the words of x are not closed under reading backwards. -/
theorem not_mirror (hk : 1 ≤ k) : ∃ w : List ℕ, Fc w (xs k) ∧ ¬ Fc w.reverse (xs k) :=
  ⟨_,four_present hk,mirror_absent hk⟩

/-- Theorem 4(b): two-sided sequences whose words are mirror images of words of x. -/
theorem theorem_four_b (hk : 1 ≤ k) :
    (∃ z : ℤ → ℕ, (fun n => z (-1-n)) ∈ YY (xs k)) ∧
    ∀ z : ℤ → ℕ, (fun n => z (-1-n)) ∈ YY (xs k) →
      z ∈ XX (8*k) ∧ ∀ p, ¬ Occ (BB (8*k) 4) z p := by
  have b1 : 1 < 8*k := by omega
  constructor
  · obtain ⟨y,hy⟩ := (YY_system (b := 8*k) (x := xs k) fun n => lt_two k _).ne
    refine ⟨fun n => y (-1-n),?_⟩
    have : (fun n : ℤ => y (-1-(-1-n))) = y := by funext n; congr 1; ring
    rw [this]; exact hy
  · intro z hz
    refine ⟨?_,fun p hp => mirror_absent hk ?_⟩
    · have := XX_rev (YY_sub b1 (x_smooth hk) hz)
      have e : (fun n : ℤ => z (-1-(-1-n))) = z := by funext n; congr 1; ring
      rw [e] at this; exact this
    · obtain ⟨e,he⟩ := hz (-p-(BB (8*k) 4).length) (BB (8*k) 4).length
      refine ⟨e,fun i hi => ?_⟩
      rw [List.length_reverse] at hi
      rw [← he i hi,List.getElem_reverse,hp _ (by omega)]
      congr 1; omega

/-- §3 (vi): the number of words of x does not have the order n^ρ of the conjecture. -/
theorem not_order (hk : 1 ≤ k) :
    1 < Real.log (1+8*k)/Real.log ((1+8*k)/2) ∧ ¬ ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      C*(n:ℝ)^(Real.log (1+8*k)/Real.log ((1+8*k)/2)) ≤ (Perron.Fac (xs k) n).ncard := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have r1 : 1 < Real.log (1+8*k)/Real.log ((1+8*k)/2) := by
    rw [one_lt_div (Real.log_pos (by linarith))]
    exact Real.log_lt_log (by linarith) (by linarith)
  refine ⟨r1,?_⟩
  generalize Real.log (1+8*k)/Real.log ((1+8*k)/2) = ρ at r1 ⊢
  rintro ⟨C,hC,h⟩
  obtain ⟨L,hL⟩ := x_complexity hk
  have T := (tendsto_rpow_atTop (show 0 < ρ-1 by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,a,b,n1⟩ := (h.and ((T.eventually_gt_atTop (((L:ℝ)+1)/C)).and
    (eventually_ge_atTop 1))).exists
  have c : ((Perron.Fac (xs k) n).ncard : ℝ) ≤ L*n+1 := by exact_mod_cast (hL n n1).2
  have n0 : (1:ℝ) ≤ n := by exact_mod_cast n1
  have s : (n:ℝ)^ρ = (n:ℝ)^(ρ-1)*n := by
    rw [← Real.rpow_add_one (by linarith)]; congr 1; ring
  rw [Function.comp_apply,div_lt_iff₀ hC] at b
  rw [s] at a
  nlinarith

#print axioms mirror_absent
#print axioms four_present
#print axioms length_eight
#print axioms theorem_four_b
#print axioms not_order
end Kol.MA
