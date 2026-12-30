import EfWords
import TrType

/-! early-forks, Section 7.3: under (a), if the biases of the rows H tend to m ≠ 0, then all long
intervals have a bias near m, there is no conflict, and K₁…K_N has few words. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist
variable {h i j n N' p q r t x y C g e : ℕ} {u v w : ℕ × ℕ} {m ε : ℝ} {T : ℕ → ℕ}

lemma quot (hT : Tendsto T atTop atTop) (hr : 1 ≤ r) : Tendsto (fun i => T i/r) atTop atTop :=
  (Nat.tendsto_div_const_atTop (by omega)).comp hT

lemma xs_small (ha : Blk) (hT : Tendsto T atTop atTop) (C : ℕ) (hr : 1 ≤ r) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Xs (T i/r) (C*T i) ≤ ε := by
  have z := (wide ha (C*(2*r))).comp (quot hT hr)
  filter_upwards [Metric.tendsto_nhds.1 z ε hε,hT.eventually_ge_atTop r] with i a b
  rw [Real.dist_eq,sub_zero] at a
  refine (Xs_mono (le_refl _) ?_).trans ((le_abs_self _).trans a.le)
  have q1 : 1 ≤ T i/r := (Nat.one_le_div_iff (by omega)).2 b
  have q2 : T i < r*(T i/r)+r := by
    have := Nat.div_add_mod (T i) r
    have := Nat.mod_lt (T i) (show 0 < r by omega)
    omega
  have q3 : r ≤ r*(T i/r) := Nat.le_mul_of_pos_right r q1
  calc C*T i ≤ C*(2*(r*(T i/r))) := Nat.mul_le_mul_left C (by omega)
    _ = C*(2*r)*(T i/r) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

/-- The rows between H/r and C·H have biases near m. -/
lemma flat_rows (ha : Blk) (hT : Tendsto T atTop atTop) (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m))
    (C : ℕ) (hr : 1 ≤ r) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ h, T i/r ≤ h → h ≤ C*T i → |M h-m| ≤ ε := by
  filter_upwards [xs_small ha hT (C+1) hr (half_pos hε),Metric.tendsto_nhds.1 hm (ε/2) (half_pos hε)]
    with i a b h h1 h2
  rw [Real.dist_eq] at b
  have T1 : T i/r ≤ T i := Nat.div_le_self _ _
  have T2 : T i ≤ (C+1)*T i := Nat.le_mul_of_pos_left _ (by omega)
  have T3 : C*T i ≤ (C+1)*T i := Nat.mul_le_mul_right _ (by omega)
  have c : |M h-M (T i)| ≤ ε/2 := by
    rcases le_total h (T i) with l | l
    · rw [abs_sub_comm]; exact (M_far l).trans ((Xs_mono h1 T2).trans a)
    · exact (M_far l).trans ((Xs_mono T1 (h2.trans T3)).trans a)
  have := abs_add_le (M h-M (T i)) (M (T i)-m)
  rw [sub_add_sub_cancel] at this
  linarith

lemma N_pow (h : ℕ) : 2^h ≤ N (3*h) := by
  have a := A_big (3*h)
  have b := A_eq (3*h)
  have c : (2:ℝ)^h ≤ (4/3)^(3*h) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have : ((2^h:ℕ):ℝ) ≤ N (3*h) := by push_cast; linarith
  exact Nat.cast_le.1 this

/-- Flat intervals: every interval w of K₁…K_{2^{CH}} with |w|^r ≥ 2^H has a bias near m. -/
theorem flat (ha : Blk) (hT : Tendsto T atTop atTop) (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m))
    (hC : 1 ≤ C) (hr : 1 ≤ r) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ p q, p ≤ q → q ≤ 2^(C*T i) →
      2^T i ≤ (q-p)^r → |(d (seg p q):ℝ)-m*((q:ℝ)-p)| ≤ ε*((q:ℝ)-p) := by
  have e3 : 0 < ε/3 := by linarith
  have pw : Tendsto (fun i => (2:ℝ)^(T i/(2*r))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (quot hT (by omega))
  filter_upwards [xs_small ha hT (3*C) (r := 2*r) (by omega) e3,
    flat_rows ha hT hm (3*C) (r := 2*r) (by omega) e3,pw.eventually_ge_atTop (30/ε)] with i a b c p q l hq big
  have k1 : T i/(2*r) ≤ 3*C*T i :=
    (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hS : q ≤ N (3*C*T i) := by
    have := N_pow (C*T i)
    rw [← Nat.mul_assoc] at this; exact hq.trans this
  have w := eight_words k1 l hS
  have z := b _ k1 le_rfl
  have sq : (2^(T i/(2*r)))^2 ≤ q-p := by
    refine (Nat.pow_le_pow_iff_left (show r ≠ 0 by omega)).1 (le_trans ?_ big)
    rw [← pow_mul,← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    exact Nat.div_mul_le_self _ _
  have sq' : ((2:ℝ)^(T i/(2*r)))^2 ≤ (q:ℝ)-p := by
    rw [← Nat.cast_sub l]; exact_mod_cast sq
  have n0 : (0:ℝ) ≤ (q:ℝ)-p := le_trans (by positivity) sq'
  generalize (2:ℝ)^(T i/(2*r)) = X at *
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) c
  have c' : 10 ≤ ε/3*X := by
    rw [div_le_iff₀ hε] at c; linarith
  have t1 : 10*X ≤ ε/3*((q:ℝ)-p) := by
    have := mul_le_mul_of_nonneg_right c' X0.le
    have := mul_le_mul_of_nonneg_left sq' e3.le
    linarith
  have t2 := mul_le_mul_of_nonneg_left a n0
  have t3 := mul_le_mul_of_nonneg_right z n0
  rw [← abs_of_nonneg n0,← abs_mul,abs_of_nonneg n0] at t3
  have := abs_add_le ((d (seg p q):ℝ)-M (3*C*T i)*((q:ℝ)-p)) ((M (3*C*T i)-m)*((q:ℝ)-p))
  rw [show (d (seg p q):ℝ)-M (3*C*T i)*((q:ℝ)-p)+(M (3*C*T i)-m)*((q:ℝ)-p) =
    (d (seg p q):ℝ)-m*((q:ℝ)-p) by ring] at this
  linarith

/-- No conflict of length n in K₁…K_N, if n^r ≥ 2^H and N ≤ 2^{CH}. -/
theorem flat_free (ha : Blk) (hT : Tendsto T atTop atTop) (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m))
    (m0 : m ≠ 0) (C : ℕ) (hr : 1 ≤ r) : ∀ᶠ i in atTop, ∀ n N', 2^T i ≤ n^r → N' ≤ 2^(C*T i) →
      Fr.Free n N' := by
  have mp : 0 < |m| := abs_pos.2 m0
  filter_upwards [flat ha hT hm (C := C+1) (by omega) hr (show 0 < |m|/4 by linarith),
    hT.eventually_ge_atTop 1] with i a T1 n N' hn hN x y hx hy w
  by_contra ne
  obtain ⟨L,e1,e2,s⟩ := expand_not w ne
  have L1 : n ≤ L := by have := PL.P_add_le x n; omega
  have up : ∀ z, z+n ≤ N' → P (z+n) ≤ 2^((C+1)*T i) := by
    intro z hz
    have a := Fr.P_two (z+n)
    calc P (z+n) ≤ 2^1*2^(C*T i) := by omega
      _ = 2^(1+C*T i) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_mul]; omega)
  have big : 2^T i ≤ L^r := hn.trans (Nat.pow_le_pow_left L1 r)
  have b1 := a (P x) (P x+L) (by omega) (by rw [← e1]; exact up x hx) (by rwa [Nat.add_sub_cancel_left])
  have b2 := a (P y) (P y+L) (by omega) (by rw [← e2]; exact up y hy) (by rwa [Nat.add_sub_cancel_left])
  rw [s,DZ.Ray.d_not] at b1
  push_cast at b1 b2
  rw [add_sub_cancel_left] at b1 b2
  have L0 : (0:ℝ) < L := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun z => ?_)
    rw [z,Nat.zero_pow (by omega)] at big
    have := Nat.one_le_two_pow (n := T i); omega
  have k : |2*(m*L)| ≤ |m|/2*L := by
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1,b1.2,b2.1,b2.2]
  rw [abs_mul,abs_mul,abs_of_pos L0,abs_two] at k
  have := mul_pos mp L0
  linarith

/-! ### The upper count -/

/-- A word of at least 3 letters inside the image of a vertex crosses the cut of a vertex below. -/
lemma crossing_cut (hn : 3 ≤ n) (h : ℕ) : ∀ j, ∀ v ∈ row j, P^[h] v.1 ≤ x → x+n ≤ P^[h] v.2 →
    ∃ g e u, u ∈ row e ∧ g+1+e = j+h ∧ Sp u ∧ P^[g+1] u.1 ≤ x ∧
      x < P^[g] (mid (P u.1) (P u.2)) ∧ P^[g] (mid (P u.1) (P u.2)) < x+n ∧ x+n ≤ P^[g+1] u.2 := by
  induction h with
  | zero =>
    intro j v hv a b
    have := (row_pc hv).le
    change v.1 ≤ x at a; change x+n ≤ v.2 at b; omega
  | succ h ih =>
    intro j v hv a b
    have key : ∀ c ∈ kids v, P^[h] c.1 ≤ x → x+n ≤ P^[h] c.2 → ∃ g e u, u ∈ row e ∧ g+1+e = j+(h+1) ∧
        Sp u ∧ P^[g+1] u.1 ≤ x ∧ x < P^[g] (mid (P u.1) (P u.2)) ∧ P^[g] (mid (P u.1) (P u.2)) < x+n ∧ x+n ≤ P^[g+1] u.2 := by
      intro c hc a b
      obtain ⟨g,e,u,h1,h2,h3⟩ := ih (j+1) c (Finset.mem_biUnion.2 ⟨v,hv,hc⟩) a b
      exact ⟨g,e,u,h1,by omega,h3⟩
    rw [iterate_succ_apply] at a b
    by_cases s : Sp v
    · by_cases c1 : x+n ≤ P^[h] (mid (P v.1) (P v.2))
      · exact key _ (mem_kids.2 (Or.inl ⟨s,Or.inl rfl⟩)) a c1
      by_cases c2 : P^[h] (mid (P v.1) (P v.2)) ≤ x
      · exact key _ (mem_kids.2 (Or.inl ⟨s,Or.inr rfl⟩)) c2 b
      exact ⟨h,j,v,hv,by omega,s,by rw [iterate_succ_apply]; exact a,by omega,by omega,
        by rw [iterate_succ_apply]; exact b⟩
    · exact key _ (mem_kids.2 (Or.inr ⟨s,rfl⟩)) a b

/-- The word of a vertex and the first g+1 digits of its left cut fix the image and the cut in it. -/
lemma same_cut (hv : Pc v) (hw : Pc w) (e : seg v.1 v.2 = seg w.1 w.2)
    (c : ∀ i < g+1, Col v.1 i = Col w.1 i) : ∃ a L, P^[g] (mid (P v.1) (P v.2)) = P^[g+1] v.1+a ∧
      P^[g] (mid (P w.1) (P w.2)) = P^[g+1] w.1+a ∧ P^[g+1] v.2 = P^[g+1] v.1+L ∧
      P^[g+1] w.2 = P^[g+1] w.1+L ∧
      seg (P^[g+1] v.1) (P^[g+1] v.1+L) = seg (P^[g+1] w.1) (P^[g+1] w.1+L) := by
  have l : v.2-v.1 = w.2-w.1 := by simpa only [length_seg] using congrArg List.length e
  have v2 : v.2 = v.1+(v.2-v.1) := by have := hv.lt; omega
  have w2 : w.2 = w.1+(v.2-v.1) := by have := hw.lt; omega
  have e' : seg v.1 (v.1+(v.2-v.1)) = seg w.1 (w.1+(v.2-v.1)) := by rw [← v2,← w2]; exact e
  obtain ⟨L,m1,m2,s⟩ := images e' (g+1) c
  obtain ⟨b,n1,n2,s1⟩ := images e' 1 fun i hi => c i (by omega)
  rw [← v2] at m1 n1; rw [← w2] at m2 n2
  simp only [iterate_one] at n1 n2 s1
  have mv := mid_spec hv
  have mw := mid_spec hw
  have same : mid (P v.1) (P v.2)-P v.1 = mid (P w.1) (P w.2)-P w.1 := by
    have b0 : 0 < b := by have := mv.1; have := mv.2.1; omega
    have k0 := Fr.win_iff.1 s1 0 b0
    rw [Nat.add_zero,Nat.add_zero] at k0
    rw [n1,n2]; unfold mid
    rw [k0]
    by_cases b2 : b = 2
    · subst b2
      rw [Fr.win_iff.1 s1 1 (by omega)]
      simp only [true_and]
      split_ifs <;> omega
    · rw [ite_eq_right (show ¬(P v.1+b = P v.1+2 ∧ k (P v.1+1) = false) by omega),
        ite_eq_right (show ¬(P w.1+b = P w.1+2 ∧ k (P w.1+1) = false) by omega)]
      split_ifs <;> omega
  set f := mid (P v.1) (P v.2)-P v.1 with hf
  have s2 : seg (P v.1) (P v.1+f) = seg (P w.1) (P w.1+f) :=
    Fr.win_le (by have := mv.2.1; omega) s1
  obtain ⟨a,a1,a2,-⟩ := images s2 g fun i hi => by
    rw [← col_succ,← col_succ]; exact c (i+1) (by omega)
  rw [show P v.1+f = mid (P v.1) (P v.2) by have := mv.1; omega,← iterate_succ_apply] at a1
  rw [show P w.1+f = mid (P w.1) (P w.2) by have := mw.1; omega,← iterate_succ_apply] at a2
  exact ⟨a,L,a1,a2,m1,m2,s⟩

/-- The sign of the bias fixes the later digits. -/
lemma digits_fixed {K S d h : ℕ} (mp : m ≠ 0) (hx : Xs K S ≤ |m|/8) (hM : ∀ h, K ≤ h → h ≤ S → |M h-m| ≤ |m|/8)
    (hv : v ∈ row d) (hw : w ∈ row d) (hd : h+d ≤ S) (e : seg v.1 v.2 = seg w.1 w.2)
    (c : ∀ i < K, Col v.1 i = Col w.1 i) : ∀ i < h, Col v.1 i = Col w.1 i := by
  have m1 : 0 < |m| := abs_pos.2 mp
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases l : i < K
    · exact c i l
    by_contra ne
    have cc : ∀ l < i, Col v.1 l = Col w.1 l := fun l hl => ih l hl (by omega)
    have o := opposite (row_pc hv) (row_pc hw) e cc ne
    have near : ∀ u ∈ row d, |D (i+1) u-m*L (i+1) u| ≤ |m|/4*L (i+1) u := by
      intro u hu
      have a := path_dev (root_row 0) (i+1) d u hu
      have b := hM (i+1+d) (by omega) (by omega)
      have x := Xs_mono (show K ≤ i+1 by omega) (show i+1+d ≤ S by omega)
      have t := abs_add_le (F (i+1) u-M (i+1+d)) (M (i+1+d)-m)
      rw [sub_add_sub_cancel] at t
      have p := L_pos (row_pc hu) (i+1)
      rw [← FL (row_pc hu),← sub_mul,abs_mul,abs_of_pos (show 0 < L (i+1) u by linarith)]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      change |F (i+1) u-M (i+1+d)| ≤ _ at a
      linarith
    have a := near v hv
    have b := near w hw
    have p := L_pos (row_pc hv) (i+1)
    have p' := L_pos (row_pc hw) (i+1)
    rw [o] at a
    have k : |m*(L (i+1) v+L (i+1) w)| ≤ |m|/4*(L (i+1) v+L (i+1) w) := by
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1,a.2,b.1,b.2]
    rw [abs_mul,abs_of_pos (show 0 < L (i+1) v+L (i+1) w by linarith)] at k
    have := mul_pos m1 (show 0 < L (i+1) v+L (i+1) w by linarith)
    linarith

lemma ncard_code {α β γ : Type*} {X : Set α} {f : α → β} {g : α → γ} {B : Set γ} (hB : B.Finite)
    (hg : ∀ x ∈ X, g x ∈ B) (h : ∀ x ∈ X, ∀ y ∈ X, g x = g y → f x = f y) : (f '' X).ncard ≤ B.ncard := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x0,-⟩
  · simp
  have : Nonempty α := ⟨x0⟩
  choose! c hc e using fun b (hb : b ∈ f '' X) => hb
  exact Set.ncard_le_ncard_of_injOn (fun b => g (c b)) (fun b hb => hg _ (hc b hb))
    (fun b hb b' hb' l => by rw [← e b hb,← e b' hb']; exact h _ (hc b hb) _ (hc b' hb') l) hB

/-- The number of words with at most two letters (7). -/
noncomputable def c7 : ℕ := {u : List Bool | u.length ≤ 2}.ncard

/-- The count: p(n, N_S) ≤ 1+c·S·n·2^K. -/
lemma words_upper {K S : ℕ} (mp : m ≠ 0) (hx' : Xs K S ≤ |m|/8) (hM : ∀ h, K ≤ h → h ≤ S → |M h-m| ≤ |m|/8)
    (hn : 3 ≤ n) (hN : N' ≤ N S) : Fr.pn n N' ≤ 1+S*(n*(c7*2^K)) := by
  let X : Set ℕ := {x | 1 ≤ x ∧ x+n ≤ N'}
  have ex : ∀ x ∈ X, ∃ g e u, u ∈ row e ∧ g+1+e = 0+S ∧ Sp u ∧ P^[g+1] u.1 ≤ x ∧
      x < P^[g] (mid (P u.1) (P u.2)) ∧ P^[g] (mid (P u.1) (P u.2)) < x+n ∧ x+n ≤ P^[g+1] u.2 :=
    fun x hx => crossing_cut hn S 0 root (root_row 0) (by
      change P^[S] 1 ≤ x; rw [it_one]; exact hx.1) (hx.2.trans hN)
  choose! g e u h1 h2 h3 h4 h5 h6 h7 using ex
  let B : Set (ℕ × ℕ × List Bool × List Bool) :=
    Set.Iio S ×ˢ Set.Iio n ×ˢ {u : List Bool | u.length ≤ 2} ×ˢ (phs K '' Set.univ)
  have fp : (phs K '' Set.univ).Finite := (List.finite_length_eq Bool K).subset
    (by rintro _ ⟨x,-,rfl⟩; exact length_phs _ _)
  have fB : B.Finite :=
    (Set.finite_Iio S).prod ((Set.finite_Iio n).prod ((List.finite_length_le Bool 2).prod fp))
  have cB : B.ncard ≤ S*(n*(c7*2^K)) := by
    change (Set.Iio S ×ˢ Set.Iio n ×ˢ {u : List Bool | u.length ≤ 2} ×ˢ (phs K '' Set.univ)).ncard ≤ _
    have i : ∀ a : ℕ, (Set.Iio a).ncard = a := fun a => by
      rw [← Finset.coe_Iio,Set.ncard_coe_finset,Nat.card_Iio]
    rw [Set.ncard_prod,Set.ncard_prod,Set.ncard_prod,i,i]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Fr.phs_ncard K _)))
  have main := ncard_code (X := X) (f := fun x => seg x (x+n))
    (g := fun x => (g x,P^[g x] (mid (P (u x).1) (P (u x).2))-x,seg (u x).1 (u x).2,phs K (u x).1)) fB
    (fun x hx => by
      have := h2 x hx; have := h5 x hx; have := h6 x hx
      have := (row_pc (h1 x hx)).le
      refine ⟨?_,?_,?_,⟨_,Set.mem_univ _,rfl⟩⟩
      · change g x < S; omega
      · change P^[g x] (mid (P (u x).1) (P (u x).2))-x < n; omega
      · change (seg (u x).1 (u x).2).length ≤ 2; rw [length_seg]; omega)
    (fun x hx y hy E => by
      simp only [Prod.mk.injEq] at E
      obtain ⟨E1,E2,E3,E4⟩ := E
      have a2 := h2 x hx; have b2 := h2 y hy
      have ee : e x = e y := by omega
      have a1 := h1 x hx; have b1 := h1 y hy
      have a4 := h4 x hx; have b4 := h4 y hy
      have a5 := h5 x hx; have b5 := h5 y hy
      have a7 := h7 x hx; have b7 := h7 y hy
      rw [← ee] at b1
      rw [← E1] at b4 b5 b7 E2
      have dg := digits_fixed mp hx' hM a1 b1 (show g x+1+e x ≤ S by omega) E3 ((phs_iff K).1 E4)
      obtain ⟨a,L,m1,m2,m3,m4,s⟩ := same_cut (row_pc a1) (row_pc b1) E3 dg
      refine Fr.win_iff.2 fun i hi => ?_
      have := Fr.win_iff.1 s (x-P^[g x+1] (u x).1+i) (by omega)
      rwa [show P^[g x+1] (u x).1+(x-P^[g x+1] (u x).1+i) = x+i by omega,
        show P^[g x+1] (u y).1+(x-P^[g x+1] (u x).1+i) = y+i by omega] at this)
  have all : (fun x => seg x (x+n)) '' {x | x+n ≤ N'} ⊆ insert (seg 0 (0+n)) ((fun x => seg x (x+n)) '' X) := by
    rintro _ ⟨x,hx,rfl⟩
    rcases Nat.eq_zero_or_pos x with rfl | l
    · exact Or.inl rfl
    · exact Or.inr ⟨x,⟨l,hx⟩,rfl⟩
  have fX : ((fun x => seg x (x+n)) '' X).Finite :=
    (Fr.range_finite n).subset (Set.image_subset_range _ _)
  have c := Set.ncard_le_ncard all (fX.insert _)
  have c' := Set.ncard_insert_le (seg 0 (0+n)) ((fun x => seg x (x+n)) '' X)
  change Fr.pn n N' ≤ _ at c
  omega

lemma lin_pow (a : ℕ) : ∀ᶠ k : ℕ in atTop, 1+a*k ≤ 2^k := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
  have a0 : (0:ℝ) < 1/(1+a) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 t _ a0,eventually_ge_atTop 1] with k h k1
  rw [Real.dist_eq,sub_zero,pow_one,abs_of_nonneg (by positivity),div_lt_div_iff₀ (by positivity) (by positivity)] at h
  have k1' : (1:ℝ) ≤ k := by exact_mod_cast k1
  have : ((1+a*k:ℕ):ℝ) ≤ ((2^k:ℕ):ℝ) := by push_cast; linarith
  exact Nat.cast_le.1 this

/-- p(n, N) ≤ n·2^{H/q} for all n ≥ 3 and N ≤ 2^{CH}, if H is large. -/
theorem flat_upper (ha : Blk) (hT : Tendsto T atTop atTop) (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m))
    (m0 : m ≠ 0) (C : ℕ) (hq : 1 ≤ q) : ∀ᶠ i in atTop, ∀ n N', 3 ≤ n → N' ≤ 2^(C*T i) →
      Fr.pn n N' ≤ n*2^(T i/q) := by
  have mp : 0 < |m|/8 := by have := abs_pos.2 m0; linarith
  have Q := quot hT (r := 2*q) (by omega)
  filter_upwards [xs_small ha hT (3*C) (r := 2*q) (by omega) mp,
    flat_rows ha hT hm (3*C) (r := 2*q) (by omega) mp,Q.eventually (lin_pow (12*C*c7*q)),
    Q.eventually_ge_atTop 1] with i a b c k1 n N' hn hN
  have hS : N' ≤ N (3*C*T i) := by
    have := N_pow (C*T i)
    rw [← Nat.mul_assoc] at this; exact hN.trans this
  have w := words_upper m0 a b hn hS
  have two : 2^(T i/(2*q))*2^(T i/(2*q)) ≤ 2^(T i/q) := by
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.div_mul_le_self (T i) (2*q)
    calc (T i/(2*q)+T i/(2*q))*q = T i/(2*q)*(2*q) := by ring
      _ ≤ _ := this
  have T4 : T i ≤ 4*q*(T i/(2*q)) := by
    have := Nat.div_add_mod (T i) (2*q)
    have := Nat.mod_lt (T i) (show 0 < 2*q by omega)
    have := Nat.le_mul_of_pos_right (2*q) k1
    have e : 4*q*(T i/(2*q)) = 2*(2*q*(T i/(2*q))) := by ring
    omega
  generalize T i/(2*q) = K at *
  have o : 1 ≤ n*2^K := Nat.mul_pos (by omega) (Nat.two_pow_pos K)
  calc Fr.pn n N' ≤ 1+3*C*T i*(n*(c7*2^K)) := w
    _ ≤ n*2^K+3*C*(4*q*K)*(n*(c7*2^K)) := by
        have := Nat.mul_le_mul_right (n*(c7*2^K)) (Nat.mul_le_mul_left (3*C) T4)
        omega
    _ = n*(2^K*(1+12*C*c7*q*K)) := by ring
    _ ≤ n*(2^K*2^K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)
    _ ≤ _ := Nat.mul_le_mul_left _ two
end Kol.Tr
