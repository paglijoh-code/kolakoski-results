import OaMul
import OaOrd

/-!
# relatives/odd-alphabet-complexity: the inequality of Cassaigne and Henry

For letters 1 ≤ a < b of any parity and every n,

  1 + n + Π(n) ≤ p(n) ≤ 1 + n + 3Π(n)   (`ch`),

so the hypothesis `CH a b` of `Odds.order` and `CHl a b` of `Odds.lower` hold, and Theorems 1 and 3 hold
without a hypothesis (`theorem_one`, `theorem_one_ratio`, `theorem_one_not_O`, `theorem_one_three`,
`theorem_three`).

The second difference of p at n is the sum of the multiplicities `mu` of the words of length n
(`second`). They are supported on the words Q…Q(z) with z empty, a^a, b^a, a^(b−1) or b^(b−1). For
each string of maps the contribution of these five words lies between that of the empty word and
three times it, since a prefix has a shorter image.
-/

namespace Kol.Oa
open List

variable {a b : ℕ}

/-! ### Strings of maps -/

/-- The maps Q with the letters s, applied to z. -/
def Rs (a b : ℕ) : List Bool → List Bool → List Bool
  | [],z => z
  | q::s,z => Q a b q (Rs a b s z)

lemma Rs_nil (s : List Bool) : Rs a b s [] = rn a b s := by
  induction s with
  | nil => rfl
  | cons q s ih => rw [Rs,ih,rn]

lemma Rs_snoc (s : List Bool) (q : Bool) (v : List Bool) :
    Rs a b (s++[q]) v = Rs a b s (Q a b q v) := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [cons_append,Rs,ih,Rs]

lemma Q_len (ha : 1 ≤ a) (hb : a < b) (q : Bool) (v : List Bool) :
    v.length+1 ≤ (Q a b q v).length := by
  have h1 := (su_le hb v).1
  have h2 := Nat.le_mul_of_pos_left v.length ha
  have : (Q a b q v).length = 2*a+su a b v := by
    rw [Q,length_wr]; simp [rr,su]; omega
  omega

lemma Rs_len (ha : 1 ≤ a) (hb : a < b) (s v : List Bool) :
    v.length+s.length ≤ (Rs a b s v).length := by
  induction s with
  | nil => simp [Rs]
  | cons q s ih =>
    have := Q_len ha hb q (Rs a b s v)
    rw [Rs,length_cons]; omega

lemma wr_prefix {l1 l2 : List ℕ} (h : ∀ q, wr q l1 <+: wr q l2) (l : List ℕ) :
    ∀ q, wr q (l++l1) <+: wr q (l++l2) := by
  induction l with
  | nil => exact h
  | cons r l ih =>
    intro q
    rw [cons_append,cons_append,wr,wr]
    exact (prefix_append_right_inj _).2 (ih _)

/-- Q keeps the prefix order. -/
lemma Q_prefix (hb : a < b) (q : Bool) {u v : List Bool} (h : u <+: v) :
    Q a b q u <+: Q a b q v := by
  obtain ⟨t,rfl⟩ := h
  have k : ∀ q, wr q [a] <+: wr q (t.map (vl a b)++[a]) := by
    intro q
    have c (x : ℕ) (hx : a ≤ x) (l : List ℕ) : wr q [a] <+: wr q (x::l) := by
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
      rw [wr,wr,wr,append_nil,replicate_add,append_assoc]
      exact prefix_append _ _
    rcases t with _ | ⟨x,t⟩
    · exact prefix_refl _
    · rw [map_cons,cons_append]
      exact c _ (by cases x <;> simp [vl]; omega) _
  have := wr_prefix k (a::u.map (vl a b)) q
  simpa [Q,rr] using this

lemma Rs_prefix (hb : a < b) (s : List Bool) {u v : List Bool} (h : u <+: v) :
    Rs a b s u <+: Rs a b s v := by
  induction s with
  | nil => exact h
  | cons q s ih => exact Q_prefix hb q ih

/-! ### Sums over all words of length less than n -/

def Bn (n : ℕ) : Finset (List Bool) := (Finset.range n).biUnion bt

lemma mem_Bn {n : ℕ} {w : List Bool} : w ∈ Bn n ↔ w.length < n := by
  simp [Bn,mem_bt]

lemma sum_Bn (n : ℕ) (f : List Bool → ℤ) :
    ∑ w ∈ Bn n, f w = ∑ j ∈ Finset.range n, ∑ w ∈ bt j, f w := by
  refine Finset.sum_biUnion ?_
  intro i _ j _ ij
  rw [Function.onFun,Finset.disjoint_left]
  intro s h1 h2
  exact ij (((mem_bt _ _).1 h1).symm.trans ((mem_bt _ _).1 h2))

/-- The words that carry the multiplicities, apart from the images of Q. -/
structure Roots (a b : ℕ) (Z : Finset (List Bool)) : Prop where
  all : ∀ w, mu a b w ≠ 0 → w ∈ Z ∨ ∃ q u, w = Q a b q u
  new : ∀ w ∈ Z, ∀ q u, w ≠ Q a b q u

variable {Z : Finset (List Bool)}

lemma peel (ha : 1 ≤ a) (hb : a < b) (hZ : Roots a b Z) {n : ℕ} {h : List Bool → ℤ}
    (h0 : ∀ w, n ≤ w.length → h w = 0) : ∑ w ∈ Bn n, mu a b w*h w =
    ∑ z ∈ Z, mu a b z*h z+∑ v ∈ Bn n, mu a b v*(h (Q a b true v)+h (Q a b false v)) := by
  classical
  let I (q : Bool) := (Bn n).image (Q a b q)
  have inj (q : Bool) : Function.Injective (Q a b q) := fun _ _ e => (Q_inj ha hb e).2
  have sI (q : Bool) : ∑ w ∈ I q, mu a b w*h w = ∑ v ∈ Bn n, mu a b v*h (Q a b q v) := by
    rw [Finset.sum_image fun _ _ _ _ e => inj q e]
    exact Finset.sum_congr rfl fun v _ => by rw [mu_Q ha hb]
  have d1 : Disjoint (I true) (I false) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨u,-,e1⟩ := Finset.mem_image.1 h1
    obtain ⟨v,-,e2⟩ := Finset.mem_image.1 h2
    exact absurd (Q_inj ha hb (e1.trans e2.symm)).1 (by simp)
  have d2 : Disjoint Z (I true ∪ I false) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_union.1 h2 with h2 | h2 <;> obtain ⟨u,-,e⟩ := Finset.mem_image.1 h2 <;>
      exact hZ.new w h1 _ u e.symm
  have key : ∑ w ∈ Bn n, mu a b w*h w = ∑ w ∈ Z ∪ (I true ∪ I false), mu a b w*h w := by
    have l := Finset.sum_subset (Finset.subset_union_left (s₁ := Bn n)
      (s₂ := Z ∪ (I true ∪ I false))) (f := fun w => mu a b w*h w) fun w _ hw => by
        rw [h0 w (not_lt.1 fun k => hw (mem_Bn.2 k)),mul_zero]
    have r := Finset.sum_subset (Finset.subset_union_right (s₁ := Bn n)
      (s₂ := Z ∪ (I true ∪ I false))) (f := fun w => mu a b w*h w) fun w hw hn => by
        have hw : w ∈ Bn n := (Finset.mem_union.1 hw).resolve_right hn
        by_contra k
        rcases hZ.all w (left_ne_zero_of_mul k) with z | ⟨q,u,rfl⟩
        · exact hn (Finset.mem_union_left _ z)
        · have hu : u ∈ Bn n := mem_Bn.2 (by
            have := Q_len ha hb q u; have := mem_Bn.1 hw; omega)
          have := Finset.mem_image_of_mem (Q a b q) hu
          cases q
          · exact hn (Finset.mem_union_right _ (Finset.mem_union_right _ this))
          · exact hn (Finset.mem_union_right _ (Finset.mem_union_left _ this))
    exact l.trans r.symm
  rw [key,Finset.sum_union d2,Finset.sum_union d1,sI,sI,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

lemma peel_all (ha : 1 ≤ a) (hb : a < b) (hZ : Roots a b Z) {n : ℕ} {h : List Bool → ℤ}
    (h0 : ∀ w, n ≤ w.length → h w = 0) (N : ℕ) : ∑ w ∈ Bn n, mu a b w*h w =
    ∑ k ∈ Finset.range N, ∑ s ∈ bt k, ∑ z ∈ Z, mu a b z*h (Rs a b s z)+
      ∑ s ∈ bt N, ∑ v ∈ Bn n, mu a b v*h (Rs a b s v) := by
  induction N with
  | zero => simp [bt,Rs]
  | succ N ih =>
    rw [ih,Finset.sum_range_succ,add_assoc,sum_snoc,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [peel ha hb hZ (h := fun v => h (Rs a b s v)) fun w hw => h0 _ (by
      have := Rs_len ha hb s w; omega),← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [Rs_snoc,Rs_snoc]; ring

/-! ### The second difference of the complexity -/

lemma pn_sum (n : ℕ) : (pn a b n : ℤ) = ∑ w ∈ bt n, si a b w := by
  classical
  have : {w : List Bool | w.length = n ∧ Sm a b w} = ↑((bt n).filter (Sm a b)) := by
    ext w; simp [mem_bt]
  rw [pn,this,Set.ncard_coe_finset,Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun w _ => (ind_ite Iff.rfl).symm

/-- The second difference of p is the sum of the multiplicities. -/
theorem second (n : ℕ) : (pn a b (n+2) : ℤ)-2*pn a b (n+1)+pn a b n = ∑ w ∈ bt n, mu a b w := by
  have h1 : (pn a b (n+1) : ℤ) = ∑ w ∈ bt n, (si a b (true::w)+si a b (false::w)) := by
    rw [pn_sum,sum_bt]
  have h2 : (pn a b (n+1) : ℤ) = ∑ w ∈ bt n, (si a b (w++[true])+si a b (w++[false])) := by
    rw [pn_sum,sum_snoc]
  have h3 : (pn a b (n+2) : ℤ) = ∑ w ∈ bt n, (si a b (true::(w++[true]))+
      si a b (false::(w++[true]))+(si a b (true::(w++[false]))+si a b (false::(w++[false])))) := by
    rw [pn_sum,sum_bt,sum_snoc]
  have e : (2 : ℤ)*pn a b (n+1) = pn a b (n+1)+pn a b (n+1) := by ring
  rw [e]
  nth_rw 1 [h1]
  rw [h2,h3,pn_sum n,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by unfold mu; ring

lemma twice (f D : ℕ → ℤ) (f0 : f 0 = 1) (f1 : f 1 = 2) (h : ∀ n, f (n+2)-2*f (n+1)+f n = D n)
    (n : ℕ) : f n = 1+n+∑ j ∈ Finset.range n, ((n : ℤ)-j-1)*D j := by
  have key : ∀ n, f n = 1+n+∑ j ∈ Finset.range n, ((n : ℤ)-j-1)*D j ∧
      f (n+1)-f n = 1+∑ j ∈ Finset.range n, D j := by
    intro n
    induction n with
    | zero => simp [f0,f1]
    | succ n ih =>
      obtain ⟨h1,h2⟩ := ih
      constructor
      · rw [Finset.sum_range_succ]
        have : ∑ j ∈ Finset.range n, (((n+1 : ℕ) : ℤ)-j-1)*D j =
            ∑ j ∈ Finset.range n, ((n : ℤ)-j-1)*D j+∑ j ∈ Finset.range n, D j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [this]; push_cast; linear_combination h1+h2
      · rw [Finset.sum_range_succ]; linear_combination h2+h n
  exact (key n).1

/-- p(n) = 1 + n + Σ mu(w)·max(0, n − |w| − 1). -/
theorem pn_mu (ha : 1 ≤ a) (hb : a < b) (n : ℕ) :
    (pn a b n : ℤ) = 1+n+∑ w ∈ Bn n, mu a b w*((n-w.length-1 : ℕ) : ℤ) := by
  have f0 : (pn a b 0 : ℤ) = 1 := by rw [pn_sum]; simp [bt,si_nil]
  have f1 : (pn a b 1 : ℤ) = 2 := by
    rw [pn_sum,sum_bt]; simp [bt,si_letter ha hb]
  rw [twice (fun n => (pn a b n : ℤ)) (fun n => ∑ w ∈ bt n, mu a b w) f0 f1 second n,sum_Bn]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have := Finset.mem_range.1 hj
  rw [(mem_bt _ _).1 hw,Nat.sub_sub,Nat.cast_sub (by omega)]
  push_cast; ring

/-! ### The words with at most one run -/

lemma rl_rep {p : ℕ} (hp : 1 ≤ p) (q : Bool) : DB.rl (replicate p q) = [p] := by
  have := DB.rl_rep_append q [] (by simp) p hp
  rwa [append_nil] at this

lemma one_run {w : List Bool} {p : ℕ} (e : DB.rl w = [p]) : ∃ q, w = replicate p q := by
  obtain ⟨q,-,h,-⟩ := ends (ne_nil e)
  have := wr_rl w q h
  rw [e,wr,wr,append_nil] at this
  exact ⟨q,this.symm⟩

/-- A word with multiplicity ≠ 0 that is not in the image of Q. -/
lemma mu_cases (ha : 1 ≤ a) (hb : a < b) {w : List Bool} (h : mu a b w ≠ 0) :
    w = [] ∨ (∃ q u, w = Q a b q u) ∨
      ∃ p q, w = replicate p q ∧ a+1 < b ∧ (p = a ∨ p+1 = b) := by
  rcases e : DB.rl w with _ | ⟨p,t⟩
  · exact .inl (by_contra fun k => DB.rl_ne_nil k e)
  · rcases t.eq_nil_or_concat with rfl | ⟨m,r,rfl⟩
    · obtain ⟨q,hq⟩ := one_run e
      rw [mu_one ha hb e] at h
      refine .inr (.inr ⟨p,q,hq,?_⟩)
      split_ifs at h <;> omega
    · rw [concat_eq_append] at e
      exact .inr (.inl (mu_ne ha hb e h))

lemma not_Q (ha : 1 ≤ a) (hb : a < b) {w : List Bool} (h : (DB.rl w).length ≤ 1) (q u) :
    w ≠ Q a b q u := by
  rintro rfl
  rw [Q,rl_wr _ _ (rr_pos ha hb u)] at h
  simp [rr] at h

/-- For each string s the words Q…Q(z) contribute between 1 and 3 times what the vertex does. -/
lemma contribution (ha : 1 ≤ a) (hb : a < b) : ∃ Z, Roots a b Z ∧ ∀ (n : ℕ) (s : List Bool),
    ((n-(rn a b s).length-1 : ℕ) : ℤ) ≤
      ∑ z ∈ Z, mu a b z*((n-(Rs a b s z).length-1 : ℕ) : ℤ) ∧
    ∑ z ∈ Z, mu a b z*((n-(Rs a b s z).length-1 : ℕ) : ℤ) ≤
      3*((n-(rn a b s).length-1 : ℕ) : ℤ) := by
  classical
  have q0 (q u) : ([] : List Bool) ≠ Q a b q u := not_Q ha hb (by simp [DB.rl]) q u
  by_cases hab : a+1 < b
  · have qr {p : ℕ} (hp : 1 ≤ p) (c q u) : replicate p c ≠ Q a b q u :=
      not_Q ha hb (by simp [rl_rep hp]) q u
    have b1 : 1 ≤ b-1 := by omega
    have ne (c d : Bool) : replicate a c ≠ replicate (b-1) d := fun e => by
      have := congrArg length e
      simp only [length_replicate] at this; omega
    have ne2 {p : ℕ} (hp : 1 ≤ p) : replicate p true ≠ replicate p false := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hp
      simp [replicate_succ]
    have ne0 {p : ℕ} (hp : 1 ≤ p) (c : Bool) : [] ≠ replicate p c := fun e => by
      have := congrArg length e
      simp only [length_replicate,length_nil] at this; omega
    refine ⟨{[],replicate a true,replicate a false,replicate (b-1) true,replicate (b-1) false},
      ⟨fun w hw => ?_,fun w hw q u => ?_⟩,fun n s => ?_⟩
    · rcases mu_cases ha hb hw with rfl | h | ⟨p,q,rfl,-,h⟩
      · simp
      · exact .inr h
      · left
        rcases h with rfl | h
        · cases q <;> simp
        · obtain rfl : p = b-1 := by omega
          cases q <;> simp
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact q0 q u
      · exact qr ha _ q u
      · exact qr ha _ q u
      · exact qr b1 _ q u
      · exact qr b1 _ q u
    · rw [Finset.sum_insert (by simp [ne0 ha,ne0 b1]),
        Finset.sum_insert (by simp [ne2 ha,ne]),Finset.sum_insert (by simp [ne]),
        Finset.sum_insert (by simp [ne2 b1]),Finset.sum_singleton]
      have ma (c) : mu a b (replicate a c) = 1 := by
        rw [mu_one ha hb (rl_rep ha c)]; split_ifs <;> omega
      have mb (c) : mu a b (replicate (b-1) c) = -1 := by
        rw [mu_one ha hb (rl_rep b1 c)]; split_ifs <;> omega
      have l1 (c) : (rn a b s).length ≤ (Rs a b s (replicate a c)).length := by
        rw [← Rs_nil]; exact (Rs_prefix hb s nil_prefix).length_le
      have l2 (c) : (Rs a b s (replicate a c)).length ≤ (Rs a b s (replicate (b-1) c)).length := by
        refine (Rs_prefix hb s ?_).length_le
        rw [show b-1 = a+(b-1-a) by omega,replicate_add]
        exact prefix_append _ _
      rw [mu_nil ha hb,ma,ma,mb,mb,Rs_nil]
      have := l1 true; have := l1 false; have := l2 true; have := l2 false
      omega
  · refine ⟨{[]},⟨fun w hw => ?_,fun w hw q u => ?_⟩,fun n s => ?_⟩
    · rcases mu_cases ha hb hw with rfl | h | ⟨p,q,-,h,-⟩
      · simp
      · exact .inr h
      · exact absurd h hab
    · rw [Finset.mem_singleton.1 hw]; exact q0 q u
    · rw [Finset.sum_singleton,mu_nil ha hb,Rs_nil]; omega

/-- **The inequality of Cassaigne and Henry**, for 1 ≤ a < b of any parity. -/
theorem ch (ha : 1 ≤ a) (hb : a < b) : CH a b := by
  intro n
  obtain ⟨Z,hZ,hs⟩ := contribution ha hb
  have h1 := pn_mu ha hb n
  rw [peel_all ha hb hZ (h := fun w => ((n-w.length-1 : ℕ) : ℤ)) (fun w hw => by
    have : n-w.length-1 = 0 := by omega
    simp [this]) n] at h1
  have z : ∑ s ∈ bt n, ∑ v ∈ Bn n, mu a b v*((n-(Rs a b s v).length-1 : ℕ) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun s h => Finset.sum_eq_zero fun v _ => ?_
    have := Rs_len ha hb s v
    have l := (mem_bt _ _).1 h
    have : n-(Rs a b s v).length-1 = 0 := by omega
    simp [this]
  rw [z,add_zero] at h1
  have h2 : (PI a b n : ℤ) =
      ∑ k ∈ Finset.range n, ∑ s ∈ bt k, ((n-(rn a b s).length-1 : ℕ) : ℤ) := by
    rw [PI_eq ha hb le_rfl]; push_cast [ln_eq]; rfl
  have lo := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) =>
    Finset.sum_le_sum fun s (_ : s ∈ bt k) => (hs n s).1
  have up := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) =>
    Finset.sum_le_sum fun s (_ : s ∈ bt k) => (hs n s).2
  simp only [← Finset.mul_sum] at up
  rw [← h2] at lo up
  constructor <;> omega

theorem chl (ha : 1 ≤ a) (hb : a < b) : CHl a b := fun n => (ch ha hb n).1

/-! ### Theorems 1 and 3 without a hypothesis -/

open Filter Topology Asymptotics

/-- **Theorem 1**, first part. -/
theorem theorem_one (h : Odds a b) : DD a b < tt a b (k0 a b) ∧ ∀ n : ℕ, 1 ≤ n →
    1/(4*(8*(cc a b*mm a b^2))^tt a b (k0 a b))*(n : ℝ)^(1+tt a b (k0 a b)) ≤ pn a b n :=
  lower h (chl h.one h.lt)
/-- **Theorem 1**: the quotient by n^(1+D) tends to infinity. -/
theorem theorem_one_ratio (h : Odds a b) :
    Tendsto (fun n : ℕ => (pn a b n : ℝ)/(n : ℝ)^(1+DD a b)) atTop atTop :=
  ratio h (chl h.one h.lt)
/-- **Theorem 1**: p(n) is not O(n^(1+D)). -/
theorem theorem_one_not_O (h : Odds a b) :
    ¬(fun n : ℕ => (pn a b n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)^(1+DD a b) :=
  not_O h (chl h.one h.lt)
/-- **Theorem 1** for the letters 1 and 3. -/
theorem theorem_one_three {n : ℕ} (hn : 1 ≤ n) : (n : ℝ)^(2.0025 : ℝ)/130 ≤ pn 1 3 n :=
  one_three (chl le_rfl (by norm_num)) hn
/-- **Theorem 3**: the exact order of p. -/
theorem theorem_three (h : Odds a b) {d : ℝ} (hd : 0 < d) (z : Ph a b d = 0) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      k*(n : ℝ)^(1+d) ≤ pn a b n ∧ (pn a b n : ℝ) ≤ K*(n : ℝ)^(1+d) :=
  h.order (ch h.one h.lt) hd z

end Kol.Oa
#print axioms Kol.Oa.ch
#print axioms Kol.Oa.theorem_one
#print axioms Kol.Oa.theorem_one_ratio
#print axioms Kol.Oa.theorem_one_not_O
#print axioms Kol.Oa.theorem_one_three
#print axioms Kol.Oa.theorem_three
