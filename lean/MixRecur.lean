import MixTower

/-! Sequences built from blocks at every level: linear recurrence and linear complexity. -/
namespace Kol.Perron
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {p m n a i j l d : ℕ}
  {s s' : ℕ → ι} {W : ι → List ι} {c : ℕ → ℕ}

/-- Every word of length n of s stands in every window of length Ln. -/
def LinRec {α : Type*} (s : ℕ → α) : Prop := ∃ L : ℕ, ∀ n ≥ 1, ∀ a d, ∃ e, d ≤ e ∧ e+n ≤ d+L*n ∧
  ∀ j < n, s (e+j) = s (a+j)

lemma LinRec.map {α β : Type*} {s : ℕ → α} (h : LinRec s) (g : α → β) :
    LinRec fun n => g (s n) := by
  obtain ⟨L,h⟩ := h
  refine ⟨L,fun n hn a d => ?_⟩
  obtain ⟨e,x,y,z⟩ := h n hn a d
  exact ⟨e,x,y,fun j hj => congrArg g (z j hj)⟩

/-- The words of length n of s. -/
def Fac {α : Type*} (s : ℕ → α) (n : ℕ) : Set (Fin n → α) :=
  Set.range fun a => fun j : Fin n => s (a+j)

/-- A linearly recurrent sequence has O(n) words of length n. -/
theorem LinRec.complexity {α : Type*} {s : ℕ → α} (h : LinRec s) :
    ∃ L : ℕ, ∀ n ≥ 1, (Fac s n).Finite ∧ (Fac s n).ncard ≤ L*n+1 := by
  classical
  obtain ⟨L,h⟩ := h
  refine ⟨L,fun n hn => ?_⟩
  have sub : Fac s n ⊆ ↑((range (L*n+1)).image fun a => fun j : Fin n => s (a+j)) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨e,-,y,z⟩ := h n hn a 0
    rw [coe_image]
    exact ⟨e,by rw [mem_coe,mem_range]; omega,funext fun j => z j j.2⟩
  refine ⟨(finite_toSet _).subset sub,(Set.ncard_le_ncard sub (finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (card_range _).le

lemma len_add (m n : ℕ) (t : ι) : len M (m+n) t = ∑ z, (M^m) t z*len M n z := by
  unfold len; rw [it_add]; rfl

/-- The integral form of primitivity that lengths of words satisfy. -/
structure Whole (M : Matrix ι ι ℝ) (p : ℕ) : Prop where
  nn : ∀ s t, 0 ≤ M s t
  row : ∀ s, ∃ t, 1 ≤ M s t
  all : ∀ s t, 1 ≤ (M^p) s t
  two : 2 ≤ Fintype.card ι

lemma Whole.prim (h : Whole M p) : Prim M p where
  nn := h.nn
  row s := by obtain ⟨t,ht⟩ := h.row s; exact ⟨t,one_pos.trans_le ht⟩
  pos s t := one_pos.trans_le (h.all s t)

lemma Whole.one (h : Whole M p) (m : ℕ) : ∀ t, 1 ≤ len M m t := by
  induction m with
  | zero => intro t; unfold len; rw [it_zero]
  | succ m ih =>
    intro t
    rw [show m+1 = 1+m by omega,len_add,pow_one]
    obtain ⟨z,hz⟩ := h.row t
    refine (one_le_mul_of_one_le_of_one_le hz (ih z)).trans ?_
    exact single_le_sum (f := fun z => M t z*len M m z)
      (fun z _ => mul_nonneg (h.nn t z) (zero_le_one.trans (ih z))) (mem_univ z)

/-- Lengths grow without bound. -/
lemma Whole.big (h : Whole M p) (i : ℕ) : ∀ m ≥ p*i, ∀ t, (2:ℝ)^i ≤ len M m t := by
  induction i with
  | zero => intro m _ t; rw [pow_zero]; exact h.one m t
  | succ i ih =>
    intro m hm t
    rw [Nat.mul_succ] at hm
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ m by omega)
    rw [len_add]
    have two : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast h.two
    calc _ ≤ (Fintype.card ι : ℝ)*2^i := by
          rw [_root_.pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_right two (by positivity)
      _ = ∑ _z : ι, (2:ℝ)^i := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun z _ => by
          have x := ih r (by omega) z
          have y := h.all t z
          have : (0:ℝ) < 2^i := by positivity
          nlinarith

section
variable [Nonempty ι]

lemma Whole.compare (h : Whole M p) : ∃ H : ℝ, 0 ≤ H ∧ ∀ m t t',
    len M (p+m) t ≤ H*len M (p+m) t' := by
  obtain ⟨x,hx⟩ := Finite.exists_max fun z : ι × ι => (M^p) z.1 z.2
  have H0 : 0 ≤ (M^p) x.1 x.2 := zero_le_one.trans (h.all _ _)
  refine ⟨_,H0,fun m t t' => ?_⟩
  rw [len_add,len_add,mul_sum]
  refine sum_le_sum fun z _ => ?_
  have L := zero_le_one.trans (h.one m z)
  calc _ ≤ (M^p) x.1 x.2*len M m z := mul_le_mul_of_nonneg_right (hx (t,z)) L
    _ ≤ (M^p) x.1 x.2*((M^p) t' z*len M m z) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left L (h.all t' z)) H0

/-- A level whose block lengths are between n and Kn. -/
lemma Whole.level (h : Whole M p) : ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ m, ∀ t,
    (n:ℝ) ≤ len M m t ∧ len M m t ≤ K*n := by
  classical
  obtain ⟨H,H0,hH⟩ := h.compare
  obtain ⟨x,hx⟩ := Finite.exists_max fun z : Fin (p+1) × ι => len M z.1 z.2
  obtain ⟨y,hy⟩ := Finite.exists_max fun z : ι => len M 1 z
  have R0 := zero_le_one.trans (h.one 1 y)
  obtain ⟨K,hK⟩ := exists_nat_ge (max (len M x.1 x.2) (len M 1 y*H))
  refine ⟨K,fun n hn => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ex : ∃ m, ∀ t, (n:ℝ) ≤ len M m t := ⟨p*n,fun t => le_trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) (h.big n _ le_rfl t)⟩
  refine ⟨Nat.find ex,fun t => ⟨Nat.find_spec ex t,?_⟩⟩
  rcases Nat.lt_or_ge (Nat.find ex) (p+1) with w | w
  · have a := hx (⟨_,w⟩,t)
    have b := (le_max_left _ _).trans hK
    have c : (0:ℝ) ≤ K := Nat.cast_nonneg K
    exact (a.trans b).trans (le_mul_of_one_le_right c n1)
  · have q := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
    push Not at q
    obtain ⟨t',ht'⟩ := q
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show p ≤ Nat.find ex-1 by omega)
    rw [show Nat.find ex = 1+(p+r) by omega,len_add,pow_one]
    rw [hr] at ht'
    calc _ ≤ ∑ z, M t z*(H*n) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          ((hH r z t').trans (mul_le_mul_of_nonneg_left ht'.le H0)) (h.nn t z)
      _ = len M 1 t*(H*n) := by
          rw [← sum_mul]; congr 1
          rw [show (1:ℕ) = 1+0 from rfl,len_add,pow_one]
          exact sum_congr rfl fun z _ => by unfold len; rw [it_zero,mul_one]
      _ ≤ len M 1 y*(H*n) := mul_le_mul_of_nonneg_right (hy t) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
                    ((le_max_right _ _).trans hK) (by positivity)

omit [Nonempty ι] [DecidableEq ι] in
lemma Par.upper {B : ℕ} (A : Par M s s' W c) (hB : ∀ t, (W t).length ≤ B) (i j : ℕ) :
    c (i+j) ≤ c i+j*B := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,A.suc,Nat.succ_mul]; have := hB (s' (i+j)); omega

omit [Nonempty ι] [DecidableEq ι] in
/-- Equal pairs of symbols carry equal words. -/
lemma Par.pair (A : Par M s s' W c) (h0 : s' j = s' i) (h1 : s' (j+1) = s' (i+1)) (x : ℕ)
    (hx : c i+x < c (i+2)) : s (c j+x) = s (c i+x) := by
  have a := A.suc i
  have b := A.suc (i+1)
  have a' := A.suc j
  rw [h0] at a'
  rcases Nat.lt_or_ge x (W (s' i)).length with w | w
  · have u := A.at' i x w
    have v := A.at' j x (by rw [h0]; exact w)
    rw [h0,u] at v
    exact (Option.some.inj v).symm
  · have w' : x-(W (s' i)).length < (W (s' (i+1))).length := by
      rw [show i+2 = i+1+1 from rfl] at hx; omega
    have u := A.at' (i+1) _ w'
    have v := A.at' (j+1) _ (by rw [h1]; exact w')
    rw [h1,u] at v
    have e := Option.some.inj v
    rw [show c (i+1)+(x-(W (s' i)).length) = c i+x by omega,
      show c (j+1)+(x-(W (s' i)).length) = c j+x by omega] at e
    exact e.symm

variable {κ : Type*} {sq : κ → ℕ → ι}

omit [Nonempty ι] [DecidableEq ι] in
lemma maxlen (W : ι → List ι) : ∃ B, ∀ t, (W t).length ≤ B :=
  ⟨∑ t, (W t).length,fun t => single_le_sum (f := fun t => (W t).length)
    (fun _ _ => Nat.zero_le _) (mem_univ t)⟩

omit [Nonempty ι] in
/-- Every symbol recurs with bounded gaps. -/
lemma sym_rec (h : Whole M p) (T : Fam M sq) (z : κ) : ∃ G, ∀ t d, ∃ e, d ≤ e ∧ e ≤ d+G ∧
    sq z e = t := by
  obtain ⟨z',W,c,A⟩ := T.pow p z
  obtain ⟨B,hB⟩ := maxlen W
  refine ⟨2*B,fun t d => ?_⟩
  obtain ⟨i,x,y⟩ := A.floor h.prim d
  have mem : t ∈ W (sq z' (i+1)) := by
    by_contra no
    have := A.cnt (sq z' (i+1)) (Pi.single t 1)
    rw [mulVec_single_one] at this
    have e : ((W (sq z' (i+1))).map (Pi.single t (1:ℝ))).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact Pi.single_eq_of_ne (fun q => no (by rw [← q]; exact hu)) _
    rw [e] at this
    have q := h.all (sq z' (i+1)) t
    rw [show (M^p).col t (sq z' (i+1)) = (M^p) (sq z' (i+1)) t from rfl] at this
    linarith
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
  have a := A.at' (i+1) j hj
  rw [List.getElem?_eq_getElem hj,e] at a
  have s1 := A.suc i
  have b1 := hB (sq z' i)
  have b2 := hB (sq z' (i+1))
  exact ⟨c (i+1)+j,by omega,by omega,(Option.some.inj a).symm⟩

omit [Nonempty ι] in
/-- Every pair of neighbours recurs with bounded gaps. -/
lemma pair_one (h : Whole M p) (T : Fam M sq) (z : κ) (i : ℕ) : ∃ G, ∀ d, ∃ e, d ≤ e ∧ e ≤ d+G ∧
    sq z e = sq z i ∧ sq z (e+1) = sq z (i+1) := by
  obtain ⟨z',W,c,A⟩ := T.pow (p*(i+2)) z
  obtain ⟨B,hB⟩ := maxlen W
  obtain ⟨G,hG⟩ := sym_rec h T z'
  refine ⟨B+G*B+i,fun d => ?_⟩
  obtain ⟨k,x,y⟩ := A.floor h.prim d
  obtain ⟨e,e1,e2,e3⟩ := hG (sq z' 0) (k+1)
  have long : i+2 ≤ (W (sq z' 0)).length := by
    have := h.big (i+2) _ le_rfl (sq z' 0)
    rw [← A.length] at this
    have w : 2^(i+2) ≤ (W (sq z' 0)).length := by exact_mod_cast this
    exact (Nat.lt_two_pow_self (n := i+2)).le.trans w
  have look (j : ℕ) (hj : j < i+2) : sq z (c e+j) = sq z j := by
    have u := A.at' 0 j (by omega)
    have v := A.at' e j (by rw [e3]; omega)
    rw [e3,u,A.zero,Nat.zero_add] at v
    exact (Option.some.inj v).symm
  have m := A.mono e1
  have t := A.upper hB (k+1) (e-(k+1))
  rw [Nat.add_sub_of_le e1] at t
  have t' : (e-(k+1))*B ≤ G*B := Nat.mul_le_mul_right _ (by omega)
  have s1 := A.suc k
  have b1 := hB (sq z' k)
  exact ⟨c e+i,by omega,by omega,look i (by omega),look (i+1) (by omega)⟩

omit [Nonempty ι] in
lemma pair_rec [Finite κ] (h : Whole M p) (T : Fam M sq) : ∃ G, ∀ z i d, ∃ e, d ≤ e ∧ e ≤ d+G ∧
    sq z e = sq z i ∧ sq z (e+1) = sq z (i+1) := by
  classical
  have key (x : κ × ι × ι) : ∃ G, ∀ i, sq x.1 i = x.2.1 → sq x.1 (i+1) = x.2.2 → ∀ d, ∃ e,
      d ≤ e ∧ e ≤ d+G ∧ sq x.1 e = x.2.1 ∧ sq x.1 (e+1) = x.2.2 := by
    by_cases w : ∃ i, sq x.1 i = x.2.1 ∧ sq x.1 (i+1) = x.2.2
    · obtain ⟨i,a,b⟩ := w
      obtain ⟨G,hG⟩ := pair_one h T x.1 i
      rw [a,b] at hG
      exact ⟨G,fun _ _ _ => hG⟩
    · exact ⟨0,fun i a b => absurd ⟨i,a,b⟩ w⟩
  choose g hg using key
  obtain ⟨C,hC⟩ := (Set.finite_range g).bddAbove
  refine ⟨C,fun z i d => ?_⟩
  obtain ⟨e,a,b,u⟩ := hg (z,sq z i,sq z (i+1)) i rfl rfl d
  have := hC (Set.mem_range_self (z,sq z i,sq z (i+1)))
  exact ⟨e,a,by omega,u⟩

/-- Sequences built from blocks at every level are linearly recurrent. -/
theorem linrec [Finite κ] (h : Whole M p) (T : Fam M sq) (z : κ) : LinRec (sq z) := by
  obtain ⟨K,hK⟩ := h.level
  obtain ⟨G,hG⟩ := pair_rec h T
  refine ⟨2*K+G*K+1,fun n hn a d => ?_⟩
  obtain ⟨m,hm⟩ := hK n hn
  obtain ⟨z',W,c,A⟩ := T.pow m z
  have lo t : n ≤ (W t).length := by
    have := (hm t).1; rw [← A.length] at this; exact_mod_cast this
  have hi t : (W t).length ≤ K*n := by
    have := (hm t).2; rw [← A.length] at this; exact_mod_cast this
  obtain ⟨i,i1,i2⟩ := A.floor h.prim a
  obtain ⟨k,k1,k2⟩ := A.floor h.prim d
  obtain ⟨e,e1,e2,e3,e4⟩ := hG z' i (k+1)
  have m1 := A.mono e1
  have t := A.upper hi (k+1) (e-(k+1))
  rw [Nat.add_sub_of_le e1] at t
  have t' : (e-(k+1))*(K*n) ≤ G*(K*n) := Nat.mul_le_mul_right _ (by omega)
  have s1 := A.suc k
  have b1 := hi (sq z' k)
  have s2 := A.suc i
  have b2 := hi (sq z' i)
  have s3 := A.suc (i+1)
  have b3 := lo (sq z' (i+1))
  have ex : (2*K+G*K+1)*n = 2*(K*n)+G*(K*n)+n := by ring
  refine ⟨c e+(a-c i),by omega,by rw [ex]; omega,fun j hj => ?_⟩
  have := A.pair e3 e4 (a-c i+j) (by rw [show i+2 = i+1+1 from rfl]; omega)
  rw [show c e+(a-c i)+j = c e+(a-c i+j) by omega,this]
  congr 1
  omega

#print axioms linrec
#print axioms LinRec.complexity
end
end Kol.Perron
