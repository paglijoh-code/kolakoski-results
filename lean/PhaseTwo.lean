import PhaseOne
import FinLong
import StripPower
import AgeDiff
import HistCount
import Mathlib.Analysis.SpecificLimits.Basic

/-! strip-phases, second theorem: the phases of given cycles that occur in the late rows, and
polynomially many disjoint copies of every word with every legal branch
(results/structure/strip-phases). -/
namespace Kol.Stp
open List Set Function Filter
open Kol.OM (Lg MinSub)
open Kol.FS (Ms)
variable {A : ℕ → Set (ℤ → Bool)} {p L i j h l m n r s e a b k x G : ℕ} {W g : List Bool}

/-! ### Disjoint placement -/

/-- Each request has copies in every slot of length G of its own region. Then all requests can be
met by pairwise disjoint copies. -/
lemma greedy (Q : ℕ → ℕ → Prop) (st : ℕ → ℕ) (lG : l ≤ G)
    (H : ∀ i < n, ∀ t ≤ n, ∃ v ≥ st i+t*(2*G), v+l ≤ st i+t*(2*G)+G ∧ Q i v) :
    ∀ m ≤ n, ∃ v : ℕ → ℕ, (∀ i < m, Q i (v i)) ∧
      ∀ i < m, ∀ j < i, v i+l ≤ v j ∨ v j+l ≤ v i := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨id,fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro mn
    obtain ⟨v,v1,v2⟩ := ih (by omega)
    let f : ℕ → ℕ := fun i => (v i+l-1-st m)/(2*G)
    obtain ⟨t,ht,hf⟩ : ∃ t ∈ Finset.range (m+1), t ∉ (Finset.range m).image f := by
      by_contra! q
      have := (Finset.card_le_card (fun t ht => q t ht)).trans Finset.card_image_le
      rw [Finset.card_range,Finset.card_range] at this
      omega
    have tm := Finset.mem_range.1 ht
    obtain ⟨w,w1,w2,w3⟩ := H m (by omega) t (by omega)
    have away (i : ℕ) (hi : i < m) : w+l ≤ v i ∨ v i+l ≤ w := by
      by_contra! q
      refine hf (Finset.mem_image.2 ⟨i,Finset.mem_range.2 hi,?_⟩)
      refine Nat.div_eq_of_lt_le ?_ ?_
      · omega
      · rw [Nat.succ_mul]; omega
    refine ⟨fun i => if i = m then w else v i,fun i hi => ?_,fun i hi j hj => ?_⟩
    · by_cases c : i = m
      · subst c; simpa using w3
      · simpa [c] using v1 i (by omega)
    · have c : j ≠ m := by omega
      by_cases d : i = m
      · simpa [c,d] using away j (by omega)
      · simpa [c,d] using v2 i (by omega) j hj

/-- Pairwise disjoint copies in [a,b], one for each request: a word of length l with its first
h bits. -/
def Fits (a b l h : ℕ) {n : ℕ} (word bits : Fin n → List Bool) : Prop :=
  ∃ v : Fin n → ℕ, (∀ i, a ≤ v i ∧ v i+l ≤ b ∧ seg (v i) (v i+l) = word i ∧
      phs h (v i) = bits i) ∧ ∀ i j, i ≠ j → v i+l ≤ v j ∨ v j+l ≤ v i

lemma fits {word bits : Fin n → List Bool} (s e : Fin n → ℕ) (lG : l ≤ G)
    (lo : ∀ i, a ≤ s i) (hi : ∀ i, e i ≤ b) (room : ∀ i, s i+(2*n+1)*G ≤ e i)
    (H : ∀ i, ∀ x ≥ s i, x+G ≤ e i →
      ∃ v ≥ x, v+l ≤ x+G ∧ seg v (v+l) = word i ∧ phs h v = bits i) :
    Fits a b l h word bits := by
  obtain ⟨v,v1,v2⟩ := greedy (n := n)
    (fun i v => ∀ q : i < n, a ≤ v ∧ v+l ≤ b ∧ seg v (v+l) = word ⟨i,q⟩ ∧ phs h v = bits ⟨i,q⟩)
    (fun i => if q : i < n then s ⟨i,q⟩ else 0) lG (fun i q t ht => by
      rw [dite_eq_left q]
      have r := room ⟨i,q⟩
      have t1 : t*(2*G) ≤ n*(2*G) := Nat.mul_le_mul_right _ ht
      have t2 : (2*n+1)*G = n*(2*G)+G := by ring
      obtain ⟨v,a1,a2,a3,a4⟩ := H ⟨i,q⟩ (s ⟨i,q⟩+t*(2*G)) (Nat.le_add_right _ _) (by omega)
      have := lo ⟨i,q⟩
      have := hi ⟨i,q⟩
      exact ⟨v,a1,a2,fun _ => ⟨by omega,by omega,a3,a4⟩⟩) n le_rfl
  refine ⟨fun i => v i,fun i => v1 i i.2 i.2,fun i j c => ?_⟩
  rcases Nat.lt_or_gt_of_ne (fun q => c (Fin.ext q)) with d | d
  · exact (v2 j j.2 i d).symm
  · exact v2 i i.2 j d

/-! ### Growth -/

lemma wider (w : a+3 ≤ b) (t : ℕ) : (2:ℝ)+(4/3)^t ≤ (P^[t] b:ℝ)-P^[t] a := by
  have (t : ℕ) : P^[t] a+3 ≤ P^[t] b ∧ (2:ℝ)+(4/3)^t ≤ (P^[t] b:ℝ)-P^[t] a := by
    induction t with
    | zero =>
      have : (a:ℝ)+3 ≤ b := by exact_mod_cast w
      simp only [iterate_zero,id_eq,pow_zero]
      exact ⟨w,by linarith⟩
    | succ t ih =>
      obtain ⟨u1,u2⟩ := ih
      have g := Ages.spread (g := 1) (show P^[t] a ≤ P^[t] b by omega) one_pos
      rw [iterate_one] at g
      simp only [iterate_succ_apply']
      refine ⟨by omega,?_⟩
      have : 4*P^[t] b+3*P (P^[t] a) ≤ 3*P (P^[t] b)+4*P^[t] a+2 := by omega
      have : (4*P^[t] b+3*P (P^[t] a):ℝ) ≤ 3*P (P^[t] b)+4*P^[t] a+2 := by exact_mod_cast this
      rw [pow_succ]
      linarith
  exact (this t).2

lemma beats {α : ℝ} (hα : α < Real.log (4/3)/Real.log 2) (M G k : ℕ) :
    ∀ᶠ j : ℕ in atTop, 2*((2*(M*((2:ℝ)^(j+2))^α)+1)*G) ≤ (4/3)^(j-k) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have r0 : (0:ℝ) < 2^α := Real.rpow_pos_of_pos two_pos _
  have r1 : (2:ℝ)^α < 4/3 := by
    rw [← Real.log_lt_log_iff r0 (by norm_num),Real.log_rpow two_pos]
    exact (lt_div_iff₀ l2).1 hα
  have t1 : Tendsto (fun j : ℕ => ((2:ℝ)^α/(4/3))^j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one (by norm_num)]; exact r1)
  have t2 : Tendsto (fun j : ℕ => ((3:ℝ)/4)^j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t3 := (t1.const_mul (4*M*((2:ℝ)^α)^2*G*(4/3)^k)).add (t2.const_mul (2*G*(4/3:ℝ)^k))
  rw [mul_zero,mul_zero,add_zero] at t3
  filter_upwards [t3.eventually (gt_mem_nhds one_pos),eventually_ge_atTop k] with j hj kj
  have e : ((2:ℝ)^(j+2))^α = (2^α)^j*(2^α)^2 := by
    rw [← pow_add,← Real.rpow_natCast,← Real.rpow_mul two_pos.le,mul_comm,
      Real.rpow_mul two_pos.le,Real.rpow_natCast]
  have q : (0:ℝ) < (4/3)^j := by positivity
  have q' : (0:ℝ) < (4/3)^k := by positivity
  have f : ((4:ℝ)/3)^(j-k)*(4/3)^k = (4/3)^j := by rw [← pow_add,Nat.sub_add_cancel kj]
  have f2 : ((3:ℝ)/4)^j*(4/3)^j = 1 := by rw [← mul_pow]; norm_num
  have f3 : ((2:ℝ)^α/(4/3))^j*(4/3)^j = (2^α)^j := by
    rw [← mul_pow,div_mul_cancel₀ _ (by norm_num)]
  refine le_of_mul_le_mul_right ?_ q'
  rw [f,e]
  have := mul_le_mul_of_nonneg_right hj.le q.le
  calc _ = (4*M*((2:ℝ)^α)^2*G*(4/3)^k)*(((2:ℝ)^α/(4/3))^j*(4/3)^j)+
        (2*G*(4/3:ℝ)^k)*(((3:ℝ)/4)^j*(4/3)^j) := by rw [f3,f2]; ring
    _ ≤ _ := by linarith

/-! ### Offsets -/

/-- Offsets e modulo p such that some row n contains a word of length L of A (n+e). -/
def Offsets (A : ℕ → Set (ℤ → Bool)) (p L : ℕ) : Set ℕ :=
  {e | e < p ∧ ∃ n v, Kol.u n ≤ v ∧ v+L ≤ Kol.u (n+1) ∧ seg v (v+L) ∈ Lg (A (n+e))}

lemma Cycle.offset (C : Cycle A p) (i j : ℕ) : ∃ e < p, A (j+e) = A i := by
  refine ⟨(i+(p-1)*j)%p,Nat.mod_lt _ C.pos,?_⟩
  rw [← C.mod (j+_),← C.mod i]
  congr 1
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' C.pos
  rw [Nat.add_sub_cancel]
  calc (j+(i+c*j)%(c+1))%(c+1) = (j+(i+c*j))%(c+1) := by rw [Nat.add_mod_mod]
    _ = (i+(c+1)*j)%(c+1) := by congr 1; ring
    _ = i%(c+1) := Nat.add_mul_mod_self_left _ _ _

lemma Cycle.offsets_of (C : Cycle A p) {v : ℕ} (a : Kol.u j ≤ v) (b : v+L ≤ Kol.u (j+1))
    (w : seg v (v+L) ∈ Lg (A i)) : ∃ e ∈ Offsets A p L, A (j+e) = A i := by
  obtain ⟨e,ep,he⟩ := C.offset i j
  exact ⟨e,⟨ep,j,v,a,b,by rw [he]; exact w⟩,he⟩

lemma row_of (h : Kol.u m ≤ a) : ∃ n ≥ m, Kol.u n ≤ a ∧ a < Kol.u (n+1) := by
  have ex : ∃ n, a < Kol.u n := ⟨a,by have := Pairs.u_ge a; omega⟩
  classical
  have s := Nat.find_spec ex
  have lt : m < Nat.find ex := by
    by_contra q
    have := Pairs.row_mono (not_lt.1 q)
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' (Nat.zero_lt_of_lt lt)
  have := Nat.find_min ex (m := n) (by omega)
  rw [hn] at s lt
  exact ⟨n,by omega,not_lt.1 this,s⟩

lemma u_succ (n : ℕ) : Kol.u (n+1) = P (Kol.u n) := iterate_succ_apply' P n 2

lemma Cycle.offsets_nonempty (C : Cycle A p) (L : ℕ) : (Offsets A p L).Nonempty := by
  obtain ⟨y,hy⟩ := (C.min 0).ne
  obtain ⟨a,a1,a2⟩ := FS.late_word (w := TT.wd y 0 (2*L)) (OM.wd_mem_Lg (C.sub 0 hy) _ _)
    (Kol.u (3*L))
  rw [TT.length_wd] at a2
  have w : seg a (a+2*L) ∈ Lg (A 0) := by rw [a2]; exact OM.wd_mem_Lg hy _ _
  obtain ⟨n,n1,n2,n3⟩ := row_of a1
  by_cases c : a+L ≤ Kol.u (n+1)
  · obtain ⟨e,he,-⟩ := C.offsets_of n2 c
      (DZ.Lg_infix (FS.seg_infix le_rfl (by omega) (by omega)) w)
    exact ⟨e,he⟩
  · have g := Pairs.P_extra (Kol.u (n+1))
    have := Pairs.u_ge (n+1)
    rw [← u_succ] at g
    obtain ⟨e,he,-⟩ := C.offsets_of (j := n+1) (v := Kol.u (n+1)) (L := L) le_rfl (by omega)
      (DZ.Lg_infix (FS.seg_infix (by omega) (by omega) (by omega)) w)
    exact ⟨e,he⟩

/-- Different phases have no common word of length L. -/
def Apart (A : ℕ → Set (ℤ → Bool)) (L : ℕ) : Prop :=
  ∀ i j, ∀ w ∈ Lg (A i), w ∈ Lg (A j) → L ≤ w.length → A i = A j

lemma Cycle.exists_apart (C : Cycle A p) : ∃ L, Apart A L := by
  let f : ℕ → Ms FC.Yh := fun i => ⟨A i,C.sub i,C.min i⟩
  have fin : (range f).Finite := ((Finset.range p).finite_toSet.image f).subset (by
    rintro _ ⟨i,rfl⟩
    exact ⟨i%p,Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ C.pos)),
      Subtype.ext (C.mod i)⟩)
  obtain ⟨L,hL⟩ := FS.separate _ fin
  exact ⟨L,fun i j w a b c => congrArg Subtype.val
    (hL (f i) ⟨i,rfl⟩ (f j) ⟨j,rfl⟩ ⟨w,a,b,c⟩)⟩

/-! ### The theorem -/

/-- Length L is good for the cycle: at locked steps exchanged words of length L do not occur,
and different phases have no common word of length L. -/
structure Good (A : ℕ → Set (ℤ → Bool)) (L : ℕ) : Prop where
  three : 3 ≤ L
  long : Long A L
  apart : Apart A L

/-- One length is good for finitely many cycles. -/
theorem exists_good {ι : Type*} [Finite ι] {A : ι → ℕ → Set (ℤ → Bool)} {p : ι → ℕ}
    (C : ∀ c, Cycle (A c) (p c)) : ∃ L, ∀ c, Good (A c) L := by
  choose f hf using fun c => (C c).exists_long
  choose q hq using fun c => (C c).exists_apart
  obtain ⟨M,hM⟩ := (Set.finite_range f).bddAbove
  obtain ⟨N,hN⟩ := (Set.finite_range q).bddAbove
  refine ⟨3+M+N,fun c => ⟨by omega,(hf c).mono ?_,fun i j w a b k => hq c i j w a b ?_⟩⟩
  · have := hM ⟨c,rfl⟩; omega
  · have := hN ⟨c,rfl⟩; omega

/-- Part 1, the phases: a word of length l ≥ L of a phase lies wholly in row j only if that phase
is A (j+e) for an offset e. -/
theorem Cycle.only_offsets (C : Cycle A p) (hl : L ≤ l) {v : ℕ} (a : Kol.u j ≤ v)
    (b : v+l ≤ Kol.u (j+1)) (w : seg v (v+l) ∈ Lg (A i)) :
    ∃ e ∈ Offsets A p L, A (j+e) = A i :=
  C.offsets_of a (by omega) (DZ.Lg_infix (FS.seg_infix le_rfl (by omega) (by omega)) w)

/-- Part 3, the tree: a legal branch over a word of A i continues with both bits exactly at the
heights t with i+t free. -/
theorem Cycle.legal_tree (C : Cycle A p) (H : Good A L) (k : L ≤ W.length) (h : W ∈ Lg (A i)) :
    Tree (fun t => Free A (i+t)) {g | Leg A i g W} where
  root := trivial
  parent _ _ l := (leg_snoc.1 l).1
  both _ l f c := C.leg_free h l f c
  one _ l f := C.leg_locked H.long k h l f

/-- Part 3, first differences: the columns of two occurrences of a word of A i first differ at a
height t with i+t free. -/
theorem Cycle.differ_free (C : Cycle A p) (H : Good A L) (k : L ≤ W.length) (h : W ∈ Lg (A i))
    {u v t : ℕ} (hu : seg u (u+W.length) = W) (hv : seg v (v+W.length) = W)
    (same : ∀ s < t, (P^[s] u).bodd = (P^[s] v).bodd) (diff : (P^[t] u).bodd ≠ (P^[t] v).bodd) :
    Free A (i+t) :=
  C.first_difference H.long k h hu hv ((Hist.phs_iff t).2 same) diff

section family
variable {ι : Type*} [Finite ι] {A : ι → ℕ → Set (ℤ → Bool)} {p : ι → ℕ}

/-- A region in which the words of a phase have copies in every slot. -/
lemma supply_family (C : ∀ c, Cycle (A c) (p c)) (H : ∀ c, Good (A c) L) (hl : L ≤ l) (h : ℕ) :
    ∃ G ≥ l, ∀ c i W g, W.length = l → g.length = h → W ∈ Lg (A c i) → Leg (A c) i g W →
      ∀ x, 1 ≤ x → seg x (x+G) ∈ Lg (A c i) →
        ∃ v ≥ x, v+l ≤ x+G ∧ seg v (v+l) = W ∧ phs h v = g := by
  choose f hf using fun c => (C c).supply_all (H c).long hl h
  obtain ⟨M,hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨l+M,Nat.le_add_right _ _,fun c i W g a b d e x x1 w => ?_⟩
  exact hf c i W g a b d e x (x+(l+M)) x1 (by have := hM ⟨c,rfl⟩; omega) w

/-- One witness block for every offset, expanded to a late row. -/
lemma witness (C : ∀ c, Cycle (A c) (p c)) (H : ∀ c, Good (A c) L) : ∃ k, ∀ j ≥ k, ∀ c,
    ∀ e ∈ Offsets (A c) (p c) L, ∃ a b, Kol.u j ≤ a ∧ b ≤ Kol.u (j+1) ∧ a+L ≤ b ∧
      (2:ℝ)+(4/3)^(j-k) ≤ (b:ℝ)-a ∧ seg a b ∈ Lg (A c (j+e)) := by
  have one (c : ι) (e : ℕ) : ∃ k v, e ∈ Offsets (A c) (p c) L →
      Kol.u k ≤ v ∧ v+L ≤ Kol.u (k+1) ∧ seg v (v+L) ∈ Lg (A c (k+e)) := by
    by_cases q : e ∈ Offsets (A c) (p c) L
    · obtain ⟨-,k,v,h⟩ := q
      exact ⟨k,v,fun _ => h⟩
    · exact ⟨0,0,fun h => absurd h q⟩
  choose f v hv using one
  choose N hN using fun c => ((Finset.range (p c)).finite_toSet.image (f c)).bddAbove
  obtain ⟨k,hk⟩ := (Set.finite_range N).bddAbove
  refine ⟨k,fun j hj c e he => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hv c e he
  have le : f c e ≤ k := (hN c ⟨e,Finset.mem_coe.2 (Finset.mem_range.2 he.1),rfl⟩).trans
    (hk ⟨c,rfl⟩)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le.trans hj)
  obtain ⟨g1,g2⟩ := (C c).follows (H c).long le_rfl h3 t
  have r (i : ℕ) : P^[t] (Kol.u i) = Kol.u (i+t) := Pairs.row_iter i t
  refine ⟨P^[t] (v c e),P^[t] (v c e+L),?_,?_,g1,?_,?_⟩
  · rw [← r]; exact P_iter_mono t h1
  · rw [show f c e+t+1 = f c e+1+t by omega,← r]; exact P_iter_mono t h2
  · refine le_trans ?_ (wider (Nat.add_le_add_left (H c).three _) t)
    gcongr
    · norm_num
    · omega
  · rwa [show f c e+t+e = f c e+e+t by omega]

/-- What a request asks for: an offset of a cycle, a word of length l of the phase i+e and a
legal branch of h bits over it. -/
def Asks (A : ι → ℕ → Set (ℤ → Bool)) (p : ι → ℕ) (L l h : ℕ) (i : ι → ℕ → ℕ) (c : ι) (e : ℕ)
    (W g : List Bool) : Prop :=
  e ∈ Offsets (A c) (p c) L ∧ W ∈ Lg (A c (i c e+e)) ∧ W.length = l ∧
    Leg (A c) (i c e+e) g W ∧ g.length = h

omit [Finite ι] in
lemma place (Gl : l ≤ G) (i s e' : ι → ℕ → ℕ)
    (hG : ∀ c i W g, W.length = l → g.length = h → W ∈ Lg (A c i) → Leg (A c) i g W →
      ∀ x, 1 ≤ x → seg x (x+G) ∈ Lg (A c i) →
        ∃ v ≥ x, v+l ≤ x+G ∧ seg v (v+l) = W ∧ phs h v = g) (a1 : 1 ≤ a)
    (reg : ∀ c, ∀ e ∈ Offsets (A c) (p c) L, a ≤ s c e ∧ e' c e ≤ b ∧
      s c e+(2*n+1)*G ≤ e' c e ∧ seg (s c e) (e' c e) ∈ Lg (A c (i c e+e)))
    (c : Fin n → ι) (e : Fin n → ℕ) (W g : Fin n → List Bool)
    (R : ∀ q, Asks A p L l h i (c q) (e q) (W q) (g q)) : Fits a b l h W g := by
  refine fits (fun q => s (c q) (e q)) (fun q => e' (c q) (e q)) (G := G) Gl
    (fun q => (reg _ _ (R q).1).1) (fun q => (reg _ _ (R q).1).2.1)
    (fun q => (reg _ _ (R q).1).2.2.1) fun q x x1 x2 => ?_
  obtain ⟨r1,r2,r3,r4,r5⟩ := R q
  obtain ⟨s1,-,-,s4⟩ := reg _ _ r1
  exact hG _ _ _ _ r3 r5 r2 r4 x (by omega)
    (DZ.Lg_infix (FS.seg_infix x1 (by omega) x2) s4)

/-- **Part 1.** In every late row j all words of length l of the phases j+e, e an offset, occur with
all legal branches of h bits, and up to M·(u j)^α requests, over all given cycles together, have
pairwise disjoint copies wholly in the row. -/
theorem rows (C : ∀ c, Cycle (A c) (p c)) (H : ∀ c, Good (A c) L) (l0 : L ≤ l) (h M : ℕ) {α : ℝ}
    (α0 : 0 < α) (hα : α < Real.log (4/3)/Real.log 2) : ∃ J, ∀ j ≥ J, ∀ n : ℕ,
    (n:ℝ) ≤ M*(Kol.u j:ℝ)^α → ∀ (c : Fin n → ι) (e : Fin n → ℕ) (W g : Fin n → List Bool),
      (∀ q, Asks A p L l h (fun _ _ => j) (c q) (e q) (W q) (g q)) →
        Fits (Kol.u j) (Kol.u (j+1)) l h W g := by
  obtain ⟨G,Gl,hG⟩ := supply_family C H l0 h
  obtain ⟨k,hk⟩ := witness C H
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (beats hα M G k)
  refine ⟨J+k,fun j hj n hn c e W g R => ?_⟩
  have big := hJ j (by omega)
  have w (c : ι) (e : ℕ) : ∃ a b, e ∈ Offsets (A c) (p c) L → Kol.u j ≤ a ∧ b ≤ Kol.u (j+1) ∧
      a+L ≤ b ∧ (2:ℝ)+(4/3)^(j-k) ≤ (b:ℝ)-a ∧ seg a b ∈ Lg (A c (j+e)) := by
    by_cases q : e ∈ Offsets (A c) (p c) L
    · obtain ⟨a,b,h⟩ := hk j (by omega) c e q
      exact ⟨a,b,fun _ => h⟩
    · exact ⟨0,0,fun h => absurd h q⟩
  choose s t hs using w
  refine place Gl _ s t hG (by have := Pairs.u_ge j; omega) (fun c e he => ?_) c e W g R
  obtain ⟨h1,h2,-,h4,h5⟩ := hs c e he
  refine ⟨h1,h2,?_,h5⟩
  have up : (Kol.u j:ℝ)^α ≤ ((2:ℝ)^(j+2))^α := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ α0.le
    exact_mod_cast (Strips.uBound j).trans (Nat.pow_le_pow_right two_pos (by omega))
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have G0 : (0:ℝ) ≤ G := Nat.cast_nonneg _
  have n2 := hn.trans (mul_le_mul_of_nonneg_left up M0)
  have : (2*(n:ℝ)+1)*G ≤ (2*(M*((2:ℝ)^(j+2))^α)+1)*G := by gcongr
  have pos : (0:ℝ) ≤ (2*(n:ℝ)+1)*G := by positivity
  have : ((s c e+(2*n+1)*G:ℕ):ℝ) ≤ t c e := by push_cast; linarith
  exact_mod_cast this

/-- **Part 2.** For every late x, in row j, each offset e has a phase j+e or j+1+e whose words
have the same abundance in the strip from x to P(x). -/
theorem strips (C : ∀ c, Cycle (A c) (p c)) (H : ∀ c, Good (A c) L) (l0 : L ≤ l) (h M : ℕ) {α : ℝ}
    (α0 : 0 < α) (hα : α < Real.log (4/3)/Real.log 2) : ∃ X, ∀ x ≥ X, ∀ j, Kol.u j ≤ x →
    x < Kol.u (j+1) → ∃ τ : ι → ℕ → ℕ, (∀ c e, τ c e = j ∨ τ c e = j+1) ∧ ∀ n : ℕ,
      (n:ℝ) ≤ M*(x:ℝ)^α → ∀ (c : Fin n → ι) (e : Fin n → ℕ) (W g : Fin n → List Bool),
        (∀ q, Asks A p L l h τ (c q) (e q) (W q) (g q)) → Fits x (P x) l h W g := by
  obtain ⟨G,Gl,hG⟩ := supply_family C H l0 h
  obtain ⟨k,hk⟩ := witness C H
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (beats hα M G k)
  refine ⟨Kol.u (J+k),fun x hx j j1 j2 => ?_⟩
  have hj : J+k ≤ j := by
    by_contra q
    have := Pairs.row_mono (show j+1 ≤ J+k by omega)
    omega
  have big := hJ j (by omega)
  have w (c : ι) (e : ℕ) : ∃ i a b, (i = j ∨ i = j+1) ∧ (e ∈ Offsets (A c) (p c) L → x ≤ a ∧
      b ≤ P x ∧ (4/3:ℝ)^(j-k) ≤ 2*((b:ℝ)-a) ∧ seg a b ∈ Lg (A c (i+e))) := by
    by_cases q : e ∈ Offsets (A c) (p c) L
    swap
    · exact ⟨j,0,0,Or.inl rfl,fun h => absurd h q⟩
    obtain ⟨a,b,h1,h2,h3,h4,h5⟩ := hk j (by omega) c e q
    have L3 := (H c).three
    have ux : Kol.u (j+1) ≤ P x := by rw [u_succ]; exact P_mono j1
    by_cases d : b-a ≤ 2*(b-max a x)
    · refine ⟨j,max a x,b,Or.inl rfl,fun _ => ⟨le_max_right _ _,h2.trans ux,?_,?_⟩⟩
      · have : b+2*max a x ≤ 2*b+a := by omega
        have : (b:ℝ)+2*(max a x:ℕ) ≤ 2*b+a := by exact_mod_cast this
        linarith
      · exact DZ.Lg_infix (FS.seg_infix (le_max_left _ _) (by omega) le_rfl) h5
    · have ax : a < min x b := by omega
      have half : b-a < 2*(min x b-a) := by omega
      have len : a+L ≤ min x b := by
        have M0 : (0:ℝ) ≤ M*((2:ℝ)^(j+2))^α := by positivity
        have G0 : (0:ℝ) ≤ G := Nat.cast_nonneg _
        have := mul_nonneg M0 G0
        have : (2*G+a:ℝ) ≤ b := by linarith
        have : 2*G+a ≤ b := by exact_mod_cast this
        omega
      obtain ⟨-,f⟩ := (C c).follows (H c).long len
        (DZ.Lg_infix (FS.seg_infix le_rfl ax.le (min_le_right _ _)) h5) 1
      rw [iterate_one] at f
      have g := FS.P_step_ge ax.le
      refine ⟨j+1,P a,P (min x b),Or.inr rfl,fun _ => ⟨?_,P_mono (min_le_left _ _),?_,?_⟩⟩
      · have := P_mono h1
        rw [← u_succ] at this
        omega
      · have : b+2*P a ≤ 2*P (min x b)+a := by omega
        have : (b:ℝ)+2*P a ≤ 2*P (min x b)+a := by exact_mod_cast this
        linarith
      · rwa [show j+1+e = j+e+1 by omega]
  choose τ s t hτ hs using w
  refine ⟨τ,hτ,fun n hn c e W g R => ?_⟩
  refine place Gl τ s t hG (by have := Pairs.u_ge j; omega) (fun c e he => ?_) c e W g R
  obtain ⟨h1,h2,h4,h5⟩ := hs c e he
  refine ⟨h1,h2,?_,h5⟩
  have up : (x:ℝ)^α ≤ ((2:ℝ)^(j+2))^α := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ α0.le
    exact_mod_cast j2.le.trans (Strips.uBound (j+1))
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have G0 : (0:ℝ) ≤ G := Nat.cast_nonneg _
  have n2 := hn.trans (mul_le_mul_of_nonneg_left up M0)
  have : (2*(n:ℝ)+1)*G ≤ (2*(M*((2:ℝ)^(j+2))^α)+1)*G := by gcongr
  have : ((s c e+(2*n+1)*G:ℕ):ℝ) ≤ t c e := by push_cast; linarith
  exact_mod_cast this
/-- A legal branch can be continued to any length. -/
lemma Cycle.leg_ext {A : ℕ → Set (ℤ → Bool)} {p : ℕ} (C : Cycle A p) (h : W ∈ Lg (A i))
    (l : Leg A i g W) (m : ℕ) : ∃ g', g'.length = m ∧ Leg A i (g++g') W := by
  induction m with
  | zero => exact ⟨[],rfl,by rwa [append_nil]⟩
  | succ m ih =>
    obtain ⟨g',a,b⟩ := ih
    obtain ⟨c,hc⟩ := C.some (leg_mem h b)
    exact ⟨g'++[c],by rw [length_append,a]; rfl,by rw [← append_assoc]; exact leg_snoc.2 ⟨b,hc⟩⟩

/-- In every late row each word of a contributing phase has a copy with strictly later copies in
the same row whose columns first differ from its column at every prescribed free height. -/
theorem later_witnesses (C : ∀ c, Cycle (A c) (p c)) (H : ∀ c, Good (A c) L) (l0 : L ≤ l) (h : ℕ) :
    ∃ J, ∀ j ≥ J, ∀ c, ∀ e ∈ Offsets (A c) (p c) L, ∀ W ∈ Lg (A c (j+e)), W.length = l →
      ∃ v ≥ Kol.u j, v+l ≤ Kol.u (j+1) ∧ seg v (v+l) = W ∧ ∀ t < h, Free (A c) (j+e+t) →
        ∃ w ≥ v+l, w+l ≤ Kol.u (j+1) ∧ seg w (w+l) = W ∧ phs t w = phs t v ∧
          (P^[t] w).bodd ≠ (P^[t] v).bodd := by
  have q0 : 0 < Real.log (4/3)/Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)
  let N := (List.finite_length_eq Bool h).toFinset
  obtain ⟨J,hJ⟩ := rows C H l0 h N.card (half_pos q0) (half_lt_self q0)
  refine ⟨J,fun j hj c e he W hW wl => ?_⟩
  classical
  let F := N.filter fun g => Leg (A c) (j+e) g W
  have mem (g : List Bool) : g ∈ F ↔ g.length = h ∧ Leg (A c) (j+e) g W := by
    rw [Finset.mem_filter,Set.Finite.mem_toFinset]; exact Iff.rfl
  let f : Fin F.card → List Bool := fun q => (F.equivFin.symm q).1
  have hf (q) : f q ∈ F := (F.equivFin.symm q).2
  have hs (g) (hg : g ∈ F) : ∃ q, f q = g :=
    ⟨F.equivFin ⟨g,hg⟩,by change (F.equivFin.symm (F.equivFin ⟨g,hg⟩)).1 = g; simp⟩
  have size : ((F.card:ℕ):ℝ) ≤ N.card*(Kol.u j:ℝ)^(Real.log (4/3)/Real.log 2/2) := by
    have a : (F.card:ℝ) ≤ N.card := by exact_mod_cast Finset.card_filter_le _ _
    have b : (1:ℝ) ≤ (Kol.u j:ℝ)^(Real.log (4/3)/Real.log 2/2) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ Kol.u j by have := Pairs.u_ge j; omega))
        (half_pos q0).le
    exact a.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) b)
  obtain ⟨v,v1,v2⟩ := hJ j hj F.card size (fun _ => c) (fun _ => e) (fun _ => W) f fun q =>
    ⟨he,hW,wl,((mem _).1 (hf q)).2,((mem _).1 (hf q)).1⟩
  obtain ⟨g0,g1,g2⟩ := (C c).leg_ext (g := []) hW trivial h
  obtain ⟨q0,-⟩ := hs g0 ((mem _).2 ⟨g1,g2⟩)
  have : Nonempty (Fin F.card) := ⟨q0⟩
  obtain ⟨m,hm⟩ := Finite.exists_min v
  obtain ⟨a1,a2,a3,a4⟩ := v1 m
  refine ⟨v m,a1,a2,a3,fun t th fr => ?_⟩
  have leg := ((mem _).1 (hf m)).2
  rw [← a4] at leg
  have cut (x : ℕ) (n : ℕ) (hn : n ≤ h) : phs h x = phs n x++(phs h x).drop n := by
    conv_lhs => rw [← take_append_drop n (phs h x),take_phs hn]
  rw [cut _ t th.le] at leg
  have leg1 := (leg_append.1 leg).1
  have leg2 := (C c).leg_free hW leg1 (by rwa [length_phs]) (!(P^[t] (v m)).bodd)
  obtain ⟨g',b1,b2⟩ := (C c).leg_ext hW leg2 (h-(t+1))
  obtain ⟨q,hq⟩ := hs _ ((mem _).2 ⟨by
    rw [length_append,length_append,length_phs,b1,length_singleton]; omega,b2⟩)
  obtain ⟨c1,c2,c3,c4⟩ := v1 q
  rw [hq,cut _ (t+1) th] at c4
  have c5 := (append_inj c4 (by simp [length_phs])).1
  rw [phs_snoc] at c5
  obtain ⟨c6,c7⟩ := append_inj c5 (by simp only [length_phs])
  have c8 : (P^[t] (v q)).bodd ≠ (P^[t] (v m)).bodd := by
    rw [(cons.inj c7).1]; exact Bool.not_ne_self _
  have L3 := (H c).three
  have ne : q ≠ m := fun z => c8 (by rw [z])
  have le := hm q
  refine ⟨v q,?_,c2,c3,c6,c8⟩
  rcases v2 q m ne with z | z
  · omega
  · exact z
end family

end Kol.Stp
#print axioms Kol.Stp.rows
#print axioms Kol.Stp.strips
#print axioms Kol.Stp.later_witnesses
#print axioms Kol.Stp.exists_good
#print axioms Kol.Stp.Cycle.offsets_nonempty
#print axioms Kol.Stp.Cycle.legal_tree
#print axioms Kol.Stp.Cycle.differ_free
#print axioms Kol.Stp.Cycle.only_offsets
