import LastStrip

/-! last-in-strip, the single-length consequence, and the shared transition count. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset Filter
variable {a b c x y z r q n m N t i j k M D d lo hi : ℕ} {F' : ℕ → ℕ → Prop}
  {S : Finset (ℕ × ℕ)}

lemma last_finite (n : ℕ) : {x | LastStart n x}.Finite := by
  apply Set.Finite.of_finite_image _ (last_bij n).injOn
  rw [(last_bij n).image_eq]
  exact words_finite n (S := FinWords n) fun w hw => hw.1

lemma last_card (n : ℕ) : {x | LastStart n x}.ncard = F n := by
  rw [← (last_bij n).injOn.ncard_image,(last_bij n).image_eq]
  rfl

lemma LastStart.succ (h : LastStart n x) : LastStart (n+1) x := fun g =>
  h (g.sub le_rfl (by omega) (by omega))

lemma LastStart.pred (h : LastStart n (x+1)) : LastStart (n+1) x := fun g =>
  h (g.sub (by omega) (by omega) (by omega))

/-- New last starts are counted by the first difference. -/
theorem new_starts (T : Finset ℕ) (h : ∀ x ∈ T, ¬ LastStart n x ∧ LastStart (n+1) x) :
    F n+T.card ≤ F (n+1) := by
  classical
  let A := (last_finite n).toFinset
  have e : A.card = F n := by
    rw [← last_card n,Set.ncard_eq_toFinset_card _ (last_finite n)]
  have dis : Disjoint A T := disjoint_left.mpr fun x hx hT =>
    (h x hT).1 ((last_finite n).mem_toFinset.mp hx)
  rw [← e,← card_union_of_disjoint dis]
  apply count_F
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact LastStart.succ ((last_finite n).mem_toFinset.mp hx)
  · exact (h x hx).2

lemma F_mono (n : ℕ) : F n ≤ F (n+1) := by
  have := new_starts (n := n) ∅ (by simp)
  simpa using this

/-- Between a cut outside L_n and a later one inside it lies a transition. -/
lemma transition (xy : x < y) (hx : ¬ LastStart n x) (hy : LastStart n y) :
    ∃ i, x ≤ i ∧ i < y ∧ ¬ LastStart n i ∧ LastStart (n+1) i := by
  classical
  have ex : ∃ v, x < v ∧ LastStart n v := ⟨y,xy,hy⟩
  obtain ⟨p,q⟩ := Nat.find_spec ex
  have le : Nat.find ex ≤ y := Nat.find_min' ex ⟨xy,hy⟩
  have no : ¬ LastStart n (Nat.find ex-1) := by
    rcases Nat.eq_or_lt_of_le (show x ≤ Nat.find ex-1 by omega) with e | e
    · rwa [← e]
    · exact fun g => Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega) ⟨e,g⟩
  refine ⟨Nat.find ex-1,by omega,by omega,no,LastStart.pred ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

/-- d+1 disjoint increasing segments, each with a transition, give F(n)+d+1 ≤ F(n+1). -/
theorem segments {f g : ℕ → ℕ} (lt : ∀ k < m, f k < g k) (ord : ∀ k, k+1 < m → g k ≤ f (k+1))
    (out : ∀ k < m, ¬ LastStart n (f k)) (inn : ∀ k < m, LastStart n (g k)) :
    F n+m ≤ F (n+1) := by
  classical
  have ex (k) (hk : k < m) := transition (lt k hk) (out k hk) (inn k hk)
  choose! i lo hi no yes using ex
  have far (s : ℕ) : ∀ k, k+s+1 < m → g k ≤ f (k+s+1) := by
    induction s with
    | zero => exact fun k h => ord k h
    | succ s ih =>
      intro k h
      have a := ih k (by omega)
      have b := lt (k+s+1) (by omega)
      have c := ord (k+s+1) h
      exact a.trans (b.le.trans c)
  have mono (k s) (hs : s < m) (l : k < s) : i k < i s := by
    have a := far (s-k-1) k (by omega)
    rw [show k+(s-k-1)+1 = s by omega] at a
    have := hi k (by omega)
    have := lo s hs
    omega
  have := new_starts ((range m).image i) (n := n) (by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have hk := mem_range.mp hk
    exact ⟨no k hk,yes k hk⟩)
  rwa [card_image_of_injOn,card_range] at this
  intro k hk s hs e
  have hk := mem_range.mp (mem_coe.mp hk)
  have hs := mem_range.mp (mem_coe.mp hs)
  rcases lt_trichotomy k s with l | l | l
  · have := mono k s hs l; omega
  · exact l
  · have := mono s k hk l; omega

/-- Disjoint members of a short range include one of length at most n. -/
lemma short_member (s : Family F' lo hi S) (le : lo ≤ hi) (h : hi < lo+S.card*(n+1)) :
    ∃ p ∈ S, p.2 ≤ p.1+n := by
  classical
  by_contra! no
  have dis : (S : Set (ℕ × ℕ)).PairwiseDisjoint fun p => Ioc p.1 p.2 := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro x hx hy
    have a := mem_Ioc.mp hx
    have b := mem_Ioc.mp hy
    have := s.apart p hp q hq ne
    omega
  have sub : S.biUnion (fun p => Ioc p.1 p.2) ⊆ Ioc lo hi := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    have a := mem_Ioc.mp hx
    have := s.lo p hp
    have := s.hi p hp
    exact mem_Ioc.mpr (by omega)
  have c := card_le_card sub
  rw [card_biUnion dis,Nat.card_Ioc] at c
  have : S.card*(n+1) ≤ ∑ p ∈ S, (Ioc p.1 p.2).card := by
    rw [← smul_eq_mul]
    apply card_nsmul_le_sum
    intro p hp
    have := no p hp
    rw [Nat.card_Ioc]; omega
  omega

lemma member_start (s : Family (fun x z => ¬ Hit 0 x z) lo hi S) {p : ℕ × ℕ} (hp : p ∈ S)
    (h : p.2 ≤ p.1+n) : LastStart n p.1 := fun g => s.bad p hp (g.sub le_rfl (s.lt p hp).le h)

/-- For a fixed range of cuts, long enough words have no later copy. -/
lemma fixed_cuts (u : Unbounded) (A : ℕ) : ∃ N, ∀ n ≥ N, ∀ a ≤ A, LastStart n a := by
  obtain ⟨A',h⟩ := strip_many u 1
  obtain ⟨S,s,c⟩ := h (max A A') (le_max_right _ _)
  obtain ⟨p,hp⟩ := card_pos.mp c
  have := s.lo p hp
  have := s.lt p hp
  have := le_max_left A A'
  exact ⟨p.2,fun n hn a ha g => s.bad p hp (g.sub (by omega) (by omega) (by omega))⟩

lemma iter_large (k a : ℕ) : a ≤ P^[k] a := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_P _)

/-- Expanding a later copy k times keeps the word after the iterated cut. -/
lemma expand_hit (ha : 1 ≤ a) (k : ℕ) : ∀ r, Hit (r+k) a (a+n) →
    Hit r (P^[k] a) (P^[k] a+n) := by
  induction k with
  | zero => exact fun r h => h
  | succ k ih =>
    intro r h
    have g := ih (r+1) (by rwa [show r+1+k = r+(k+1) by omega])
    have le := iter_large k a
    rw [Function.iterate_succ_apply']
    have p := (hit_pad (by omega) (Nat.le_add_right _ _)).mpr g
    have q := SQ.P_add_ge (show P^[k] a ≤ P^[k] a+n by omega)
    exact p.sub (by show P (P^[k] a)-1 ≤ _; omega) (by omega)
      (by show _ ≤ P (P^[k] a+n)+1; omega)

lemma iter_double (k a : ℕ) : P^[k] a ≤ 2^k*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    have := double (P^[k] a)
    nlinarith

/-- If F(n+1) ≤ F(n)+d with d ≤ D, no word after a cut a ≤ Mn has a later match through d bits. -/
theorem no_match (u : Unbounded) (M D : ℕ) : ∃ N, ∀ n ≥ N, ∀ d ≤ D, F (n+1) ≤ F n+d →
    ∀ a ≤ M*n, ¬ Hit d a (a+n) := by
  obtain ⟨A,hA⟩ := strip_many u (2^(D+1)*M+1)
  obtain ⟨N,hN⟩ := fixed_cuts u (A+1)
  refine ⟨N+1,fun n hn d hd le a ha hit => ?_⟩
  have big : A+1 < a := by
    by_contra! l
    exact hN n (by omega) a l (hit.weaken (Nat.zero_le d))
  have ex (k) (hk : k < d+1) : ∃ y, P^[k] a < y ∧ y ≤ P^[k+1] a ∧ LastStart n y := by
    have ge := iter_large k a
    obtain ⟨S,s,c⟩ := hA (P^[k] a) (by omega)
    have out : ¬ LastStart n (P^[k] a) := fun g =>
      g (expand_hit (by omega) k 0 (hit.weaken (by omega)))
    have up : P (P^[k] a) ≤ 2^(D+1)*M*n := by
      rw [← Function.iterate_succ_apply' P k a]
      calc _ ≤ 2^(k+1)*a := iter_double _ _
        _ ≤ 2^(D+1)*(M*n) := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) ha
        _ = _ := by ring
    obtain ⟨p,hp,l⟩ := short_member (n := n) s (le_P _) (by nlinarith)
    have st := member_start s hp l
    have a1 := s.lo p hp
    have a2 := s.lt p hp
    have a3 := s.hi p hp
    refine ⟨p.1,lt_of_le_of_ne a1 (fun e => out (by rwa [e])),?_,st⟩
    rw [Function.iterate_succ_apply']
    omega
  choose! g lt le' inn using ex
  have := segments (n := n) (m := d+1) (f := fun k => P^[k] a) (g := g) lt
    (fun k h => le' k (by omega)) (fun k hk g =>
      g (expand_hit (by omega) k 0 (hit.weaken (by omega)))) inn
  omega

/-- A word occurs at most 2^d times at cuts through Mn. -/
theorem occurrences (h : ∀ a ≤ M, ¬ Hit d a (a+n)) (w : List Bool) :
    ((range (M+1)).filter fun a => seg a (a+n) = w).card ≤ 2^d := by
  classical
  have inj : Set.InjOn (fun a (j : Fin d) => (P^[j] a).bodd)
      ((range (M+1)).filter fun a => seg a (a+n) = w : Finset ℕ) := by
    have key (a b) (ha : a ≤ M) (e : seg a (a+n) = w) (e' : seg b (b+n) = w)
        (f : (fun j : Fin d => (P^[j] a).bodd) = fun j : Fin d => (P^[j] b).bodd) : ¬ a < b := by
      intro l
      refine h a ha ⟨b,l,by rw [Nat.add_sub_cancel_left,e,e'],?_⟩
      unfold phs
      apply List.map_congr_left
      intro j hj
      exact (congrFun f ⟨j,List.mem_range.mp hj⟩).symm
    intro a ha b hb f
    obtain ⟨a1,a2⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨b1,b2⟩ := mem_filter.mp (mem_coe.mp hb)
    have a1 := mem_range.mp a1
    have b1 := mem_range.mp b1
    have p := key a b (by omega) a2 b2 f
    have q := key b a (by omega) b2 a2 f.symm
    omega
  calc _ ≤ (univ : Finset (Fin d → Bool)).card := card_le_card_of_injOn _ (by simp) inj
    _ = 2^d := by simp

/-- The case d = 0. No other copy on either side. -/
theorem zero_unique (h : ∀ a ≤ M, ¬ Hit 0 a (a+n)) (ha : a ≤ M) : Single a (a+n) := by
  intro c ne v
  have w := v.word
  rw [Nat.add_sub_cancel_left] at w
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · exact h c (by omega) (hit_word.mpr ⟨a,l,w.symm⟩)
  · exact h a ha (hit_word.mpr ⟨c,l,w⟩)

/-- The case d = 1. Two copies start at cuts of opposite parity. -/
theorem one_parity (h : ∀ a ≤ M, ¬ Hit 1 a (a+n)) (ha : a ≤ M) (l : a < c)
    (w : seg c (c+n) = seg a (a+n)) : c.bodd ≠ a.bodd := fun e =>
  h a ha ⟨c,l,by rwa [Nat.add_sub_cancel_left],by rw [phs_succ,phs_succ,e]; rfl⟩

/-- The single-length consequence of the note. -/
theorem single_length (u : Unbounded) (M D : ℕ) : ∃ N, ∀ n ≥ N, F (n+1)-F n ≤ D →
    (∀ a ≤ M*n, ¬ Hit (F (n+1)-F n) a (a+n)) ∧
    (∀ w, ((range (M*n+1)).filter fun a => seg a (a+n) = w).card ≤ 2^(F (n+1)-F n)) ∧
    (F (n+1) = F n → ∀ a ≤ M*n, Single a (a+n)) := by
  obtain ⟨N,h⟩ := no_match u M D
  refine ⟨N,fun n hn hd => ?_⟩
  have g := h n hn _ hd (by have := F_mono n; omega)
  refine ⟨g,occurrences g,fun e a ha => zero_unique (M := M*n) ?_ ha⟩
  rwa [e,Nat.sub_self] at g

#print axioms single_length
#print axioms one_parity
#print axioms segments
end Kol.Pairs
