import FrFork

/-! early-forks, Sections 1 to 4: the scale D_j, the closure lemma, the finite test for a fork at t. -/
namespace Kol.Ef
open List Function Filter Kol.Hist Kol.Fr
variable {i j m n t p q x y : ℕ}

/-! ### The scale -/

/-- D_j: D_0 = 1, D_{j+1} = P(D_j)+1. -/
def Ds (j : ℕ) : ℕ := Fr.F^[j] 1

lemma Ds_zero : Ds 0 = 1 := rfl
lemma Ds_succ (j : ℕ) : Ds (j+1) = Fr.F (Ds j) := iterate_succ_apply' _ _ _
lemma Ds_pos (j : ℕ) : 1 ≤ Ds j := by
  cases j with
  | zero => exact le_rfl
  | succ j => rw [Ds_succ]; exact F_pos _
lemma Ds_lt (h : i < j) : Ds i < Ds j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := F_big (Ds j)
    rw [Ds_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with l | l
    · exact (ih l).trans this
    · rwa [l]
lemma Ds_mono (h : i ≤ j) : Ds i ≤ Ds j := by
  rcases h.lt_or_eq with l | l
  · exact (Ds_lt l).le
  · rw [l]

/-- m+⌊m/3⌋+1 ≤ F(m) ≤ 2m+1. -/
lemma F_bounds (m : ℕ) : m+m/3+1 ≤ Fr.F m ∧ Fr.F m ≤ 2*m+1 := by
  have := P_growth (Nat.zero_le m)
  have : P 0 = 0 := rfl
  have := P_sub_le (Nat.zero_le m)
  unfold Fr.F; omega

/-- (2). -/
theorem Ds_bounds (j : ℕ) : (4/3:ℝ)^j ≤ Ds j ∧ Ds j ≤ 2^(j+1)-1 := by
  constructor
  · induction j with
    | zero => simp [Ds_zero]
    | succ j ih =>
      have := (F_bounds (Ds j)).1
      rw [← Ds_succ] at this
      have : 4*Ds j ≤ 3*Ds (j+1) := by omega
      have : (4:ℝ)*Ds j ≤ 3*Ds (j+1) := by exact_mod_cast this
      rw [pow_succ]; linarith
  · induction j with
    | zero => simp [Ds_zero]
    | succ j ih =>
      have := (F_bounds (Ds j)).2
      rw [← Ds_succ] at this
      have := Nat.one_le_two_pow (n := j+1)
      rw [pow_succ]; omega

/-- J_t: the least j such that two of the cuts 0, …, D_j fork at t; ⊤ if no two cuts fork at t. -/
noncomputable def J (t : ℕ) : ℕ∞ := least {j | ft t ≤ (Ds j:ℕ)}

lemma ft_le (h : Fork t x y) (hx : x ≤ n) (hy : y ≤ n) : ft t ≤ n := least_le ⟨x,y,hx,hy,h⟩

lemma ft_top (h : ∀ x y, ¬ Fork t x y) : ft t = ⊤ := by
  by_contra c
  obtain ⟨n,⟨x,y,-,-,f⟩,-⟩ := least_finite c
  exact h x y f

lemma ft_iff : ft t ≤ n ↔ ∃ x y, x ≤ n ∧ y ≤ n ∧ Fork t x y := by
  constructor
  · intro h
    obtain ⟨m,⟨x,y,hx,hy,f⟩,e⟩ := least_finite (S := {f | ∃ x y, x ≤ f ∧ y ≤ f ∧ Fork t x y})
      (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
    have : (m:ℕ∞) ≤ n := e ▸ h
    have := Nat.cast_le.1 this
    exact ⟨x,y,hx.trans this,hy.trans this,f⟩
  · rintro ⟨x,y,hx,hy,f⟩; exact ft_le f hx hy

/-- J_t is the least j such that two of the cuts 0, …, D_j fork at t. -/
theorem J_iff : J t ≤ j ↔ ∃ x y, x ≤ Ds j ∧ y ≤ Ds j ∧ Fork t x y := by
  rw [← ft_iff]
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := least_finite (S := {j | ft t ≤ (Ds j:ℕ)}) (ne_top_of_le_ne_top (ENat.natCast_ne_top j) h)
    have : (i:ℕ∞) ≤ j := e ▸ h
    exact le_trans hi (Nat.cast_le.2 (Ds_mono (Nat.cast_le.1 this)))
  · exact fun h => least_le h

lemma J_top : J t = ⊤ ↔ ∀ x y, ¬ Fork t x y := by
  constructor
  · intro h x y f
    have : J t ≤ (max x y:ℕ) := J_iff.2 ⟨x,y,(le_max_left _ _).trans (big _),(le_max_right _ _).trans (big _),f⟩
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    by_contra c
    obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.1 c
    obtain ⟨x,y,-,-,f⟩ := J_iff.1 hn.ge
    exact h x y f
where big (n : ℕ) : n ≤ Ds n := by have := F_iter_big 1 n; unfold Ds; omega

/-- The cuts 0 and 1 differ in the first digit. -/
lemma two_le_ft (ht : 1 ≤ t) : (1:ℕ) < ft t := by
  refine lt_least fun f hf => ?_
  obtain ⟨x,y,hx,hy,h⟩ := hf
  by_contra! c
  have := phs_le ht h.1
  have b : x.bodd = y.bodd := (phs_iff 1).1 this 0 (by omega)
  have ne := h.ne
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ : x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by omega
  all_goals simp at b

lemma one_le_J (ht : 1 ≤ t) : 1 ≤ J t := by
  by_contra! c
  have : J t ≤ (0:ℕ) := by rw [Order.lt_one_iff] at c; rw [c]; exact le_rfl
  obtain ⟨x,y,hx,hy,f⟩ := J_iff.1 this
  exact (two_le_ft ht).not_ge (ft_le f hx hy)

/-! ### Crossing a letter -/

/-- The maps g_a on strings (the first argument is a bound for the length). -/
def gs : ℕ → Bool → List Bool → List Bool
  | 0,_,_ => []
  | _+1,_,[] => []
  | n+1,a,b :: v => (!b) :: (gs n b)^[val a] v

lemma step (h : k x = k y) : phs t (x+1) = phs t (y+1) ↔ phs t x = phs t y := Dek.phs_step_iff h

/-- (6): c_t(p+1) = g_a(c_t(p)), a the letter after the cut p. -/
theorem crossing (t p : ℕ) : phs t (p+1) = gs t (k p) (phs t p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    have go : ∀ r ≤ val (k p), phs t (P p+r) = (gs t p.bodd)^[r] (phs t (P p)) := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ir =>
        intro hr
        rw [← Nat.add_assoc,ih,ir (by omega),PL.k_run (by omega),iterate_succ_apply']
    rw [phs_succ,phs_succ,P_succ,go _ le_rfl,Nat.bodd_succ]
    rfl

/-- g_1 and g_2 are bijections on the strings of each length. -/
theorem gs_bij (n : ℕ) (a : Bool) : Set.BijOn (gs n a) {w | w.length = n} {w | w.length = n} := by
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ _ => rfl,fun x hx y hy _ => ?_,fun x hx => ⟨[],rfl,(List.length_eq_zero_iff.1 hx).symm⟩⟩
    exact (List.length_eq_zero_iff.1 hx).trans (List.length_eq_zero_iff.1 hy).symm
  | succ n ih =>
    have it := fun b => (ih b).iterate (val a)
    refine ⟨fun x hx => ?_,fun x hx y hy e => ?_,fun x hx => ?_⟩
    · match x, hx with
      | b :: v, hx => exact congrArg (·+1) ((it b).mapsTo (Nat.succ.inj hx))
    · match x, y, hx, hy, e with
      | b :: v, c :: w, hx, hy, e =>
        obtain ⟨e1,e2⟩ := List.cons.inj e
        obtain rfl : b = c := by simpa using e1
        rw [(it b).injOn (Nat.succ.inj hx) (Nat.succ.inj hy) e2]
    · match x, hx with
      | c :: w, hx =>
        obtain ⟨v,hv,e⟩ := (it (!c)).surjOn (Nat.succ.inj hx)
        refine ⟨(!c) :: v,congrArg (·+1) hv,?_⟩
        change (!(!c)) :: _ = _
        rw [e,Bool.not_not]

/-! ### The closure lemma -/

lemma digit (ht : 1 ≤ t) (h : phs t x = phs t y) : x.bodd = y.bodd := (phs_iff t).1 h 0 (by omega)

lemma phs_next : phs (t+1) x = phs (t+1) y ↔ x.bodd = y.bodd ∧ phs t (P x) = phs t (P y) := by
  rw [phs_succ,phs_succ,List.cons.injEq]

/-- Along equal letters. -/
lemma walk (h : phs t x = phs t y) {l : ℕ} (e : ∀ i < l, k (x+i) = k (y+i)) :
    ∀ i ≤ l, phs t (x+i) = phs t (y+i) := by
  intro i
  induction i with
  | zero => intro _; exact h
  | succ i ih => intro hi; exact (step (e i (by omega))).2 (ih (by omega))

/-- Lemma 6. -/
theorem closure (ht : 1 ≤ t) (hm : 1 ≤ m)
    (free : ∀ x y, x ≤ Fr.F m → y ≤ Fr.F m → ¬ Fork t x y)
    (old : ∀ p, 1 ≤ p → p ≤ Fr.F m → ∃ r, 1 ≤ r ∧ r ≤ m ∧ phs t p = phs t r) :
    ∀ p q, phs t p = phs t q → Col p = Col q := by
  have M2 : 2 ≤ Fr.F m := by have := F_big m; omega
  have hT : ∀ x y, x ≤ Fr.F m → y ≤ Fr.F m → phs t x = phs t y → phs t (P x) = phs t (P y) := by
    intro x y hx hy e
    by_contra c
    exact free x y hx hy ⟨e,fun h => c (phs_next.1 h).2⟩
  have PM : ∀ s ≤ m, P s < Fr.F m := fun s hs => Nat.lt_succ_of_le (P_mono hs)
  -- the images of the edges below M
  have img : ∀ y < Fr.F m, ∀ r < val (k y), ∃ z < Fr.F m, phs t (P y+r) = phs t z ∧ k (P y+r) = k z := by
    intro y hy r hr
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · have v : val (k 0) = 1 := by decide +kernel
      obtain rfl : r = 0 := by omega
      exact ⟨0,by omega,rfl,rfl⟩
    rcases Nat.eq_zero_or_pos r with rfl | r0
    · obtain ⟨s,s1,s2,e⟩ := old y y0 hy.le
      refine ⟨P s,PM s s2,hT _ _ hy.le (by have := F_big m; omega) e,?_⟩
      rw [Nat.add_zero,k_P,k_P,digit ht e]
    · have v := PL.val_le_two (k y)
      obtain ⟨s,s1,s2,e⟩ := old (y+1) (by omega) hy
      have e' := hT _ _ hy (by have := F_big m; omega) e
      have ps := PM s s2
      have p1 := le_P s
      have py := P_succ y
      have a := SQ.k_pred_P s1
      have b := SQ.k_pred_P (show 1 ≤ y+1 by omega)
      rw [show P (y+1)-1 = P y+r by omega] at b
      have c : k (P y+r) = k (P s-1) := by rw [a,b,digit ht e]
      refine ⟨P s-1,by omega,?_,c⟩
      refine (step c).1 ?_
      rwa [show P y+r+1 = P (y+1) by omega,show P s-1+1 = P s by omega]
  -- all of K
  have all : ∀ n, Fr.F m ≤ n → (∀ x < n, ∃ y < Fr.F m, phs t x = phs t y ∧ k x = k y) ∧
      ∀ x ≤ n, ∃ y ≤ Fr.F m, phs t x = phs t y ∧ phs t (P x) = phs t (P y) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨fun x hx => ⟨x,hx,rfl,rfl⟩,fun x hx => ⟨x,hx,rfl,rfl⟩⟩
    | succ n hn ih =>
      obtain ⟨E,T⟩ := ih
      have both : ∀ c, c < n → ∃ y < Fr.F m, phs t c = phs t y ∧ k c = k y ∧
          phs t (P c) = phs t (P y) := by
        intro c hc
        obtain ⟨y,hy,a,b⟩ := E c hc
        obtain ⟨z,hz,a',b'⟩ := T c hc.le
        exact ⟨y,hy,a,b,b'.trans (hT z y hz hy.le (a'.symm.trans a))⟩
      have En : ∃ y < Fr.F m, phs t n = phs t y ∧ k n = k y := by
        obtain ⟨c,h1,h2⟩ := exists_run n
        have cn : c < n := by
          rcases Nat.lt_or_ge c 2 with l | l
          · omega
          · have := P_big l; omega
        obtain ⟨y,hy,a,b,d⟩ := both c cn
        have pc := P_succ c
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h1
        have hr : r < val (k c) := by omega
        have hr' : r < val (k y) := by rwa [← b]
        have par := digit ht a
        obtain ⟨z,hz,u,v⟩ := img y hy r hr'
        have w := walk d (l := r) (fun i hi => by
          rw [PL.k_run (by omega),PL.k_run (by omega),par]) r le_rfl
        refine ⟨z,hz,w.trans u,?_⟩
        rw [← v,PL.k_run hr,PL.k_run hr',par]
      refine ⟨fun x hx => ?_,fun x hx => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with l | rfl
        · exact E x l
        · exact En
      · rcases hx.lt_or_eq with l | rfl
        · exact T x (by omega)
        obtain ⟨y,hy,a,b⟩ := En
        obtain ⟨z,hz,a',b'⟩ := T n le_rfl
        have d := b'.trans (hT z y hz hy.le (a'.symm.trans a))
        have par := digit ht a
        refine ⟨y+1,hy,(step b).2 a,?_⟩
        rw [P_succ,P_succ,← b]
        exact walk d (l := val (k n)) (fun i hi => by
          rw [PL.k_run hi,PL.k_run (by rwa [← b]),par]) _ le_rfl
  have next : ∀ p q, phs t p = phs t q → phs t (P p) = phs t (P q) := by
    intro p q e
    obtain ⟨y,hy,a,b⟩ := (all (Fr.F m+p) (by omega)).2 p (by omega)
    obtain ⟨z,hz,a',b'⟩ := (all (Fr.F m+q) (by omega)).2 q (by omega)
    exact b.trans ((hT y z hy hz (a.symm.trans (e.trans a'))).trans b'.symm)
  intro p q e
  have it : ∀ i, phs t (P^[i] p) = phs t (P^[i] q) := by
    intro i
    induction i with
    | zero => exact e
    | succ i ih => rw [iterate_succ_apply',iterate_succ_apply']; exact next _ _ ih
  exact funext fun i => digit ht (it i)

/-! ### Theorem 1 and Corollary 2 -/

/-- V_j: the strings c_t(p), 1 ≤ p ≤ D_j. -/
def Vs (t j : ℕ) : Set (List Bool) := phs t '' {p | 1 ≤ p ∧ p ≤ Ds j}

lemma Vs_finite (t j : ℕ) : (Vs t j).Finite :=
  Set.Finite.image _ (Set.Finite.subset (Set.finite_Iic (Ds j)) (t := {p | 1 ≤ p ∧ p ≤ Ds j}) fun _ h => h.2)

lemma Vs_mono (h : i ≤ j) : Vs t i ⊆ Vs t j :=
  Set.image_mono fun _ hp => ⟨hp.1,hp.2.trans (Ds_mono h)⟩

/-- Before the first fork the sets V_j increase strictly. -/
lemma Vs_grow (ht : 1 ≤ t) (hf : ∃ x y, Fork t x y) : ∀ j, (Ds j:ℕ) < ft t → j+1 ≤ (Vs t j).ncard := by
  intro j
  induction j with
  | zero =>
    intro _
    exact (Set.ncard_pos (Vs_finite t 0)).2 ⟨_,1,⟨le_rfl,le_rfl⟩,rfl⟩
  | succ j ih =>
    intro h
    have a := ih ((Nat.cast_lt.2 (Ds_lt (Nat.lt_succ_self j))).trans h)
    have ss : Vs t j ⊂ Vs t (j+1) := by
      refine (Vs_mono (Nat.le_succ j)).ssubset_of_not_subset fun sub => ?_
      obtain ⟨x,y,f⟩ := hf
      have := closure ht (Ds_pos j) (fun x y hx hy => by
        rw [← Ds_succ] at hx hy
        exact no_fork ((Nat.cast_le.2 hx).trans_lt h) ((Nat.cast_le.2 hy).trans_lt h))
        (fun p p1 p2 => by
          obtain ⟨r,⟨r1,r2⟩,e⟩ := sub ⟨p,⟨p1,by rwa [Ds_succ]⟩,rfl⟩
          exact ⟨r,r1,r2,e.symm⟩) x y f.1
      exact f.2 (col_iff.1 this _)
    have := Set.ncard_lt_ncard ss (Vs_finite t (j+1))
    omega

lemma Vs_le (t j : ℕ) : (Vs t j).ncard ≤ 2^t := phs_ncard t _

/-- If no two cuts fork at t, the first t digits determine the column. -/
theorem no_fork_determines (ht : 1 ≤ t) (h : ∀ x y, ¬ Fork t x y) :
    ∀ p q, phs t p = phs t q → Col p = Col q := by
  intro p q e
  have it : ∀ i, phs t (P^[i] p) = phs t (P^[i] q) := by
    intro i
    induction i with
    | zero => exact e
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      by_contra c
      exact h _ _ ⟨ih,fun g => c (phs_next.1 g).2⟩
  exact funext fun i => digit ht (it i)

lemma morphic_of (h : ∀ p q, phs t p = phs t q → Col p = Col q) : PL.Morphic k := by
  rw [Mor.columns_iff]
  have fin : (Set.range (phs t)).Finite := (words_finite t).subset fun u hu => by
    obtain ⟨x,rfl⟩ := hu; exact length_phs t x
  classical
  refine (fin.image fun u => if g : ∃ x, phs t x = u then Col g.choose else Col 0).subset ?_
  rintro _ ⟨x,rfl⟩
  have g : ∃ y, phs t y = phs t x := ⟨x,rfl⟩
  refine ⟨phs t x,⟨x,rfl⟩,?_⟩
  dsimp only
  rw [dite_eq_left g]
  exact h _ _ g.choose_spec

/-- Theorem 1. -/
theorem theorem_one (ht : 1 ≤ t) :
    ((∃ x y, Fork t x y) → ∃ x y, x ≤ Ds (2^t) ∧ y ≤ Ds (2^t) ∧ Fork t x y) ∧
    (∀ j : ℕ, J t = j → 1 ≤ j ∧ j ≤ (Vs t (j-1)).ncard) ∧
    ((∀ x y, ¬ Fork t x y) → (∀ p q, phs t p = phs t q → Col p = Col q) ∧ PL.Morphic k) := by
  have two : ∀ j : ℕ, J t = j → 1 ≤ j ∧ j ≤ (Vs t (j-1)).ncard := by
    intro j hj
    have h1 : 1 ≤ j := by
      have := one_le_J ht
      rw [hj] at this; exact_mod_cast this
    have hf : ∃ x y, Fork t x y := by
      obtain ⟨x,y,-,-,f⟩ := J_iff.1 hj.le
      exact ⟨x,y,f⟩
    refine ⟨h1,?_⟩
    have := Vs_grow ht hf (j-1) (by
      by_contra! c
      have := J_iff.2 (ft_iff.1 c)
      rw [hj] at this
      have := Nat.cast_le.1 this
      omega)
    omega
  refine ⟨fun hf => ?_,two,fun h => ?_⟩
  · have : J t ≠ ⊤ := fun c => by
      obtain ⟨x,y,f⟩ := hf; exact J_top.1 c x y f
    obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.1 this
    refine J_iff.1 ?_
    rw [← hj]
    exact Nat.cast_le.2 ((two j hj.symm).2.trans (Vs_le t _))
  · have := no_fork_determines ht h
    exact ⟨this,morphic_of this⟩

/-- If K is not morphic, there is a fork at every t. -/
theorem fork_of (hm : ¬ PL.Morphic k) (ht : 1 ≤ t) : ∃ x y, Fork t x y := by
  by_contra! c; exact hm ((theorem_one ht).2.2 c).2

/-- v_k(H): the number of strings c_k(p), 0 ≤ p ≤ D_H. -/
noncomputable def vn (n H : ℕ) : ℕ := (phs n '' {p | p ≤ Ds H}).ncard

/-- Corollary 2, the first part. -/
theorem corollary_two_a (hm : ¬ PL.Morphic k) (ht : 1 ≤ t) : J t ≤ (2^t:ℕ) :=
  J_iff.2 ((theorem_one ht).1 (fork_of hm ht))

/-- Corollary 2, (3). -/
theorem corollary_two_b (hm : ¬ PL.Morphic k) {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H) :
    min (n+1) (H+1) ≤ vn n H := by
  classical
  have fin : ∀ n, (phs n '' {p | p ≤ Ds H}).Finite := fun n => (Set.finite_Iic (Ds H)).image _
  induction n, hn using Nat.le_induction with
  | base =>
    have : ({phs 1 0,phs 1 1} : Set (List Bool)).ncard ≤ vn 1 H := by
      refine Set.ncard_le_ncard ?_ (fin 1)
      rintro u (rfl | rfl)
      · exact ⟨0,Nat.zero_le _,rfl⟩
      · exact ⟨1,Ds_pos H,rfl⟩
    rw [Set.ncard_pair (by decide +kernel)] at this
    omega
  | succ n hn ih =>
    have im : List.take n '' (phs (n+1) '' {p | p ≤ Ds H}) = phs n '' {p | p ≤ Ds H} := by
      rw [Set.image_image]
      exact Set.image_congr fun x _ => take_phs (Nat.le_succ n) x
    have le : vn n H ≤ vn (n+1) H := by
      unfold vn; rw [← im]; exact Set.ncard_image_le (fin _)
    by_cases c : ft n ≤ (Ds H:ℕ)
    · obtain ⟨x,y,hx,hy,f⟩ := ft_iff.1 c
      have : vn n H ≠ vn (n+1) H := by
        intro e
        unfold vn at e
        rw [← im] at e
        refine f.2 ((Set.injOn_of_ncard_image_eq e (fin _)) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ?_)
        rw [take_phs (Nat.le_succ n),take_phs (Nat.le_succ n)]
        exact f.1
      omega
    · have a := Vs_grow hn (fork_of hm hn) H (not_le.1 c)
      have b : (Vs n H).ncard ≤ vn n H := Set.ncard_le_ncard (Set.image_mono fun _ h => h.2) (fin n)
      omega
end Kol.Ef
