import SplitWords

/-! forced-columns, "Spacing of long copies": a smooth two-sided word has no factor of period p ≥ 2
and length at least 6p − 7. -/
namespace Kol.Forced
open TT Set
variable {x : ℤ → Bool} {a i j t : ℤ}

lemma mono (hx : NoTri x) (h0 : IsRS x 0) : StrictMono (rs x) :=
  strictMono_int_of_lt_succ (rs_lt_succ hx h0)

lemma adv (hx : NoTri x) (h0 : IsRS x 0) (h : i ≤ j) : j-i ≤ rs x j-rs x i := by
  induction j, h using Int.leInduction with
  | base => simp
  | succ j _ ih => have := rs_lt_succ hx h0 j; omega

lemma val_le (b : Bool) : 1 ≤ val b ∧ val b ≤ 2 := by cases b <;> simp [val]

/-- The run which covers a site. -/
lemma floor (hx : NoTri x) (h0 : IsRS x 0) (t : ℤ) : ∃ i, rs x i ≤ t ∧ t < rs x (i+1) := by
  obtain ⟨i,h,m⟩ := Int.exists_greatest_of_bdd (P := fun i => rs x i ≤ t)
    ⟨max 0 t,fun z hz => by
      rcases le_or_gt z 0 with h | h
      · omega
      · have := adv hx h0 h.le; rw [rs_zero] at this; omega⟩
    ⟨min 0 t,by have := adv hx h0 (min_le_left 0 t); rw [rs_zero] at this; omega⟩
  exact ⟨i,h,by by_contra c; have := m (i+1) (not_lt.1 c); omega⟩

lemma onto (hx : NoTri x) (h0 : IsRS x 0) (h : IsRS x t) : ∃ i, rs x i = t := by
  obtain ⟨i,l,u⟩ := floor hx h0 t
  refine ⟨i,?_⟩
  by_contra ne
  rw [rs_succ_eq hx h0] at u
  have v := (val_le (Dz x i)).2
  have e : t = rs x i+1 := by omega
  have d : Dz x i = true := by
    cases q : Dz x i
    · rw [q] at u; simp [val] at u; omega
    · rfl
  apply h
  rw [e,add_sub_cancel_right]
  simpa [Dz] using d

/-- Three consecutive runs have at least four letters. -/
lemma three (hx : NoTri x) (h0 : IsRS x 0) (hd : NoTri (Dz x)) (i : ℤ) :
    rs x i+4 ≤ rs x (i+3) := by
  have a := rs_succ_eq hx h0 i
  have b := rs_succ_eq hx h0 (i+1)
  have c := rs_succ_eq hx h0 (i+2)
  rw [show i+1+1 = i+2 by ring] at b
  rw [show i+2+1 = i+3 by ring] at c
  have := hd i
  cases p : Dz x i <;> cases q : Dz x (i+1) <;> cases r : Dz x (i+2) <;>
    simp_all [val] <;> omega

lemma letters (hx : NoTri x) (h0 : IsRS x 0) (i : ℤ) (n : ℕ) :
    x (rs x (i+n)) = (x (rs x i) ^^ n.bodd) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i+((n+1:ℕ):ℤ) = i+n+1 by push_cast; ring,letter_rs_succ hx h0,ih,Nat.bodd_succ]
    cases x (rs x i) <;> cases n.bodd <;> rfl

/-- The period p of a factor passes to a smaller period of the derivative. -/
lemma descend (hx : x ∈ Xs) (h0 : IsRS x 0) {p : ℤ} (p3 : 3 ≤ p)
    (per : ∀ t, a ≤ t → t+p < a+(6*p-7) → x t = x (t+p)) :
    ∃ q : ℤ, 2 ≤ q ∧ q < p ∧ ∃ c, ∀ t, c ≤ t → t+q < c+(6*q-7) → Dz x t = Dz x (t+q) := by
  have T := noTri_of_mem_Xs hx
  have TD := noTri_of_mem_Xs (Dz_mem_Xs hx h0)
  have M := mono T h0
  have st : ∀ t, a+1 ≤ t → t+p ≤ a+6*p-8 → (IsRS x t ↔ IsRS x (t+p)) := fun t l u => by
    unfold IsRS
    rw [per (t-1) (by omega) (by omega),per t (by omega) (by omega),
      show t-1+p = t+p-1 by ring]
  obtain ⟨m,m1,m2⟩ := floor T h0 a
  obtain ⟨s,rfl⟩ : ∃ s, m = s-1 := ⟨m+1,by ring⟩
  rw [sub_add_cancel] at m2
  have m3 : rs x s ≤ a+2 := by
    have := rs_succ_eq T h0 (s-1)
    rw [sub_add_cancel] at this
    have := (val_le (Dz x (s-1))).2
    omega
  obtain ⟨j,hj⟩ := onto T h0 ((st _ (by omega) (by omega)).1 (isRS_rs T h0 s))
  have sj : s < j := M.lt_iff_lt.1 (by omega)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = s+n := ⟨(j-s).toNat,by omega⟩
  have key : ∀ i, s ≤ i → (rs x i+p ≤ a+6*p-8 ∨ rs x (i+n) ≤ a+6*p-8) →
      rs x (i+n) = rs x i+p := fun i hi => by
    induction i, hi using Int.leInduction with
    | base => exact fun _ => hj
    | succ i hi ih =>
      intro o
      have g := rs_lt_succ T h0 i
      have g' := rs_lt_succ T h0 (i+n)
      rw [show i+1+(n:ℤ) = i+n+1 by ring] at o ⊢
      have e := ih (by omega)
      have ls := M.monotone hi
      have A : rs x (i+1)+p ≤ a+6*p-8 → rs x (i+n+1) ≤ rs x (i+1)+p := fun u => by
        obtain ⟨r,hr⟩ := onto T h0 ((st _ (by omega) u).1 (isRS_rs T h0 (i+1)))
        have : i+n < r := M.lt_iff_lt.1 (by omega)
        rw [← hr]; exact M.monotone (by omega)
      have B : rs x (i+n+1) ≤ a+6*p-8 → rs x (i+1)+p ≤ rs x (i+n+1) := fun u => by
        have w := isRS_rs T h0 (i+n+1)
        rw [show rs x (i+n+1) = rs x (i+n+1)-p+p by ring] at w
        obtain ⟨r,hr⟩ := onto T h0 ((st _ (by omega) (by omega)).2 w)
        have : i < r := M.lt_iff_lt.1 (by omega)
        have := M.monotone (show i+1 ≤ r by omega)
        omega
      rcases o with o | o
      · have := A o; have := B (by omega); omega
      · have := B o; have := A (by omega); omega
  have even : n.bodd = false := by
    have := letters T h0 s n
    rw [hj,← per _ (by omega) (by omega)] at this
    cases h : x (rs x s) <;> cases h' : n.bodd <;> simp_all
  have two : n%2 = 0 := by rw [Nat.mod_two_of_bodd,even]; rfl
  have np : (n:ℤ) < p := by
    by_contra c
    have h1 := adv T h0 (show s+3 ≤ s+n by omega)
    have h2 := three T h0 TD s
    omega
  have K : ∀ i, s ≤ i → rs x i+p ≤ a+6*p-8 → rs x (i+n) = rs x i+p := fun i l u => key i l (.inl u)
  have top : rs x (s+(6*n-7)) ≤ a+6*p-8 := by
    rcases (show n = 2 ∨ 4 ≤ n by omega) with rfl | n4
    · have e0 := rs_succ_eq T h0 s
      have e1 := (val_le (Dz x s)).2
      have e3 := K (s+1) (by omega) (by omega)
      have e5 := K (s+1+(2:ℕ)) (by omega) (by omega)
      rw [show s+1+((2:ℕ):ℤ)+((2:ℕ):ℤ) = s+(6*((2:ℕ):ℤ)-7) by norm_num; ring] at e5
      omega
    · have e2 := K (s+n) (by omega) (by omega)
      have e3 := K (s+n+n) (by omega) (by omega)
      have l : rs x (s+n+n+n-1) ≤ a+3*p := by
        have g := adv T h0 (show s+n+n+n-1 ≤ s+n+n+n by omega)
        by_contra c
        have w := isRS_rs T h0 (s+n+n+n-1)
        rw [show rs x (s+n+n+n-1) = a+1+p+p+p by omega] at w
        obtain ⟨r,hr⟩ := onto T h0 ((st _ (by omega) (by omega)).2
          ((st _ (by omega) (by omega)).2 ((st _ (by omega) (by omega)).2 w)))
        have := M.lt_iff_lt.1 (show rs x (s-1) < rs x r by omega)
        have := M.lt_iff_lt.1 (show rs x r < rs x s by omega)
        omega
      have t1 := three T h0 TD (s+n+n+n-7)
      have t2 := three T h0 TD (s+n+n+n-4)
      rw [show s+(n:ℤ)+n+n-7+3 = s+n+n+n-4 by ring] at t1
      rw [show s+(n:ℤ)+n+n-4+3 = s+n+n+n-1 by ring] at t2
      have f1 := K (s+n+n+n-7) (by omega) (by omega)
      have f2 := K (s+n+n+n-7+n) (by omega) (by omega)
      have f3 := K (s+n+n+n-7+n+n) (by omega) (by omega)
      rw [show s+(n:ℤ)+n+n-7+n+n+n = s+(6*n-7) by ring] at f3
      omega
  refine ⟨n,by omega,np,s,fun t l u => ?_⟩
  have a1 := key t l (.inr ((M.monotone (by omega)).trans top))
  have a2 := key (t+1) (by omega) (.inr ((M.monotone (by omega)).trans top))
  rw [rs_succ_eq T h0,show t+1+(n:ℤ) = t+n+1 by ring,rs_succ_eq T h0,a1] at a2
  cases h : Dz x t <;> cases h' : Dz x (t+n) <;> simp_all [val] <;> omega

lemma two_sites (hx : x ∈ Xs) (h0 : IsRS x 0)
    (per : ∀ t, a ≤ t → t+2 < a+5 → x t = x (t+2)) : False := by
  have T := noTri_of_mem_Xs hx
  have e0 := per a (by omega) (by omega)
  have e1 := per (a+1) (by omega) (by omega)
  have e2 := per (a+2) (by omega) (by omega)
  have ne : x a ≠ x (a+1) := fun h => T a ⟨h,h ▸ e0⟩
  rw [show a+1+2 = a+3 by ring] at e1
  rw [show a+2+2 = a+4 by ring] at e2
  obtain ⟨i,hi⟩ := onto T h0 (show IsRS x (a+1) by unfold IsRS; rwa [add_sub_cancel_right])
  have d0 : Dz x i = false := by
    simp only [Dz,hi,decide_eq_false_iff_not]
    rw [show a+1+1 = a+2 by ring,← e0]; exact ne.symm
  have h1 := rs_succ_eq T h0 i
  rw [d0,hi,val_false] at h1
  have d1 : Dz x (i+1) = false := by
    simp only [Dz,h1,decide_eq_false_iff_not]
    rw [show a+1+((1:ℕ):ℤ) = a+2 by push_cast; ring,show a+2+1 = a+3 by ring,← e0,← e1]; exact ne
  have h2 := rs_succ_eq T h0 (i+1)
  rw [d1,h1,val_false] at h2
  have d2 : Dz x (i+2) = false := by
    simp only [Dz,show i+2 = i+1+1 by ring,h2,decide_eq_false_iff_not]
    rw [show a+1+((1:ℕ):ℤ)+((1:ℕ):ℤ) = a+3 by push_cast; ring,show a+3+1 = a+4 by ring,← e1,← e2,← e0]
    exact ne.symm
  exact noTri_of_mem_Xs (Dz_mem_Xs hx h0) i ⟨d0.trans d1.symm,d1.trans d2.symm⟩

/-- **Spacing.** A smooth two-sided word has no factor of period p ≥ 2 and length 6p − 7. -/
theorem spacing (n : ℕ) (n2 : 2 ≤ n) : ∀ {x : ℤ → Bool}, x ∈ Xs → ∀ a : ℤ,
    ¬ ∀ t, a ≤ t → t+n < a+(6*n-7) → x t = x (t+n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx a per
  obtain ⟨m,hm⟩ := exists_zsh_mem_Aset 1 hx
  have h0 := mem_Bs_iff.1 hm.1
  have hz := zsh_mem_Xs hx (m:ℤ)
  have per' : ∀ t, a-m ≤ t → t+n < a-m+(6*n-7) → zsh m x t = zsh m x (t+n) := fun t l u => by
    rw [zsh_apply,zsh_apply,per (t+m) (by omega) (by omega)]; congr 1; ring
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | n3
  · exact two_sites hz h0 fun t l u => per' t l (by push_cast; omega)
  · obtain ⟨q,q2,qn,c,hc⟩ := descend hz h0 (by omega) per'
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
    exact ih q (by omega) (by omega) (Dz_mem_Xs hz h0) c hc

/-- Two equal windows of length n are more than n/6 apart. -/
theorem apart (hx : x ∈ Xs) {n p : ℕ} (n6 : 6 ≤ n) (p0 : 0 < p) (h : 6*p ≤ n) (a : ℤ) :
    wd x a n ≠ wd x (a+p) n := fun e => by
  have f : ∀ t, a ≤ t → t < a+n → x t = x (t+p) := fun t l u => by
    have := congrFun (List.ofFn_inj.1 e) ⟨(t-a).toNat,by omega⟩
    simp only at this
    rw [show a+((t-a).toNat:ℤ) = t by omega,show a+p+((t-a).toNat:ℤ) = t+p by omega] at this
    exact this
  rcases (show p = 1 ∨ 2 ≤ p by omega) with rfl | p2
  · refine noTri_of_mem_Xs hx a ⟨f a (by omega) (by omega),?_⟩
    rw [f (a+1) (by omega) (by omega)]; congr 1; push_cast; ring
  · exact spacing p p2 hx a fun t l u => f t l (by omega)

#print axioms spacing
#print axioms apart
