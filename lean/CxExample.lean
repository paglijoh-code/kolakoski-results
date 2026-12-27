import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! complexity-exponent, Remark 3 of §4.5: the sequence x = 1 0 1 00 1 000 1 ⋯ has at most n²+n+1
and at least c·n² factors of length n, but only the words 0ⁿ have positive upper Banach density. -/
namespace Kol.CX.Ex
open Filter Topology
variable {a b i j m n L u : ℕ}

/-- The place of the letter 1 number j (from 0). -/
def T : ℕ → ℕ
  | 0 => 0
  | j+1 => T j+j+2

/-- The sequence; true is the letter 1. -/
def x (i : ℕ) : Prop := ∃ j, T j = i

lemma T_mono : StrictMono T := strictMono_nat_of_lt_succ fun j => by change T j < T j+j+2; omega

lemma T_add (j d : ℕ) : T (j+d) = T j+j*d+T d := by
  induction d with
  | zero => simp [T]
  | succ d ih => change T (j+d)+(j+d)+2 = _+(T d+d+2); rw [ih]; ring

lemma T_ge (j : ℕ) : j*j ≤ 2*T j := by
  induction j with
  | zero => simp
  | succ j ih => change _ ≤ 2*(T j+j+2); nlinarith

/-- The factor of length n after a letters. -/
def fac (n a : ℕ) : Fin n → Prop := fun i => x (a+i)

/-- The words of length n. -/
def words (n : ℕ) : Set (Fin n → Prop) := Set.range (fac n)

/-- The word with the letters 1 of the sequence from number j on, the first one at place u. -/
def word (n u j : ℕ) : Fin n → Prop := fun i => ∃ d, u+(T (j+d)-T j) = i

lemma fac_word (h : a ≤ T j) (h' : ∀ i < j, T i < a) : fac n a = word n (T j-a) j := by
  funext i
  refine propext ⟨?_,?_⟩
  · rintro ⟨l,hl⟩
    have : j ≤ l := by by_contra q; have := h' l (by omega); omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le this
    have := T_mono.monotone (Nat.le_add_right j d)
    exact ⟨d,by omega⟩
  · rintro ⟨d,hd⟩
    have := T_mono.monotone (Nat.le_add_right j d)
    exact ⟨j+d,by omega⟩

lemma first (a : ℕ) : ∃ j, a ≤ T j ∧ ∀ i < j, T i < a := by
  have h : ∃ j, a ≤ T j := ⟨a,T_mono.le_apply⟩
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun i hi => not_le.1 (Nat.find_min h hi)⟩

/-- At most n²+n+1 factors of length n. -/
theorem upper (n : ℕ) : (words n).ncard ≤ n^2+n+1 := by
  classical
  let f : Option (ℕ ⊕ ℕ × ℕ) → Fin n → Prop
    | none => fun _ => False
    | some (Sum.inl u) => fun i => (i : ℕ) = u
    | some (Sum.inr (u,j)) => word n u j
  let C : Finset (Option (ℕ ⊕ ℕ × ℕ)) :=
    Finset.insertNone ((Finset.range n).disjSum (Finset.range n ×ˢ Finset.range n))
  have sub : words n ⊆ f '' (C : Set (Option (ℕ ⊕ ℕ × ℕ))) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨j,h1,h2⟩ := first a
    rw [fac_word h1 h2]
    set u := T j-a
    have far (d : ℕ) : T (j+(d+1))-T j ≥ j+2 := by
      have := T_mono.monotone (show j+1 ≤ j+(d+1) by omega)
      have e : T (j+1) = T j+j+2 := rfl
      omega
    by_cases c1 : n ≤ u
    · refine ⟨none,by simp [C],?_⟩
      funext i
      refine propext ⟨False.elim,?_⟩
      rintro ⟨d,hd⟩; have := i.2; omega
    by_cases c2 : n ≤ u+j+2
    · refine ⟨some (Sum.inl u),by simp [C]; omega,?_⟩
      funext i
      refine propext ⟨fun h => ⟨0,by change _ = u at h; simp [h]⟩,?_⟩
      rintro ⟨d,hd⟩
      change (i : ℕ) = u
      rcases d with _ | d
      · simpa using hd.symm
      · have := far d; have := i.2; omega
    · exact ⟨some (Sum.inr (u,j)),by simp [C]; omega,rfl⟩
  refine (Set.ncard_le_ncard sub ((Finset.finite_toSet C).image f)).trans ?_
  refine (Set.ncard_image_le (Finset.finite_toSet C)).trans ?_
  rw [Set.ncard_coe_finset]
  simp [C]; ring_nf; omega

lemma word_inj {u' j' : ℕ} (h : u+j+2 < n) (h' : u'+j'+2 < n) (e : word n u j = word n u' j') :
    u = u' ∧ j = j' := by
  have far (j d : ℕ) : T (j+(d+1))-T j ≥ j+2 := by
    have := T_mono.monotone (show j+1 ≤ j+(d+1) by omega)
    have e : T (j+1) = T j+j+2 := rfl
    omega
  have one (j) : T (j+1)-T j = j+2 := by change T j+j+2-T j = _; omega
  have get {u j u' j' : ℕ} (h : u+j+2 < n) (e : word n u j = word n u' j') :
      u' ≤ u ∧ (u' = u → j' ≤ j) := by
    have h1 : word n u j ⟨u,by omega⟩ := ⟨0,by simp⟩
    have h2 : word n u j ⟨u+(j+2),by omega⟩ := ⟨1,by rw [one]⟩
    rw [e] at h1 h2
    obtain ⟨d,hd⟩ := h1
    obtain ⟨d',hd'⟩ := h2
    simp only at hd hd'
    refine ⟨by omega,fun q => ?_⟩
    rcases d' with _ | d'
    · simp at hd'; omega
    · have := far j' d'; omega
  obtain ⟨a1,a2⟩ := get h e
  obtain ⟨b1,b2⟩ := get h' e.symm
  have : u = u' := by omega
  exact ⟨this,(b2 this).antisymm (a2 this.symm)⟩

/-- At least (n/4)² factors of length n, for n ≥ 8. -/
theorem lower (hn : 8 ≤ n) : (n/4)^2 ≤ (words n).ncard := by
  classical
  let C : Finset (ℕ × ℕ) := Finset.range (n/4) ×ˢ Finset.Ico (n/4) (2*(n/4))
  have fin : (words n).Finite := Set.toFinite _
  have hC : C.card = (n/4)^2 := by simp [C,two_mul,sq]
  rw [← hC,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun p => word n p.1 p.2) ?_ ?_ fin
  · rintro ⟨u,j⟩ h
    obtain ⟨h1,h2⟩ := Finset.mem_product.1 h
    have h1 := Finset.mem_range.1 h1
    have h2 := Finset.mem_Ico.1 h2
    simp only at h1 h2
    obtain ⟨l,rfl⟩ : ∃ l, j = l+1 := ⟨j-1,by omega⟩
    have e : T (l+1) = T l+l+2 := rfl
    refine ⟨T (l+1)-u,?_⟩
    rw [fac_word (j := l+1) (by omega) fun i hi => ?_]
    · congr 1; omega
    · have := T_mono.monotone (show i ≤ l by omega); omega
  · rintro ⟨u,j⟩ h ⟨u',j'⟩ h' e
    obtain ⟨h1,h2⟩ := Finset.mem_product.1 h
    obtain ⟨h1',h2'⟩ := Finset.mem_product.1 h'
    have h1 := Finset.mem_range.1 h1
    have h2 := Finset.mem_Ico.1 h2
    have h1' := Finset.mem_range.1 h1'
    have h2' := Finset.mem_Ico.1 h2'
    simp only at h1 h2 h1' h2'
    obtain ⟨rfl,rfl⟩ := word_inj (by omega) (by omega) e
    rfl

open Classical in
/-- A window of L letters contains O(√L) letters 1. -/
theorem few (a L : ℕ) : ((Finset.range L).filter fun i => x (a+i)).card^2 ≤ 8*L+8 := by
  obtain ⟨j,h1,h2⟩ := first a
  set S := (Finset.range L).filter fun i => x (a+i)
  rcases S.eq_empty_or_nonempty with e | -
  · rw [e]; simp
  have sub : S ⊆ (Finset.range (Nat.sqrt (2*L)+1)).image fun d => T (j+d)-a := fun i hi => by
    obtain ⟨h3,l,hl⟩ := Finset.mem_filter.1 hi
    have h3 := Finset.mem_range.1 h3
    have : j ≤ l := by by_contra q; have := h2 l (by omega); omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le this
    refine Finset.mem_image.2 ⟨d,Finset.mem_range.2 ?_,by omega⟩
    have e := T_add j d
    have g := T_ge d
    have : 0 ≤ j*d := Nat.zero_le _
    exact Nat.lt_succ_of_le (Nat.le_sqrt.2 (by omega))
  have h3 := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range] at h3
  have h4 := Nat.sqrt_le (2*L)
  generalize Nat.sqrt (2*L) = m at h3 h4
  have h5 := Nat.pow_le_pow_left h3 2
  rcases Nat.lt_or_ge m 2 with q | q
  · have := Nat.pow_le_pow_left (show S.card ≤ 2 by omega) 2
    change S.card^2 ≤ _; omega
  · nlinarith

open Classical in
/-- So every word with a letter 1 has upper Banach density 0: the share of its starts in windows of
length L tends to 0, uniformly in the window. -/
theorem density {n : ℕ} (w : Fin n → Prop) (hw : ∃ i, w i) (e : ℝ) (e0 : 0 < e) :
    ∃ L0 : ℕ, ∀ L ≥ L0, ∀ a, (((Finset.range L).filter fun i => fac n (a+i) = w).card : ℝ) ≤ e*L := by
  obtain ⟨t,ht⟩ := hw
  obtain ⟨L0,hL⟩ := exists_nat_ge (16/e^2)
  refine ⟨L0+1,fun L hl a => ?_⟩
  have h1 : ((Finset.range L).filter fun i => fac n (a+i) = w).card ≤
      ((Finset.range L).filter fun i => x (a+t+i)).card := by
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_filter.2 ⟨h1,?_⟩
    rw [← h2] at ht
    rwa [show a+t+i = a+i+t by omega]
  have h2 := few (a+t) L
  refine (Nat.cast_le.2 h1).trans ?_
  have h3 : (((Finset.range L).filter fun i => x (a+t+i)).card : ℝ)^2 ≤ 8*L+8 := by exact_mod_cast h2
  have l1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have l2 : 16/e^2 ≤ L := hL.trans (Nat.cast_le.2 (by omega))
  rw [div_le_iff₀ (by positivity)] at l2
  refine abs_le_of_sq_le_sq' (b := e*L) ?_ (by positivity) |>.2
  nlinarith

/-- The word 0ⁿ fills windows of every length, so its upper Banach density is 1. -/
theorem zeros (n L : ℕ) : ∃ a, ∀ i < L, ∀ t, ¬ fac n (a+i) t := by
  refine ⟨T (n+L)+1,fun i hi t => ?_⟩
  rintro ⟨l,hl⟩
  have := t.2
  have e : T (n+L+1) = T (n+L)+(n+L)+2 := rfl
  have h1 : n+L < l := by
    by_contra q
    have := T_mono.monotone (show l ≤ n+L by omega); omega
  have := T_mono.monotone (show n+L+1 ≤ l by omega)
  omega
end Kol.CX.Ex
#print axioms Kol.CX.Ex.upper
#print axioms Kol.CX.Ex.lower
#print axioms Kol.CX.Ex.density
#print axioms Kol.CX.Ex.zeros
