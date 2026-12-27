import ScaleMass

/-! # Ordered groups of copies: the binary selection and the spatial ordering
(results/returns/ordered-groups) -/
namespace Kol.Groups
open Finset

variable {ι : Type*} {b : ι → ℕ → Bool} {i j m n q : ℕ} {A A' : Finset ι} {T T' : Finset ℕ}

/-- A choice of a member of A for every binary label on T, with first disagreements exactly at the
first differing label coordinate. -/
def Real (b : ι → ℕ → Bool) (A : Finset ι) (T : Finset ℕ) : Prop :=
  ∃ φ : (ℕ → Bool) → ι, (∀ g, φ g ∈ A) ∧ ∀ g g', ∀ t ∈ T, (∀ s ∈ T, s < t → g s = g' s) →
    g t ≠ g' t → (∀ s < t, b (φ g) s = b (φ g') s) ∧ b (φ g) t ≠ b (φ g') t

lemma Real.mono (h : Real b A T) (s : A ⊆ A') : Real b A' T := by
  obtain ⟨φ,a,c⟩ := h
  exact ⟨φ,fun g => s (a g),c⟩

lemma Real.sub (h : Real b A T) (s : T' ⊆ T) : Real b A T' := by
  classical
  obtain ⟨φ,a,c⟩ := h
  refine ⟨fun g => φ fun t => if t ∈ T' then g t else false,fun g => a _,fun g g' t ht e d => ?_⟩
  refine c _ _ t (s ht) (fun u _ ut => ?_) ?_
  · by_cases w : u ∈ T'
    · simp only [w,ite_true]; exact e u w ut
    · simp only [w,ite_false]
  · simp only [ht,ite_true]; exact d

lemma Real.join {A₀ A₁ : Finset ι} (h₀ : Real b A₀ T) (h₁ : Real b A₁ T) (low : ∀ t ∈ T, i < t)
    (z₀ : ∀ x ∈ A₀, b x i = false) (z₁ : ∀ x ∈ A₁, b x i = true) (s₀ : A₀ ⊆ A) (s₁ : A₁ ⊆ A)
    (same : ∀ x ∈ A, ∀ y ∈ A, ∀ s < i, b x s = b y s) : Real b A (insert i T) := by
  obtain ⟨φ,a,c⟩ := h₀
  obtain ⟨ψ,a',c'⟩ := h₁
  refine ⟨fun g => bif g i then ψ g else φ g,fun g => ?_,fun g g' t ht e d => ?_⟩
  · dsimp only
    cases g i
    · exact s₀ (a g)
    · exact s₁ (a' g)
  · dsimp only
    rcases mem_insert.mp ht with rfl | ht
    · cases x : g t <;> cases y : g' t
      · rw [x,y] at d; exact absurd rfl d
      · refine ⟨same _ (s₀ (a g)) _ (s₁ (a' g')),?_⟩
        change b (φ g) t ≠ b (ψ g') t
        rw [z₀ _ (a g),z₁ _ (a' g')]; decide
      · refine ⟨same _ (s₁ (a' g)) _ (s₀ (a g')),?_⟩
        change b (ψ g) t ≠ b (φ g') t
        rw [z₁ _ (a' g),z₀ _ (a g')]; decide
      · rw [x,y] at d; exact absurd rfl d
    · have gi := e i (mem_insert_self _ _) (low t ht)
      have e' : ∀ s ∈ T, s < t → g s = g' s := fun s hs => e s (mem_insert_of_mem hs)
      rw [← gi]
      cases g i
      · exact c g g' t ht e' d
      · exact c' g g' t ht e' d

open Classical in
/-- There are at least as many realizable sets of heights as strings. -/
theorem winning (n : ℕ) : ∀ (i : ℕ) (A : Finset ι), (∀ x ∈ A, ∀ y ∈ A, ∀ s < i, b x s = b y s) →
    (∀ x ∈ A, ∀ y ∈ A, (∀ s < i+n, b x s = b y s) → x = y) →
    #A ≤ #{T ∈ (Ico i (i+n)).powerset | Real b A T} := by
  induction n with
  | zero =>
    intro i A same inj
    rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact Nat.zero_le _
    · refine (card_le_one.mpr fun x hx y hy => inj x hx y hy (same x hx y hy)).trans ?_
      refine card_pos.mpr ⟨∅,mem_filter.mpr ⟨empty_mem_powerset _,fun _ => x,fun _ => hx,?_⟩⟩
      intro _ _ t ht
      exact absurd ht (notMem_empty t)
  | succ n ih =>
    intro i A same inj
    set A₀ := {x ∈ A | b x i = false} with h₀
    set A₁ := {x ∈ A | b x i = true} with h₁
    have m₀ {x} (h : x ∈ A₀) := mem_filter.mp h
    have m₁ {x} (h : x ∈ A₁) := mem_filter.mp h
    have r₀ := ih (i+1) A₀ (fun x hx y hy s hs => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with l | rfl
        · exact same x (m₀ hx).1 y (m₀ hy).1 s l
        · rw [(m₀ hx).2,(m₀ hy).2])
      (fun x hx y hy e => inj x (m₀ hx).1 y (m₀ hy).1 fun s hs => e s (by omega))
    have r₁ := ih (i+1) A₁ (fun x hx y hy s hs => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with l | rfl
        · exact same x (m₁ hx).1 y (m₁ hy).1 s l
        · rw [(m₁ hx).2,(m₁ hy).2])
      (fun x hx y hy e => inj x (m₁ hx).1 y (m₁ hy).1 fun s hs => e s (by omega))
    set R₀ := {T ∈ (Ico (i+1) (i+1+n)).powerset | Real b A₀ T} with q₀
    set R₁ := {T ∈ (Ico (i+1) (i+1+n)).powerset | Real b A₁ T} with q₁
    have low {T : Finset ℕ} (h : T ∈ (Ico (i+1) (i+1+n)).powerset) : ∀ t ∈ T, i < t :=
      fun t ht => (mem_Ico.mp (mem_powerset.mp h ht)).1
    have up {T : Finset ℕ} (h : T ∈ (Ico (i+1) (i+1+n)).powerset) : T ⊆ Ico i (i+(n+1)) :=
      fun t ht => by
        have := mem_Ico.mp (mem_powerset.mp h ht)
        exact mem_Ico.mpr (by omega)
    have cA : #A = #A₀+#A₁ := by
      rw [← card_filter_add_card_filter_not (s := A) (fun x => b x i = false)]
      congr 2
      ext x
      simp only [mem_filter,h₁,Bool.not_eq_false]
    have dis : Disjoint (R₀ ∪ R₁) ((R₀ ∩ R₁).image (insert i)) := by
      rw [disjoint_left]
      intro T hT hI
      obtain ⟨U,-,rfl⟩ := mem_image.mp hI
      have : insert i U ∈ (Ico (i+1) (i+1+n)).powerset := by
        rcases mem_union.mp hT with h | h
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
      exact lt_irrefl i (low this i (mem_insert_self _ _))
    have ci : #((R₀ ∩ R₁).image (insert i)) = #(R₀ ∩ R₁) := by
      refine card_image_of_injOn fun U hU V hV e => ?_
      have hU := low (mem_filter.mp (mem_inter.mp hU).1).1
      have hV := low (mem_filter.mp (mem_inter.mp hV).1).1
      have := congrArg (fun T => T.erase i) e
      rwa [erase_insert fun h => lt_irrefl i (hU i h),
        erase_insert fun h => lt_irrefl i (hV i h)] at this
    calc #A ≤ #R₀+#R₁ := by omega
      _ = #((R₀ ∪ R₁) ∪ (R₀ ∩ R₁).image (insert i)) := by
        rw [card_union_of_disjoint dis,ci,card_union_add_card_inter]
      _ ≤ _ := card_le_card fun T hT => by
        rcases mem_union.mp hT with h | h
        · rcases mem_union.mp h with h | h
          · obtain ⟨a,r⟩ := mem_filter.mp h
            exact mem_filter.mpr ⟨mem_powerset.mpr (up a),r.mono (filter_subset _ _)⟩
          · obtain ⟨a,r⟩ := mem_filter.mp h
            exact mem_filter.mpr ⟨mem_powerset.mpr (up a),r.mono (filter_subset _ _)⟩
        · obtain ⟨U,hU,rfl⟩ := mem_image.mp h
          obtain ⟨a,r⟩ := mem_filter.mp (mem_inter.mp hU).1
          obtain ⟨-,r'⟩ := mem_filter.mp (mem_inter.mp hU).2
          refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_Ico.mpr (by omega)) (up a)),?_⟩
          exact r.join r' (low a) (fun x h => (m₀ h).2) (fun x h => (m₁ h).2)
            (filter_subset _ _) (filter_subset _ _) same

/-- Few sets of heights are small. -/
lemma few {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1) (j m : ℕ) :
    (#{T ∈ (range j).powerset | #T < m} : ℝ)*z^m ≤ (1+z)^j := by
  have s := sum_pow_mul_eq_add_pow z 1 (range j)
  simp only [one_pow,mul_one,card_range] at s
  rw [add_comm 1 z,← s,← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ (fun T : Finset ℕ => z^#T) _ fun T hT =>
    pow_le_pow_of_le_one z0.le z1 (mem_filter.mp hT).2.le).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- Enough strings realize a set of m heights. -/
theorem realize {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1)
    (inj : ∀ x ∈ A, ∀ y ∈ A, (∀ s < j, b x s = b y s) → x = y)
    (big : (1+z)^j < (#A:ℝ)*z^m) : ∃ T ⊆ range j, #T = m ∧ Real b A T := by
  classical
  have w := winning j 0 A (fun _ _ _ _ s hs => absurd hs (Nat.not_lt_zero s))
    (by simpa only [Nat.zero_add] using inj)
  rw [Nat.zero_add,← range_eq_Ico] at w
  by_contra! no
  have sub : {T ∈ (range j).powerset | Real b A T} ⊆ {T ∈ (range j).powerset | #T < m} := by
    intro T hT
    obtain ⟨a,r⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨a,?_⟩
    by_contra! l
    obtain ⟨U,hU,c⟩ := exists_subset_card_eq l
    exact no U (hU.trans (mem_powerset.mp a)) c (r.sub hU)
  have c := w.trans (card_le_card sub)
  have f := few z0 z1 j m
  have c : (#A:ℝ) ≤ #{T ∈ (range j).powerset | #T < m} := by exact_mod_cast c
  have := mul_le_mul_of_nonneg_right c (pow_pos z0 m).le
  linarith

/-- Scanning from left to right separates the groups in space. -/
theorem separate {α : Type*} (q : ℕ) (hq : 0 < q) (n : ℕ) : ∀ (I : Finset α) (G : α → Finset ℕ),
    #I = n → (∀ a ∈ I, n*q ≤ #(G a)) → ∃ G' : α → Finset ℕ, (∀ a ∈ I, G' a ⊆ G a ∧ #(G' a) = q) ∧
      ∀ a ∈ I, ∀ c ∈ I, a ≠ c → (∀ x ∈ G' a, ∀ y ∈ G' c, x < y) ∨ ∀ x ∈ G' a, ∀ y ∈ G' c, y < x := by
  classical
  induction n with
  | zero =>
    intro I G hI _
    rw [card_eq_zero.mp hI]
    exact ⟨G,fun a h => absurd h (notMem_empty a),fun a h => absurd h (notMem_empty a)⟩
  | succ n ih =>
    intro I G hI big
    obtain ⟨a₀,ha₀⟩ := card_pos.mp (show 0 < #I by omega)
    have ex : ∃ p, ∃ a ∈ I, q ≤ #{x ∈ G a | x < p} := by
      refine ⟨(G a₀).sup id+1,a₀,ha₀,?_⟩
      rw [filter_true_of_mem fun x hx => show x < (G a₀).sup id+1 from
        Nat.lt_succ_of_le (le_sup (f := id) hx)]
      have := big a₀ ha₀
      nlinarith
    obtain ⟨a,ha,qa⟩ := Nat.find_spec ex
    set p := Nat.find ex with hp
    have p0 : 0 < p := by
      by_contra! w
      rw [Nat.le_zero.mp w] at qa
      simp only [Nat.not_lt_zero,filter_false,card_empty] at qa
      omega
    have less : ∀ c ∈ I, #{x ∈ G c | x < p} ≤ q := by
      intro c hc
      have l := Nat.find_min ex (show p-1 < Nat.find ex by omega)
      push Not at l
      have l := l c hc
      have : {x ∈ G c | x < p} ⊆ insert (p-1) {x ∈ G c | x < p-1} := by
        intro x hx
        obtain ⟨u,v⟩ := mem_filter.mp hx
        by_cases w : x = p-1
        · rw [w]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.mpr ⟨u,by omega⟩)
      have := (card_le_card this).trans (card_insert_le _ _)
      omega
    obtain ⟨F,hF,cF⟩ := exists_subset_card_eq qa
    obtain ⟨G',g1,g2⟩ := ih (I.erase a) (fun c => {x ∈ G c | ¬ x < p})
      (by rw [card_erase_of_mem ha]; omega) (fun c hc => by
        have hc := mem_of_mem_erase hc
        have := card_filter_add_card_filter_not (s := G c) (fun x => x < p)
        have := less c hc
        have := big c hc
        rw [Nat.succ_mul] at this
        omega)
    have front : ∀ c ∈ I, c ≠ a → ∀ x ∈ F, ∀ y ∈ G' c, x < y := by
      intro c hc ne x hx y hy
      have u := (mem_filter.mp (hF hx)).2
      have v := (mem_filter.mp ((g1 c (mem_erase.mpr ⟨ne,hc⟩)).1 hy)).2
      omega
    refine ⟨fun c => if c = a then F else G' c,fun c hc => ?_,fun c hc e he ne => ?_⟩
    · by_cases w : c = a
      · simp only [w,ite_true]
        exact ⟨hF.trans (filter_subset _ _),cF⟩
      · simp only [w,ite_false]
        have := g1 c (mem_erase.mpr ⟨w,hc⟩)
        exact ⟨this.1.trans (filter_subset _ _),this.2⟩
    · by_cases w : c = a
      · have w' : e ≠ a := fun h => ne (w.trans h.symm)
        simp only [w,w',ite_true,ite_false]
        exact Or.inl (front e he w')
      · by_cases w' : e = a
        · simp only [w,w',ite_true,ite_false]
          exact Or.inr fun x hx y hy => front c hc w y hy x hx
        · simp only [w,w',ite_false]
          exact g2 c (mem_erase.mpr ⟨w,hc⟩) e (mem_erase.mpr ⟨w',he⟩) ne

/-- Groups of 2^d members, indexed by labels of length d, on d common heights with at least d
levels before them and 2d levels after them. -/
theorem select {d : ℕ} {b : ℕ → ℕ → Bool} {A : Finset ℕ} {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1)
    (inj : ∀ x ∈ A, ∀ y ∈ A, (∀ s < j, b x s = b y s) → x = y)
    (big : (1+z)^j < (#A:ℝ)*z^(4*d)) :
    ∃ (t : Fin d → ℕ) (G : (Fin d → Bool) → Finset ℕ), StrictMono t ∧
      (∀ r, d ≤ t r ∧ t r+2*d < j) ∧ (∀ a, G a ⊆ A ∧ #(G a) = 2^d) ∧
      (∀ a c, a ≠ c → (∀ x ∈ G a, ∀ y ∈ G c, x < y) ∨ ∀ x ∈ G a, ∀ y ∈ G c, y < x) ∧
      ∀ a c r, (∀ s < r, a s = c s) → a r ≠ c r → ∀ x ∈ G a, ∀ y ∈ G c,
        (∀ s < t r, b x s = b y s) ∧ b x (t r) ≠ b y (t r) := by
  classical
  obtain ⟨T,Tj,cT,φ,a1,a2⟩ := realize z0 z1 inj big
  let e := T.orderEmbOfFin cT
  have eT (u : Fin (4*d)) : e u ∈ T := orderEmbOfFin_mem T cT u
  have onto {s : ℕ} (hs : s ∈ T) : ∃ u, e u = s := by
    have : s ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hs
    exact this
  have em : StrictMono e := e.strictMono
  have low (u : Fin (4*d)) : (u:ℕ) ≤ e u := by
    obtain ⟨u,hu⟩ := u
    induction u with
    | zero => exact Nat.zero_le _
    | succ u ih =>
      have := ih (by omega)
      have := em (show (⟨u,by omega⟩ : Fin (4*d)) < ⟨u+1,hu⟩ from Nat.lt_succ_self u)
      simp only at *
      omega
  have high (k : ℕ) (u : Fin (4*d)) (h : (u:ℕ)+k < 4*d) : e u+k < j := by
    induction k with
    | zero => exact mem_range.mp (Tj (eT u))
    | succ k ih => 
      have step : ∀ k (h : (u:ℕ)+k < 4*d), e u+k ≤ e ⟨u+k,h⟩ := by
        intro k
        induction k with
        | zero => intro h; exact le_rfl
        | succ k ih =>
          intro h
          have := ih (by omega)
          have := em (show (⟨u+k,by omega⟩ : Fin (4*d)) < ⟨u+(k+1),h⟩ from by
            rw [Fin.lt_def]; simp only; omega)
          omega
      exact (step (k+1) h).trans_lt (mem_range.mp (Tj (eT _)))
  -- the label with d zeros, then a, then v
  let lab (a : Fin d → Bool) (v : Fin (2*d) → Bool) : ℕ → Bool := fun s =>
    if h : ∃ r : Fin d, e ⟨d+r,by omega⟩ = s then a h.choose
    else if h : ∃ r : Fin (2*d), e ⟨2*d+r,by omega⟩ = s then v h.choose else false
  have lab1 (a v) (r : Fin d) : lab a v (e ⟨d+r,by omega⟩) = a r := by
    have h : ∃ r' : Fin d, e ⟨d+r',by omega⟩ = e ⟨d+r,by omega⟩ := ⟨r,rfl⟩
    have := Fin.mk.inj (e.injective h.choose_spec)
    simp only [lab]
    rw [dite_eq_left h]
    congr 1
    exact Fin.ext (by omega)
  have lab2 (a v) (r : Fin (2*d)) : lab a v (e ⟨2*d+r,by omega⟩) = v r := by
    have h' : ¬ ∃ r' : Fin d, e ⟨d+r',by omega⟩ = e ⟨2*d+r,by omega⟩ := by
      rintro ⟨r',h⟩
      have := Fin.mk.inj (e.injective h)
      omega
    have h : ∃ r' : Fin (2*d), e ⟨2*d+r',by omega⟩ = e ⟨2*d+r,by omega⟩ := ⟨r,rfl⟩
    have := Fin.mk.inj (e.injective h.choose_spec)
    simp only [lab]
    rw [dite_eq_right h',dite_eq_left h]
    congr 1
    exact Fin.ext (by omega)
  have lab0 (a v) (u : Fin (4*d)) (hu : (u:ℕ) < d) : lab a v (e u) = false := by
    have h' : ¬ ∃ r' : Fin d, e ⟨d+r',by omega⟩ = e u := by
      rintro ⟨r',h⟩
      have := congrArg Fin.val (e.injective h)
      simp only at this
      omega
    have h : ¬ ∃ r' : Fin (2*d), e ⟨2*d+r',by omega⟩ = e u := by
      rintro ⟨r',h⟩
      have := congrArg Fin.val (e.injective h)
      simp only at this
      omega
    simp only [lab]
    rw [dite_eq_right h',dite_eq_right h]
  let G (a : Fin d → Bool) : Finset ℕ := univ.image fun v => φ (lab a v)
  have cG (a) : #(G a) = 2^d*2^d := by
    rw [card_image_of_injective,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      two_mul,pow_add]
    intro v w h
    by_contra ne
    have ex : ∃ r : ℕ, ∃ hr : r < 2*d, v ⟨r,hr⟩ ≠ w ⟨r,hr⟩ := by
      obtain ⟨r,hr⟩ := Function.ne_iff.mp ne
      exact ⟨r,r.2,hr⟩
    obtain ⟨hr,dr⟩ := Nat.find_spec ex
    set r := Nat.find ex
    have := (a2 (lab a v) (lab a w) (e ⟨2*d+r,by omega⟩) (eT _) (fun s hs l => by
      obtain ⟨u,rfl⟩ := onto hs
      have l : (u:ℕ) < 2*d+r := em.lt_iff_lt.mp l
      by_cases u1 : (u:ℕ) < d
      · rw [lab0 _ _ _ u1,lab0 _ _ _ u1]
      by_cases u2 : (u:ℕ) < 2*d
      · have q : u = ⟨d+(⟨u-d,by omega⟩ : Fin d),by simp only; omega⟩ :=
          Fin.ext (by simp only; omega)
        rw [q,lab1,lab1]
      · have q : u = ⟨2*d+(⟨u-2*d,by omega⟩ : Fin (2*d)),by simp only; omega⟩ :=
          Fin.ext (by simp only; omega)
        rw [q,lab2,lab2]
        by_contra ne
        exact Nat.find_min ex (show (u:ℕ)-2*d < Nat.find ex by omega) ⟨by omega,ne⟩)
      (by
        have x := lab2 a v ⟨r,hr⟩
        have y := lab2 a w ⟨r,hr⟩
        simp only at x y
        rw [x,y]; exact dr)).2
    simp only at h
    rw [h] at this
    exact this rfl
  obtain ⟨G',g1,g2⟩ := separate (2^d) (by positivity) (2^d) (univ : Finset (Fin d → Bool)) G
    (by rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]) (fun a _ => (cG a).ge)
  refine ⟨fun r => e ⟨d+r,by omega⟩,G',?_,?_,?_,?_,?_⟩
  · intro r s h
    exact em (Fin.lt_def.mpr (by simp only; have := Fin.lt_def.mp h; omega))
  · intro r
    refine ⟨(Nat.le_add_right d r).trans (low ⟨d+r,by omega⟩),high _ _ (by simp only; omega)⟩
  · intro a
    refine ⟨fun x hx => ?_,(g1 a (mem_univ _)).2⟩
    obtain ⟨v,-,rfl⟩ := mem_image.mp ((g1 a (mem_univ _)).1 hx)
    exact a1 _
  · intro a c ne
    exact g2 a (mem_univ _) c (mem_univ _) ne
  · intro a c r same diff x hx y hy
    obtain ⟨v,-,rfl⟩ := mem_image.mp ((g1 a (mem_univ _)).1 hx)
    obtain ⟨w,-,rfl⟩ := mem_image.mp ((g1 c (mem_univ _)).1 hy)
    refine a2 _ _ _ (eT _) (fun s hs l => ?_) (by rw [lab1,lab1]; exact diff)
    obtain ⟨u,rfl⟩ := onto hs
    have l : (u:ℕ) < d+r := em.lt_iff_lt.mp l
    by_cases u1 : (u:ℕ) < d
    · rw [lab0 _ _ _ u1,lab0 _ _ _ u1]
    · have q : u = ⟨d+(⟨u-d,by omega⟩ : Fin d),by simp only; omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [q,lab1,lab1]
      exact same _ (Fin.lt_def.mpr (by simp only; omega))

#print axioms winning
#print axioms select
end Kol.Groups
