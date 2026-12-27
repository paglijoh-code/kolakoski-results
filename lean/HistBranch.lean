import HistCount

/-! history-multiplicities: the two divisibility tests and the range of sizes. -/
namespace Kol.Hist
open List Function
variable {x y u v n N d q : ℕ} {b t : Bool} {z : ℕ → Bool}

/-- Beyond some cut, no class meets a given initial segment. -/
lemma escape (A : AllFin) (N : ℕ) : ∃ L ≥ N, ∀ x > L, ∀ y ≤ N, Col x ≠ Col y := by
  have f : (⋃ y ∈ Set.Iic N, {x | Col x = Col y}).Finite :=
    (Set.finite_Iic N).biUnion fun y _ => A (Col y)
  obtain ⟨B,hB⟩ := f.bddAbove
  refine ⟨max B N,le_max_right _ _,fun x hx y hy h => ?_⟩
  have := hB (Set.mem_biUnion (Set.mem_Iic.2 hy) h)
  omega

/-! ### Class sizes -/

/-- Infinitely many classes have size nonzero modulo d. -/
theorem sizes (A : AllFin) (hd : 2 ≤ d) : {z | ¬ d ∣ M z}.Infinite := by
  intro fin
  have inf : {z | ∃ t, ¬ d ∣ W t z}.Infinite := by
    intro f
    have fv : (⋃ z ∈ {z | ∃ t, ¬ d ∣ W t z}, {x | Col x = z}).Finite := f.biUnion fun z _ => A z
    obtain ⟨B,hB⟩ := fv.bddAbove
    obtain ⟨x,hx,ac⟩ := active_far A hd (B+1)
    have := hB (Set.mem_biUnion (show Col x ∈ {z | ∃ t, ¬ d ∣ W t z} from ⟨k x,ac⟩) rfl)
    omega
  obtain ⟨F,hF,cF⟩ := inf.exists_subset_card_eq (2*fin.toFinset.card)
  have fv : (⋃ z ∈ F, {x | Col x = z}).Finite := F.finite_toSet.biUnion fun z _ => A z
  obtain ⟨B,hB⟩ := fv.bddAbove
  have sub : F ⊆ S d (max B 1) := fun z hz => mem_S.2 ⟨hF hz,fun y hy =>
    (hB (Set.mem_biUnion (Finset.mem_coe.2 hz) hy)).trans (le_max_left _ _)⟩
  have dl : D d (max B 1) ⊆ fin.toFinset := fun z hz => fin.mem_toFinset.2 (mem_D.1 hz).2
  have a := Finset.card_le_card sub
  have b := Finset.card_le_card dl
  have c := count A hd (N := max B 1) (le_max_right _ _)
  omega

/-- Test 2, with all classes finite. -/
theorem size_test (A : AllFin) (hd : 2 ≤ d) (N : ℕ) : ∃ x ≥ N, ¬ d ∣ M (Col x) := by
  by_contra! h
  refine sizes A hd (((Set.finite_Iio N).image Col).subset fun z hz => ?_)
  have ne : {x | Col x = z}.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty] at e
    exact hz (by unfold M; rw [e,Set.ncard_empty]; exact dvd_zero d)
  obtain ⟨x,rfl⟩ := ne
  refine ⟨x,Set.mem_Iio.2 ?_,rfl⟩
  by_contra! l
  exact hz (h x l)

/-- Statement 2: some column occurs infinitely often with a fixed following letter. -/
theorem class_sizes (hd : 2 ≤ d) (N : ℕ)
    (h : ∀ x ≥ N, {y | Col y = Col x}.Finite → d ∣ M (Col x)) :
    ∃ z t, {x | Col x = z ∧ k x = t}.Infinite := by
  by_contra! g
  have A : AllFin := fun z => by
    refine ((g z true).union (g z false)).subset fun x hx => ?_
    cases e : k x
    · exact Or.inr ⟨hx,e⟩
    · exact Or.inl ⟨hx,e⟩
  obtain ⟨x,hx,nd⟩ := size_test A hd N
  exact nd (h x hx (A _))

/-- The visit counts in every tail have greatest common divisor one. -/
theorem gcd_one (A : AllFin) (N : ℕ) (h : ∀ x ≥ N, d ∣ M (Col x)) : d = 1 := by
  rcases Nat.lt_or_ge d 2 with l|l
  · obtain rfl|rfl : d = 0 ∨ d = 1 := by omega
    · have := M_pos A N
      rw [zero_dvd_iff.1 (h N le_rfl)] at this
      omega
    · rfl
  · obtain ⟨x,hx,nd⟩ := size_test A l N
    exact (nd (h x hx)).elim

/-- The same when only the visits inside the tail are counted. -/
theorem gcd_tail (A : AllFin) (N : ℕ) (h : ∀ x ≥ N, d ∣ {y | N ≤ y ∧ Col y = Col x}.ncard) :
    d = 1 := by
  obtain ⟨L,hL,far⟩ := escape A N
  refine gcd_one A (L+1) fun x hx => ?_
  have e : {y | Col y = Col x} = {y | N ≤ y ∧ Col y = Col x} := by
    ext y
    refine ⟨fun g => ⟨?_,g⟩,fun g => g.2⟩
    by_contra! l
    exact far x (by omega) y l.le (Eq.symm g)
  unfold M; rw [e]
  exact h x (by omega)

/-! ### Branching weights -/

/-- Only one letter follows the history of x. -/
def One (x : ℕ) := ∀ y, Col y = Col x → k y = k x

lemma One.of (h : One x) (e : Col y = Col x) : One y := fun w hw =>
  (h w (hw.trans e)).trans (h y e).symm

lemma One.weight (h : One x) : W (k x) (Col x) = M (Col x) := by
  unfold W M
  congr 1; ext y
  exact ⟨fun g => g.1,fun g => ⟨g,h y g⟩⟩

/-- A nonbranching tail contradicts aperiodicity as soon as any history repeats. -/
lemma tail_inj (L : ℕ) (h : ∀ x > L, One x) : Injective Col := by
  have key : ∀ x y, x < y → Col x ≠ Col y := by
    intro x y l e
    have mo (n : ℕ) : P^[n] x < P^[n] y := RO.P_strictMono.iterate n l
    have y2 : 2 ≤ y := by
      by_contra! g
      obtain ⟨rfl,rfl⟩ : x = 0 ∧ y = 1 := by omega
      exact absurd (congrFun e 0) (by decide)
    have big := iter_big y2 (L+1)
    have e' := col_iter e (L+1)
    have lt := mo (L+1)
    generalize P^[L+1] x = a at e' lt
    generalize P^[L+1] y = c at e' lt big
    have run (i : ℕ) : Col (a+i) = Col (c+i) := by
      induction i with
      | zero => exact e'
      | succ i ih =>
        exact (cross (h (c+i) (by omega) _ ih)).2 ih
    refine Restart.aperiodic (c-a) (by omega) a fun i hi => ?_
    have := h (c+(i-a)) (by omega) _ (run (i-a))
    rw [show i+(c-a) = c+(i-a) by omega,← this,show a+(i-a) = i by omega]
  intro x y e
  by_contra ne
  rcases lt_or_gt_of_ne ne with l|l
  · exact key x y l e
  · exact key y x l e.symm

/-- The backward trace. -/
lemma trace (A : AllFin) {L : ℕ} (far : ∀ x > L, Act d x → One x ∧ ∀ y, Col y = Col x → 1 ≤ y) :
    ∀ B x, (∀ y, Col y = Col x → k y = k x → y ≤ B) → Act d x →
      ∃ e ≤ L, ∃ n, Col (e+n) = Col x ∧ k (e+n) = k x ∧ ∀ i, 1 ≤ i → i ≤ n → One (e+i) := by
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
  intro x hB ac
  by_cases l : x ≤ L
  · exact ⟨x,l,0,rfl,rfl,fun i a b => by omega⟩
  obtain ⟨one,pos⟩ := far x (by omega) ac
  have inc : ∃ y, Col (y+1) = Col x ∧ Act d y := by
    by_contra! g
    have g' : ∀ y, Col (y+1) = Col x → d ∣ W (k y) (Col y) := fun y hy => not_not.1 (g y hy)
    let O : Set ℕ := {y | Col (y+1) = Col x}
    have im : {y | Col y = Col x} = (fun y => y+1) '' O := by
      ext y
      constructor
      · intro hy
        have := pos y hy
        exact ⟨y-1,by change Col (y-1+1) = _; rwa [Nat.sub_add_cancel this],
          Nat.sub_add_cancel this⟩
      · rintro ⟨w,hw,rfl⟩; exact hw
    have fO : O.Finite := by
      have := A (Col x)
      rw [im] at this
      exact this.of_finite_image Nat.succ_injective.injOn
    have dv := whole fO (d := d) (fun a ha c hc hk => ((cross hk).2 hc).trans ha) g'
    refine ac ?_
    rw [one.weight]
    unfold M
    rwa [im,Set.ncard_image_of_injective _ Nat.succ_injective]
  obtain ⟨y,hy,ay⟩ := inc
  have b1 : 1 ≤ B := (pos _ hy).trans (by
    have := hB _ hy (one _ hy); omega)
  obtain ⟨e,he,n,c1,c2,c3⟩ := ih (B-1) (by omega) y (fun w hw kw => by
    have a := ((cross kw).2 hw).trans hy
    have := hB _ a (one _ a)
    omega) ay
  have c4 : Col (e+(n+1)) = Col x := ((cross c2).2 c1).trans hy
  refine ⟨e,he,n+1,c4,one _ c4,fun i a b => ?_⟩
  rcases Nat.lt_or_ge n i with g|g
  · obtain rfl : i = n+1 := by omega
    exact one.of c4
  · exact c3 i a g

/-- Test 1, with all classes finite. -/
theorem branch_test (A : AllFin) (hd : 2 ≤ d) (N : ℕ)
    (h : ∀ x ≥ N, (∃ y, Col y = Col x ∧ k y ≠ k x) → d ∣ W (k x) (Col x)) : Injective Col := by
  obtain ⟨L,hL,out⟩ := escape A N
  have far : ∀ x > L, Act d x → One x ∧ ∀ y, Col y = Col x → 1 ≤ y := by
    intro x hx ac
    refine ⟨fun y hy => ?_,fun y hy => ?_⟩
    · by_contra ne
      exact ac (h x (by omega) ⟨y,hy,ne⟩)
    · by_contra! l
      exact out x hx y (by omega) hy.symm
  refine tail_inj L fun x hx => ?_
  obtain ⟨L',hL',out'⟩ := escape A x
  obtain ⟨w,hw,ac⟩ := active_far A hd (L'+1)
  obtain ⟨B,hB⟩ := (A (Col w)).bddAbove
  obtain ⟨e,he,n,c1,-,c3⟩ := trace A far B w (fun y hy _ => hB hy) ac
  have : x < e+n := by
    by_contra! l
    exact out' w (by omega) _ l c1.symm
  have := c3 (x-e) (by omega) (by omega)
  rwa [Nat.add_sub_cancel' (by omega)] at this

/-- Statement 1. -/
theorem branching (hd : 2 ≤ d) (N : ℕ)
    (h : ∀ x ≥ N, W true (Col x) ≠ 0 → W false (Col x) ≠ 0 →
      d ∣ W true (Col x) ∧ d ∣ W false (Col x)) :
    Injective Col ∨ ∃ z, {x | Col x = z}.Infinite := by
  by_cases A : AllFin
  · refine Or.inl (branch_test A hd N fun x hx ⟨y,hy,ne⟩ => ?_)
    have nz (w : ℕ) (hw : Col w = Col x) : W (k w) (Col x) ≠ 0 :=
      ((Set.ncard_pos (s := {y | Col y = Col x ∧ k y = k w}) (A.sub _)).2 ⟨w,hw,rfl⟩).ne'
    have a := nz x rfl
    have b := nz y hy
    cases e : k x <;> cases f : k y <;> rw [e] at a <;> rw [f] at b
    · exact (ne (f.trans e.symm)).elim
    · exact (h x hx b a).2
    · exact (h x hx a b).1
    · exact (ne (f.trans e.symm)).elim
  · unfold AllFin at A
    push Not at A
    exact Or.inr A

/-! ### The range of sizes -/

/-- Eventual multiplicities in [q,2q] are impossible. -/
theorem range (hq : 2 ≤ q) (N : ℕ) : ¬ ∀ x ≥ N, q ≤ M (Col x) ∧ M (Col x) ≤ 2*q := by
  intro h
  have A : AllFin := by
    intro z
    by_contra inf
    obtain ⟨x,hx,l⟩ := (show Set.Infinite {x | Col x = z} from inf).exists_gt N
    have a := (h x l.le).1
    rw [show Col x = z from hx] at a
    unfold M at a
    rw [Set.Infinite.ncard inf] at a
    omega
  have low : ∀ x ≥ P (N+1), q ≤ W (k x) (Col x) := by
    intro x hx
    obtain ⟨c,l,r⟩ := exists_run x
    have cN : N < c := by
      by_contra! g
      have := P_mono (show c+1 ≤ N+1 by omega)
      omega
    have col := k_run l r
    rw [weight A]
    by_cases last : x+1 = P (c+1)
    · have e : bs (!k x) (Col (x+1)) = Col (c+1) := by
        symm
        exact col_bs.2 ⟨by rw [Nat.bodd_succ,col],by rw [last]⟩
      have m : Mp (Col (c+1)) = M (Col (c+1)) := by
        unfold Mp M
        congr 1; ext y
        refine ⟨fun g => g.2,fun g => ⟨?_,g⟩⟩
        by_contra! l
        obtain rfl : y = 0 := by omega
        exact zero_only A (show 1 ≤ c+1 by omega) (Eq.symm g)
      rw [e,m]
      exact (h (c+1) (by omega)).1.trans (Nat.le_add_right _ _)
    · have two : k c = true := by
        by_contra g
        have := Restart.P_one (by simpa using g)
        omega
      have := Restart.P_two two
      have xc : P c = x := by omega
      -- every visit to the column of c gives this edge
      have sub : P '' {y | Col y = Col c} ⊆ {y | Col y = Col x ∧ k y = k x} := by
        rintro _ ⟨y,hy,rfl⟩
        refine ⟨by rw [col_P hy,xc],?_⟩
        rw [k_P,col]
        exact congrFun hy 0
      have := Set.ncard_le_ncard sub (A.sub _)
      rw [Set.ncard_image_of_injective _ RO.P_strictMono.injective] at this
      rw [← weight A]
      exact (h c cN.le).1.trans this
  obtain ⟨L,hL,out⟩ := escape A (P (N+1))
  have inj : Injective Col := by
    refine branch_test A hq (L+1) fun x hx ⟨y,hy,ne⟩ => ?_
    have a := low x (by omega)
    have b := low y (by
      by_contra! g
      exact out x hx y g.le hy.symm)
    have c := (h x (by have := le_P (N+1); omega)).2
    rw [hy] at b
    rw [M_split A] at c
    have : W (k x) (Col x) = q := by
      cases e : k x <;> cases f : k y <;> rw [e] at a <;> rw [f] at b
      · exact (ne (f.trans e.symm)).elim
      · omega
      · omega
      · exact (ne (f.trans e.symm)).elim
    rw [this]
  have a := (h N le_rfl).1
  have e : {x | Col x = Col N} = {N} := by
    ext x
    exact ⟨fun g => inj g,fun g => congrArg Col g⟩
  unfold M at a
  rw [e,Set.ncard_singleton] at a
  omega

/-- The finite-precision consequence. -/
theorem late_match (N : ℕ) (other : ∀ x ≥ N, ∀ h, ∃ y, y ≠ x ∧ phs h y = phs h x)
    (size : ∀ x ≥ N, M (Col x) ≤ 4) :
    ∃ z ≥ 3, ∀ h B, ∃ y ≥ B, phs h y = phs h z := by
  by_contra! g
  refine range (le_refl 2) (max N 3) fun x hx => ⟨?_,size x (by omega)⟩
  obtain ⟨h,B,no⟩ := g x (by omega)
  have cut {m n : ℕ} {y : ℕ} (l : m ≤ n) (e : phs n y = phs n x) : phs m y = phs m x :=
    (phs_iff m).2 fun j hj => (phs_iff n).1 e j (by omega)
  -- one precision excludes every inexact cut below B
  have bound : ∀ C, ∃ H, ∀ y < C, phs H y = phs H x → Col y = Col x := by
    intro C
    induction C with
    | zero => exact ⟨0,fun y hy => absurd hy (Nat.not_lt_zero _)⟩
    | succ C ih =>
      obtain ⟨H,hH⟩ := ih
      by_cases e : Col C = Col x
      · refine ⟨H,fun y hy p => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hy with l|rfl
        · exact hH y l p
        · exact e
      · rw [col_iff] at e
        push Not at e
        obtain ⟨H',hH'⟩ := e
        refine ⟨max H H',fun y hy p => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hy with l|rfl
        · exact hH y l (cut (le_max_left _ _) p)
        · exact (hH' (cut (le_max_right _ _) p)).elim
  obtain ⟨H,hH⟩ := bound B
  obtain ⟨y,ne,e⟩ := other x (by omega) (max h H)
  have yB : y < B := by
    by_contra! l
    exact no y l (cut (le_max_left _ _) e)
  have ex := hH y yB (cut (le_max_right _ _) e)
  have fin : {w | Col w = Col x}.Finite := by
    refine (Set.finite_Iio B).subset fun w hw => Set.mem_Iio.2 ?_
    by_contra! l
    exact no w l (col_iff.1 hw h)
  have := Set.ncard_le_ncard (s := {y,x}) (t := {w | Col w = Col x}) (by
    rintro w (rfl|rfl)
    · exact ex
    · rfl) fin
  rwa [Set.ncard_pair ne] at this

/-- The fixed cut can be taken arbitrarily large. -/
theorem late_match_large (N : ℕ) (other : ∀ x ≥ N, ∀ h, ∃ y, y ≠ x ∧ phs h y = phs h x)
    (size : ∀ x ≥ N, M (Col x) ≤ 4) (A : ℕ) :
    ∃ z ≥ A, ∀ h B, ∃ y ≥ B, phs h y = phs h z := by
  obtain ⟨z,z3,hz⟩ := late_match N other size
  refine ⟨P^[A] z,(iter_big (by omega) A).trans' (by omega),fun h B => ?_⟩
  obtain ⟨y,hy,e⟩ := hz (h+A) (B+2)
  refine ⟨P^[A] y,(iter_big (by omega) A).trans' (by omega),(phs_iff h).2 fun j hj => ?_⟩
  have := (phs_iff (h+A)).1 e (j+A) (by omega)
  unfold Col at this ⊢
  rwa [iterate_add_apply,iterate_add_apply] at this

end Kol.Hist
#print axioms Kol.Hist.class_sizes
#print axioms Kol.Hist.sizes
#print axioms Kol.Hist.gcd_tail
#print axioms Kol.Hist.branching
#print axioms Kol.Hist.range
#print axioms Kol.Hist.late_match_large
