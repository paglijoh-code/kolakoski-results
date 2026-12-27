import RestartParse
import PairBase

/-! history-multiplicities: weights on complete parity histories, and the count by last visit. -/
namespace Kol.Hist
open List Function
variable {x y u v n N d : ℕ} {b t : Bool} {z : ℕ → Bool}

/-- The complete parity history of cut x. -/
def Col (x : ℕ) : ℕ → Bool := fun n => (P^[n] x).bodd

lemma col_zero (x : ℕ) : Col x 0 = x.bodd := rfl
lemma col_succ (x n : ℕ) : Col x (n+1) = Col (P x) n := rfl

lemma phs_iff (h : ℕ) : phs h x = phs h y ↔ ∀ j < h, Col x j = Col y j := by
  unfold phs
  rw [List.map_inj_left]
  exact forall_congr' fun j => by rw [List.mem_range]; rfl

lemma col_iff : Col x = Col y ↔ ∀ h, phs h x = phs h y :=
  ⟨fun e h => (phs_iff h).2 fun j _ => congrFun e j,
    fun e => funext fun n => (phs_iff (n+1)).1 (e _) n (Nat.lt_succ_self n)⟩

/-- Crossing equal letters is injective in both directions on complete histories. -/
lemma cross (h : k x = k y) : Col (x+1) = Col (y+1) ↔ Col x = Col y := by
  rw [col_iff,col_iff]
  exact forall_congr' fun m => Dek.phs_step_iff h

/-- Prepending a bit. -/
def bs (b : Bool) (z : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n+1 => z n

lemma col_bs : Col u = bs b z ↔ u.bodd = b ∧ Col (P u) = z := by
  constructor
  · intro h
    exact ⟨congrFun h 0,funext fun n => congrFun h (n+1)⟩
  · rintro ⟨a,c⟩
    funext n
    cases n with
    | zero => exact a
    | succ n => exact congrFun c n

lemma bs_inj {b' : Bool} {z' : ℕ → Bool} (h : bs b z = bs b' z') : b = b' ∧ z = z' :=
  ⟨congrFun h 0,funext fun n => congrFun h (n+1)⟩

lemma col_P (h : Col x = Col y) : Col (P x) = Col (P y) := funext fun n => congrFun h (n+1)

lemma col_iter (h : Col x = Col y) (n : ℕ) : Col (P^[n] x) = Col (P^[n] y) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply']; exact col_P ih

lemma P_big (h : 2 ≤ x) : x+1 ≤ P x := by
  have a := SQ.P_add_ge h
  have b : P 2 = 3 := by decide +kernel
  omega

lemma iter_big (h : 2 ≤ x) (n : ℕ) : x+n ≤ P^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    have := P_big (show 2 ≤ P^[n] x by omega)
    omega

/-- Visits, by following letter. -/
noncomputable def W (t : Bool) (z : ℕ → Bool) : ℕ := {x | Col x = z ∧ k x = t}.ncard
/-- All visits. -/
noncomputable def M (z : ℕ → Bool) : ℕ := {x | Col x = z}.ncard
/-- Visits at positive cuts. -/
noncomputable def Mp (z : ℕ → Bool) : ℕ := {x | 1 ≤ x ∧ Col x = z}.ncard

/-- Every complete history occurs finitely often. -/
def AllFin := ∀ z, {x | Col x = z}.Finite

lemma AllFin.sub (A : AllFin) {p : ℕ → Prop} (z : ℕ → Bool) : {x | Col x = z ∧ p x}.Finite :=
  (A z).subset fun _ h => h.1

lemma M_split (A : AllFin) (z : ℕ → Bool) : M z = W true z+W false z := by
  unfold M W
  rw [← Set.ncard_union_eq _ (A.sub z) (A.sub z)]
  · congr 1
    ext x
    constructor
    · intro h
      cases e : k x
      · exact Or.inr ⟨h,e⟩
      · exact Or.inl ⟨h,e⟩
    · rintro (h|h) <;> exact h.1
  · rw [Set.disjoint_left]
    rintro x ⟨-,a⟩ ⟨-,b⟩
    rw [a] at b; exact absurd b (by decide)

lemma M_pos (A : AllFin) (x : ℕ) : 0 < M (Col x) := (Set.ncard_pos (A _)).2 ⟨x,rfl⟩

/-- A repeated history at a cut at least 2 would recur forever. -/
lemma small (A : AllFin) (hx : P x = x) (hy : 2 ≤ y) : Col y ≠ Col x := by
  intro h
  have fx (n : ℕ) : P^[n] x = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,hx]
  obtain ⟨B,hB⟩ := (A (Col x)).bddAbove
  have a := col_iter h (B+1)
  rw [fx] at a
  have := hB a
  have := iter_big hy (B+1)
  omega

lemma zero_only (A : AllFin) (hy : 1 ≤ y) : Col y ≠ Col 0 := by
  rcases Nat.lt_or_ge y 2 with h|h
  · obtain rfl : y = 1 := by omega
    exact fun e => absurd (congrFun e 0) (by decide)
  · exact small A P_zero h

lemma one_only (A : AllFin) (hy : y ≠ 1) : Col y ≠ Col 1 := by
  rcases Nat.lt_or_ge y 2 with h|h
  · obtain rfl : y = 0 := by omega
    exact fun e => absurd (congrFun e 0) (by decide)
  · exact small A (by decide +kernel) h

/-- The identity for one weight: last sites of runs, and first sites of doubles. -/
theorem weight (A : AllFin) (x : ℕ) :
    W (k x) (Col x) = Mp (bs (!k x) (Col (x+1)))+W true (bs (k x) (Col x)) := by
  have e : {y | Col y = Col x ∧ k y = k x} =
      (fun v => P v-1) '' {v | 1 ≤ v ∧ Col v = bs (!k x) (Col (x+1))} ∪
      P '' {u | Col u = bs (k x) (Col x) ∧ k u = true} := by
    ext y
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨c,l,r⟩ := exists_run y
      have col := k_run l r
      by_cases last : y+1 = P (c+1)
      · refine Or.inl ⟨c+1,⟨by omega,col_bs.2 ⟨?_,?_⟩⟩,by dsimp only; omega⟩
        · rw [Nat.bodd_succ,← col,b]
        · rw [← last]; exact (cross b).2 a
      · have two : k c = true := by
          by_contra h
          have := Restart.P_one (by simpa using h)
          omega
        have := Restart.P_two two
        have yc : P c = y := by omega
        exact Or.inr ⟨c,⟨col_bs.2 ⟨by rw [← col,b],by rw [yc]; exact a⟩,two⟩,yc⟩
    · rintro (⟨v,⟨a,b⟩,rfl⟩|⟨u,⟨a,b⟩,rfl⟩)
      · obtain ⟨c,e⟩ := col_bs.1 b
        obtain ⟨w,rfl⟩ : ∃ w, v = w+1 := ⟨v-1,by omega⟩
        have lt := P_lt_succ w
        have col := k_run (show P w ≤ P (w+1)-1 by omega) (by omega)
        have kk : k (P (w+1)-1) = k x := by
          rw [col]
          rw [Nat.bodd_succ] at c
          revert c
          cases w.bodd <;> cases k x <;> decide
        refine ⟨(cross kk).1 ?_,kk⟩
        rwa [Nat.sub_add_cancel (by omega)]
      · obtain ⟨c,e⟩ := col_bs.1 a
        exact ⟨e,by rw [k_P,c]⟩
  unfold W Mp
  have f1 : {v | 1 ≤ v ∧ Col v = bs (!k x) (Col (x+1))}.Finite := (A _).subset fun _ h => h.2
  have f2 : {u | Col u = bs (k x) (Col x) ∧ k u = true}.Finite := A.sub _
  rw [e,Set.ncard_union_eq ?_ (f1.image _) (f2.image _)]
  · rw [Set.InjOn.ncard_image,Set.ncard_image_of_injective _ RO.P_strictMono.injective]
    intro v hv w hw h
    have a := le_P v
    have b := le_P w
    have c := hv.1
    have d := hw.1
    dsimp only at h
    exact RO.P_strictMono.injective (by omega)
  · rw [Set.disjoint_left]
    rintro y ⟨v,⟨a,-⟩,rfl⟩ ⟨u,⟨-,b⟩,h⟩
    dsimp only at h
    have p := Restart.P_two b
    have q := le_P v
    have l : P u < P v := by omega
    have g := RO.P_strictMono.lt_iff_lt.1 l
    have := P_mono (show u+1 ≤ v by omega)
    omega

/-- A finite union of whole edges with weights divisible by d has size divisible by d. -/
lemma whole {O : Set ℕ} (fin : O.Finite)
    (closed : ∀ x ∈ O, ∀ y, Col y = Col x → k y = k x → y ∈ O)
    (dv : ∀ x ∈ O, d ∣ W (k x) (Col x)) : d ∣ O.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card O fin,
    Finset.card_eq_sum_card_image (fun x => (Col x,k x)) fin.toFinset]
  refine Finset.dvd_sum fun p hp => ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hp
  have hx' := fin.mem_toFinset.1 hx
  have e : W (k x) (Col x) =
      (fin.toFinset.filter fun y => (Col y,k y) = (Col x,k x)).card := by
    unfold W
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [Finset.coe_filter,fin.mem_toFinset,Prod.mk.injEq,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨closed x hx' y h.1 h.2,h⟩,fun h => h.2⟩
  rw [← e]
  exact dv x hx'

/-- An edge whose weight is nonzero modulo d. -/
def Act (d x : ℕ) := ¬ d ∣ W (k x) (Col x)

/-- The signed count of one across the boundary: active edges occur arbitrarily late. -/
theorem active_far (A : AllFin) (hd : 2 ≤ d) (N : ℕ) : ∃ x ≥ N, Act d x := by
  by_contra! h
  unfold Act at h
  push Not at h
  let S : Set (ℕ → Bool) := Col '' Set.Iic N
  have fS : S.Finite := (Set.finite_Iic N).image _
  have fV : {x | Col x ∈ S}.Finite := by
    have : {x | Col x ∈ S} = ⋃ z ∈ S, {x | Col x = z} := by ext x; simp
    rw [this]; exact fS.biUnion fun z _ => A z
  let O : Set ℕ := {x | Col x ∈ S ∧ Col (x+1) ∉ S}
  let I : Set ℕ := {x | Col x ∉ S ∧ Col (x+1) ∈ S}
  let J : Set ℕ := {x | Col x ∈ S ∧ Col (x+1) ∈ S}
  have fT : {x | Col (x+1) ∈ S}.Finite :=
    fV.preimage (f := fun x => x+1) (fun a _ b _ h => Nat.succ_injective h)
  have fO : O.Finite := fV.subset fun _ h => h.1
  have fI : I.Finite := fT.subset fun _ h => h.2
  have fJ : J.Finite := fV.subset fun _ h => h.1
  have late (x : ℕ) (h : ¬ (Col x ∈ S ∧ Col (x+1) ∈ S)) : N ≤ x := by
    by_contra! l
    exact h ⟨⟨x,Set.mem_Iic.2 l.le,rfl⟩,⟨x+1,Set.mem_Iic.2 l,rfl⟩⟩
  have dO : d ∣ O.ncard := whole fO
    (fun x hx y a b => ⟨by rw [a]; exact hx.1,by rw [(cross b).2 a]; exact hx.2⟩)
    fun x hx => h x (late x fun g => hx.2 g.2)
  have dI : d ∣ I.ncard := whole fI
    (fun x hx y a b => ⟨by rw [a]; exact hx.1,by rw [(cross b).2 a]; exact hx.2⟩)
    fun x hx => h x (late x fun g => hx.1 g.1)
  have e1 : {x | Col x ∈ S}.ncard = J.ncard+O.ncard := by
    rw [← Set.ncard_union_eq _ fJ fO]
    · congr 1; ext x
      by_cases c : Col (x+1) ∈ S <;> simp [J,O,c]
    · rw [Set.disjoint_left]; exact fun x a b => b.2 a.2
  have e2 : {x | Col (x+1) ∈ S}.ncard = J.ncard+I.ncard := by
    rw [← Set.ncard_union_eq _ fJ fI]
    · congr 1; ext x
      by_cases c : Col x ∈ S <;> simp [J,I,c]
    · rw [Set.disjoint_left]; exact fun x a b => b.1 a.1
  have e3 : {x | Col x ∈ S}.ncard = {x | Col (x+1) ∈ S}.ncard+1 := by
    have e : {x | Col x ∈ S} = insert 0 ((fun x => x+1) '' {x | Col (x+1) ∈ S}) := by
      ext x
      cases x with
      | zero =>
        exact iff_of_true ⟨0,Set.mem_Iic.2 (Nat.zero_le _),rfl⟩ (Set.mem_insert _ _)
      | succ x => simp
    rw [e,Set.ncard_insert_of_notMem (by simp) (fT.image _),
      Set.ncard_image_of_injective _ Nat.succ_injective]
  obtain ⟨a,ha⟩ := dO
  obtain ⟨b,hb⟩ := dI
  have f : d*a = d*b+1 := by omega
  have : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_right d b)).1 (f ▸ dvd_mul_right d a)
  exact absurd (Nat.le_of_dvd one_pos this) (by omega)

/-! ### Counting classes by last visit -/

/-- Active columns whose last visit is at most N. -/
noncomputable def S (d N : ℕ) : Finset (ℕ → Bool) := by
  classical exact ((Finset.range (N+1)).image Col).filter fun z =>
    (∃ t, ¬ d ∣ W t z) ∧ ∀ y, Col y = z → y ≤ N

/-- Those with class size nonzero modulo d. -/
noncomputable def D (d N : ℕ) : Finset (ℕ → Bool) := by
  classical exact (S d N).filter fun z => ¬ d ∣ M z

lemma mem_S : z ∈ S d N ↔ (∃ t, ¬ d ∣ W t z) ∧ ∀ y, Col y = z → y ≤ N := by
  classical
  unfold S
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨t,ht⟩ := h.1
  have : {x | Col x = z ∧ k x = t}.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty] at e
    exact ht (by unfold W; rw [e,Set.ncard_empty]; exact dvd_zero d)
  obtain ⟨x,hx⟩ := this
  exact Finset.mem_image.2 ⟨x,Finset.mem_range.2 (Nat.lt_succ_of_le (h.2 x hx.1)),hx.1⟩

lemma mem_D : z ∈ D d N ↔ z ∈ S d N ∧ ¬ d ∣ M z := by
  classical
  unfold D; rw [Finset.mem_filter]

lemma edge (h : ¬ d ∣ W t z) : ∃ x, Col x = z ∧ k x = t := by
  by_contra! e
  refine h ?_
  have : {x | Col x = z ∧ k x = t} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => e x hx.1 hx.2
  unfold W; rw [this,Set.ncard_empty]; exact dvd_zero d

/-- The history after crossing t from z. -/
noncomputable def nx (t : Bool) (z : ℕ → Bool) : ℕ → Bool := by
  classical exact if h : ∃ x, Col x = z ∧ k x = t then Col (h.choose+1) else z

lemma nx_eq (x : ℕ) : nx (k x) (Col x) = Col (x+1) := by
  classical
  have ex : ∃ y, Col y = Col x ∧ k y = k x := ⟨x,rfl,rfl⟩
  have e : nx (k x) (Col x) = Col (ex.choose+1) := by
    unfold nx; rw [dite_eq_left ex]
  rw [e]
  exact (cross ex.choose_spec.2).2 ex.choose_spec.1

theorem count (A : AllFin) (hd : 2 ≤ d) (hN : 1 ≤ N) : (S d N).card+2 ≤ 2*(D d N).card := by
  classical
  let E := ((S d N) ×ˢ (Finset.univ : Finset Bool)).filter fun p => ¬ d ∣ W p.2 p.1
  let E1 := E.filter fun p => ¬ d ∣ Mp (bs (!p.2) (nx p.2 p.1))
  let E2 := E.filter fun p => ¬ ¬ d ∣ Mp (bs (!p.2) (nx p.2 p.1))
  have mE (p : (ℕ → Bool) × Bool) (hp : p ∈ E) : p.1 ∈ S d N ∧ ¬ d ∣ W p.2 p.1 := by
    have := Finset.mem_filter.1 hp
    exact ⟨(Finset.mem_product.1 this.1).1,this.2⟩
  have parts : E1.card+E2.card = E.card := Finset.card_filter_add_card_filter_not _
  have c0 : {x | Col x = Col 0} = {0} := by
    ext x
    refine ⟨fun h => ?_,fun h => by rw [Set.mem_singleton_iff.1 h]; rfl⟩
    by_contra ne
    exact zero_only A (Nat.one_le_iff_ne_zero.2 ne) h
  have m0 : ¬ d ∣ M (Col 0) := by
    unfold M; rw [c0,Set.ncard_singleton]
    exact fun h => absurd (Nat.le_of_dvd one_pos h) (by omega)
  have s0 : Col 0 ∈ S d N := by
    refine mem_S.2 ⟨?_,fun y hy => ?_⟩
    · by_contra! h
      exact m0 (by rw [M_split A]; exact dvd_add (h _) (h _))
    · have : y ∈ ({0} : Set ℕ) := c0 ▸ hy
      rw [Set.mem_singleton_iff.1 this]; omega
  have d0 : Col 0 ∈ D d N := mem_D.2 ⟨s0,m0⟩
  have b1 : E1.card ≤ ((D d N).erase (Col 0)).card := by
    refine Finset.card_le_card_of_injOn (fun p => bs (!p.2) (nx p.2 p.1)) ?_ ?_
    · intro p hp
      obtain ⟨he,hm⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨hs,hw⟩ := mE p he
      obtain ⟨x,hx,kx⟩ := edge hw
      obtain ⟨z,t⟩ := p
      dsimp only at hx kx hs hw hm ⊢
      subst hx; subst kx
      rw [nx_eq] at hm ⊢
      have ne : bs (!k x) (Col (x+1)) ≠ Col 0 := by
        intro h
        refine hm ?_
        have : {y | 1 ≤ y ∧ Col y = bs (!k x) (Col (x+1))} = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy => zero_only A hy.1 (hy.2.trans h)
        unfold Mp; rw [this,Set.ncard_empty]; exact dvd_zero d
      have pos (y : ℕ) (hy : Col y = bs (!k x) (Col (x+1))) : 1 ≤ y := by
        by_contra! l
        obtain rfl : y = 0 := by omega
        exact ne hy.symm
      have mm : M (bs (!k x) (Col (x+1))) = Mp (bs (!k x) (Col (x+1))) := by
        unfold M Mp
        congr 1; ext y
        exact ⟨fun h => ⟨pos y h,h⟩,fun h => h.2⟩
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨ne,mem_D.2 ⟨mem_S.2 ⟨?_,fun v hv => ?_⟩,?_⟩⟩)
      · by_contra! h
        exact hm (by rw [← mm,M_split A]; exact dvd_add (h _) (h _))
      · have v1 := pos v hv
        rcases Nat.lt_or_ge v 2 with l|l
        · omega
        have big := P_big l
        obtain ⟨c,e⟩ := col_bs.1 hv
        obtain ⟨w,rfl⟩ : ∃ w, v = w+1 := ⟨v-1,by omega⟩
        have lt := P_lt_succ w
        have col := k_run (show P w ≤ P (w+1)-1 by omega) (by omega)
        have kk : k (P (w+1)-1) = k x := by
          rw [col]
          rw [Nat.bodd_succ] at c
          revert c
          cases w.bodd <;> cases k x <;> decide
        have := (mem_S.1 hs).2 (P (w+1)-1) ((cross kk).1 (by
          rwa [Nat.sub_add_cancel (by omega)]))
        omega
      · rw [mm]; exact hm
    · intro p hp p' hp' h
      obtain ⟨x,hx,kx⟩ := edge (mE p (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1).2
      obtain ⟨x',hx',kx'⟩ := edge (mE p' (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).1).2
      obtain ⟨z,t⟩ := p
      obtain ⟨z',t'⟩ := p'
      dsimp only at hx kx hx' kx' h
      subst hx; subst kx; subst hx'; subst kx'
      rw [nx_eq,nx_eq] at h
      obtain ⟨a,b⟩ := bs_inj h
      have a : k x = k x' := by revert a; cases k x <;> cases k x' <;> decide
      rw [(cross a).1 b,a]
  have b2 : E2.card ≤ ((S d N).erase (Col 0)).card := by
    refine Finset.card_le_card_of_injOn (fun p => bs p.2 p.1) ?_ ?_
    · intro p hp
      obtain ⟨he,hm⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨hs,hw⟩ := mE p he
      obtain ⟨x,hx,kx⟩ := edge hw
      obtain ⟨z,t⟩ := p
      dsimp only at hx kx hs hw hm ⊢
      subst hx; subst kx
      rw [nx_eq,not_not] at hm
      have w2 : ¬ d ∣ W true (bs (k x) (Col x)) := by
        intro h
        exact hw (by rw [weight A]; exact dvd_add hm h)
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_,mem_S.2 ⟨⟨true,w2⟩,fun u hu => ?_⟩⟩)
      · intro h
        obtain ⟨u,hu,ku⟩ := edge w2
        have : u = 0 := by
          by_contra ne
          exact zero_only A (Nat.one_le_iff_ne_zero.2 ne) (hu.trans h)
        rw [this,Restart.k0] at ku
        exact absurd ku (by decide)
      · exact (le_P u).trans ((mem_S.1 hs).2 _ (col_bs.1 hu).2)
    · intro p _ p' _ h
      obtain ⟨a,b⟩ := bs_inj h
      exact Prod.ext b a
  have low : 2*(S d N).card ≤ E.card+(D d N).card := by
    have e1 : E.card = ∑ z ∈ S d N, ((Finset.univ : Finset Bool).filter fun t => ¬ d ∣ W t z).card := by
      rw [Finset.card_filter,Finset.sum_product]
      exact Finset.sum_congr rfl fun z _ => (Finset.card_filter _ _).symm
    have e2 : (D d N).card = ∑ z ∈ S d N, if ¬ d ∣ M z then 1 else 0 := by
      unfold D; rw [Finset.card_filter]
    rw [e1,e2,← Finset.sum_add_distrib,mul_comm,← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun z hz => ?_
    obtain ⟨⟨t,ht⟩,-⟩ := mem_S.1 hz
    rw [Finset.card_filter,Fintype.sum_bool,M_split A]
    by_cases a : d ∣ W true z <;> by_cases b : d ∣ W false z
    · cases t
      · exact (ht b).elim
      · exact (ht a).elim
    · simp [a,b,(Nat.dvd_add_right a)]
    · simp [a,b,(Nat.dvd_add_left b)]
    · simp [a,b]
  rw [Finset.card_erase_of_mem d0] at b1
  rw [Finset.card_erase_of_mem s0] at b2
  have p1 := Finset.card_pos.2 ⟨_,d0⟩
  have p2 := Finset.card_pos.2 ⟨_,s0⟩
  omega

open Classical in
/-- Equality at N = 1, with the two singleton classes of 0 and 1. -/
theorem count_one (A : AllFin) (hd : 2 ≤ d) : S d 1 = {Col 0,Col 1} ∧ D d 1 = {Col 0,Col 1} := by
  classical
  have ne : Col 0 ≠ Col 1 := fun e => absurd (congrFun e 0) (by decide)
  have sub : S d 1 ⊆ {Col 0,Col 1} := by
    intro z hz
    obtain ⟨⟨t,ht⟩,b⟩ := mem_S.1 hz
    obtain ⟨x,hx,-⟩ := edge ht
    have := b x hx
    rw [← hx,Finset.mem_insert,Finset.mem_singleton]
    obtain rfl|rfl : x = 0 ∨ x = 1 := by omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  have sd : D d 1 ⊆ S d 1 := fun z hz => (mem_D.1 hz).1
  have c := count A hd (le_refl 1)
  have c1 := Finset.card_le_card sd
  have c2 := Finset.card_le_card sub
  rw [Finset.card_pair ne] at c2
  have e : S d 1 = {Col 0,Col 1} :=
    Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair ne]; omega)
  exact ⟨e,(Finset.eq_of_subset_of_card_le sd (by omega)).trans e⟩

end Kol.Hist
#print axioms Kol.Hist.weight
#print axioms Kol.Hist.active_far
#print axioms Kol.Hist.count
#print axioms Kol.Hist.count_one
