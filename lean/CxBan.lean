import CxK
import CxSum

/-! complexity-exponent, sections 1.1, 2.3 and 3.1(b): upper Banach density of a word in K and the
two dictionaries of records. -/
namespace Kol.CX
open List Filter Topology Kol.ReturnGaps
variable {a b c g i j m n h L : ℕ} {e : Bool} {p q u v w x y : List Bool} {s : ℝ}

/-- The number of starts of w in the window of L sites after the cut a. -/
noncomputable def ct (w : List Bool) (a L : ℕ) : ℕ :=
  (@Finset.filter _ (fun i => Occ w (a+i)) (Classical.decPred _) (Finset.range L)).card

lemma ct_le (w : List Bool) (a L : ℕ) : ct w a L ≤ L := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_range L).le

lemma ct_add (w : List Bool) (a L M : ℕ) : ct w a (L+M) = ct w a L+ct w (a+L) M := by
  classical
  unfold ct
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- An injection of starts of u to starts of v that maps windows to windows. -/
lemma ct_inj (f : ℕ → ℕ) (hf : ∀ i < L, Occ u (a+i) → Occ v (b+f i) ∧ f i < L)
    (inj : ∀ i < L, ∀ j < L, Occ u (a+i) → Occ u (a+j) → f i = f j → i = j) :
    ct u a L ≤ ct v b L := by
  classical
  refine Finset.card_le_card_of_injOn f (fun i hi => ?_) fun i hi j hj h => ?_
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨h3,h4⟩ := hf i (Finset.mem_range.1 h1) h2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h4,h3⟩)
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨h3,h4⟩ := Finset.mem_filter.1 hj
    exact inj i (Finset.mem_range.1 h1) j (Finset.mem_range.1 h3) h2 h4 h

/-- ν_w(L), the largest number of starts of w in a window of L sites. -/
noncomputable def nu (w : List Bool) (L : ℕ) : ℕ := sSup (Set.range fun a => ct w a L)

lemma nu_bdd (w : List Bool) (L : ℕ) : BddAbove (Set.range fun a => ct w a L) :=
  ⟨L,by rintro _ ⟨a,rfl⟩; exact ct_le w a L⟩

lemma ct_le_nu (w : List Bool) (a L : ℕ) : ct w a L ≤ nu w L := le_csSup (nu_bdd w L) ⟨a,rfl⟩

lemma nu_attained (w : List Bool) (L : ℕ) : ∃ a, ct w a L = nu w L :=
  Nat.sSup_mem (Set.range_nonempty _) (nu_bdd w L)

lemma nu_le (w : List Bool) (L : ℕ) : nu w L ≤ L := by
  obtain ⟨a,h⟩ := nu_attained w L; rw [← h]; exact ct_le w a L

lemma nu_add (w : List Bool) (L M : ℕ) : nu w (L+M) ≤ nu w L+nu w M := by
  obtain ⟨a,h⟩ := nu_attained w (L+M)
  rw [← h,ct_add]
  exact Nat.add_le_add (ct_le_nu _ _ _) (ct_le_nu _ _ _)

lemma nu_sub (w : List Bool) : Subadditive fun L => (nu w L : ℝ) :=
  fun L M => by
    change (nu w (L+M) : ℝ) ≤ nu w L+nu w M
    exact_mod_cast nu_add w L M

lemma nu_low (w : List Bool) : BddBelow (Set.range fun L : ℕ => (nu w L : ℝ)/L) :=
  ⟨0,by rintro _ ⟨L,rfl⟩; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

/-- The upper Banach density BD(w) of the set of starting sites of w. -/
noncomputable def BD (w : List Bool) : ℝ := limUnder atTop fun L : ℕ => (nu w L : ℝ)/L

/-- The limit in the definition of BD(w) exists. -/
theorem BD_tendsto (w : List Bool) : Tendsto (fun L : ℕ => (nu w L : ℝ)/L) atTop (𝓝 (BD w)) :=
  tendsto_nhds_limUnder ⟨_,(nu_sub w).tendsto_lim (nu_low w)⟩

/-- It is the infimum: BD(w) ≤ ν_w(L)/L. -/
theorem BD_le (w : List Bool) (hL : L ≠ 0) : BD w ≤ (nu w L : ℝ)/L := by
  rw [tendsto_nhds_unique (BD_tendsto w) ((nu_sub w).tendsto_lim (nu_low w))]
  exact (nu_sub w).lim_le_div (nu_low w) hL

lemma BD_nonneg (w : List Bool) : 0 ≤ BD w :=
  ge_of_tendsto (BD_tendsto w) (Eventually.of_forall fun L =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg L))

lemma BD_mono (h : ∀ L, nu u L ≤ nu v L) : BD u ≤ BD v := by
  refine le_of_tendsto_of_tendsto (BD_tendsto u) (BD_tendsto v) (Eventually.of_forall fun L => ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h L) (Nat.cast_nonneg L)

/-- A factor of w has at least as many starts. -/
lemma nu_infix (h : u <:+: v) (L : ℕ) : nu v L ≤ nu u L := by
  obtain ⟨x,y,rfl⟩ := h
  obtain ⟨a,e⟩ := nu_attained (x ++ u ++ y) L
  rw [← e]
  refine (ct_inj (b := a+x.length) id (fun i hi o => ⟨?_,hi⟩) fun i _ j _ _ _ h => h).trans
    (ct_le_nu _ (a+x.length) L)
  have := (occ_append.1 (occ_append.1 o).1).2
  rwa [show a+x.length+id i = a+i+x.length by rw [id]; omega]

lemma BD_infix (h : u <:+: v) : BD v ≤ BD u := BD_mono (nu_infix h)

lemma occ_of_BD (h : 0 < BD w) : ∃ a, Occ w a := by
  classical
  by_contra! n
  have z : ∀ L, nu w L = 0 := fun L => by
    obtain ⟨a,e⟩ := nu_attained w L
    rw [← e,ct,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun i _ => n _
  have := BD_le w one_ne_zero
  rw [z] at this; norm_num at this; linarith

/-- The records whose word occurs in K. -/
def RK : Set (List Bool) := {p | ∃ a, Occ (Mk p) a}

/-- The records whose word has positive upper Banach density. -/
def RP : Set (List Bool) := {p | 0 < BD (Mk p)}

lemma RP_sub : RP ⊆ RK := fun _ h => occ_of_BD h

lemma left_inc (ha : 1 ≤ a) (d : ℕ) : left a+d ≤ left (a+d) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => have := left_strict (show 1 ≤ a+d by omega) (show a+d < a+(d+1) by omega); omega

/-- Lemma 2.3, passing to the parent. -/
lemma nu_parent (e : Bool) (p : List Bool) (L : ℕ) : nu (Mk (e :: p)) L ≤ nu (Mk p) L := by
  classical
  obtain ⟨a,h⟩ := nu_attained (Mk (e :: p)) L
  rw [← h]
  by_cases hn : ∃ i < L, Occ (Mk (e :: p)) (a+i)
  swap
  · have : ct (Mk (e :: p)) a L = 0 := by
      rw [ct,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      exact fun i hi o => hn ⟨i,Finset.mem_range.1 hi,o⟩
    rw [this]; exact Nat.zero_le _
  have choose (i : ℕ) : ∃ c, Occ (Mk (e :: p)) (a+i) → 1 ≤ c ∧ a+i = left c ∧ Occ (Mk p) c := by
    by_cases o : Occ (Mk (e :: p)) (a+i)
    · obtain ⟨c,h1,h2,-,h3⟩ := unpad o
      exact ⟨c,fun _ => ⟨h1,h2,h3⟩⟩
    · exact ⟨0,fun h => absurd h o⟩
  choose f hf using choose
  obtain ⟨i0,l0,o0⟩ : ∃ i0 < L, Occ (Mk (e :: p)) (a+i0) ∧
      ∀ i < i0, ¬ Occ (Mk (e :: p)) (a+i) := by
    refine ⟨Nat.find hn,(Nat.find_spec hn).1,(Nat.find_spec hn).2,fun i hi o => ?_⟩
    exact Nat.find_min hn hi ⟨hi.trans (Nat.find_spec hn).1,o⟩
  have dist : ∀ i < L, Occ (Mk (e :: p)) (a+i) → f i0 ≤ f i ∧ f i-f i0 < L := by
    intro i hi o
    obtain ⟨h1,h2,-⟩ := hf i o
    obtain ⟨h3,h4,-⟩ := hf i0 o0.1
    have i0i : i0 ≤ i := by by_contra q; exact o0.2 i (by omega) o
    have le : f i0 ≤ f i := by
      by_contra q
      have := left_strict h1 (not_le.1 q); omega
    have := left_inc h3 (f i-f i0)
    rw [Nat.add_sub_of_le le] at this
    exact ⟨le,by omega⟩
  refine (ct_inj (b := f i0) (fun i => f i-f i0) (fun i hi o => ?_) fun i hi j hj o o' h => ?_).trans
    (ct_le_nu _ (f i0) L)
  · obtain ⟨h1,h2⟩ := dist i hi o
    refine ⟨?_,h2⟩
    rw [Nat.add_sub_of_le h1]; exact (hf i o).2.2
  · have h1 := (dist i hi o).1
    have h2 := (dist j hj o').1
    have h : f i-f i0 = f j-f i0 := h
    have e : f i = f j := by omega
    have := (hf i o).2.1
    rw [e,← (hf j o').2.1] at this; omega

lemma RK_all (k : ℕ) : ∃ p ∈ RK, p.length = k := by
  obtain ⟨p,l,e⟩ := gap_word 2 k fun i _ => one_le_two.trans (iter_ge le_rfl i)
  exact ⟨p,⟨_,e ▸ occ_seg (iter_le 2 k)⟩,l⟩

lemma left_two (a : ℕ) : left a ≤ 2*a := by
  have : P a ≤ 2*a := by
    induction a with
    | zero => simp [P_zero]
    | succ a ih =>
      have : val (k a) ≤ 2 := by cases k a <;> decide
      rw [P_succ]; omega
  unfold left; omega

lemma iter_two (g : ℕ) : ∀ j, left^[j] g ≤ 2^j*g
  | 0 => by simp
  | j+1 => by
    rw [Function.iterate_succ_apply',pow_succ]
    have := left_two (left^[j] g)
    have := iter_two g j
    nlinarith

/-- The set of all records of one depth. -/
noncomputable def full (k : ℕ) : Finset (List Bool) := (finite_length_eq Bool k).toFinset

lemma mem_full {k : ℕ} : p ∈ full k ↔ p.length = k := by simp [full]

/-- Lemma 2.3: some record of each depth has positive upper Banach density. -/
lemma RP_all (k : ℕ) : ∃ p ∈ RP, p.length = k := by
  classical
  by_contra! no
  have z : ∀ p ∈ full k, BD (Mk p) = 0 := fun p hp => by
    by_contra q
    exact no p ((BD_nonneg _).lt_of_ne' q) (mem_full.1 hp)
  have lim : Tendsto (fun L : ℕ => ∑ p ∈ full k, (nu (Mk p) L : ℝ)/L) atTop (𝓝 0) := by
    have := tendsto_finsetSum (full k) fun p _ => BD_tendsto (Mk p)
    rwa [Finset.sum_eq_zero z] at this
  have c0 : (0 : ℝ) < 1/(4*2^k) := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 (lim.eventually_lt_const c0)
  set G := M+1
  set L := 2^k*(4*G)
  have LM : M ≤ L := by
    have := Nat.one_le_two_pow (n := k)
    simp only [L,G]; nlinarith
  have L0 : (0 : ℝ) < L := by
    have : 0 < L := by positivity
    exact_mod_cast this
  have h := hM L LM
  rw [← Finset.sum_div,div_lt_iff₀ L0] at h
  have low : G ≤ ∑ p ∈ full k, nu (Mk p) L := by
    have H : ∀ g ∈ Finset.Icc 2 (G+1), ∃ p ∈ full k, Occ (Mk p) (0+left^[k] g) := fun g hg => by
      have g2 := (Finset.mem_Icc.1 hg).1
      obtain ⟨p,l,e⟩ := gap_word g k fun i _ => one_le_two.trans (g2.trans (iter_ge g2 i))
      exact ⟨p,mem_full.2 l,by rw [zero_add]; exact e ▸ occ_seg (iter_le g k)⟩
    calc G = (Finset.Icc 2 (G+1)).card := by simp
      _ = ((Finset.Icc 2 (G+1)).image fun g => left^[k] g).card := by
        refine (Finset.card_image_of_injOn fun g hg g' hg' h => ?_).symm
        have a := (Finset.mem_Icc.1 hg).1
        have b := (Finset.mem_Icc.1 hg').1
        exact gap_unique k (fun i _ => one_le_two.trans (a.trans (iter_ge a i)))
          (fun i _ => one_le_two.trans (b.trans (iter_ge b i))) h
      _ ≤ ((full k).biUnion fun p => (Finset.range L).filter fun i => Occ (Mk p) (0+i)).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨p,hp,o⟩ := H g hg
        refine Finset.mem_biUnion.2 ⟨p,hp,Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_,o⟩⟩
        have := iter_two g k
        have := (Finset.mem_Icc.1 hg).2
        have : 2^k*g < 2^k*(4*G) := Nat.mul_lt_mul_of_pos_left (by simp only [G] at *; omega) (by positivity)
        omega
      _ ≤ ∑ p ∈ full k, ((Finset.range L).filter fun i => Occ (Mk p) (0+i)).card :=
        Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun p _ => by
        have := ct_le_nu (Mk p) 0 L
        unfold ct at this; convert this
  have low : (G : ℝ) ≤ ∑ p ∈ full k, (nu (Mk p) L : ℝ) := by exact_mod_cast low
  have e : (1/(4*2^k) : ℝ)*L = G := by simp only [L]; push_cast; field_simp
  rw [e] at h; linarith

/-- Lemma 2.3 for the records that occur in K. -/
theorem dict_RK : Dict RK where
  anc e p := by
    rintro ⟨a,h⟩
    obtain ⟨c,-,-,-,o⟩ := unpad h
    exact ⟨c,o⟩
  fac p q := by rintro ⟨a,h⟩ s; exact h.infix s
  all := RK_all

/-- Lemma 2.3 for the records of positive upper Banach density. -/
theorem dict_RP : Dict RP where
  anc e p h := lt_of_lt_of_le (show 0 < BD (Mk (e :: p)) from h) (BD_mono (nu_parent e p))
  fac p _ h s := lt_of_lt_of_le (show 0 < BD (Mk p) from h) (BD_infix s)
  all := RP_all

/-- The dictionary of all records. -/
theorem dict_all : Dict Set.univ where
  anc _ _ _ := trivial
  fac _ _ _ _ := trivial
  all k := by obtain ⟨p,-,l⟩ := RK_all k; exact ⟨p,trivial,l⟩

/-- Finitely many words of density 0 are together rare in every long window. -/
lemma rare (Q : Finset (List Bool)) (hQ : ∀ p ∈ Q, BD (Mk p) = 0) {r : ℝ} (r0 : 0 < r) :
    ∃ L0 : ℕ, ∀ L ≥ L0, ∑ p ∈ Q, (nu (Mk p) L : ℝ) ≤ r*L := by
  have lim : Tendsto (fun L : ℕ => ∑ p ∈ Q, (nu (Mk p) L : ℝ)/L) atTop (𝓝 0) := by
    have := tendsto_finsetSum Q fun p _ => BD_tendsto (Mk p)
    rwa [Finset.sum_eq_zero hQ] at this
  obtain ⟨M,hM⟩ := eventually_atTop.1 (lim.eventually_lt_const r0)
  refine ⟨M+1,fun L hL => ?_⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have := (hM L (by omega)).le
  rwa [← Finset.sum_div,div_le_iff₀ L0] at this

end Kol.CX
#print axioms Kol.CX.dict_RK
#print axioms Kol.CX.dict_RP
