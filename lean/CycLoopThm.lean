import CycLoop
import CycErg

/-! different-means, Theorem 3: for b = 16k the two loops can be used in any order. This gives
continuum many minimal, uniquely ergodic subsystems of the smooth two-sided sequences over {1,b}. -/
namespace Kol.Cy.Lp
open Finset Cardinal MeasureTheory
open Kol.MA (Let IsD UFreq Rows XX Sh YY System MinSys ZFreq YY_sub YY_freq)
variable {k n x y : ℕ} {e e' : ℕ → Bool} {l : Bool}

lemma pl_hl (h : y/128 = lb x) : pl k y = hl k x := by
  unfold pl hl
  by_cases q : y < 128
  · rw [ite_eq_left q,ite_eq_left (by omega)]
  · rw [ite_eq_right q,ite_eq_right (by omega)]

/-- The rules for the sequence e of loops are rules in the sense of Var. -/
theorem var (k1 : 1 ≤ k) (e : ℕ → Bool) : Var (sg k e) (pl k) (hl k) (Ge e) (Re e) (he e) 18
    root.toFinset ((16*k)^18) where
  Q0 := by omega
  pos x := by unfold pl; split <;> omega
  mem n x g y hy := ((step e n).mem x g y (wd_mem hy)).1
  len n x _ := wd_len
  letter n x g y hy := pl_hl ((step e n).mem x g y (wd_mem hy)).2
  hG n := (heads _ _ (Nat.mod_lt _ (by omega))).2
  first n := by
    have a := wd_head (d := (rd (e (n/18))).getD (n%18) 0) (x := he e (n+1)) k1
    rw [nH,(heads (e (n/18)) (n%18) (Nat.mod_lt _ (by omega))).1] at a
    obtain ⟨L,hL⟩ := List.head?_eq_some_iff.mp a
    refine ⟨L,?_⟩
    unfold sg
    rw [nH,hL]; rfl
  chain n x g := (step e n).wd g
  joint n x y r u hu v hv := by
    obtain rfl := Option.some.inj ((wd_last k1).symm.trans hu)
    obtain rfl := Option.some.inj ((wd_head k1).symm.trans hv)
    exact (step e n).joint x y r
  alt n x y r := by
    have := (step e n).ne x y r
    have := lb_lt (x := x)
    have := lb_lt (x := y)
    unfold hl
    split <;> split <;> omega
  GA j x := by
    unfold Ge
    rw [show 18*j%18 = 0 by omega,List.mem_toFinset]; rfl
  two := by decide
  all j x hx y hy := V_all k1 e j (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  lenl j x hx := by
    have := V_sum (k := k) (fun _ => 1) (root_lt x (List.mem_toFinset.mp hx)) e j
    rw [len_sum,len_sum] at this
    rw [this]; exact lw_le k1

/-- The row n for the sequence e of loops. -/
def rw' (k : ℕ) (e : ℕ → Bool) (n : ℕ) : ℕ → ℕ := Var.row (sg k e) (pl k) (he e) 18 n

lemma rw_two (n r : ℕ) : Let (16*k) (rw' k e n r) := by
  unfold rw' Var.row pl
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! The shares. -/

lemma root_ne : root.toFinset.Nonempty := ⟨2,by decide⟩

/-- The greatest share of b in a word of the loop T₀. -/
noncomputable def hi (k : ℕ) : ℝ := root.toFinset.sup' root_ne (shr k false)

/-- The least share of b in a word of the loop T₁. -/
noncomputable def lo (k : ℕ) : ℝ := root.toFinset.inf' root_ne (shr k true)

lemma len_pos (k1 : 1 ≤ k) (l : Bool) (hx : x ∈ root) : (0 : ℝ) < (lw k l x).length := by
  have a := V_all k1 (fun _ => l) 0 hx hx
  have b := V_sum (k := k) (fun _ => 1) (root_lt x hx) (fun _ => l) 0
  rw [len_sum,len_sum] at b
  have := List.length_pos_of_mem a
  exact_mod_cast b ▸ this

theorem hi_lt_lo (k1 : 1 ≤ k) : hi k < lo k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' k1
  have W : (0 : ℝ) < ev u sW := by
    have := side_true (x := 2) (by decide) u
    exact_mod_cast Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt this)
  refine lt_trans (b := (ev u sV : ℝ)/ev u sW) ?_ ?_
  · refine (Finset.sup'_lt_iff _).mpr fun x hx => ?_
    have hx := List.mem_toFinset.mp hx
    unfold shr
    rw [div_lt_div_iff₀ (len_pos k1 _ hx) W]
    exact_mod_cast side_false hx u
  · refine (Finset.lt_inf'_iff _).mpr fun x hx => ?_
    have hx := List.mem_toFinset.mp hx
    unfold shr
    rw [div_lt_div_iff₀ W (len_pos k1 _ hx)]
    exact_mod_cast side_true hx u

/-- The intervals: the shares of b in the words of the two loops. -/
noncomputable def iv (k : ℕ) (l : Bool) : Set ℝ :=
  Set.Icc (root.toFinset.inf' root_ne (shr k l)) (root.toFinset.sup' root_ne (shr k l))

lemma iv_disj (k1 : 1 ≤ k) : Disjoint (iv k false) (iv k true) :=
  Set.disjoint_left.mpr fun _ a b => absurd (hi_lt_lo k1) (not_lt.mpr (b.1.trans a.2))

lemma ib_sum : ∀ L : List ℕ, (∀ y ∈ L, y < 256) → 1 ≤ k →
    (L.map (ib (pl k) (16*k))).sum = ((L.map fun x => x/128).sum : ℕ)
  | [], _, _ => by simp
  | a::L, h, k1 => by
    have := h a (by simp)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      ib_sum L (fun y hy => h y (List.mem_cons_of_mem _ hy)) k1,Nat.cast_add]
    congr 1
    unfold ib pl
    by_cases q : a < 128
    · rw [ite_eq_left q,ite_eq_right (by omega),Nat.div_eq_of_lt q,Nat.cast_zero]
    · rw [ite_eq_right q,ite_eq_left rfl,show a/128 = 1 by omega,Nat.cast_one]

/-- The row 18j has a uniform frequency of b, in the interval of the loop e j. -/
theorem freq (k1 : 1 ≤ k) (e : ℕ → Bool) (j : ℕ) :
    ∃ f ∈ iv k (e j), UFreq (16*k) (rw' k e (18*j)) f := by
  have H := var k1 e
  obtain ⟨f,F,a,b⟩ := H.ufreq (b := 16*k) j
  have key : ∀ x ∈ root.toFinset, ((V (sg k e) (18*j) 18 x).map (ib (pl k) (16*k))).sum =
      shr k (e j) x*(V (sg k e) (18*j) 18 x).length := fun x hx => by
    have hr := List.mem_toFinset.mp hx
    have hx2 := root_lt x hr
    have l1 := V_sum (k := k) (fun _ => 1) hx2 e j
    rw [len_sum,len_sum] at l1
    have G : x ∈ rowA (e ((18*j+18)/18)) ((18*j+18)%18) := by
      have := (H.GA (j+1) x).mpr hx
      exact this
    rw [ib_sum _ (fun y hy => root_lt y (List.mem_toFinset.mp ((H.GA j y).mp
      (Var.V_mem H (18*j) 18 x G y hy)))) k1,V_sum (fun x => x/128) hx2,l1]
    unfold shr
    rw [div_mul_cancel₀ _ (len_pos k1 _ hr).ne']; rfl
  refine ⟨f,⟨b _ fun x hx => ?_,a _ fun x hx => ?_⟩,F⟩
  · rw [key x hx]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ hx) (Nat.cast_nonneg _)
  · rw [key x hx]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ hx) (Nat.cast_nonneg _)

/-! The subsystems. -/

/-- The subsystem of the sequence e of loops. -/
def Xe (k : ℕ) (e : ℕ → Bool) : Set (ℤ → ℕ) := YY (rw' k e 0)

lemma xe_sub (k1 : 1 ≤ k) : Xe k e ⊆ XX (16*k) :=
  YY_sub (by omega) ((var k1 e).smooth (fun x => by
    unfold pl; split
    · exact Or.inl rfl
    · exact Or.inr rfl) 0)

lemma xe_min (k1 : 1 ≤ k) : MinSys (Xe k e) :=
  yy_min (b := 16*k) (rw_two 0) fun a n => (var k1 e).recur 0 a n

lemma xe_erg (k1 : 1 ≤ k) : ∃ μ : Measure (ℤ → ℕ), Ergodic (Sh 1) μ ∧ IsProbabilityMeasure μ ∧
    μ (Xe k e)ᶜ = 0 ∧ ∀ ν : Measure (ℤ → ℕ), MeasurePreserving (Sh 1) ν ν →
      IsProbabilityMeasure ν → ν (Xe k e)ᶜ = 0 → ν = μ :=
  yy_unique (b := 16*k) (rw_two 0) fun w => (var k1 e).word 0 w

/-- The frequencies of b in the derivatives of the orders 18j. -/
lemma xe_freq (k1 : 1 ≤ k) {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} (H : Rows (16*k) r c)
    (h : r 0 ∈ Xe k e) (j : ℕ) : ∃ f ∈ iv k (e j), ZFreq (16*k) (r (18*j)) f := by
  obtain ⟨f,hf,F⟩ := freq k1 e j
  exact ⟨f,hf,YY_freq F (yy_rows H (fun n => (var k1 e).der n) h (18*j))⟩

lemma xe_disj (k1 : 1 ≤ k) (ne : e ≠ e') : Disjoint (Xe k e) (Xe k e') :=
  Set.disjoint_left.mpr fun z a b => by
    obtain ⟨r,c,H,rfl⟩ := xe_sub k1 a
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    obtain ⟨f,hf,F⟩ := xe_freq k1 H a j
    obtain ⟨g,hg,G⟩ := xe_freq k1 H b j
    obtain rfl := F.unique G
    have D := Set.disjoint_left.mp (iv_disj k1)
    cases h : e j <;> cases h' : e' j <;> rw [h] at hf hj <;> rw [h'] at hg hj
    · exact hj rfl
    · exact D hf hg
    · exact D hg hf
    · exact hj rfl

/-- Theorem 3. Here 16k is the letter b, XX b the space of the smooth two-sided sequences over
{1,b}, and r j the derivative of order j of r 0 when Rows b r c holds. -/
theorem theorem_three (k1 : 1 ≤ k) : ∃ I : Bool → Set ℝ,
    (∀ l, ∃ a b : ℝ, a ≤ b ∧ I l = Set.Icc a b) ∧ Disjoint (I false) (I true) ∧
    ∃ X : (ℕ → Bool) → Set (ℤ → ℕ),
      (∀ e, X e ⊆ XX (16*k) ∧ MinSys (X e) ∧
        ∃ μ : Measure (ℤ → ℕ), Ergodic (Sh 1) μ ∧ IsProbabilityMeasure μ ∧ μ (X e)ᶜ = 0 ∧
          ∀ ν : Measure (ℤ → ℕ), MeasurePreserving (Sh 1) ν ν → IsProbabilityMeasure ν →
            ν (X e)ᶜ = 0 → ν = μ) ∧
      (∀ e r c, Rows (16*k) r c → r 0 ∈ X e → ∀ j, ∃ f ∈ I (e j), ZFreq (16*k) (r (18*j)) f) ∧
      ∀ e e', e ≠ e' → Disjoint (X e) (X e') := by
  refine ⟨iv k,fun l => ⟨_,_,?_,rfl⟩,iv_disj k1,Xe k,fun e => ⟨xe_sub k1,xe_min k1,xe_erg k1⟩,
    fun e r c H h j => xe_freq k1 H h j,fun e e' ne => xe_disj k1 ne⟩
  obtain ⟨x,hx⟩ := root_ne
  exact (Finset.inf'_le _ hx).trans (Finset.le_sup' _ hx)

/-- There are exactly continuum many minimal subsystems. -/
theorem card_minimal (k1 : 1 ≤ k) : #{Y : Set (ℤ → ℕ) | Y ⊆ XX (16*k) ∧ MinSys Y} = 𝔠 := by
  refine le_antisymm (closed_card _ fun Y h => h.2.1.closed) (seq_card (Xe k)
    (fun e => ⟨xe_sub k1,xe_min k1⟩) fun e e' h => ?_)
  by_contra ne
  obtain ⟨z,hz⟩ := (xe_min (e := e) k1).1.ne
  exact Set.disjoint_left.mp (xe_disj k1 ne) hz (h ▸ hz)

/-- There are exactly continuum many ergodic measures. -/
theorem card_ergodic (k1 : 1 ≤ k) : #{μ : Measure (ℤ → ℕ) | Ergodic (Sh 1) μ ∧
    IsProbabilityMeasure μ ∧ μ (XX (16*k))ᶜ = 0} = 𝔠 := by
  choose m hm using fun e => xe_erg (k := k) (e := e) k1
  refine le_antisymm (meas_card _ fun μ h => h.2.1) (seq_card m
    (fun e => ⟨(hm e).1,(hm e).2.1,measure_mono_null (Set.compl_subset_compl.mpr (xe_sub k1))
      (hm e).2.2.1⟩) fun e e' h => ?_)
  by_contra ne
  have a := (hm e).2.2.1
  have b := (hm e').2.2.1
  rw [← h] at b
  have := (hm e).2.1
  have u : m e Set.univ ≤ m e (Xe k e)ᶜ+m e (Xe k e')ᶜ := by
    refine (measure_mono fun z _ => ?_).trans (measure_union_le _ _)
    by_cases w : z ∈ Xe k e
    · exact Or.inr fun w' => Set.disjoint_left.mp (xe_disj k1 ne) w w'
    · exact Or.inl w
  rw [a,b,measure_univ] at u
  simp at u

end Kol.Cy.Lp

#print axioms Kol.Cy.Lp.theorem_three
#print axioms Kol.Cy.Lp.card_minimal
#print axioms Kol.Cy.Lp.card_ergodic
