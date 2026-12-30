import UqPairs

/-!
# structure/unique-or-repeated, Lemma 6: the transfer relations

* `Ix h y i k`: site i lies in the k-th h-cell to the right of the h-cell of site 0.
* `V h d G`: some word from site 0 to a site i belongs to G, reaches at most the 7th h-cell to the right, and
  its ends lie in the same (h+d)-cell but not in the same (h+d−1)-cell.
* `rel_V`: the masses of `V h d G`, d ≥ 7, satisfy the relations (8).
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt

lemma mem_words (n : ℕ) (u : List Bool) : u ∈ words n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [words]
  | succ n ih =>
    simp only [words,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩) <;> simp [(ih v).1 hv]
    · intro h
      cases u with
      | nil => simp at h
      | cons a t =>
        have := (ih t).2 (by simpa using h)
        cases a
        · exact .inl ⟨t,this,rfl⟩
        · exact .inr ⟨t,this,rfl⟩

lemma good_all (u : List Bool) (h : 1 ≤ u.length) (h' : u.length ≤ 8) :
    Bc 9 u+11*Bc 7 u = 6*Bc 8 u+6*Bc 6 u ∧ 5*Bc 7 u ≤ Bc 8 u+6*Bc 6 u ∧ Bc 8 u+9*Bc 6 u ≤ 6*Bc 7 u := by
  have g : good u.length = true := by
    generalize u.length = n at h h'
    interval_cases n
    exacts [good_one,good_two,good_three,good_four,good_five,good_six,good_seven,good_eight]
  have := List.all_eq_true.1 g u ((mem_words _ _).2 rfl)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at this
  omega

lemma sum_rel (l : List (List Bool)) (a b c d : List Bool → ℕ) (h : ∀ p ∈ l, a p+11*b p = 6*c p+6*d p) :
    (l.map a).sum+11*(l.map b).sum = 6*(l.map c).sum+6*(l.map d).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have := h p List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]; omega

lemma count_rel (d : ℕ) (hd : 6 ≤ d) (u : List Bool) (h : 1 ≤ u.length) (h' : u.length ≤ 8) :
    Bc (d+3) u+11*Bc (d+1) u = 6*Bc (d+2) u+6*Bc d u := by
  induction d,hd using Nat.le_induction generalizing u with
  | base => exact (good_all u h h').1
  | succ d hd ih =>
    by_cases l : u.length = 1
    · simp only [Bc,l,ite_true,pow_succ]; omega
    · have s (δ : Fin 3) := sum_rel (par δ u) (Bc (d+3)) (Bc (d+1)) (Bc (d+2)) (Bc d) fun p hp => by
        have := (par_both δ u).2 p hp
        exact ih p this.1 (this.2.trans h')
      have := s 0; have := s 1; have := s 2
      rw [show Bc (d+1+3) u = _ from by rw [Bc,ite_eq_right l],show Bc (d+1+1) u = _ from by rw [Bc,ite_eq_right l],
        show Bc (d+1+2) u = _ from by rw [Bc,ite_eq_right l],show Bc (d+1) u = _ from by rw [Bc,ite_eq_right l]]
      omega

/-- The relations (8). -/
structure Rel (f : ℕ → ℝ) : Prop where
  nn : ∀ d, 0 ≤ f d
  rc : ∀ d ≥ 7, f (d+2) = f (d+1)-2/9*f d
  lo : 2/3*f 7 ≤ f 8
  hi : f 8 ≤ f 7

lemma Rel.zero : Rel fun _ => 0 := ⟨fun _ => le_rfl,fun _ _ => by ring,by norm_num,le_rfl⟩
lemma Rel.add {f g : ℕ → ℝ} (a : Rel f) (b : Rel g) : Rel fun d => f d+g d :=
  ⟨fun d => add_nonneg (a.nn d) (b.nn d),fun d h => by simp only [a.rc d h,b.rc d h]; ring,
    by linarith [a.lo,b.lo],by linarith [a.hi,b.hi]⟩
lemma Rel.mul {f : ℕ → ℝ} (a : Rel f) {c : ℝ} (hc : 0 ≤ c) : Rel fun d => c*f d :=
  ⟨fun d => mul_nonneg hc (a.nn d),fun d h => by simp only [a.rc d h]; ring,
    by nlinarith [a.lo],by nlinarith [a.hi]⟩
lemma Rel.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Rel (f i)) :
    Rel fun d => ∑ i ∈ s, f i d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rel.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Rel.congr {f g : ℕ → ℝ} (a : Rel f) (nn : ∀ d, 0 ≤ g d) (h : ∀ d ≥ 1, g d = f d) : Rel g :=
  ⟨nn,fun d k => by rw [h _ (by omega),h _ (by omega),h _ (by omega)]; exact a.rc d k,
    by rw [h _ (by omega),h _ (by omega)]; exact a.lo,by rw [h _ (by omega),h _ (by omega)]; exact a.hi⟩

/-- The word u stands at site 0 and lies in the d-cell of site 0, not in its (d−1)-cell. -/
def Ex (d : ℕ) (u : List Bool) : Set (ℤ → Bool) :=
  {y | wd y 0 u.length = u ∧ (u.length:ℤ) ≤ th d y ∧ th (d-1) y < u.length}

lemma Ex_eq (d : ℕ) (u : List Bool) : Ex d u = In d u \ In (d-1) u := by
  ext y
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b⟩,fun h => absurd h.2 (not_le.2 c)⟩
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,b,not_le.1 fun h => c ⟨a,h⟩⟩

lemma meas_Ex (d : ℕ) (u : List Bool) : MeasurableSet (Ex d u) := by
  rw [Ex_eq]; exact (meas_In d u).diff (meas_In _ u)

lemma Ex_real (d : ℕ) (u : List Bool) (hu : u ≠ []) :
    nu.real (Ex (d+1) u) = (Bc (d+1) u-3*Bc d u)/(2*3^(d+1)) := by
  have e : (In d u ∩ In (d+1) u : Set _) =ᵐ[nu] In d u := by
    filter_upwards [ae_Xs nu_mem] with y hy
    refine ⟨fun h => h.1,fun h => ⟨h,h.1,h.2.trans ?_⟩⟩
    exact (tile_mono d hy).2
  have := measureReal_inter_add_sdiff (μ := nu) (s := In (d+1) u) (meas_In d u)
  rw [inter_comm,measureReal_congr e,In_real _ u hu,In_real _ u hu] at this
  rw [Ex_eq,Nat.add_sub_cancel,eq_sub_of_add_eq' this,pow_succ]
  field_simp

lemma rel_Ex (u : List Bool) (h : 1 ≤ u.length) (h' : u.length ≤ 8) : Rel fun d => nu.real (Ex d u) := by
  have hu : u ≠ [] := by rintro rfl; simp at h
  have g := good_all u h h'
  have g2 : (5:ℝ)*Bc 7 u ≤ Bc 8 u+6*Bc 6 u := by exact_mod_cast g.2.1
  have g3 : (Bc 8 u:ℝ)+9*Bc 6 u ≤ 6*Bc 7 u := by exact_mod_cast g.2.2
  refine ⟨fun _ => measureReal_nonneg,fun d hd => ?_,?_,?_⟩
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
    have c : (Bc (m+3) u:ℝ)+11*Bc (m+1) u = 6*Bc (m+2) u+6*Bc m u := by
      exact_mod_cast count_rel m (by omega) u h h'
    show nu.real (Ex (m+2+1) u) = nu.real (Ex (m+1+1) u)-2/9*nu.real (Ex (m+1) u)
    rw [Ex_real _ u hu,Ex_real _ u hu,Ex_real _ u hu,show (Bc (m+2+1) u:ℝ) = 6*Bc (m+2) u+6*Bc m u-11*Bc (m+1) u by
      linarith]
    simp only [pow_succ]; field_simp; ring
  · rw [show (7:ℕ) = 6+1 from rfl,show (8:ℕ) = 7+1 from rfl,Ex_real _ u hu,Ex_real _ u hu]
    rw [div_eq_mul_inv,div_eq_mul_inv]; norm_num; linarith
  · rw [show (7:ℕ) = 6+1 from rfl,show (8:ℕ) = 7+1 from rfl,Ex_real _ u hu,Ex_real _ u hu]
    rw [div_eq_mul_inv,div_eq_mul_inv]; norm_num; linarith

/-! ### Cells to the right -/

def Ix : ℕ → (ℤ → Bool) → ℕ → ℕ → Prop
  | 0,_,i,k => i = k
  | h+1,y,i,k => ∃ K : ℕ, InRun y i K ∧ Ix h (DD y) K k

/-- No word of G is a proper beginning of another. -/
def Unq (G : Set (List Bool)) : Prop := [] ∉ G ∧ ∀ u ∈ G, ∀ v ∈ G, u <+: v → u = v

def V (h d : ℕ) (G : Set (List Bool)) : Set (ℤ → Bool) :=
  {y | ∃ i : ℕ, wd y 0 (i+1) ∈ G ∧ ∃ k ≤ 7, Ix h y i k ∧ (k:ℤ) < th d (DD^[h] y) ∧ th (d-1) (DD^[h] y) ≤ k}

lemma meas_InRun (i K : ℤ) : MeasurableSet {y : ℤ → Bool | InRun y i K} := by
  have m (k : ℤ) : Measurable fun y : ℤ → Bool => st y+rs (hd y) k :=
    measurable_st.add ((measurable_rs k).comp measurable_hd)
  exact (measurableSet_le (m K) measurable_const).inter (measurableSet_lt measurable_const (m (K+1)))

lemma meas_Ix (h i k : ℕ) : MeasurableSet {y | Ix h y i k} := by
  induction h generalizing i with
  | zero => exact MeasurableSet.const _
  | succ h ih =>
    have : {y | Ix (h+1) y i k} = ⋃ K : ℕ, {y | InRun y i K} ∩ DD ⁻¹' {y | Ix h y K k} := by
      ext y; simp only [Ix,mem_iUnion,mem_inter_iff,mem_preimage,Set.mem_ofPred_eq]
    rw [this]
    exact .iUnion fun K => (meas_InRun _ _).inter (measurable_DD (ih K))

lemma meas_V (h d : ℕ) (G : Set (List Bool)) : MeasurableSet (V h d G) := by
  have : V h d G = ⋃ i : ℕ, {y | wd y 0 (i+1) ∈ G} ∩ ⋃ k : ℕ, ⋃ _ : k ≤ 7, {y | Ix h y i k} ∩
      ({y | (k:ℤ) < th d (DD^[h] y)} ∩ {y | th (d-1) (DD^[h] y) ≤ k}) := by
    ext y; simp only [V,mem_iUnion,mem_inter_iff,Set.mem_ofPred_eq,exists_prop]
  rw [this]
  have m := measurable_DD.iterate h
  exact .iUnion fun i => (meas_wd G _).inter (.iUnion fun k => .iUnion fun _ => (meas_Ix h i k).inter
    ((measurableSet_lt measurable_const ((measurable_th d).comp m)).inter
      (measurableSet_le ((measurable_th _).comp m) measurable_const)))

/-- The words above the words of G. -/
def ups (G : Set (List Bool)) (b : Bool) (δ : Fin 3) : Set (List Bool) := {p | ∃ u ∈ G, Bl b (of δ) p u}

lemma Unq.ups {G : Set (List Bool)} (h : Unq G) (b : Bool) (δ : Fin 3) : Unq (ups G b δ) := by
  refine ⟨fun ⟨u,_,k⟩ => k.ne rfl,?_⟩
  rintro p ⟨u,hu,a⟩ q ⟨v,hv,c⟩ e
  have pre : (E b p).drop (of δ) <+: (E b q).drop (of δ) := by
    obtain ⟨t,rfl⟩ := e
    rw [E_append]
    exact (List.prefix_append _ _).drop _
  have f : u = v := by
    rcases le_total u.length v.length with l | l
    · exact h.2 u hu v hv (List.prefix_of_prefix_length_le (a.2.1.trans pre) c.2.1 l)
    · exact (h.2 v hv u hu (List.prefix_of_prefix_length_le c.2.1 (a.2.1.trans pre) l)).symm
  exact bl_uniq a c (by rw [f]) e

lemma V_succ {y : ℤ → Bool} (hy : NoTri y) (h d : ℕ) (G : Set (List Bool)) :
    y ∈ V (h+1) d G ↔ DD y ∈ V h d (ups G (y 0) (dig y)) := by
  constructor
  · rintro ⟨i,hG,k,k7,⟨K,hK,hI⟩,r⟩
    exact ⟨K,⟨_,hG,(bl_row hy K _).2 ⟨i,rfl,hK⟩⟩,k,k7,hI,r⟩
  · rintro ⟨K,⟨u,hG,B⟩,k,k7,hI,r⟩
    obtain ⟨i,rfl,hK⟩ := (bl_row hy K u).1 B
    exact ⟨i,hG,k,k7,⟨K,hK,hI⟩,r⟩

lemma V_letter (h d : ℕ) (G : Set (List Bool)) (b : Bool) :
    V h d G ∩ at0 b = V h d {u ∈ G | u.head? = some b} := by
  ext y
  constructor
  · rintro ⟨⟨i,hG,r⟩,e⟩
    refine ⟨i,⟨hG,?_⟩,r⟩
    obtain ⟨t,f⟩ := wd_front y i
    rw [f]; exact congrArg some e
  · rintro ⟨i,⟨hG,e⟩,r⟩
    refine ⟨⟨i,hG,r⟩,?_⟩
    obtain ⟨t,f⟩ := wd_front y i
    rw [f] at e; exact Option.some.inj e

lemma Unq.sub {G H : Set (List Bool)} (h : Unq G) (s : H ⊆ G) : Unq H :=
  ⟨fun k => h.1 (s k),fun u hu v hv => h.2 u (s hu) v (s hv)⟩

lemma V_real (h d : ℕ) (G : Set (List Bool)) : nu.real (V (h+1) d G) =
    ∑ b : Bool, ∑ δ : Fin 3, 1/3*nu.real (V h d {u ∈ ups G b δ | u.head? = some (lt δ)}) := by
  have key (b : Bool) (δ : Fin 3) : nu.real (V (h+1) d G ∩ at0 b ∩ {x | dig x = δ}) =
      1/3*nu.real (V h d {u ∈ ups G b δ | u.head? = some (lt δ)}) := by
    rw [← V_letter,← digit_law (meas_V h d _) b δ]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with y hy
    have := V_succ (noTri_of_mem_Xs hy) h d G
    constructor
    · rintro ⟨⟨a,e⟩,f⟩
      have e' : y 0 = b := e
      have f' : dig y = δ := f
      refine ⟨⟨e,f⟩,?_⟩
      have := this.1 a
      rwa [e',f'] at this
    · rintro ⟨⟨e,f⟩,a⟩
      have e' : y 0 = b := e
      have f' : dig y = δ := f
      refine ⟨⟨this.2 ?_,e⟩,f⟩
      rw [e',f']; exact a
  rw [split_letter,split_digit,split_digit (V (h+1) d G ∩ at0 true),Fintype.sum_bool,add_comm]
  simp only [key]

lemma V_zero {G : Set (List Bool)} (hG : Unq G) : ∃ s : Finset (List Bool),
    (∀ u ∈ s, 1 ≤ u.length ∧ u.length ≤ 8) ∧ ∀ d ≥ 1, nu.real (V 0 d G) = ∑ u ∈ s, nu.real (Ex d u) := by
  classical
  refine ⟨((Finset.range 9).biUnion fun n => (words n).toFinset).filter (· ∈ G),fun u hu => ?_,fun d hd => ?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.1 hu
    obtain ⟨n,hn,c⟩ := Finset.mem_biUnion.1 a
    have := (mem_words n u).1 (List.mem_toFinset.1 c)
    have := Finset.mem_range.1 hn
    have : u ≠ [] := by rintro rfl; exact hG.1 b
    have := List.length_pos_iff.2 this
    omega
  · rw [← measureReal_biUnion_finset ?_ fun u _ => meas_Ex d u]
    · congr 1
      ext y
      simp only [V,mem_iUnion,Set.mem_ofPred_eq,exists_prop,Ix,Function.iterate_zero,id]
      constructor
      · rintro ⟨i,g,k,k7,rfl,a,b⟩
        refine ⟨_,Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨i+1,Finset.mem_range.2 (by omega),
          List.mem_toFinset.2 ((mem_words _ _).2 (length_wd _ _ _))⟩,g⟩,by rw [length_wd],?_,?_⟩
        · rw [length_wd]; push_cast; omega
        · rw [length_wd]; push_cast; omega
      · rintro ⟨u,hu,e,a,b⟩
        obtain ⟨p,g⟩ := Finset.mem_filter.1 hu
        obtain ⟨n,hn,c⟩ := Finset.mem_biUnion.1 p
        have l := (mem_words n u).1 (List.mem_toFinset.1 c)
        have := Finset.mem_range.1 hn
        have : u ≠ [] := by rintro rfl; exact hG.1 g
        have := List.length_pos_iff.2 this
        refine ⟨u.length-1,by rw [Nat.sub_add_cancel this,e]; exact g,_,by omega,rfl,by omega,by omega⟩
    · intro u hu v hv ne
      have a := (Finset.mem_filter.1 hu).2
      have b := (Finset.mem_filter.1 hv).2
      refine Set.disjoint_left.2 fun y h k => ne ?_
      rcases le_total u.length v.length with l | l
      · exact hG.2 u a v b (by rw [← h.1,← k.1]; simpa using wd_pre y 0 l)
      · exact (hG.2 v b u a (by rw [← h.1,← k.1]; simpa using wd_pre y 0 l)).symm

/-- **Lemma 6**, for any set of words none of which begins another. -/
theorem rel_V (h : ℕ) {G : Set (List Bool)} (hG : Unq G) : Rel fun d => nu.real (V h d G) := by
  induction h generalizing G with
  | zero =>
    obtain ⟨s,l,e⟩ := V_zero hG
    exact (Rel.sum s fun u hu => rel_Ex u (l u hu).1 (l u hu).2).congr (fun _ => measureReal_nonneg) e
  | succ h ih =>
    simp only [V_real]
    exact Rel.sum _ fun b _ => Rel.sum _ fun δ _ => (ih ((hG.ups b δ).sub (Set.sep_subset _ _))).mul (by norm_num)

end Kol.Uq
