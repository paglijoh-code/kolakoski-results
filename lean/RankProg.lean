import RankSpec

/-! The rank program of split-rank-drop computes first ends and counts. -/
namespace Kol.RD
open List Kol.OM

lemma getD_list (W : Array Bool) (i : ℕ) : W.getD i false = W.toList.getD i false := by
  rw [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,Array.getElem?_toList]

lemma drop_getD {V : List Bool} {p : ℕ} (h : p < V.length) :
    V.drop p = V.getD p false :: V.drop (p+1) := by
  rw [drop_eq_getElem_cons h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]; rfl

lemma getD_set (M : Array ℕ) (i j m : ℕ) (h : i < M.size) :
    (M.setIfInBounds i m).getD j 0 = if j = i then m else M.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e,Ne.symm e]

/-- Common prefix lengths by distance, for the start p. -/
def Good (V : List Bool) (p : ℕ) (M : Array ℕ) : Prop :=
  M.size = V.length+1 ∧ ∀ g, 1 ≤ g → M.getD g 0 = cp (V.drop (p+g)) (V.drop p)

lemma slice_snoc {V : List Bool} {p j : ℕ} (h : p ≤ j) (l : j < V.length) :
    slice V p (j+1) = slice V p j ++ [V.getD j false] := by
  unfold slice
  rw [take_add_one,drop_append_of_le_length (by rw [length_take]; omega),
    List.getElem?_eq_getElem l,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem l]
  rfl

lemma dv_snoc (U : List Bool) (c : Bool) : dv (U ++ [c]) = ((dv U).1 ^^ !c,(dv U).2 ^^ c) := by
  cases c <;> simp [dv]

lemma cp_drop {V : List Bool} {p j : ℕ} (hp : p < V.length) (hj : j < V.length) :
    cp (V.drop j) (V.drop p) = if (V.getD j false == V.getD p false) = true
      then cp (V.drop (j+1)) (V.drop (p+1))+1 else 0 := by
  rw [drop_getD hp,drop_getD hj,cp]

theorem inner_spec {W : Array Bool} {V : List Bool} (hW : W.toList = V) (F : ℕ → ℕ) {p : ℕ}
    (hp : p < V.length) (k j : ℕ) (hj : p < j) (jk : j+k = V.length) (x y : Bool)
    (hx : dv (slice V p j) = (x,y)) (M : Array ℕ) (s : St) (hM : M.size = V.length+1)
    (new : ∀ g, 1 ≤ g → g < j-p → M.getD g 0 = cp (V.drop (p+g)) (V.drop p))
    (old : ∀ g, j-p ≤ g → M.getD g 0 = cp (V.drop (p+1+g)) (V.drop (p+1))) :
    Good V p (inner W p (F p-p) (V.getD p false) k j x y M s).1 ∧
    (inner W p (F p-p) (V.getD p false) k j x y M s).2 =
      (row V F p j k).foldl (step V F) s := by
  induction k generalizing j x y M s with
  | zero =>
    refine ⟨⟨hM,fun g g1 => ?_⟩,rfl⟩
    change M.getD g 0 = _
    by_cases l : g < j-p
    · exact new g g1 l
    · rw [old g (by omega),drop_eq_nil_of_le (by omega : V.length ≤ p+1+g),
        drop_eq_nil_of_le (by omega : V.length ≤ p+g),cp_nil,cp_nil]
  | succ k ih =>
    have jV : j < V.length := by omega
    have c : W.getD j false = V.getD j false := by rw [getD_list,hW]
    have hm : (if (V.getD j false == V.getD p false) = true then M.getD (j-p) 0+1 else 0) =
        cp (V.drop j) (V.drop p) := by
      rw [cp_drop hp jV,old _ le_rfl,show p+1+(j-p) = j+1 by omega]
    rw [inner]
    simp only [c,hm]
    have r : (row V F p j (k+1)).foldl (step V F) s = (row V F p (j+1) k).foldl (step V F)
        (if F p-p ≤ cp (V.drop j) (V.drop p) then hit s x y (j+(F p-p)) else s) := by
      unfold row
      rw [range'_succ,filter_cons]
      by_cases q : F p-p ≤ cp (V.drop j) (V.drop p)
      · simp only [q,decide_true,ite_true,map_cons,foldl_cons,step,hx]
      · simp only [q,decide_false,ite_false,Bool.false_eq_true]
    rw [r]
    refine ih (j+1) (by omega) (by omega) _ _ ?_ _ _ ?_ ?_ ?_
    · rw [slice_snoc hj.le jV,dv_snoc,hx]
    · rw [Array.size_setIfInBounds,hM]
    · intro g g1 g2
      rw [getD_set _ _ _ _ (by omega)]
      by_cases e : g = j-p
      · rw [ite_eq_left e,e,Nat.add_sub_cancel' hj.le]
      · rw [ite_eq_right e]; exact new g g1 (by omega)
    · intro g g1
      rw [getD_set _ _ _ _ (by omega),ite_eq_right (by omega)]
      exact old g (by omega)

theorem outer_spec {W : Array Bool} {V : List Bool} (hW : W.toList = V) (E : Array ℕ) (p : ℕ)
    (hp : p ≤ V.length) (M : Array ℕ) (hM : Good V p M) (l : List ℕ)
    (hl : ∀ i < V.length-p, l.getD i 0 = mid (state V (fun i => E.getD i 0) (p+i))) :
    (∀ i < V.length, (outer W E p M (state V (fun i => E.getD i 0) p) l).1.getD i 0 =
      mid (state V (fun i => E.getD i 0) i)) ∧
    (outer W E p M (state V (fun i => E.getD i 0) p) l).2 =
      state V (fun i => E.getD i 0) 0 := by
  induction p generalizing M l with
  | zero =>
    refine ⟨fun i hi => ?_,rfl⟩
    change l.getD i 0 = _
    rw [hl i (by omega),zero_add]
  | succ p ih =>
    have c : W.getD p false = V.getD p false := by rw [getD_list,hW]
    have size : W.size = V.length := by rw [← hW,Array.length_toList]
    have x0 : dv (slice V p (p+1)) = (!V.getD p false,V.getD p false) := by
      rw [slice_snoc le_rfl (by omega),dv_snoc,slice_eq,Nat.sub_self,take_zero]
      simp [dv]
    obtain ⟨g,st⟩ := inner_spec hW (fun i => E.getD i 0) (by omega : p < V.length)
      (V.length-(p+1)) (p+1) (by omega) (by omega) _ _ x0 M
      (state V (fun i => E.getD i 0) (p+1)) hM.1 (fun g _ _ => by omega)
      (fun g hg => hM.2 g (by omega))
    have e : state V (fun i => E.getD i 0) p = (row V (fun i => E.getD i 0) p (p+1)
        (V.length-(p+1))).foldl (step V fun i => E.getD i 0)
          (state V (fun i => E.getD i 0) (p+1)) := by
      unfold state
      rw [show V.length-p = V.length-(p+1)+1 by omega,rows,foldl_append]
    rw [← e] at st
    rw [outer]
    simp only [c,size,st]
    refine ih (by omega) _ g _ fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i =>
      rw [getD_cons_succ,hl i (by omega),show p+1+i = p+(i+1) by omega]

theorem layer_spec {W : Array Bool} {V : List Bool} (hW : W.toList = V) (E : Array ℕ) :
    (∀ i < V.length, (layer W E).1.getD i 0 = mid (state V (fun i => E.getD i 0) i)) ∧
    (layer W E).2 = state V (fun i => E.getD i 0) 0 := by
  have size : W.size = V.length := by rw [← hW,Array.length_toList]
  have s0 : (⟨V.length+1,V.length+1,V.length+1,0,0,0,0⟩ : St) =
      state V (fun i => E.getD i 0) V.length := by
    unfold state; rw [Nat.sub_self]; rfl
  unfold layer
  simp only [size]
  rw [s0]
  refine outer_spec hW E _ le_rfl _ ⟨by simp,fun g g1 => ?_⟩ [] fun i hi => by omega
  rw [drop_eq_nil_of_le (by omega : V.length ≤ V.length+g),cp_nil,Array.getD_eq_getD_getElem?,
    Array.getElem?_replicate]
  split <;> rfl

lemma slice_cons {V : List Bool} {p t : ℕ} (h : p < t) (l : p < V.length) :
    slice V p t = V.getD p false :: slice V (p+1) t := by
  rw [slice_eq,slice_eq,drop_getD l,show t-p = t-(p+1)+1 by omega,take_succ_cons]

lemma slice_nil (V : List Bool) {p t : ℕ} (h : t ≤ p) : slice V p t = [] := by
  rw [slice_eq,show t-p = 0 by omega,take_zero]

/-- The first ends of the words with both letters. -/
theorem base_spec {W : Array Bool} {V : List Bool} (hW : W.toList = V) (p e : ℕ) (l : List ℕ)
    (hp : p ≤ V.length) (he : First 0 V p e) (hl : ∀ i < V.length-p, First 0 V (p+i) (l.getD i 0)) :
    ∀ i < V.length, First 0 V i ((base W p e l).getD i 0) := by
  induction p generalizing e l with
  | zero => intro i hi; have := hl i (by omega); rwa [zero_add] at this
  | succ p ih =>
    have pV : p < V.length := by omega
    have size : W.size = V.length := by rw [← hW,Array.length_toList]
    have new : First 0 V p (if (p+1 < W.size && W.getD p false != W.getD (p+1) false) = true
        then p+2 else e) := by
      intro t ht pt
      rw [getD_list,getD_list,hW,size]
      rcases pt.eq_or_lt with rfl|pt
      · rw [slice_nil _ le_rfl]
        have : p < e := by
          by_contra! c
          have := ((he (p+1) (by omega) le_rfl).2 (by omega)).1
          rw [slice_nil _ le_rfl] at this
          simp at this
        refine iff_of_false (fun h => by simpa using h.1) ?_
        split <;> omega
      · rw [slice_cons pt pV]
        have old := he t ht pt
        by_cases t1 : t = p+1
        · subst t1
          have : ¬ InB 0 (slice V (p+1) (p+1)) := fun h => by
            have := h.1; rw [slice_nil _ le_rfl] at this; simp at this
          have := mt old.2 this
          rw [slice_nil _ le_rfl]
          refine iff_of_false ?_ ?_
          · rintro ⟨a,b⟩
            simp only [mem_singleton] at a b
            exact absurd (a.trans b.symm) (by decide)
          · split <;> omega
        · have q : p+1 < V.length := by omega
          have c := slice_cons (by omega : p+1 < t) q
          by_cases d : V.getD p false = V.getD (p+1) false
          · rw [ite_eq_right (by simp only [d]; simp),← old,d]
            rw [c]
            constructor
            · rintro ⟨a,b⟩
              exact ⟨by simpa using a,by simpa using b⟩
            · rintro ⟨a,b⟩
              exact ⟨mem_cons_of_mem _ a,mem_cons_of_mem _ b⟩
          · rw [ite_eq_left (by simpa [q] using d),c]
            refine iff_of_true ?_ (by omega)
            change false ∈ _ ∧ true ∈ _
            revert d
            cases V.getD p false <;> cases V.getD (p+1) false <;> simp
    rw [base]
    refine ih _ _ (by omega) new fun i hi => ?_
    cases i with
    | zero => exact new
    | succ i =>
      rw [getD_cons_succ,show p+(i+1) = p+1+i by omega]; exact hl i (by omega)

theorem start_spec {W : Array Bool} {V : List Bool} (hW : W.toList = V) :
    ∀ i < V.length, First 0 V i ((start W).getD i 0) := by
  have size : W.size = V.length := by rw [← hW,Array.length_toList]
  intro i hi
  have := base_spec hW V.length (V.length+1) [] le_rfl (fun t ht h => by
    rw [show slice V V.length t = [] from drop_eq_nil_of_le (by rw [length_take]; omega)]
    exact iff_of_false (fun h => by simpa using h.1) (by omega)) (fun i hi => by omega) i hi
  unfold start
  rwa [size,Array.getD_eq_getD_getElem?,List.getElem?_toArray,← List.getD_eq_getElem?_getD]

theorem go_spec {W : Array Bool} {V : List Bool} (hW : W.toList = V) (n0 : V ≠ []) (k : ℕ)
    (E : Array ℕ) (s : ℕ) (hE : ∀ i < V.length, First s V i (E.getD i 0)) (r : ℕ)
    (x : ℕ × St) (h : (go W k E)[r]? = some x) :
    First (s+r) V 0 x.1 ∧ ∀ v, x.2.num v = count (s+r) V v := by
  induction k generalizing E s r with
  | zero => simp [go] at h
  | succ k ih =>
    obtain ⟨a,b⟩ := layer_spec hW E
    rw [go] at h
    cases r with
    | zero =>
      simp only [getElem?_cons_zero,Option.some.injEq] at h
      subst h
      refine ⟨hE 0 (length_pos_iff.2 n0),fun v => ?_⟩
      change (layer W E).2.num v = _
      rw [b,state_count hE]; rfl
    | succ r =>
      rw [getElem?_cons_succ] at h
      have := ih (layer W E).1.toArray (s+1) (fun i hi => by
        rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray,← List.getD_eq_getElem?_getD,
          a i hi]
        exact state_first hE hi.le) r h
      rwa [show s+1+r = s+(r+1) by omega] at this

/-- What a line of the table says. -/
theorem table_spec {W : Array Bool} {V : List Bool} (hW : W.toList = V) (n0 : V ≠ []) {k r : ℕ}
    {e a b c d : ℕ} (h : (table W k)[r]? = some (e,a,b,c,d)) :
    (InB r V ↔ e ≤ V.length) ∧ count r V (false,false) = a ∧ count r V (true,false) = b ∧
      count r V (false,true) = c ∧ count r V (true,true) = d := by
  unfold table at h
  rw [getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,q⟩ := h
  obtain ⟨f,n⟩ := go_spec hW n0 k _ 0 (start_spec hW) r x hx
  rw [zero_add] at f n
  simp only [Prod.mk.injEq] at q
  obtain ⟨q0,q1,q2,q3,q4⟩ := q
  have w := f V.length le_rfl (Nat.zero_le _)
  rw [slice_eq,drop_zero,Nat.sub_zero,take_length,q0] at w
  exact ⟨w,(n _).symm.trans q1,(n _).symm.trans q2,(n _).symm.trans q3,(n _).symm.trans q4⟩

/-- Rank plus one; 0 for a word with one letter only. -/
def Rk : ℕ → List Bool → Prop
  | 0, V => ¬ InB 0 V
  | r+1, V => InB r V ∧ ¬ InB (r+1) V

theorem exact_spec {W : Array Bool} {V : List Bool} (hW : W.toList = V) (n0 : V ≠ []) {k r : ℕ}
    (h : exact r (table W k) V.length = true) : Rk (r+1) V := by
  unfold exact at h
  split at h
  · simp at h
  · rename_i e a b c d q
    obtain ⟨i,-,x,y,z⟩ := table_spec hW n0 q
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    refine ⟨i.2 h.1,no_next ?_⟩
    rw [x,y,z]; tauto

end Kol.RD
#print axioms Kol.RD.table_spec
#print axioms Kol.RD.exact_spec
