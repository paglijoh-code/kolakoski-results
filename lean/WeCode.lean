import WeEnt

/-! entropy/window-entropy: the entropy of a window, when a stretch of the sequence is cut into blocks
with labels. -/
namespace Kol.We
open Finset
variable {β T : Type*} {n m N a b i L p x : ℕ}

/-- The word of n letters of z at the place a. -/
def wn (z : ℕ → β) (a n : ℕ) : List β := (List.range n).map fun i => z (a+i)

/-- The entropy of the window of n letters at a uniform place among the first N. -/
noncomputable def Hw (z : ℕ → β) (n N : ℕ) : ℝ := ent N fun x => wn z x n

@[simp] lemma length_wn (z : ℕ → β) (a n : ℕ) : (wn z a n).length = n := by simp [wn]

lemma wn_add (z : ℕ → β) (a m n : ℕ) : wn z a (m+n) = wn z a m ++ wn z (a+m) n := by
  unfold wn
  rw [List.range_add,List.map_append,List.map_map]
  simp [Function.comp_def,Nat.add_assoc]

lemma wn_sub (z : ℕ → β) (a : ℕ) (h : p+n ≤ L) : ((wn z a L).drop p).take n = wn z (a+p) n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show p+n+r = p+(n+r) by omega,wn_add,List.drop_left' (length_wn ..),wn_add,
    List.take_left' (length_wn ..)]

/-- A stretch of z, cut at c 0 < c 1 < … < c m into the blocks with the labels t 0, t 1, … -/
structure Cuts (z : ℕ → β) (word : T → List β) (c : ℕ → ℕ) (t : ℕ → T) (m : ℕ) : Prop where
  lt : ∀ i < m, c i < c (i+1)
  block : ∀ i < m, word (t i) = wn z (c i) (c (i+1)-c i)

variable {z : ℕ → β} {word : T → List β} {c : ℕ → ℕ} {t : ℕ → T}

lemma Cuts.mono (h : Cuts z word c t m) (ab : a ≤ b) (hb : b ≤ m) : c a ≤ c b := by
  induction b,ab using Nat.le_induction with
  | base => rfl
  | succ b _ ih => exact (ih (by omega)).trans (h.lt b (by omega)).le

lemma Cuts.flat (h : Cuts z word c t m) (ab : a ≤ b) (hb : b ≤ m) :
    (((List.range' a (b-a)).map t).map word).flatten = wn z (c a) (c b-c a) := by
  induction b,ab using Nat.le_induction with
  | base => simp [wn]
  | succ b ab ih =>
    have m1 := h.mono ab (by omega)
    have m2 := h.lt b (by omega)
    rw [show b+1-a = b-a+1 by omega,List.range'_concat,List.map_append,List.map_append,
      List.flatten_append,ih (by omega),show c (b+1)-c a = (c b-c a)+(c (b+1)-c b) by omega,wn_add,
      show c a+(c b-c a) = c b by omega,← h.block b (by omega)]
    simp [show a+(b-a) = b by omega]

/-- The number of the block that contains x. -/
noncomputable def ix (c : ℕ → ℕ) (x : ℕ) : ℕ := sInf {i | x < c (i+1)}
/-- The number of the first cut at or after x+n. -/
noncomputable def ed (c : ℕ → ℕ) (n x : ℕ) : ℕ := sInf {i | x+n ≤ c i}

lemma Cuts.ix_spec (h : Cuts z word c t m) (h0 : c 0 ≤ x) (hx : x < c m) :
    ix c x < m ∧ c (ix c x) ≤ x ∧ x < c (ix c x+1) := by
  have hm : m ≠ 0 := by rintro rfl; omega
  have ne : (m-1) ∈ {i | x < c (i+1)} := by
    change x < c (m-1+1); rwa [Nat.sub_add_cancel (by omega)]
  have h1 : x < c (ix c x+1) := Nat.sInf_mem ⟨_,ne⟩
  have h2 : ix c x ≤ m-1 := Nat.sInf_le ne
  refine ⟨by omega,?_,h1⟩
  rcases Nat.eq_zero_or_pos (ix c x) with e | e
  · rwa [e]
  · by_contra! l
    have : ix c x ≤ ix c x-1 := Nat.sInf_le (show x < c (ix c x-1+1) by
      rwa [Nat.sub_add_cancel e])
    omega

lemma Cuts.ed_spec (h : Cuts z word c t m) (h0 : c 0 ≤ x) (hn : 1 ≤ n) (hx : x+n ≤ c m) :
    ix c x+1 ≤ ed c n x ∧ ed c n x ≤ m ∧ x+n ≤ c (ed c n x) ∧ ∀ i < ed c n x, c i < x+n := by
  have ne : m ∈ {i | x+n ≤ c i} := hx
  have h1 : x+n ≤ c (ed c n x) := Nat.sInf_mem ⟨_,ne⟩
  have h2 : ed c n x ≤ m := Nat.sInf_le ne
  refine ⟨?_,h2,h1,fun i hi => ?_⟩
  · obtain ⟨a1,a2,_⟩ := h.ix_spec h0 (show x < c m by omega)
    by_contra! l
    have := h.mono (show ed c n x ≤ ix c x by omega) a1.le
    omega
  · by_contra! l
    have : ed c n x ≤ i := Nat.sInf_le l
    omega

/-- The labels of the blocks that begin inside the window. -/
noncomputable def later (c : ℕ → ℕ) (t : ℕ → T) (n x : ℕ) : List T :=
  (List.range' (ix c x+1) (ed c n x-(ix c x+1))).map t

lemma Cuts.window (h : Cuts z word c t m) (h0 : c 0 ≤ x) (hn : 1 ≤ n) (hx : x+n ≤ c m) :
    wn z x n = (((word (t (ix c x)) ++ ((later c t n x).map word).flatten).drop (x-c (ix c x))).take n) := by
  obtain ⟨a1,a2,a3⟩ := h.ix_spec h0 (show x < c m by omega)
  obtain ⟨b1,b2,b3,_⟩ := h.ed_spec h0 hn hx
  have m1 := h.mono b1 b2
  unfold later
  rw [h.flat b1 b2,h.block _ a1]
  have := wn_add z (c (ix c x)) (c (ix c x+1)-c (ix c x)) (c (ed c n x)-c (ix c x+1))
  rw [show c (ix c x)+(c (ix c x+1)-c (ix c x)) = c (ix c x+1) by omega] at this
  rw [← this,wn_sub _ _ (by omega)]
  congr 1; omega

/-- **The entropy of a window of a stretch cut into blocks.** The label of the first block has the weight q₁,
the labels of the later blocks the weight q₂. The first block costs −log q₁ + log (its length), bounded by
B + G; a later block costs −log q₂ + log 2, bounded by J, and is needed for at most n starts. -/
theorem Cuts.bound (h : Cuts z word c t m) (h0 : c 0 ≤ 1) (hn : 1 ≤ n) (hN : 0 < N) (hc : N+n ≤ c m+1)
    {q₁ q₂ : T → ℝ} (s₁ : Sub q₁) (s₂ : Sub q₂) (p₁ : ∀ i < m, 0 < q₁ (t i)) (p₂ : ∀ i < m, 0 < q₂ (t i))
    {B : ℝ} (hB : 0 ≤ B) {G J : ℕ → ℝ} (G0 : ∀ i < m, 0 ≤ G i) (J0 : ∀ i < m, 0 ≤ J i)
    (hG : ∀ i < m, -Real.log (q₁ (t i))+Real.log ((c (i+1)-c i : ℕ):ℝ) ≤ B+G i)
    (hJ : ∀ i < m, -Real.log (q₂ (t i))+Real.log 2 ≤ J i) :
    N*Hw z n N ≤ N*(2*Real.log 2+B)+∑ i ∈ range m, ((c (i+1)-c i : ℕ):ℝ)*G i+
      n*∑ i ∈ range m, J i := by
  classical
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let dat : ℕ → Option (T × ℕ × List T) := fun x =>
    if x < c 0 then none else some (t (ix c x),x-c (ix c x),later c t n x)
  let φ : Option (T × ℕ × List T) → List β := fun d => match d with
    | none => wn z 0 n
    | some (u,p,l) => ((word u ++ (l.map word).flatten).drop p).take n
  have hx (x : ℕ) (x1 : x < N) (x0 : ¬ x < c 0) : c 0 ≤ x ∧ x+n ≤ c m := by omega
  have len : ∀ i < m, (word (t i)).length = c (i+1)-c i := fun i hi => by rw [h.block i hi,length_wn]
  have mem {x : ℕ} (x1 : c 0 ≤ x) (x2 : x+n ≤ c m) (a : T) (ha : a ∈ later c t n x) :
      ∃ i < m, a = t i := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range'_1] at hi
    have := h.ed_spec x1 hn x2
    exact ⟨i,by omega,rfl⟩
  have pos (x : ℕ) (x1 : x < N) : 0 < full q₁ q₂ (fun u => (word u).length) (dat x) := by
    by_cases x0 : x < c 0
    · simp only [dat,x0,ite_true,full]; norm_num
    · obtain ⟨e1,e2⟩ := hx x x1 x0
      obtain ⟨a1,a2,a3⟩ := h.ix_spec e1 (show x < c m by omega)
      simp only [dat,x0,ite_false,full,len _ a1]
      rw [ite_eq_left (by omega)]
      have : (0:ℝ) < ((c (ix c x+1)-c (ix c x) : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < _)
      refine mul_pos (by norm_num) (mul_pos (p₁ _ a1) (mul_pos (one_div_pos.2 this) ?_))
      refine wt_pos _ fun a ha => ?_
      obtain ⟨i,hi,rfl⟩ := mem e1 e2 a ha
      exact p₂ i hi
  refine (gibbs (fun x => wn z x n) dat φ (full_sub s₁ s₂ fun u => (word u).length) hN ?_ pos).trans ?_
  · intro x x1
    by_cases x0 : x < c 0
    · have : x = 0 := by omega
      simp only [dat,x0,ite_true,φ]
      rw [this]
    · obtain ⟨e1,e2⟩ := hx x x1 x0
      simp only [dat,x0,ite_false,φ]
      exact h.window e1 hn e2
  let g : ℕ → ℝ := fun x => ∑ i ∈ range m, (if c i ≤ x ∧ x < c (i+1) then G i else 0)
  let j : ℕ → ℝ := fun x => ∑ i ∈ range m, (if x < c i ∧ c i < x+n then J i else 0)
  have key : ∀ x ∈ range N, -Real.log (full q₁ q₂ (fun u => (word u).length) (dat x)) ≤
      (2*Real.log 2+B)+g x+j x := by
    intro x x1
    have x1 := mem_range.1 x1
    have g0 : 0 ≤ g x := sum_nonneg fun i hi => by
      split_ifs
      · exact G0 i (mem_range.1 hi)
      · rfl
    have j0 : 0 ≤ j x := sum_nonneg fun i hi => by
      split_ifs
      · exact J0 i (mem_range.1 hi)
      · rfl
    by_cases x0 : x < c 0
    · simp only [dat,x0,ite_true,full]
      rw [one_div,Real.log_inv]
      linarith
    · obtain ⟨e1,e2⟩ := hx x x1 x0
      obtain ⟨a1,a2,a3⟩ := h.ix_spec e1 (show x < c m by omega)
      obtain ⟨b1,b2,b3,b4⟩ := h.ed_spec e1 hn e2
      have L0 : (0:ℝ) < ((c (ix c x+1)-c (ix c x) : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < _)
      have pl : ∀ a ∈ later c t n x, 0 < q₂ a := fun a ha => by
        obtain ⟨i,hi,rfl⟩ := mem e1 e2 a ha
        exact p₂ i hi
      simp only [dat,x0,ite_false,full,len _ a1]
      rw [ite_eq_left (by omega),Real.log_mul (by norm_num)
        (mul_pos (p₁ _ a1) (mul_pos (one_div_pos.2 L0) (wt_pos _ pl))).ne',
        Real.log_mul (p₁ _ a1).ne' (mul_pos (one_div_pos.2 L0) (wt_pos _ pl)).ne',
        Real.log_mul (one_div_pos.2 L0).ne' (wt_pos _ pl).ne',one_div,one_div,Real.log_inv,Real.log_inv]
      have w := wt_log _ pl
      have hg : G (ix c x) ≤ g x := by
        have := single_le_sum (f := fun i => if c i ≤ x ∧ x < c (i+1) then G i else 0) (fun i hi => by
          split_ifs
          · exact G0 i (mem_range.1 hi)
          · rfl) (mem_range.2 a1)
        rwa [ite_eq_left ⟨a2,a3⟩] at this
      have hj : ((later c t n x).map fun a => -Real.log (q₂ a)+Real.log 2).sum ≤ j x := by
        unfold later
        rw [List.map_map]
        have e : ((List.range' (ix c x+1) (ed c n x-(ix c x+1))).map
            ((fun a => -Real.log (q₂ a)+Real.log 2) ∘ t)).sum =
            ∑ i ∈ Ico (ix c x+1) (ed c n x), (-Real.log (q₂ (t i))+Real.log 2) := rfl
        rw [e]
        simp only [j]
        rw [← sum_filter]
        refine (sum_le_sum fun i hi => hJ i ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
        · have := mem_Ico.1 hi; omega
        · intro i hi
          have hi := mem_Ico.1 hi
          have := h.mono hi.1 (by omega)
          exact mem_filter.2 ⟨mem_range.2 (by omega),by omega,b4 i hi.2⟩
        · exact fun i hi _ => J0 i (mem_range.1 (mem_filter.1 hi).1)
      have := hG _ a1
      linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  have h1 : ∑ x ∈ range N, g x ≤ ∑ i ∈ range m, ((c (i+1)-c i : ℕ):ℝ)*G i := by
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (G0 i (mem_range.1 hi))
    rw [← Nat.card_Ico]
    exact card_le_card fun x hx => mem_Ico.2 (mem_filter.1 hx).2
  have h2 : ∑ x ∈ range N, j x ≤ n*∑ i ∈ range m, J i := by
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (J0 i (mem_range.1 hi))
    calc _ ≤ (Ico (c i+1-n) (c i)).card := card_le_card fun x hx => by
          have := (mem_filter.1 hx).2
          exact mem_Ico.2 (by omega)
      _ ≤ n := by rw [Nat.card_Ico]; omega
  simp only [sum_const,card_range,nsmul_eq_mul]
  linarith

/-- The same bound when the blocks are given as a list of labels. -/
theorem list_bound (z : ℕ → β) (word : T → List β) (l : List T) (l0 : l ≠ []) {e : ℕ} (he : e ≤ 1) (hn : 1 ≤ n)
    (hN : 0 < N) (hl : (l.map word).flatten = wn z e (l.map word).flatten.length)
    (hc : N+n ≤ (l.map word).flatten.length+e+1) (ne : ∀ u ∈ l, word u ≠ [])
    {q₁ q₂ : T → ℝ} (s₁ : Sub q₁) (s₂ : Sub q₂) (p₁ : ∀ u ∈ l, 0 < q₁ u) (p₂ : ∀ u ∈ l, 0 < q₂ u)
    {B : ℝ} (hB : 0 ≤ B) {G J : T → ℝ} (G0 : ∀ u ∈ l, 0 ≤ G u) (J0 : ∀ u ∈ l, 0 ≤ J u)
    (hG : ∀ u ∈ l, -Real.log (q₁ u)+Real.log ((word u).length:ℝ) ≤ B+G u)
    (hJ : ∀ u ∈ l, -Real.log (q₂ u)+Real.log 2 ≤ J u) :
    N*Hw z n N ≤ N*(2*Real.log 2+B)+(l.map fun u => ((word u).length:ℝ)*G u).sum+
      n*(l.map J).sum := by
  have : Nonempty T := ⟨l.head l0⟩
  let c : ℕ → ℕ := fun i => e+((l.take i).map word).flatten.length
  let t : ℕ → T := fun i => l.getD i (Classical.arbitrary T)
  have ht {i : ℕ} (hi : i < l.length) : t i = l[i] := by simp [t,hi]
  have hm {i : ℕ} (hi : i < l.length) : t i ∈ l := by rw [ht hi]; exact List.getElem_mem hi
  have step {i : ℕ} (hi : i < l.length) : c (i+1) = c i+(word (t i)).length := by
    simp only [c]
    rw [ht hi,List.take_succ_eq_append_getElem hi,List.map_append,List.flatten_append,
      List.length_append,List.map_singleton,List.flatten_singleton,Nat.add_assoc]
  have cm : c l.length = e+(l.map word).flatten.length := by simp only [c,List.take_length]
  have C : Cuts z word c t l.length := by
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · rw [step hi]
      have := List.length_pos_iff.2 (ne _ (hm hi)); omega
    · rw [step hi,Nat.add_sub_cancel_left]
      have e1 : l = l.take i ++ t i :: l.drop (i+1) := by
        rw [ht hi,List.getElem_cons_drop,List.take_append_drop]
      have e2 : (l.map word).flatten = ((l.take i).map word).flatten ++
          (word (t i) ++ ((l.drop (i+1)).map word).flatten) := by
        conv_lhs => rw [e1]
        simp
      have e3 := congrArg (fun w => (w.drop ((l.take i).map word).flatten.length).take
        (word (t i)).length) (e2.symm.trans hl)
      rw [List.drop_left,List.take_left,wn_sub _ _ (by rw [e2]; simp only [List.length_append]; omega)]
        at e3
      exact e3
  have e1 : l = (List.range l.length).map t := by
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    rw [List.getElem_map,List.getElem_range,ht h1]
  have s (f : T → ℝ) : (l.map f).sum = ∑ i ∈ range l.length, f (t i) := by
    conv_lhs => rw [e1,List.map_map]
    rfl
  have w {i : ℕ} (hi : i < l.length) : c (i+1)-c i = (word (t i)).length := by rw [step hi]; omega
  have r := C.bound (n := n) (N := N) (q₁ := q₁) (q₂ := q₂) (B := B) (G := fun i => G (t i))
    (J := fun i => J (t i)) (by simpa [c] using he) hn hN (by rw [cm]; omega) s₁ s₂
    (fun i hi => p₁ _ (hm hi)) (fun i hi => p₂ _ (hm hi)) hB (fun i hi => G0 _ (hm hi))
    (fun i hi => J0 _ (hm hi)) (fun i hi => by rw [w hi]; exact hG _ (hm hi))
    (fun i hi => hJ _ (hm hi))
  rw [s,s]
  refine r.trans_eq ?_
  congr 2
  exact sum_congr rfl fun i hi => by rw [w (mem_range.1 hi)]

end Kol.We
