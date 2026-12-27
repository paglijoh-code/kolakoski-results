import MoveRows

/-! moving-cuts: four equivalent forms of an isolated history fixed by a word of steps. -/
namespace Kol.Move
open List Function Kol.Hist
variable {x y a b i j m n p N : ℕ} {w v : List (Fin 3)} {s t : ℕ → Bool} {S : Set ℕ}

/-- The first n bits of a ray. -/
def pre (n : ℕ) (t : ℕ → Bool) : List Bool := (range n).map t

lemma pre_col (n x : ℕ) : pre n (Col x) = phs n x := rfl
lemma length_pre (n : ℕ) (t : ℕ → Bool) : (pre n t).length = n := by
  rw [pre,length_map,length_range]
lemma pre_iff : pre n s = pre n t ↔ ∀ j < n, s j = t j := by
  unfold pre
  rw [List.map_inj_left]
  exact forall_congr' fun j => by rw [List.mem_range]
lemma pre_le (h : pre n s = pre n t) (l : m ≤ n) : pre m s = pre m t :=
  pre_iff.2 fun j hj => pre_iff.1 h j (by omega)
lemma ray_ext (h : ∀ n, pre n s = pre n t) : s = t :=
  funext fun n => pre_iff.1 (h (n+1)) n (by omega)

/-- Strings of n bits at arbitrarily late cuts. -/
def LL (n : ℕ) : Set (List Bool) := {u | ∀ N, ∃ x ≥ N, phs n x = u}
/-- Rays with every prefix in these lists. -/
def Y : Set (ℕ → Bool) := {t | ∀ n, pre n t ∈ LL n}

/-- The histories in S accumulate at t. -/
def Acc (S : Set ℕ) (t : ℕ → Bool) := ∀ n N, ∃ a ∈ S, N ≤ a ∧ phs n a = pre n t

lemma Acc.mem (h : Acc S t) : t ∈ Y := fun n N => by
  obtain ⟨a,-,l,e⟩ := h n N; exact ⟨a,l,e⟩
lemma acc_of_mem (h : t ∈ Y) : Acc Set.univ t := fun n N => by
  obtain ⟨a,l,e⟩ := h n N; exact ⟨a,trivial,l,e⟩

lemma exists_acc (hS : ∀ N, ∃ a ∈ S, N ≤ a) : ∃ t, Acc S t := by
  obtain ⟨r,h⟩ := limit_row hS
  refine ⟨(r 0).2,fun n N => ?_⟩
  obtain ⟨a,s,l,e⟩ := h n N
  have := (e 0 (Finset.mem_Icc.2 ⟨by omega,by omega⟩)).2
  refine ⟨a,s,l,(pre_col n a).symm.trans (pre_iff.2 fun j hj => ?_)⟩
  have z := this j (Finset.mem_range.2 hj)
  unfold rw at z
  simpa using z

/-- Every string in the lists extends to a ray of Y. -/
lemma extend {u : List Bool} (h : u ∈ LL n) : ∃ t ∈ Y, pre n t = u := by
  obtain ⟨t,ht⟩ := exists_acc (S := {x | phs n x = u}) fun N => by
    obtain ⟨x,l,e⟩ := h N; exact ⟨x,e,l⟩
  obtain ⟨a,s,-,e⟩ := ht n 0
  exact ⟨t,ht.mem,e.symm.trans s⟩

/-- The action of a word of steps on rays, read off prefixes. -/
def im (w : List (Fin 3)) (t : ℕ → Bool) : ℕ → Bool :=
  fun i => (gs w (pre (i+1+w.length) t)).getD i false

lemma im_acc (h : Acc S t) (w : List (Fin 3)) (n N : ℕ) : ∃ a ∈ S, N ≤ a ∧
    pre n (im w t) = phs n (Qs w a) := by
  obtain ⟨a,s,l,e⟩ := h (n+w.length) (max N 3)
  refine ⟨a,s,by omega,?_⟩
  rw [← pre_col]
  refine pre_iff.2 fun j hj => ?_
  have e' : pre (j+1+w.length) t = phs (j+1+w.length) a := by
    rw [← pre_col] at e ⊢; exact (pre_le e (by omega)).symm
  unfold im
  rw [e',gs_phs (by omega),← pre_col,pre,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

lemma pre_im (h : t ∈ Y) (w : List (Fin 3)) (n : ℕ) :
    pre n (im w t) = gs w (pre (n+w.length) t) := by
  obtain ⟨a,l,e⟩ := h (n+w.length) 3
  obtain ⟨c,q,l',e'⟩ := im_acc (S := {a | phs (n+w.length) a = pre (n+w.length) t})
    (t := t) (fun m N => by
      obtain ⟨c,l,e⟩ := h (max m (n+w.length)) N
      rw [← pre_col] at e
      exact ⟨c,pre_le e (le_max_right _ _),l,pre_le e (le_max_left _ _)⟩) w n 3
  rw [e',← q,gs_phs l']

/-- The steps w fix the ray t. -/
def Fix (w : List (Fin 3)) (t : ℕ → Bool) := ∀ n, gs w (pre (n+w.length) t) = pre n t

lemma fix_iff (h : t ∈ Y) : Fix w t ↔ im w t = t :=
  ⟨fun f => ray_ext fun n => (pre_im h w n).trans (f n),fun e n => by rw [← pre_im h,e]⟩

/-- Membership in a finite union of cylinders. -/
def InE (F : Finset (List Bool)) (t : ℕ → Bool) := ∃ u ∈ F, pre u.length t = u

open Classical in
/-- Statement 1. -/
def One := ∃ F : Finset (List Bool), {t | t ∈ Y ∧ InE F t}.Finite ∧ {t | t ∈ Y ∧ InE F t}.Nonempty ∧
  ∃ B, ∀ N, ∃ x ≥ N, ∃ w : List (Fin 3), w.length = B ∧ {t | t ∈ Y ∧ InE F t}.ncard+1 ≤
    ((Finset.range (B+1)).filter fun i => InE F (Col (Qs (w.take i) x))).card
/-- Statement 2. -/
def Two := ∃ t ∈ Y, (∃ n, ∀ t' ∈ Y, pre n t' = pre n t → t' = t) ∧ ∃ w ≠ [], Fix w t
/-- Statement 3 for given data. -/
def Three' (k p : ℕ) (u v : List Bool) (w : List (Fin 3)) := 1 ≤ k ∧ 1 ≤ p ∧ u ∈ LL k ∧
  v ∈ LL (k+p) ∧ v.take k = u ∧ (∀ v' ∈ LL (k+p), v'.take k = u → v' = v) ∧
    w.length = p ∧ gs w v = u
def Three := ∃ k p u v w, Three' k p u v w
/-- Statement 4. -/
def Four := ∃ k ≥ 1, ∃ u ∈ LL k, (∃ A, ∀ x ≥ A, ∀ y ≥ A, phs k x = u → phs k y = u →
  Col x = Col y) ∧ ∃ w ≠ [], ∀ N, ∃ x ≥ N, phs k x = u ∧ Col (Qs w x) = Col x

lemma pigeon {α : Type*} {T : Set α} (fin : T.Finite) {p : α → ℕ → Prop}
    (h : ∀ N, ∃ x ≥ N, ∃ a ∈ T, p a x) : ∃ a ∈ T, ∀ N, ∃ x ≥ N, p a x := by
  by_contra! g
  choose! f hf using g
  obtain ⟨B,hB⟩ := (fin.image f).bddAbove
  obtain ⟨x,l,a,ha,q⟩ := h B
  exact hf a ha x ((hB ⟨a,ha,rfl⟩).trans l) q

lemma separate {T : Set (ℕ → Bool)} (fin : T.Finite) (s : ℕ → Bool) :
    ∃ n, ∀ t ∈ T, pre n t = pre n s → t = s := by
  have ex : ∀ t : ℕ → Bool, ∃ n, pre n t = pre n s → t = s := by
    intro t
    by_contra! h
    exact (h 0).2 (ray_ext fun n => (h n).1)
  choose f hf using ex
  obtain ⟨B,hB⟩ := (fin.image f).bddAbove
  exact ⟨B,fun t ht e => hf t (pre_le e (hB ⟨t,ht,rfl⟩))⟩

lemma one_two (h : One) : Two := by
  classical
  obtain ⟨F,fin,-,B,hB⟩ := h
  have f1 : {w : List (Fin 3) | w.length = B}.Finite := List.finite_length_eq _ _
  have f2 : {I : Finset ℕ | I ⊆ Finset.range (B+1) ∧
      {t | t ∈ Y ∧ InE F t}.ncard+1 ≤ I.card}.Finite :=
    ((Finset.range (B+1)).powerset.finite_toSet).subset fun I hI =>
      Finset.mem_coe.2 (Finset.mem_powerset.2 hI.1)
  obtain ⟨⟨w,I⟩,⟨hw,hI,card⟩,hp⟩ := pigeon (f1.prod f2)
    (p := fun a x => ∀ i ∈ a.2, InE F (Col (Qs (a.1.take i) x))) (fun N => by
      obtain ⟨x,l,w,hw,c⟩ := hB N
      exact ⟨x,l,(w,_),⟨hw,Finset.filter_subset _ _,c⟩,fun i hi => (Finset.mem_filter.1 hi).2⟩)
  dsimp only at hw hI card hp
  obtain ⟨t,ht⟩ := exists_acc (S := {x | ∀ i ∈ I, InE F (Col (Qs (w.take i) x))}) fun N => by
    obtain ⟨x,l,e⟩ := hp N; exact ⟨x,e,l⟩
  have tY := ht.mem
  have maps : ∀ i ∈ I, im (w.take i) t ∈ fin.toFinset := by
    intro i hi
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun n N => ?_,?_⟩
    · obtain ⟨a,-,l,e⟩ := im_acc ht (w.take i) n (max N 3)
      have := Qs_ge (by omega : 3 ≤ a) (w.take i)
      exact ⟨_,by omega,e.symm⟩
    · obtain ⟨a,s,-,e⟩ := im_acc ht (w.take i) (F.sup length) 0
      obtain ⟨u,hu,q⟩ := s i hi
      rw [← pre_col] at e
      exact ⟨u,hu,(pre_le e (Finset.le_sup (f := length) hu)).trans q⟩
  rw [Set.ncard_eq_toFinset_card _ fin] at card
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by omega : fin.toFinset.card < I.card) maps
  wlog lt : i < j generalizing i j
  · exact this j hj i hi ne.symm e.symm (by omega)
  have jB := Finset.mem_range.1 (hI hj)
  have wB : w.length = B := hw
  obtain ⟨sY,u,hu,su⟩ := (Set.Finite.mem_toFinset _).1 (maps i hi)
  obtain ⟨n,hn⟩ := separate fin (im (w.take i) t)
  refine ⟨im (w.take i) t,sY,⟨max n u.length,fun t' ht' q => hn t' ⟨ht',u,hu,
    (pre_le q (le_max_right _ _)).trans su⟩ (pre_le q (le_max_left _ _))⟩,(w.take j).drop i,?_,?_⟩
  · intro z
    have := congrArg length z
    rw [length_drop,length_take,length_nil] at this
    omega
  · intro n
    have sp : w.take i++(w.take j).drop i = w.take j := by
      have := take_append_drop i (w.take j)
      rwa [take_take,Nat.min_eq_left lt.le] at this
    have l := congrArg length sp
    rw [length_append] at l
    rw [pre_im tY,Nat.add_assoc,Nat.add_comm (length (drop i _)),l,← gs_append,sp,← pre_im tY,e]

lemma two_three (h : Two) : Three := by
  obtain ⟨t,ht,⟨n,hn⟩,w,nw,f⟩ := h
  have wl := length_pos_iff.2 nw
  have tk (s : ℕ → Bool) : (pre (n+1+w.length) s).take (n+1) = pre (n+1) s := by
    unfold pre; rw [← map_take,take_range,Nat.min_eq_left (by omega)]
  refine ⟨n+1,w.length,pre (n+1) t,pre (n+1+w.length) t,w,by omega,wl,ht _,ht _,tk t,?_,rfl,f _⟩
  intro v' hv' e
  obtain ⟨t',ht',rfl⟩ := extend hv'
  rw [tk] at e
  rw [hn t' ht' (pre_le e (by omega))]

/-- In statement 3 all late cuts with the prefix u share one history, preserved by w. -/
theorem all_late {k p : ℕ} {u v : List Bool} (h : Three' k p u v w) : ∃ A,
    (∀ x ≥ A, ∀ y ≥ A, phs k x = u → phs k y = u → Col x = Col y) ∧
    ∀ x ≥ A, phs k x = u → ∀ i, Col ((Qs w)^[i] x) = Col x := by
  obtain ⟨k1,p1,hu,hv,vu,un,wl,gv⟩ := h
  have fin : {s : List Bool | s.length = k+p}.Finite := List.finite_length_eq _ _
  have late : ∃ A, ∀ x ≥ A, phs (k+p) x ∈ LL (k+p) := by
    by_contra! g
    obtain ⟨s,-,hs⟩ := pigeon fin (p := fun s x => phs (k+p) x = s ∧ s ∉ LL (k+p)) (fun N => by
      obtain ⟨x,l,e⟩ := g N; exact ⟨x,l,_,length_phs _ _,rfl,e⟩)
    obtain ⟨x,-,-,no⟩ := hs 0
    exact no fun N => by obtain ⟨x,l,e,-⟩ := hs N; exact ⟨x,l,e⟩
  obtain ⟨A,hA⟩ := late
  have tk (x : ℕ) : (phs (k+p) x).take k = phs k x := by
    unfold phs; rw [← map_take,take_range,Nat.min_eq_left (by omega)]
  have full : ∀ x ≥ A, phs k x = u → phs (k+p) x = v := fun x l e => un _ (hA x l) ((tk x).trans e)
  have next : ∀ x ≥ max A 3, phs k x = u → max A 3 ≤ Qs w x ∧ phs k (Qs w x) = u := by
    intro x l e
    have a := Qs_ge (by omega : 3 ≤ x) w
    refine ⟨by omega,?_⟩
    rw [← gs_phs (by omega),wl,full x (by omega) e,gv]
  have same : ∀ m, ∀ x ≥ max A 3, ∀ y ≥ max A 3, phs k x = u → phs k y = u →
      phs (k+m) x = phs (k+m) y := by
    intro m
    induction m with
    | zero => intro x _ y _ e e'; exact e.trans e'.symm
    | succ m ih =>
      intro x lx y ly e e'
      obtain ⟨a,b⟩ := next x lx e
      obtain ⟨a',b'⟩ := next y ly e'
      have q := pull (by omega) (by omega) w (k+m) (by
        have := (full x (by omega) e).trans (full y (by omega) e').symm
        exact phs_le this (by omega)) (ih _ a _ a' b b')
      exact phs_le q (by omega)
  have eq : ∀ x ≥ max A 3, ∀ y ≥ max A 3, phs k x = u → phs k y = u → Col x = Col y :=
    fun x lx y ly e e' => col_iff.2 fun h => phs_le (same h x lx y ly e e') (by omega)
  refine ⟨max A 3,eq,fun x lx e i => ?_⟩
  have it : max A 3 ≤ (Qs w)^[i] x ∧ phs k ((Qs w)^[i] x) = u := by
    induction i with
    | zero => exact ⟨lx,e⟩
    | succ i ih => rw [iterate_succ_apply']; exact next _ ih.1 ih.2
  exact eq _ it.1 _ lx it.2 e

lemma three_four (h : Three) : Four := by
  obtain ⟨k,p,u,v,w,h⟩ := h
  obtain ⟨A,h1,h2⟩ := all_late h
  refine ⟨k,h.1,u,h.2.2.1,⟨A,h1⟩,w,?_,fun N => ?_⟩
  · rintro rfl
    have := h.2.2.2.2.2.2.1
    have := h.2.1
    rw [length_nil] at *; omega
  · obtain ⟨x,l,e⟩ := h.2.2.1 (max N A)
    exact ⟨x,by omega,e,h2 x (by omega) e 1⟩

lemma four_one (h : Four) : One := by
  classical
  obtain ⟨k,k1,u,hu,⟨A,hA⟩,w,nw,hw⟩ := h
  have ul : u.length = k := by obtain ⟨x,-,e⟩ := hu 0; rw [← e,length_phs]
  obtain ⟨z,lz,ez⟩ := hu A
  have one : {t | t ∈ Y ∧ InE {u} t} = {Col z} := by
    have sub : ∀ t ∈ Y, pre k t = u → t = Col z := by
      intro t ht e
      refine ray_ext fun n => ?_
      obtain ⟨x,l,q⟩ := ht (max n k) A
      have q' : pre (max n k) (Col x) = pre (max n k) t := q
      have := hA x l z lz ((pre_le q' (le_max_right _ _)).trans e) ez
      rw [← this]; exact (pre_le q' (le_max_left _ _)).symm
    ext t
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht,u',hu',e⟩
      rw [Finset.mem_singleton] at hu'
      subst hu'
      rw [ul] at e
      exact sub t ht e
    · obtain ⟨t',ht',e⟩ := extend hu
      rintro rfl
      rw [← sub t' ht' e]
      exact ⟨ht',u,Finset.mem_singleton_self u,by rw [ul]; exact e⟩
  refine ⟨{u},by rw [one]; exact Set.finite_singleton _,by rw [one]; exact Set.singleton_nonempty _,
    w.length,fun N => ?_⟩
  obtain ⟨x,l,e,q⟩ := hw N
  refine ⟨x,l,w,rfl,?_⟩
  rw [one,Set.ncard_singleton]
  have wl := length_pos_iff.2 nw
  have sub : ({0,w.length} : Finset ℕ) ⊆ (Finset.range (w.length+1)).filter
      fun i => InE {u} (Col (Qs (w.take i) x)) := by
    intro i hi
    rw [Finset.mem_insert,Finset.mem_singleton] at hi
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),u,Finset.mem_singleton_self u,?_⟩
    rcases hi with rfl|rfl
    · rw [ul]; exact e
    · rw [take_length,q,ul]; exact e
  have := Finset.card_le_card sub
  rwa [Finset.card_pair (by omega)] at this

/-- moving-cuts, second claim. -/
theorem equivalent : [One,Two,Three,Four].TFAE := by
  tfae_have 1 → 2 := one_two
  tfae_have 2 → 3 := two_three
  tfae_have 3 → 4 := three_four
  tfae_have 4 → 1 := four_one
  tfae_finish

end Kol.Move
#print axioms Kol.Move.equivalent
#print axioms Kol.Move.all_late
#print axioms Kol.Move.fix_iff
