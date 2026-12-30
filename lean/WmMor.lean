import KolakoskiCore.ParityLock

/-!
# structure/self-reading-model, 4.5: a word with many different windows is not morphic

`Ap`: the substitution on words. `cut_window`: each window of n ≥ 2 letters in σ^k(b) is one of
at most k·|α|·(L+1)·n words. `not_morphic_of_windows`: if for all large n the windows of n letters
at the places 0, …, n³−1 are different, the sequence is not a coding of a fixed point. This
replaces the quoted theorem of Pansiot.
-/

namespace Kol.Wm
open Finset

section
variable {α : Type} (σ : α → List α)

/-- σ on words. -/
def Ap (w : List α) : List α := w.flatMap σ

variable {σ}

lemma Ap_append (u v : List α) : Ap σ (u++v) = Ap σ u++Ap σ v := by simp [Ap]

lemma Ap_it_append (k : ℕ) : ∀ u v : List α, (Ap σ)^[k] (u++v) = (Ap σ)^[k] u++(Ap σ)^[k] v := by
  induction k with
  | zero => intro u v; rfl
  | succ k ih => intro u v; rw [Function.iterate_succ_apply,Ap_append,ih]; rfl

lemma Ap_it_nil (k : ℕ) : (Ap σ)^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

lemma Ap_single (b : α) : Ap σ [b] = σ b := by simp [Ap]

variable (hne : ∀ a, σ a ≠ [])
include hne

lemma Ap_len (w : List α) : w.length ≤ (Ap σ w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have := List.length_pos_of_ne_nil (hne a)
    have e : Ap σ (a::w) = σ a++Ap σ w := by simp [Ap]
    rw [e,List.length_append,List.length_cons]; omega

lemma Ap_it_len (w : List α) {i j : ℕ} (hij : i ≤ j) : ((Ap σ)^[i] w).length ≤ ((Ap σ)^[j] w).length := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (Ap_len hne _)

omit hne in
/-- Every window of n ≥ 2 letters in σ^k(b) is a window around the border of two images of letters. -/
lemma cut_window {n L : ℕ} (hn : 2 ≤ n) (hL : ∀ a, (σ a).length ≤ L) : ∀ (k : ℕ) (b : α) (s : ℕ),
    s+n ≤ ((Ap σ)^[k] [b]).length → ∃ j < k, ∃ c, ∃ i ≤ L, ∃ r < n,
      (((Ap σ)^[k] [b]).drop s).take n =
        (((Ap σ)^[j] (σ c)).drop (((Ap σ)^[j] ((σ c).take i)).length-r)).take n := by
  intro k
  induction k with
  | zero => intro b s h; simp at h; omega
  | succ k ih =>
    intro b s h
    rw [Function.iterate_succ_apply,Ap_single] at h ⊢
    classical
    set q : ℕ → ℕ := fun i => ((Ap σ)^[k] ((σ b).take i)).length with hq
    have q0 : q 0 = 0 := by simp [hq,Ap_it_nil]
    have ex : ∃ i, s < q i := ⟨(σ b).length,by simp only [hq,List.take_length]; omega⟩
    obtain ⟨i,hi⟩ : ∃ i, Nat.find ex = i+1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun e => ?_
      have := Nat.find_spec ex
      rw [e,q0] at this; omega
    have h1 : s < q (i+1) := hi ▸ Nat.find_spec ex
    have h2 : q i ≤ s := not_lt.1 (Nat.find_min ex (by omega))
    have il : i < (σ b).length := by
      by_contra f
      have : q (i+1) = q i := by
        simp only [hq]; rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
      omega
    have qe : q (i+1) = q i+((Ap σ)^[k] [(σ b)[i]]).length := by
      simp only [hq]; rw [List.take_succ_eq_append_getElem il,Ap_it_append,List.length_append]
    by_cases c : s+n ≤ q (i+1)
    · obtain ⟨j,j1,c',i',i1,r,r1,e⟩ := ih (σ b)[i] (s-q i) (by omega)
      refine ⟨j,by omega,c',i',i1,r,r1,?_⟩
      rw [← e]
      have dec : σ b = (σ b).take i++([(σ b)[i]]++(σ b).drop (i+1)) := by
        rw [List.singleton_append,← List.drop_eq_getElem_cons il,List.take_append_drop]
      have e1 : (Ap σ)^[k] (σ b) = (Ap σ)^[k] ((σ b).take i)++((Ap σ)^[k] [(σ b)[i]]++(Ap σ)^[k] ((σ b).drop (i+1))) := by
        rw [← Ap_it_append,← Ap_it_append,← dec]
      rw [e1,List.drop_append,List.drop_eq_nil_of_le h2,List.nil_append,List.drop_append_of_le_length (by change s-q i ≤ _; omega),
        List.take_append_of_le_length (by rw [List.length_drop]; change n ≤ _-(s-q i); omega)]
    · refine ⟨k,by omega,b,i+1,il.trans_le (hL b),q (i+1)-s,by omega,?_⟩
      change _ = (((Ap σ)^[k] (σ b)).drop (q (i+1)-(q (i+1)-s))).take n
      rw [Nat.sub_sub_self h1.le]

/-- A letter with one letter in its first |α| images has one letter in all images. -/
lemma one_forever [Fintype α] {c : α} (h : ((Ap σ)^[Fintype.card α] [c]).length = 1) (m : ℕ) :
    ((Ap σ)^[m] [c]).length = 1 := by
  have low : ∀ i ≤ Fintype.card α, ((Ap σ)^[i] [c]).length = 1 := fun i hi => by
    have a := Ap_it_len hne [c] hi
    have b := Ap_it_len hne [c] (Nat.zero_le i)
    rw [Function.iterate_zero_apply] at b
    simp only [List.length_singleton] at b; omega
  have g : ∀ i : Fin (Fintype.card α+1), ∃ d, (Ap σ)^[i] [c] = [d] := fun i =>
    List.length_eq_one_iff.1 (low i (by omega))
  choose f hf using g
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog l : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 l) hij.symm)
  have eq : (Ap σ)^[(i:ℕ)] [c] = (Ap σ)^[(j:ℕ)] [c] := by rw [hf,hf,e]
  have l : (i:ℕ) < j := l
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases q : m ≤ Fintype.card α
    · exact low m q
    · have := ih (m-(j-i)) (by omega)
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show (j:ℕ) ≤ m by omega)
      rw [show m-(j-i) = t+i by omega,Function.iterate_add_apply,eq,← Function.iterate_add_apply] at this
      rwa [show m = t+j by omega]

/-- Either the images of v stay bounded, or they gain a letter in every |α| steps. -/
lemma grow_or_bounded [Fintype α] (v : List α) (i : ℕ)
    (h : ((Ap σ)^[i+Fintype.card α] v).length = ((Ap σ)^[i] v).length) (m : ℕ) :
    ((Ap σ)^[m] v).length ≤ ((Ap σ)^[i] v).length := by
  set N := Fintype.card α
  have key : ∀ w : List α, ((Ap σ)^[N] w).length = w.length → ∀ m, ((Ap σ)^[m] w).length = w.length := by
    intro w
    induction w with
    | nil => intro _ m; rw [Ap_it_nil]
    | cons c w ih =>
      intro e m
      have s : ∀ m, ((Ap σ)^[m] (c::w)).length = ((Ap σ)^[m] [c]).length+((Ap σ)^[m] w).length := fun m => by
        rw [← List.length_append,← Ap_it_append]; rfl
      have a := Ap_it_len hne [c] (Nat.zero_le N)
      have b := Ap_it_len hne w (Nat.zero_le N)
      rw [Function.iterate_zero_apply] at a b
      rw [s,List.length_cons] at e
      rw [List.length_singleton] at a
      rw [s,ih (by omega) m,one_forever hne (show ((Ap σ)^[N] [c]).length = 1 by omega) m,List.length_cons]
      omega
  rw [add_comm,Function.iterate_add_apply] at h
  rcases le_total m i with q | q
  · exact Ap_it_len hne v q
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' q
    rw [Function.iterate_add_apply,key _ h]

omit hne in
/-- v σ(v) … σ^{m−1}(v). -/
def Rr (σ : α → List α) (v : List α) : ℕ → List α
  | 0 => []
  | m+1 => Rr σ v m++(Ap σ)^[m] v

omit hne in
lemma it_start {a : α} {u : List α} (ha : σ a = a::u) (i : ℕ) : ∀ m,
    (Ap σ)^[i+m] [a] = (Ap σ)^[i] [a]++Rr σ ((Ap σ)^[i] u) m
  | 0 => by simp [Rr]
  | m+1 => by
    have e : (Ap σ)^[i+m+1] [a] = (Ap σ)^[i+m] [a]++(Ap σ)^[i+m] u := by
      rw [Function.iterate_succ_apply,Ap_single,ha,← List.singleton_append,Ap_it_append]
    rw [← add_assoc,e,it_start ha i m,Rr,List.append_assoc,← Function.iterate_add_apply,add_comm m i]

lemma Rr_len {v : List α} (hv : v ≠ []) (m : ℕ) : m ≤ (Rr σ v m).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := Ap_it_len hne v (Nat.zero_le m)
    have b := List.length_pos_of_ne_nil hv
    rw [Function.iterate_zero_apply] at a
    rw [Rr,List.length_append]; omega

end

/-- The first m letters. -/
def fst' {α : Type} (x : ℕ → α) (m : ℕ) : List α := (List.range m).map x

lemma fst'_window {α : Type} (x : ℕ → α) {s n m : ℕ} (h : s+n ≤ m) :
    ((fst' x m).drop s).take n = (List.range n).map fun i => x (s+i) := by
  refine List.ext_getElem (by simp [fst']; omega) fun i a b => ?_
  simp [fst']

lemma fixed_fst {α : Type} {σ : α → List α} {x : ℕ → α} (h : PL.IsFixedPt σ x) (m : ℕ) :
    ∃ M, Ap σ (fst' x m) = fst' x M := by
  obtain ⟨pos,p0,hp⟩ := h
  refine ⟨pos m,?_⟩
  induction m with
  | zero => simp [p0,fst',Ap]
  | succ m ih =>
    have e : fst' x (m+1) = fst' x m++[x m] := by simp [fst',List.range_succ]
    rw [e,Ap_append,ih,Ap_single,(hp m).1]
    unfold fst'
    rw [List.range_add,List.map_append,List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun i a b => ?_
    simp only [List.getElem_map,List.getElem_range,Function.comp]
    exact ((hp m).2 i a).symm

lemma fixed_it {α : Type} {σ : α → List α} {x : ℕ → α} (h : PL.IsFixedPt σ x) (k : ℕ) :
    ∃ M, (Ap σ)^[k] [x 0] = fst' x M := by
  induction k with
  | zero => exact ⟨1,rfl⟩
  | succ k ih =>
    obtain ⟨M,hM⟩ := ih
    rw [Function.iterate_succ_apply',hM]; exact fixed_fst h M

/-- If for all large n the windows of n letters at the places 0, …, n³−1 are different, then the sequence is not morphic. -/
theorem not_morphic_of_windows {y : ℕ → Bool}
    (hy : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ s t, s < t → t < n^3 → ∃ z < n, y (s+z) ≠ y (t+z)) : ¬ PL.Morphic y := by
  classical
  rintro ⟨α,fin,σ,x,τ,hne,hx,h2,hτ⟩
  obtain ⟨n0,hy⟩ := hy
  have := Fintype.ofFinite α
  have hx' := hx
  obtain ⟨pos,p0,hp⟩ := hx'
  obtain ⟨u,ha,hu⟩ : ∃ u, σ (x 0) = x 0::u ∧ u ≠ [] := by
    have e := (hp 0).2 0 (by omega)
    rw [p0] at e
    obtain ⟨c,u,hc⟩ := List.exists_cons_of_ne_nil (hne (x 0))
    simp only [hc,List.getElem_cons_zero] at e
    refine ⟨u,by rw [hc]; congr 1; exact e.symm,fun f => ?_⟩
    rw [hc,f] at h2; simp at h2
  -- windows of x
  have hxw : ∀ n ≥ n0, ∀ s t, s < t → t < n^3 →
      ((List.range n).map fun i => x (s+i)) ≠ (List.range n).map fun i => x (t+i) := by
    intro n hn s t h1 h2 e
    obtain ⟨z,z1,z2⟩ := hy n hn s t h1 h2
    apply z2
    rw [hτ,hτ]
    congr 1
    have := List.map_inj_left.1 e z (List.mem_range.2 z1)
    exact this
  set N := Fintype.card α with hN
  have Npos : 0 < N := Fintype.card_pos_iff.2 ⟨x 0⟩
  by_cases bd : ∃ i, ((Ap σ)^[i+N] u).length = ((Ap σ)^[i] u).length
  · obtain ⟨i,hi⟩ := bd
    have b := grow_or_bounded hne u i hi
    set R := ((Ap σ)^[i] u).length
    have fs : Set.Finite {l : List α | l.length ≤ R} := List.finite_length_le α R
    obtain ⟨m,-,m',-,mm,e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun m => (Ap σ)^[m] u) (t := {l : List α | l.length ≤ R}) (fun m _ => b m) fs
    wlog l : m < m' generalizing m m'
    · exact this m' m mm.symm e.symm (lt_of_le_of_ne (not_lt.1 l) mm.symm)
    set L : ℕ → ℕ := fun m => ((Ap σ)^[m] [x 0]).length with hL
    have Lt : L m < L m' := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt l
      simp only [hL]
      rw [add_assoc,it_start ha m (d+1),List.length_append]
      have := Rr_len hne (v := (Ap σ)^[m] u) (fun f => by
        have := Ap_it_len hne u (Nat.zero_le m)
        rw [f,Function.iterate_zero_apply] at this
        exact hu (List.length_eq_zero_iff.1 (by simpa using this))) (d+1)
      omega
    have win : ∀ m n, ((List.range n).map fun i => x (L m+i)) = (Rr σ ((Ap σ)^[m] u) n).take n := by
      intro m n
      obtain ⟨M,hM⟩ := fixed_it hx (m+n)
      have q := it_start ha m n
      have l1 := Rr_len hne (v := (Ap σ)^[m] u) (fun f => by
        have := Ap_it_len hne u (Nat.zero_le m)
        rw [f,Function.iterate_zero_apply] at this
        exact hu (List.length_eq_zero_iff.1 (by simpa using this))) n
      have l2 : L m+n ≤ M := by
        have := congrArg List.length (hM.symm.trans q)
        rw [List.length_append] at this
        simp only [fst',List.length_map,List.length_range] at this
        simp only [hL]; omega
      rw [← fst'_window x l2,← hM,q,List.drop_left' rfl]
    refine hxw (n0+L m'+1) (by omega) (L m) (L m') Lt ?_ ?_
    · calc L m' < n0+L m'+1 := by omega
        _ ≤ _ := Nat.le_self_pow (by norm_num) _
    · rw [win,win,show (Ap σ)^[m] u = (Ap σ)^[m'] u from e]
  · push Not at bd
    have g1 : ∀ q, q ≤ ((Ap σ)^[N*q] u).length := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have a := bd (N*q)
        have b := Ap_it_len hne u (show N*q ≤ N*q+N by omega)
        rw [Nat.mul_succ]; omega
    have g2 : ∀ q, q*q ≤ ((Ap σ)^[N*q+N*q] [x 0]).length := by
      intro q
      rw [it_start ha (N*q) (N*q),List.length_append]
      have : ∀ m, m*q ≤ (Rr σ ((Ap σ)^[N*q] u) m).length := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have a := Ap_it_len hne ((Ap σ)^[N*q] u) (Nat.zero_le m)
          rw [Function.iterate_zero_apply] at a
          have := g1 q
          rw [Rr,List.length_append,Nat.succ_mul]; omega
      have := this (N*q)
      have : q*q ≤ N*q*q := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ Npos
      omega
    set L := univ.sup fun a => (σ a).length with hL
    have hL' : ∀ a, (σ a).length ≤ L := fun a => le_sup (f := fun a => (σ a).length) (mem_univ a)
    have cnt : ∀ n q M, 2 ≤ n → n0 ≤ n → M ≤ n^3 → M+n ≤ q*q → M ≤ (N*q+N*q)*(N*((L+1)*n)) := by
      intro n q M hn hn0 hM hq
      set K := N*q+N*q
      let g : ℕ × α × ℕ × ℕ → List α := fun z =>
        (((Ap σ)^[z.1] (σ z.2.1)).drop (((Ap σ)^[z.1] ((σ z.2.1).take z.2.2.1)).length-z.2.2.2)).take n
      let T := range K ×ˢ (univ : Finset α) ×ˢ range (L+1) ×ˢ range n
      have c1 : #((range M).image fun s => (List.range n).map fun i => x (s+i)) = M := by
        rw [card_image_of_injOn,card_range]
        intro s hs t ht e
        have hs := mem_range.1 (mem_coe.1 hs); have ht := mem_range.1 (mem_coe.1 ht)
        rcases Nat.lt_trichotomy s t with a | a | a
        · exact absurd e (hxw n hn0 s t a (by omega))
        · exact a
        · exact absurd e.symm (hxw n hn0 t s a (by omega))
      rw [← c1]
      refine (card_le_card (t := T.image g) fun w hw => ?_).trans (card_image_le.trans (le_of_eq ?_))
      · obtain ⟨s,hs,rfl⟩ := mem_image.1 hw
        have hs := mem_range.1 hs
        obtain ⟨M',hM'⟩ := fixed_it hx K
        have l := g2 q
        obtain ⟨j,j1,c,i,i1,r,r1,e⟩ := cut_window hn hL' K (x 0) s (by change q*q ≤ ((Ap σ)^[K] [x 0]).length at l; omega)
        refine mem_image.2 ⟨(j,c,i,r),?_,?_⟩
        · simp only [T,mem_product,mem_range,mem_univ,true_and]; omega
        · refine e.symm.trans ?_
          have : q*q ≤ M' := by
            change q*q ≤ ((Ap σ)^[K] [x 0]).length at l
            rw [hM'] at l; simpa [fst'] using l
          rw [hM']; exact fst'_window x (by omega)
      · simp only [T,card_product,card_range,card_univ,hN]
    -- n = m², M = m⁶, q = 2m³
    obtain ⟨m,hm⟩ : ∃ m, m = 4*N*N*(L+1)+n0+2 := ⟨_,rfl⟩
    have m2 : 2 ≤ m := by omega
    have mn : m ≤ m^2 := Nat.le_self_pow (by norm_num) m
    have h := cnt (m^2) (2*m^3) (m^6) (by omega) (by omega) (le_of_eq (by ring)) (by
      have : m^2 ≤ m^6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      calc m^6+m^2 ≤ 4*m^6 := by omega
        _ = _ := by ring)
    have e : (N*(2*m^3)+N*(2*m^3))*(N*((L+1)*m^2)) = (4*N*N*(L+1))*m^5 := by ring
    rw [e] at h
    have : (4*N*N*(L+1))*m^5 < m*m^5 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have : m*m^5 = m^6 := by ring
    omega

end Kol.Wm
