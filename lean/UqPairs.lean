import UqHeight
import UqPar

/-!
# structure/unique-or-repeated, Lemma 6: the words at site 0 and their counts

* `bl_row`: the word from site 0 to site i, and the word above it.
* `In d u`: the word u stands at site 0 and lies in the d-cell of site 0; `In_real` gives its mass by the
  counts `Bc` of the computation.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt

lemma of_dig (y : ℤ → Bool) : (of (dig y) : ℤ) = -st y := by
  unfold of
  by_cases h : dig y = 2
  · rw [ite_eq_left h,dig_eq_two_iff.1 h]; rfl
  · have := mt dig_eq_two_iff.2 h
    rw [ite_eq_right h]
    rcases st_cases y with a | a
    · exact absurd a.1 this
    · rw [a.1]; rfl

lemma hd_letter (y : ℤ → Bool) : hd y 0 = y 0 := by
  rw [hd,zsh_apply]
  rcases st_cases y with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a]
  · simpa using b
  · rfl

lemma wd_front (y : ℤ → Bool) (n : ℕ) : ∃ t, wd y 0 (n+1) = y 0 :: t := by
  rw [add_comm,wd_add,wd_one]; exact ⟨_,rfl⟩

lemma wd_drop (y : ℤ → Bool) (a : ℤ) (o n : ℕ) : (wd y a (o+n)).drop o = wd y (a+o) n := by
  rw [wd_add,List.drop_append_of_le_length (by simp)]; simp

lemma wd_pre (y : ℤ → Bool) (a : ℤ) {n m : ℕ} (h : n ≤ m) : wd y a n <+: wd y a m := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wd_add]; exact List.prefix_append _ _

lemma pre_wd {y : ℤ → Bool} {a : ℤ} {m : ℕ} {u : List Bool} (h : u <+: wd y a m) :
    u = wd y a u.length ∧ u.length ≤ m := by
  have l := h.length_le
  rw [length_wd] at l
  have := wd_pre y a l
  exact ⟨(List.prefix_of_prefix_length_le h this (by simp)).eq_of_length (by simp),l⟩

lemma wd_dropLast (y : ℤ → Bool) (a : ℤ) (n : ℕ) : (wd y a (n+1)).dropLast = wd y a n := by
  rw [wd_succ,List.dropLast_concat]

/-- The word below the first runs. -/
lemma E_row {y : ℤ → Bool} (hy : NoTri y) (n : ℕ) :
    E (y 0) (wd (DD y) 0 n) = wd y (st y) (rs (hd y) n).toNat := by
  rw [← hd_letter y,show DD y = Dz (hd y) from rfl,← wd_rs (noTri_hd hy) (isRS_hd hy) n]
  conv_lhs => rw [hd,wd_zsh,zero_add]
  rfl

lemma E_len {y : ℤ → Bool} (hy : NoTri y) (n : ℕ) :
    ((E (y 0) (wd (DD y) 0 n)).length : ℤ) = rs (hd y) n := by
  rw [E_row hy,length_wd]; exact Int.toNat_of_nonneg (rs_nonneg (noTri_hd hy) (isRS_hd hy) n)

lemma of_le {y : ℤ → Bool} (hy : NoTri y) (n : ℕ) : (of (dig y) : ℤ) < rs (hd y) (n+1 : ℕ) := by
  have a := (inRun_zero hy).2
  have b := (strictMono_rs (noTri_hd hy) (isRS_hd hy)).monotone (show (0:ℤ)+1 ≤ (n+1 : ℕ) by push_cast; omega)
  rw [of_dig]; omega

lemma E_drop {y : ℤ → Bool} (hy : NoTri y) (n : ℕ) :
    (E (y 0) (wd (DD y) 0 (n+1))).drop (of (dig y)) =
      wd y 0 ((rs (hd y) (n+1 : ℕ)).toNat-of (dig y)) := by
  have a := of_le hy n
  rw [E_row hy,show (rs (hd y) (n+1 : ℕ)).toNat = of (dig y)+((rs (hd y) (n+1 : ℕ)).toNat-of (dig y)) by omega,
    wd_drop,show st y+(of (dig y):ℤ) = 0 by rw [of_dig]; ring]
  congr 1; omega

theorem bl_row {y : ℤ → Bool} (hy : NoTri y) (K : ℕ) (u : List Bool) :
    Bl (y 0) (of (dig y)) (wd (DD y) 0 (K+1)) u ↔
      ∃ i : ℕ, u = wd y 0 (i+1) ∧ InRun y i K := by
  have a := of_le hy K
  have l := E_len hy K
  have o := of_dig y
  unfold Bl
  rw [E_drop hy,wd_dropLast]
  constructor
  · rintro ⟨h,g,k⟩
    obtain ⟨e,m⟩ := pre_wd g
    have p := List.length_pos_iff.2 h
    refine ⟨u.length-1,by rwa [Nat.sub_add_cancel p],?_,?_⟩
    · omega
    · push_cast at a m ⊢; omega
  · rintro ⟨i,rfl,g,k⟩
    refine ⟨fun h => by have := congrArg List.length h; simp at this,wd_pre _ _ ?_,?_⟩
    · push_cast at a ⊢; omega
    · rw [length_wd]; omega

/-! ### Different words above -/

lemma E_pre {p q : List Bool} (b : Bool) (h : p <+: q) : (E b p).length ≤ (E b q).length := by
  obtain ⟨t,rfl⟩ := h
  rw [E_append]; simp

lemma bl_uniq {b : Bool} {o : ℕ} {p q u v : List Bool} (h : Bl b o p u) (g : Bl b o q v)
    (l : v.length = u.length) (e : p <+: q) : p = q := by
  by_contra ne
  have : p <+: q.dropLast := by
    obtain ⟨t,rfl⟩ := e
    have : t ≠ [] := by rintro rfl; simp at ne
    rw [List.dropLast_append_of_ne_nil this]; exact List.prefix_append _ _
  have a := E_pre b this
  have c := h.2.1.length_le
  rw [List.length_drop] at c
  have d := g.2.2
  have := List.length_pos_iff.2 h.1
  omega

/-! ### The masses of the words in a cell -/

def In (d : ℕ) (u : List Bool) : Set (ℤ → Bool) := {y | wd y 0 u.length = u ∧ (u.length:ℤ) ≤ th d y}

lemma meas_In (d : ℕ) (u : List Bool) : MeasurableSet (In d u) :=
  (meas_wd {u} _).inter (measurableSet_le measurable_const (measurable_th d))

lemma lt_lo (δ : Fin 3) : lt δ = lo δ := by revert δ; decide

lemma In_succ {y : ℤ → Bool} (hy : y ∈ Xs) {d : ℕ} {u : List Bool} (hu : u ≠ []) (hb : u.head? = some (y 0)) :
    y ∈ In (d+1) u ↔ ∃ p ∈ par (dig y) u, DD y ∈ In d p := by
  have nt := noTri_of_mem_Xs hy
  have pu := List.length_pos_iff.2 hu
  have z := (tl_nonpos_th_pos d (DD_mem_Xs hy)).1
  have z' := (tl_nonpos_th_pos (d+1) hy).1
  constructor
  · rintro ⟨e,m⟩
    obtain ⟨K,hK⟩ := exists_inRun nt ((u.length-1 : ℕ):ℤ)
    have K0 : 0 ≤ K := by
      have mo := strictMono_rs (noTri_hd nt) (isRS_hd nt)
      by_contra c
      have := mo.monotone (show K+1 ≤ 0 by omega)
      have a := (inRun_zero nt).1
      have b := hK.2
      omega
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le K0
    have B := (bl_row nt k u).2 ⟨u.length-1,by rw [Nat.sub_add_cancel pu,e],hK⟩
    refine ⟨_,(mem_par _ _ _ hb _).2 ⟨?_,B⟩,by rw [length_wd],?_⟩
    · obtain ⟨t,e⟩ := wd_front (DD y) k
      rw [e,List.head?_cons,DD_zero nt,← lt_lo]; rfl
    · have := ((idx_iff (m := d) hy hK).1 ⟨by omega,by omega⟩).2
      rw [length_wd]; push_cast; omega
  · rintro ⟨p,hp,e,m⟩
    have B := ((mem_par _ _ _ hb _).1 hp).2
    have pp := List.length_pos_iff.2 B.ne
    rw [← e,← Nat.sub_add_cancel pp] at B
    obtain ⟨i,f,hK⟩ := (bl_row nt _ u).1 B
    have := ((idx_iff (m := d) hy hK).2 ⟨by omega,by simp only [Nat.succ_eq_add_one,zero_add] at *; omega⟩).2
    have l : u.length = i+1 := by rw [f,length_wd]
    exact ⟨by rw [l]; exact f.symm,by rw [l]; push_cast; omega⟩

lemma pr_nodup (u : List Bool) : (pr u).Nodup := by
  induction u using pr.induct with
  | case1 => simp [pr]
  | case2 a => simp [pr]
  | case3 a => simp [pr]
  | case4 a c h ih => rw [pr]; simp only [h,ite_false]; exact ih.map (List.cons_injective)
  | case5 a t => simp [pr]
  | case6 a c t h ih => rw [pr]; simp only [ite_true,h,ite_false]; exact ih.map (List.cons_injective)
  | case7 a c d t h ih => rw [pr]; simp only [h,ite_false]; exact ih.map (List.cons_injective)

lemma pr_len (u : List Bool) : ∀ p ∈ pr u, 1 ≤ p.length ∧ p.length ≤ u.length := by
  induction u using pr.induct with
  | case1 => simp [pr]
  | case2 a => simp [pr]
  | case3 a => simp [pr]
  | case4 a c h ih =>
    rw [pr]; simp only [h,ite_false]
    intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
    have := ih q hq; simp only [List.length_cons,List.length_nil] at this ⊢; omega
  | case5 a t => simp [pr]
  | case6 a c t h ih =>
    rw [pr]; simp only [ite_true,h,ite_false]
    intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
    have := ih q hq; simp only [List.length_cons] at this ⊢; omega
  | case7 a c d t h ih =>
    rw [pr]; simp only [h,ite_false]
    intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
    have := ih q hq; simp only [List.length_cons] at this ⊢; omega

lemma pq_both (l : Bool) (u : List Bool) :
    (pq l u).Nodup ∧ ∀ p ∈ pq l u, 1 ≤ p.length ∧ p.length ≤ u.length := by
  match u with
  | [] => simp [pq]
  | [a] => simp [pq]
  | a::b::t =>
    rw [pq]; split_ifs
    · simp
    · refine ⟨(pr_nodup _).map List.cons_injective,fun p hp => ?_⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
      have := pr_len _ q hq; simp only [List.length_cons] at this ⊢; omega

lemma par_both (δ : Fin 3) (u : List Bool) :
    (par δ u).Nodup ∧ ∀ p ∈ par δ u, 1 ≤ p.length ∧ p.length ≤ u.length := by
  match δ with
  | 0 => exact pq_both _ _
  | 2 => exact pq_both _ _
  | 1 =>
    match u with
    | [] => simp [par,pr]
    | [a] => simp [par]
    | a::b::t =>
      rw [par]
      · exact ⟨(pr_nodup _).filter _,fun p hp => pr_len _ p (List.mem_filter.1 hp).1⟩
      · simp

lemma In_disj {d : ℕ} {δ : Fin 3} {u : List Bool} {b : Bool} (hb : u.head? = some b) {p q : List Bool}
    (hp : p ∈ par δ u) (hq : q ∈ par δ u) (ne : p ≠ q) : Disjoint (In d p) (In d q) := by
  refine Set.disjoint_left.2 fun y h g => ne ?_
  have a := ((mem_par _ _ _ hb _).1 hp).2
  have c := ((mem_par _ _ _ hb _).1 hq).2
  rcases le_total p.length q.length with l | l
  · exact bl_uniq a c rfl (by rw [← h.1,← g.1]; simpa using wd_pre y 0 l)
  · exact (bl_uniq c a rfl (by rw [← h.1,← g.1]; simpa using wd_pre y 0 l)).symm

theorem In_real (d : ℕ) (u : List Bool) (hu : u ≠ []) : nu.real (In d u) = Bc d u/(2*3^d) := by
  have half (b : Bool) : nu.real (at0 b) = 1/2 := by
    have := Dk.cell_mass 0 b Fin.elim0
    rw [show Dk.cell 0 b Fin.elim0 = at0 b by
      ext x; simp only [Dk.cell,Set.mem_inter_iff,Set.mem_ofPred_eq,Subsingleton.elim (addr 0 x) Fin.elim0,and_true]] at this
    rw [this]; norm_num
  have one (d : ℕ) (b : Bool) : nu.real (In d [b]) = 1/2 := by
    rw [← half b]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with y hy
    have := (tl_nonpos_th_pos d hy).2
    refine ⟨fun h => ?_,fun h => ⟨?_,by simp only [List.length_singleton]; push_cast; omega⟩⟩
    · have := h.1; show y 0 = b; simpa [wd_one] using this
    · have h : y 0 = b := h
      simp [wd_one,h]
  induction d generalizing u with
  | zero =>
    by_cases l : u.length = 1
    · obtain ⟨b,rfl⟩ := List.length_eq_one_iff.1 l
      rw [one]; simp [Bc]
    · have : In 0 u = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun y h => l ?_
        have a := h.2; simp only [th] at a
        have := List.length_pos_iff.2 hu
        omega
      rw [this]; simp [Bc,l]
  | succ d ih =>
    by_cases l : u.length = 1
    · obtain ⟨b,rfl⟩ := List.length_eq_one_iff.1 l
      rw [one,Bc]; simp only [List.length_singleton,ite_true]; push_cast; field_simp
    · obtain ⟨b,hb⟩ : ∃ b, u.head? = some b := by
        cases u with
        | nil => exact absurd rfl hu
        | cons a t => exact ⟨a,rfl⟩
      have key (δ : Fin 3) : nu.real (In (d+1) u ∩ {x | dig x = δ}) =
          1/3*(((par δ u).map (Bc d)).sum/(2*3^d)) := by
        have m : MeasurableSet (⋃ p ∈ (par δ u).toFinset, In d p) :=
          Finset.measurableSet_biUnion _ fun p _ => meas_In d p
        have e : nu.real (In (d+1) u ∩ {x | dig x = δ}) =
            nu.real (at0 b ∩ {x | dig x = δ} ∩ DD ⁻¹' (⋃ p ∈ (par δ u).toFinset, In d p)) := by
          refine measureReal_congr ?_
          filter_upwards [ae_Xs nu_mem] with y hy
          refine ⟨fun ⟨h,g⟩ => ?_,fun ⟨⟨h,g⟩,k⟩ => ?_⟩
          · have g' : dig y = δ := g
            have hb' : u.head? = some (y 0) := by
              rw [← h.1]
              obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.2 hu).ne'
              obtain ⟨t,e⟩ := wd_front y n
              rw [hn,Nat.succ_eq_add_one,e]; rfl
            obtain ⟨p,hp,i⟩ := (In_succ hy hu hb').1 h
            refine ⟨⟨?_,g⟩,?_⟩
            · have := hb'.symm.trans hb; show y 0 = b; simpa using this
            · rw [g'] at hp
              exact mem_iUnion₂.2 ⟨p,List.mem_toFinset.2 hp,i⟩
          · have g' : dig y = δ := g
            have h' : y 0 = b := h
            obtain ⟨p,hp,i⟩ := mem_iUnion₂.1 k
            exact ⟨(In_succ hy hu (by rw [h',hb])).2 ⟨p,by rw [g']; exact List.mem_toFinset.1 hp,i⟩,g⟩
        have s : (⋃ p ∈ (par δ u).toFinset, In d p) ∩ at0 (lt δ) = ⋃ p ∈ (par δ u).toFinset, In d p := by
          refine inter_eq_left.2 fun y h => ?_
          obtain ⟨p,hp,i⟩ := mem_iUnion₂.1 h
          have a := ((mem_par _ _ _ hb _).1 (List.mem_toFinset.1 hp)).1
          have l := ((par_both δ u).2 p (List.mem_toFinset.1 hp)).1
          obtain ⟨t,e⟩ := wd_front y (p.length-1)
          rw [← i.1,← Nat.sub_add_cancel l,e,List.head?_cons] at a
          rw [lt_lo]; simpa [at0] using a
        rw [e,digit_law m,s,measureReal_biUnion_finset
          (fun p hp q hq ne => In_disj hb (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq) ne)
          (fun p _ => meas_In d p),List.sum_toFinset _ (par_both δ u).1]
        congr 1
        have : ∀ l : List (List Bool), (∀ p ∈ l, p ≠ []) →
            (l.map fun p => nu.real (In d p)).sum = ((l.map (Bc d)).sum : ℕ)/(2*3^d) := by
          intro l hl
          induction l with
          | nil => simp
          | cons p l il =>
            simp only [List.map_cons,List.sum_cons,il fun q hq => hl q (List.mem_cons_of_mem _ hq),
              ih p (hl p List.mem_cons_self)]
            push_cast; ring
        exact this _ fun p hp e => by have := ((par_both δ u).2 p hp).1; simp [e] at this
      rw [split_digit,Fin.sum_univ_three,key,key,key,Bc,ite_eq_right l]
      push_cast; rw [pow_succ]; field_simp

end Kol.Uq
