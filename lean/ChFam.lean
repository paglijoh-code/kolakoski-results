import ChKc
import ChThm

/-! finitely-many-subsystems, section 5.4: markers, and the records of K counted by depth (5.10) and
by length (5.11), when finitely many cycles meet all long factors of K. -/
namespace Kol.CH
open List Kol.ReturnGaps Kol.CX Filter Topology
variable {ι : Type*} [Fintype ι] {A : ι → ℕ → Set (List Bool)} {p : ι → ℕ} {L i j m n k : ℕ}
  {b t u v w z : List Bool}

/-- Finitely many cycles whose words meet every long factor of K. -/
structure Fam (A : ι → ℕ → Set (List Bool)) (p : ι → ℕ) (L : ℕ) : Prop where
  ch : ∀ y, KChain (A y) (p y) L
  cov : ∀ w : ι → List Bool, (∀ y, w y ∈ A y 0) →
    ∃ N, ∀ v, (∃ a, Occ v a) → N ≤ v.length → ∃ y, w y <:+: v

/-- The cycle has a free step. -/
def HasFree (A : ι → ℕ → Set (List Bool)) (y : ι) : Prop := ∃ j, Free (A y) j

omit [Fintype ι] in
lemma RK_tail (h : b ++ v ∈ RK) : v ∈ RK := dict_RK.tail b v h

omit [Fintype ι] in
/-- The markers. -/
theorem Fam.markers (H : Fam A p L) : ∃ (w : ι → List Bool) (J : ℕ),
    (∀ y, w y ∈ A y 0 ∧ L ≤ (w y).length ∧ (HasFree A y → Sp (A y) 0 (w y))) ∧
    ∃ (y : List Bool → ι) (r : List Bool → ℕ), ∀ v ∈ RK, v.length = J →
      2 ≤ r v ∧ At (Mk v) (r v) (w (y v)) := by
  classical
  have one (y : ι) : ∃ w, w ∈ A y 0 ∧ L ≤ w.length ∧ (HasFree A y → Sp (A y) 0 w) := by
    have C := (H.ch y).toChain
    by_cases f : HasFree A y
    · obtain ⟨j,hj⟩ := f
      obtain ⟨w,l,s⟩ := C.split_long hj 0 L
      exact ⟨w,C.br_mem ((s true).suffix (suffix_cons _ _)),l,fun _ => s⟩
    · obtain ⟨w,l,s⟩ := C.special 0 L
      exact ⟨w,C.inf _ _ _ (prefix_append _ _).isInfix (s true),l.ge,fun h => absurd h f⟩
  choose w hw using one
  obtain ⟨N,hN⟩ := H.cov w fun y => (hw y).1
  have mark (v : List Bool) (hv : v ∈ RK) (l : v.length = N+2) : ∃ y r, 2 ≤ r ∧ At (Mk v) r (w y) := by
    obtain ⟨a,o⟩ := hv
    have := le_Mk v
    obtain ⟨y,s,t,e⟩ := hN ((Mk v).drop 2) (o.infix (drop_suffix 2 _).isInfix)
      (by rw [length_drop]; omega)
    refine ⟨y,2+s.length,by omega,(Mk v).take 2 ++ s,t,?_,?_⟩
    · rw [append_assoc,append_assoc,← append_assoc s,e,take_append_drop]
    · rw [length_append,length_take]; omega
  obtain ⟨v0,hv0,l0⟩ := RK_all (N+2)
  obtain ⟨y0,-⟩ := mark v0 hv0 l0
  have ch (v : List Bool) : ∃ y r, v ∈ RK → v.length = N+2 → 2 ≤ r ∧ At (Mk v) r (w y) := by
    by_cases h : v ∈ RK ∧ v.length = N+2
    · obtain ⟨y,r,q⟩ := mark v h.1 h.2; exact ⟨y,r,fun _ _ => q⟩
    · exact ⟨y0,0,fun a b => absurd ⟨a,b⟩ h⟩
  choose y r hr using ch
  exact ⟨w,N+2,hw,y,r,hr⟩

/-- The records of K by depth: the first half of (5.10). -/
theorem Fam.layers (H : Fam A p L) : ∃ J C : ℕ, ∀ k,
    (layer RK (k+J)).card ≤ C*∑ y, 2^fr (A y) 0 k := by
  classical
  obtain ⟨w,J,hw,y,r,hr⟩ := H.markers
  refine ⟨J,(wn RK J).card,fun k => ?_⟩
  have sub : layer RK (k+J) ⊆ (wn RK J).biUnion fun v => (wn {b | b ++ v ∈ RK} k).image (· ++ v) := by
    intro z hz
    obtain ⟨l,m⟩ := mem_layer.1 hz
    have e : z = z.take k ++ z.drop k := (take_append_drop _ _).symm
    refine Finset.mem_biUnion.2 ⟨z.drop k,mem_wn.2 ⟨by rw [length_drop]; omega,RK_tail (e ▸ m)⟩,
      Finset.mem_image.2 ⟨z.take k,mem_wn.2 ⟨by rw [length_take]; omega,?_⟩,e.symm⟩⟩
    change _ ∈ RK
    rwa [← e]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v hv => Finset.card_image_le.trans ?_
  obtain ⟨lv,mv⟩ := mem_wn.1 hv
  obtain ⟨r2,at'⟩ := hr v mv lv
  refine ((H.ch (y v)).depth at' r2 (hw _).1 (hw _).2.1 k).trans ?_
  exact Finset.single_le_sum (f := fun y => 2^fr (A y) 0 k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)

open Classical in
/-- The number of splits, over the cycles with a free step. -/
noncomputable def Bsum (A : ι → ℕ → Set (List Bool)) (p : ι → ℕ) (n : ℕ) : ℕ :=
  ∑ y, if HasFree A y then ∑ i ∈ Finset.range (p y), bn (A y) i n else 0

/-- (5.11) -/
theorem Fam.lengths (H : Fam A p L) : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ((short RK n).card : ℝ) ≤
    C*(1+Real.log (2*n)/Real.log (4/3)+Bsum A p n) := by
  classical
  obtain ⟨w,J,hw,y,r,hr⟩ := H.markers
  set V := wn Set.univ J
  set C0 := ((Finset.range J).biUnion fun k => wn Set.univ k).card
  refine ⟨C0+V.card,fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l0 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  set x := Real.log (2*n)/Real.log (4/3) with hx
  have x0 : 0 ≤ x := div_nonneg (Real.log_nonneg (by linarith)) l0.le
  set D := Nat.floor x+1
  have hD : (D : ℝ) ≤ 1+x := by
    have := Nat.floor_le x0; simp only [D]; push_cast; linarith
  have deep (z : List Bool) (h : (Mk z).length < n) : z.length < D := by
    have a := (Y_pow z).1
    have b : (Y z : ℝ) ≤ 8*n := by exact_mod_cast (show Y z ≤ 8*n by unfold Y; omega)
    have c : (4/3 : ℝ)^z.length ≤ 2*n := by linarith
    have := Real.log_le_log (by positivity) c
    rw [Real.log_pow,← le_div_iff₀ l0,← hx] at this
    exact Nat.lt_succ_of_le (Nat.le_floor this)
  let S : ι → Finset (List Bool) := fun y => if HasFree A y then (Finset.range (p y)).biUnion fun i =>
    (Finset.range n).biUnion fun m => wn {w | Sp (A y) i w} m else ∅
  have cS (y : ι) : (S y).card ≤ if HasFree A y then ∑ i ∈ Finset.range (p y), bn (A y) i n else 0 := by
    simp only [S]
    split_ifs
    · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      refine Finset.card_biUnion_le.trans ?_
      have := (H.ch y).toChain.splits i n
      change ∑ m ∈ Finset.range n, sn (A y) i m ≤ _
      omega
    · simp
  let T : Finset (ℕ ⊕ (Σ _ : ι, List Bool)) := (Finset.range D).disjSum (Finset.univ.sigma S)
  have cT : T.card ≤ D+Bsum A p n := by
    rw [Finset.card_disjSum,Finset.card_range,Finset.card_sigma]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun y _ => cS y) _
  have c1 : ((short RK n).filter fun z => z.length < J).card ≤ C0 := by
    refine Finset.card_le_card fun z hz => ?_
    exact Finset.mem_biUnion.2 ⟨z.length,Finset.mem_range.2 (Finset.mem_filter.1 hz).2,
      mem_wn.2 ⟨rfl,trivial⟩⟩
  have c2 : ((short RK n).filter fun z => ¬ z.length < J).card ≤ (V ×ˢ T).card := by
    let g : List Bool → List Bool × (ℕ ⊕ (Σ _ : ι, List Bool)) := fun z =>
      let v := z.drop (z.length-J)
      let b := z.take (z.length-J)
      (v,if HasFree A (y v) then Sum.inr ⟨y v,(hi (Mk v) (w (y v)) (r v) b).2⟩ else Sum.inl b.length)
    have parts (z : List Bool) (hz : z ∈ (short RK n).filter fun z => ¬ z.length < J) :
        z.drop (z.length-J) ∈ RK ∧ (z.drop (z.length-J)).length = J ∧ (Mk z).length < n ∧
          ∃ a, Occ (Jt (Mk (z.drop (z.length-J))) (z.take (z.length-J))) a := by
      obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hz
      obtain ⟨h1,h3⟩ := mem_short.1 h1
      have e : z = z.take (z.length-J) ++ z.drop (z.length-J) := (take_append_drop _ _).symm
      refine ⟨RK_tail (e ▸ h1),by rw [length_drop]; omega,h3,?_⟩
      rw [Jt_Mk,← e]; exact h1
    refine Finset.card_le_card_of_injOn g (fun z hz => ?_) fun z hz z' hz' h => ?_
    · obtain ⟨m,l,s,a,o⟩ := parts z hz
      obtain ⟨r2,at'⟩ := hr _ m l
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨mem_wn.2 ⟨l,trivial⟩,?_⟩)
      change (if _ then _ else _) ∈ T
      split_ifs with f
      · refine Finset.inr_mem_disjSum.2 (Finset.mem_sigma.2 ⟨Finset.mem_univ _,?_⟩)
        have C := (H.ch (y (z.drop (z.length-J)))).toChain
        have im := ((H.ch _).images at' r2 (hw _).1 (hw _).2.1 _ a o).2.2 ((hw _).2.2 f)
        have le := (hi_at at' (z.take (z.length-J))).le
        rw [Jt_Mk,take_append_drop] at le
        simp only [S,ite_eq_left f]
        refine Finset.mem_biUnion.2 ⟨(0+(z.take (z.length-J)).length)%p _,
          Finset.mem_range.2 (Nat.mod_lt _ C.pos),Finset.mem_biUnion.2 ⟨_,Finset.mem_range.2 (by omega),mem_wn.2 ⟨rfl,?_⟩⟩⟩
        have q := C.per_mod (0+(z.take (z.length-J)).length)
        intro x N
        obtain ⟨u,a1,a2,a3⟩ := im x N
        exact ⟨u,a1,a2,fun z => q ▸ a3 z⟩
      · refine Finset.inl_mem_disjSum.2 (Finset.mem_range.2 ?_)
        have := deep z s
        rw [length_take]; omega
    · obtain ⟨m,l,-,a,o⟩ := parts z hz
      obtain ⟨m',l',-,a',o'⟩ := parts z' hz'
      have h1 : z.drop (z.length-J) = z'.drop (z'.length-J) := congrArg Prod.fst h
      have h2 : (if HasFree A (y (z.drop (z.length-J))) then Sum.inr ⟨y (z.drop (z.length-J)),
          (hi (Mk (z.drop (z.length-J))) (w (y (z.drop (z.length-J)))) (r (z.drop (z.length-J)))
            (z.take (z.length-J))).2⟩ else Sum.inl (z.take (z.length-J)).length :
              ℕ ⊕ (Σ _ : ι, List Bool)) = _ := congrArg Prod.snd h
      have e : z = z.take (z.length-J) ++ z.drop (z.length-J) := (take_append_drop _ _).symm
      have e' : z' = z'.take (z'.length-J) ++ z'.drop (z'.length-J) := (take_append_drop _ _).symm
      obtain ⟨r2,at'⟩ := hr _ m l
      rw [← h1] at o' e'
      change _ = (if HasFree A (y (z'.drop (z'.length-J))) then Sum.inr ⟨y (z'.drop (z'.length-J)),
          (hi (Mk (z'.drop (z'.length-J))) (w (y (z'.drop (z'.length-J)))) (r (z'.drop (z'.length-J)))
            (z'.take (z'.length-J))).2⟩ else Sum.inl (z'.take (z'.length-J)).length :
              ℕ ⊕ (Σ _ : ι, List Bool)) at h2
      rw [← h1] at h2
      generalize z.drop (z.length-J) = v at *
      generalize z.take (z.length-J) = b at *
      generalize z'.take (z'.length-J) = b' at *
      suffices b = b' by rw [e,e',this]
      split_ifs at h2 with f
      · refine hi_inj (z := Mk v) (w := w (y v)) (r := r v) b b' ?_
        have := Sum.inr_injective h2
        exact eq_of_heq (Sigma.mk.inj this).2
      · have lb : b.length = b'.length := Sum.inl_injective h2
        have K := H.ch (y v)
        have none : fr (A (y v)) 0 b.length = 0 := by
          unfold fr
          rw [Nat.count_eq_card_filter_range,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
          exact fun i _ q => f ⟨_,q⟩
        have d := K.depth at' r2 (hw _).1 (hw _).2.1 b.length
        rw [none,pow_zero] at d
        refine Finset.card_le_one.1 d b (mem_wn.2 ⟨rfl,?_⟩) b' (mem_wn.2 ⟨lb.symm,?_⟩)
        · exact ⟨a,by rwa [Jt_Mk] at o⟩
        · exact ⟨a',by rwa [Jt_Mk] at o'⟩
  rw [Finset.card_product] at c2
  have c3 : (short RK n).card ≤ C0+V.card*(D+Bsum A p n) := by
    rw [← Finset.card_filter_add_card_filter_not (s := short RK n) (fun z => z.length < J)]
    exact Nat.add_le_add c1 (c2.trans (Nat.mul_le_mul_left _ cT))
  have c4 : ((short RK n).card : ℝ) ≤ C0+V.card*(D+Bsum A p n) := by exact_mod_cast c3
  have b0 : (0 : ℝ) ≤ Bsum A p n := Nat.cast_nonneg _
  have c5 : (V.card : ℝ)*(D+Bsum A p n) ≤ V.card*(1+x+Bsum A p n) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have c6 : (C0 : ℝ)*1 ≤ C0*(1+x+Bsum A p n) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  push_cast; linarith

end Kol.CH
#print axioms Kol.CH.Fam.layers
#print axioms Kol.CH.Fam.lengths
