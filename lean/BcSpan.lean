import BcOneB

/-!
# structure/balanced-columns, Section 5: the closed and open sets are spanned by the tiles

* `kp_window`: the phase of a k-start determines the k letters before it and the k letters after it;
* `tile_window`: the type of a tile determines the tile, and k letters on both sides;
* `cover`, `cover_unique`: the place 0 lies in exactly one k-tile;
* `Inv.mem_span`: the value of an invariant function at a closed and open set that depends on the
  letters at the places -k, …, k-1 is a combination of its values at the types of k-tiles;
* `Inv.span_le`: these values span a space of dimension at most the number of phases (Lemma 2).
-/

namespace Kol.Bc
open Finset Filter Topology Oa Module
open Kol.DZ Kol.TT Kol.TZ Kol.OM

variable {k : ℕ} {Y : Set (ℤ → Bool)}

lemma det_rs {y y' : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (hN' : NoTri y') (h0' : IsRS y' 0)
    {N : ℕ} (h : ∀ m : ℤ, -N ≤ m → m < N → Dz y m = Dz y' m) (m : ℤ) :
    -N ≤ m → m ≤ N → rs y m = rs y' m := by
  induction m using Int.induction_on with
  | zero => intro _ _; rw [rs_zero,rs_zero]
  | succ i ih =>
    intro a b
    rw [rs_succ_eq hN h0,rs_succ_eq hN' h0',ih (by omega) (by omega),h i (by omega) (by omega)]
  | pred i ih =>
    intro a b
    have e := rs_succ_eq hN h0 (-(i:ℤ)-1)
    have e' := rs_succ_eq hN' h0' (-(i:ℤ)-1)
    rw [sub_add_cancel] at e e'
    have := ih (by omega) (by omega)
    rw [e,e',h _ a (by omega)] at this
    omega

lemma det_letters {y y' : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (hN' : NoTri y')
    (h0' : IsRS y' 0) (z : y 0 = y' 0) {N : ℕ}
    (h : ∀ m : ℤ, -N ≤ m → m < N → Dz y m = Dz y' m) (p : ℤ) (p1 : -(N+1) ≤ p) (p2 : p < N+1) :
    y p = y' p := by
  have D := det_rs hN h0 hN' h0' h
  obtain ⟨m,m1,m2⟩ := exists_idx (rs_lt_succ hN h0) p
  have mo := strictMono_rs hN h0
  have r0 := rs_zero y
  have lo : ∀ n : ℕ, (n:ℤ) ≤ rs y n ∧ rs y (-n) ≤ -n := by
    intro n
    induction n with
    | zero => simp [r0]
    | succ n ih =>
      have a := mo (show (n:ℤ) < (n+1 : ℕ) by omega)
      have b := mo (show -((n+1 : ℕ):ℤ) < -n by omega)
      constructor <;> omega
  have key : rs y' m ≤ p ∧ p < rs y' (m+1) := by
    rcases le_or_gt 0 p with q | q
    · have m0 : 0 ≤ m := by
        by_contra c
        have := mo.monotone (show m+1 ≤ 0 by omega)
        omega
      have l := (lo m.toNat).1
      rw [Int.toNat_of_nonneg m0] at l
      have e := D m (by omega) (by omega)
      refine ⟨by omega,?_⟩
      by_cases c : m < N
      · rw [← D (m+1) (by omega) (by omega)]; exact m2
      · have := rs_lt_succ hN' h0' m
        omega
    · have m0 : m+1 ≤ 0 := by
        by_contra c
        have := mo.monotone (show 0 ≤ m by omega)
        omega
      have l := (lo (-(m+1)).toNat).2
      rw [Int.toNat_of_nonneg (by omega),neg_neg] at l
      have e := D (m+1) (by omega) (by omega)
      refine ⟨?_,by omega⟩
      by_cases c : -(N:ℤ) ≤ m
      · rw [← D m c (by omega)]; exact m1
      · have := rs_lt_succ hN' h0' m
        omega
  rw [((inRun_iff h0).2 ⟨m1,m2⟩).letter hN,((inRun_iff h0').2 key).letter hN',z]

/-- The phase determines k letters on both sides. -/
theorem kp_window : ∀ {k : ℕ} {y y' : ℤ → Bool}, y ∈ Xs → y' ∈ Xs → St k y → St k y' →
    DZ.kp k y = DZ.kp k y' → ∀ p : ℤ, -k ≤ p → p < k → y p = y' p
  | 0, _, _, _, _, _, _, _, p, a, b => by simp at a b; omega
  | k+1, y, y', hy, hy', hS, hS', e, p, a, b => by
    obtain ⟨e1,e2⟩ := List.append_inj' e rfl
    have i := kp_window (Dz_mem_Xs hy hS.1) (Dz_mem_Xs hy' hS'.1) hS.2 hS'.2 e1
    exact det_letters (noTri_of_mem_Xs hy) hS.1 (noTri_of_mem_Xs hy') hS'.1 (by simpa using e2) i p
      (by push_cast at a; exact a) (by push_cast at b; exact b)

lemma cu_one {y : ℤ → Bool} {e : Ed k} (hy : y ∈ Xs) (h : y ∈ Ty e) : cu k y 1 = len e := by
  obtain ⟨hS,h1,h2⟩ := h
  have l := Ray.cu_len hy hS 1
  have w1 : wd (Dz^[k] y) 0 1 = [Dz^[k] y 0] := by simp [wd]
  rwa [Nat.cast_one,w1,h1,h2] at l

/-- The type determines the tile, and k letters on both sides. -/
theorem tile_window {y y' : ℤ → Bool} {e : Ed k} (hy : y ∈ Xs) (hy' : y' ∈ Xs) (h : y ∈ Ty e)
    (h' : y' ∈ Ty e) (p : ℤ) (a : -k ≤ p) (b : p < len e+k) : y p = y' p := by
  by_cases c : p < 0
  · exact kp_window hy hy' h.1 h'.1 (h.2.1.trans h'.2.1.symm) p a (by omega)
  by_cases c' : p < len e
  · have w : ∀ z ∈ Xs, z ∈ Ty e → wd z 0 (len e) = Wf [e.2] e.1.1 := by
      intro z hz hh
      have t := tile_cu hz hh.1 1
      have w1 : wd (Dz^[k] z) 0 1 = [Dz^[k] z 0] := by simp [wd]
      rwa [Nat.cast_one,cu_one hz hh,Int.toNat_natCast,w1,hh.2.1,hh.2.2] at t
    have q := (w y hy h).trans (w y' hy' h').symm
    have := congrFun (List.ofFn_injective q) ⟨p.toNat,by omega⟩
    simpa [Int.toNat_of_nonneg (not_lt.1 c)] using this
  · have n := (next_tile hy h).1
    have n' := (next_tile hy' h').1
    have := kp_window (zsh_mem_Xs hy _) (zsh_mem_Xs hy' _) n.1 n'.1 (n.2.trans n'.2.symm)
      (p-len e) (by omega) (by omega)
    simpa [zsh] using this

/-- The place 0 lies in a k-tile. -/
lemma cover {y : ℤ → Bool} (hy : y ∈ Xs) : ∃ e : Ed k, ∃ i < len e, zsh (-(i:ℤ)) y ∈ Ty e := by
  obtain ⟨j,-,hj⟩ := Ray.exists_start hy k
  have hz := zsh_mem_Xs hy (j:ℤ)
  have mo := strictMono_cu hz hj
  obtain ⟨m,m1,m2⟩ := exists_idx (fun m => mo (lt_add_one m)) (-(j:ℤ))
  have s := (St_cu hz hj m).1
  obtain ⟨e,t⟩ : ∃ e : Ed k, zsh (cu k (zsh j y) m) (zsh j y) ∈ Ty e := ⟨_,mem_ty s⟩
  have l := cu_one (zsh_mem_Xs hz _) t
  rw [cu_shift hz hj] at l
  obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(cu k (zsh j y) m+j) by omega)
  refine ⟨e,i,by omega,?_⟩
  rw [← hi,neg_neg,← zsh_zsh]; exact t

/-- The place 0 lies in only one k-tile. -/
lemma cover_unique {y : ℤ → Bool} (hy : y ∈ Xs) {e e' : Ed k} {i i' : ℕ} (hi : i < len e)
    (hi' : i' < len e') (h : zsh (-(i:ℤ)) y ∈ Ty e) (h' : zsh (-(i':ℤ)) y ∈ Ty e') :
    i = i' ∧ e = e' := by
  have main : ∀ {e e' : Ed k} {i i' : ℕ}, i' < len e' → zsh (-(i:ℤ)) y ∈ Ty e →
      zsh (-(i':ℤ)) y ∈ Ty e' → ¬ i < i' := by
    intro e e' i i' hi' h h' l
    have hz := zsh_mem_Xs hy (-(i':ℤ))
    have q : zsh ((i':ℤ)-i) (zsh (-(i':ℤ)) y) = zsh (-(i:ℤ)) y := by
      rw [zsh_zsh]; congr 1; ring
    obtain ⟨m,hm⟩ := exists_cu hz h'.1 ((i':ℤ)-i) (by rw [q]; exact h.1)
    have mo := strictMono_cu hz h'.1
    have c0 := cu_zero k (zsh (-(i':ℤ)) y)
    have c1 := cu_one hz h'
    have a : 0 < m := mo.lt_iff_lt.1 (by omega)
    have b : m < 1 := mo.lt_iff_lt.1 (by omega)
    omega
  have e1 : i = i' := le_antisymm (not_lt.1 (main hi h' h)) (not_lt.1 (main hi' h h'))
  subst e1
  refine ⟨rfl,Prod.ext (Subtype.ext ?_) ?_⟩
  · rw [← h.2.1,← h'.2.1]
  · rw [← h.2.2,← h'.2.2]

/-- A depends only on the letters at the places -k, …, k-1. -/
def Win (k : ℕ) (A : Set (ℤ → Bool)) : Prop :=
  ∀ x x' : ℤ → Bool, (∀ p : ℤ, -k ≤ p → p < k → x p = x' p) → (x ∈ A ↔ x' ∈ A)

lemma Win.mono {A : Set (ℤ → Bool)} {n : ℕ} (h : Win n A) (l : n ≤ k) : Win k A :=
  fun x x' e => h x x' fun p a b => e p (by omega) (by omega)

/-- Every closed and open set has a window. -/
lemma exists_win {A : Set (ℤ → Bool)} (cA : IsClopen A) : ∃ n, Win n A := by
  by_contra! c
  let C : ℕ → Set ((ℤ → Bool) × (ℤ → Bool)) := fun n =>
    {q | q.1 ∈ A ∧ q.2 ∉ A ∧ ∀ p : ℤ, -n ≤ p → p < n → q.1 p = q.2 p}
  have cl : ∀ n, IsClosed (C n) := fun n => by
    change IsClosed {q : (ℤ → Bool) × (ℤ → Bool) | q.1 ∈ A ∧ q.2 ∉ A ∧ ∀ p : ℤ, -n ≤ p → p < n → q.1 p = q.2 p}
    refine (cA.1.preimage continuous_fst).inter ((cA.2.isClosed_compl.preimage continuous_snd).inter
      (s₂ := {q : (ℤ → Bool) × (ℤ → Bool) | ∀ p : ℤ, -n ≤ p → p < n → q.1 p = q.2 p}) ?_)
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_eq ((continuous_apply p).comp continuous_fst) ((continuous_apply p).comp continuous_snd)
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n q hq => ⟨hq.1,hq.2.1,fun p a b => hq.2.2 p (by push_cast; omega) (by push_cast; omega)⟩)
    (fun n => by
      have := c n
      simp only [Win,not_forall] at this
      obtain ⟨x,x',h,e⟩ := this
      by_cases a : x ∈ A
      · exact ⟨(x,x'),a,fun b => e ⟨fun _ => b,fun _ => a⟩,h⟩
      · have b : x' ∈ A := by
          by_contra b; exact e ⟨fun t => absurd t a,fun t => absurd t b⟩
        exact ⟨(x',x),b,a,fun p s t => (h p s t).symm⟩)
    (cl 0).isCompact cl
  rw [Set.mem_iInter] at hq
  have e : q.1 = q.2 := funext fun p => (hq (p.natAbs+1)).2.2 p (by omega) (by omega)
  exact (hq 0).2.1 (e ▸ (hq 0).1)

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

variable (K) in
/-- The span of the values at the types of k-tiles. -/
def Inv.Sp (F : Inv Y M) (k : ℕ) : Submodule K M :=
  Submodule.span K (Set.range fun e : Ed k => F.m (Ty e))

/-- A set with a window of k letters on both sides is a combination of types of k-tiles. -/
theorem Inv.mem_span (F : Inv Y M) (hY : Y ⊆ Xs) {A : Set (ℤ → Bool)} (cA : IsClopen A)
    (w : Win k A) : F.m A ∈ F.Sp K k := by
  classical
  let s : Finset (Σ e : Ed k, Fin (len e)) :=
    univ.filter fun q => ∃ y ∈ Y, y ∈ A ∧ zsh (-(q.2.1:ℤ)) y ∈ Ty q.1
  rw [F.sum s (S := fun q => zsh (-(q.2.1:ℤ)) ⁻¹' Ty q.1) (fun q _ => clopen_zsh (clopen_Ty _) _) cA]
  · refine Submodule.sum_mem _ fun q _ => ?_
    rw [F.shift _ _ (clopen_Ty _)]
    exact Submodule.subset_span ⟨q.1,rfl⟩
  · rintro ⟨e,i⟩ - ⟨e',i'⟩ - ne y hy h h'
    obtain ⟨a,b⟩ := cover_unique (hY hy) i.2 i'.2 h h'
    subst b
    exact ne (by rw [Fin.ext a])
  · intro y hy
    constructor
    · intro h
      obtain ⟨e,i,hi,t⟩ := cover (k := k) (hY hy)
      exact ⟨⟨e,i,hi⟩,mem_filter.2 ⟨mem_univ _,y,hy,h,t⟩,t⟩
    · rintro ⟨⟨e,i⟩,hq,t⟩
      obtain ⟨-,z,hz,zA,t'⟩ := mem_filter.1 hq
      refine (w z y fun p a b => ?_).1 zA
      have := tile_window (zsh_mem_Xs (hY hz) _) (zsh_mem_Xs (hY hy) _) t' t (p+i)
        (by omega) (by have : (i:ℕ) < len e := i.2; change p+i < len e+k; omega)
      simpa [zsh] using this

/-- **Lemma 2** for the span of the types. -/
theorem Inv.span_le (F : Inv Y M) (hY : Y ⊆ Xs) {V : Finset (List.Vector Bool k)}
    (hV : ∀ y ∈ Y, St k y → (⟨DZ.kp k y,DZ.length_kp k y⟩ : List.Vector Bool k) ∈ V)
    (h0 : V ≠ univ) : finrank K (F.Sp K k) ≤ V.card := by
  classical
  let E : Finset (Ed k) := univ.filter fun e => ∃ y ∈ Y, y ∈ Ty e
  have out : ∀ e ∉ E, F.m (Ty e) = 0 := fun e he => by
    rw [← F.empty]
    refine F.congr _ _ (clopen_Ty e) isClopen_empty fun y hy => ⟨fun h => ?_,fun h => h.elim⟩
    exact he (mem_filter.2 ⟨mem_univ _,y,hy,h⟩)
  have fd : FiniteDimensional K (F.Sp K k) := FiniteDimensional.span_of_finite K (Set.finite_range _)
  let gn : Ed k → F.Sp K k := fun e => ⟨F.m (Ty e),Submodule.subset_span ⟨e,rfl⟩⟩
  have kir : ∀ t, ∑ a, gn (t,a) = ∑ e : Ed k, if gk 1 2 k e.2 e.1 = t then gn e else 0 := by
    intro t
    apply Subtype.ext
    have := F.kirchhoff hY t
    rw [Submodule.coe_sum,Submodule.coe_sum]
    refine this.trans (sum_congr rfl fun e _ => ?_)
    split_ifs <;> rfl
  let Φ : Dual K (F.Sp K k) →ₗ[K] CircK K (gk 1 2 k) E :=
    { toFun := fun φ => ⟨fun e => φ (gn e),fun e he => by
          have : gn e = 0 := Subtype.ext (out e he)
          change φ (gn e) = 0
          rw [this,map_zero],fun t => by
          change ∑ a, φ (gn (t,a)) = ∑ e : Ed k, if gk 1 2 k e.2 e.1 = t then φ (gn e) else 0
          rw [← map_sum,kir t,map_sum]
          exact sum_congr rfl fun e _ => by split_ifs <;> simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective Φ := by
    intro φ ψ h
    have h' : ∀ e, φ (gn e) = ψ (gn e) := fun e => congrFun (congrArg Subtype.val h) e
    ext ⟨x,hx⟩
    refine Submodule.span_induction (p := fun x hx => φ ⟨x,hx⟩ = ψ ⟨x,hx⟩) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨e,rfl⟩; exact h' e
    · exact (map_zero φ).trans (map_zero ψ).symm
    · intro a b ha hb p q
      exact (map_add φ ⟨a,ha⟩ ⟨b,hb⟩).trans ((congrArg₂ _ p q).trans (map_add ψ ⟨a,ha⟩ ⟨b,hb⟩).symm)
    · intro c a ha p
      exact (map_smul φ c ⟨a,ha⟩).trans ((congrArg _ p).trans (map_smul ψ c ⟨a,ha⟩).symm)
  obtain ⟨t₀,ht⟩ : ∃ t, t ∉ V := by
    by_contra! c; exact h0 (eq_univ_iff_forall.2 c)
  have := (LinearMap.finrank_le_finrank_of_injective inj).trans
    (finrank_le_K (trans_gk (by norm_num) (by decide) k) (V := V) (fun e he => ?_) ht)
  · rwa [Subspace.dual_finrank_eq] at this
  · obtain ⟨-,y,hy,h1,h2,-⟩ := mem_filter.1 he
    have := hV y hy h1
    rwa [show (⟨DZ.kp k y,DZ.length_kp k y⟩ : List.Vector Bool k) = e.1 from Subtype.ext h2] at this

end Kol.Bc
#print axioms Kol.Bc.Inv.mem_span
#print axioms Kol.Bc.Inv.span_le
