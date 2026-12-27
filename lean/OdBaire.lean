import FLMass

/-!
[structure/odometer-dichotomy], Proposition 9 over {1,2}: either balance along a subsequence is
generic in X, or one word forces a drift of fixed sign.
-/
namespace Kol.Od
open Kol.TT Kol.TZ Kol.FG Set Filter Topology
open Kol.OM (cpl)

/-- `d_N(x)`: the number of 2s minus the number of 1s in x(0),…,x(N-1). -/
def D (x : ℤ → Bool) (N : ℕ) : ℤ := d (wd x 0 N)

lemma d_le (w : List Bool) : |d w| ≤ w.length := by
  have := List.count_true_add_count_false w
  unfold d; rw [abs_le]; omega

lemma d_one (b : Bool) : d [b] = 1 ∨ d [b] = -1 := by cases b <;> decide

lemma D_step (x : ℤ → Bool) (N : ℕ) : D x (N+1) = D x N+1 ∨ D x (N+1) = D x N-1 := by
  unfold D
  rw [wd_succ,d_append]
  rcases d_one (x (0+N)) with h | h <;> rw [h]
  · exact .inl rfl
  · exact .inr rfl

lemma D_cpl (x : ℤ → Bool) (N : ℕ) : D (cpl x) N = -D x N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold D at *
    rw [wd_succ,wd_succ,d_append,d_append,ih]
    have : d [cpl x (0+N)] = -d [x (0+N)] := by unfold OM.cpl; cases x (0+N) <;> decide
    rw [this]; ring

lemma D_shift_nat (x : ℤ → Bool) (k N : ℕ) : |D (zsh k x) N-D x N| ≤ 2*k := by
  have a := congrArg d (wd_add x 0 k N)
  have b := congrArg d (wd_add x 0 N k)
  rw [d_append] at a b
  rw [Nat.add_comm N k] at b
  have c := d_le (wd x 0 k)
  have e := d_le (wd x (0+N) k)
  rw [length_wd] at c e
  have f : D (zsh k x) N = d (wd x (0+k) N) := by unfold D; rw [wd_zsh]
  rw [f]
  unfold D
  rw [abs_le] at *
  omega

lemma D_shift (x : ℤ → Bool) (k : ℤ) (N : ℕ) : |D (zsh k x) N-D x N| ≤ 2*|k| := by
  rcases Int.eq_nat_or_neg k with ⟨n,rfl | rfl⟩
  · rw [Nat.abs_cast]; exact D_shift_nat x n N
  · have a := D_shift_nat (zsh (-(n:ℤ)) x) n N
    rw [zsh_zsh,show (n:ℤ)+(-(n:ℤ)) = 0 by ring,zsh_zero,abs_sub_comm] at a
    rw [abs_neg,Nat.abs_cast]; exact a

/-- `X_n^κ`, for all sequences. -/
def Drift (κ : ℤ) (n : ℕ) (x : ℤ → Bool) : Prop := ∀ N ≥ n, (N:ℝ)/n ≤ (κ*D x N : ℤ)

/-- The condition in (A). -/
def Even0 (x : ℤ → Bool) : Prop := liminf (fun N : ℕ => |(D x N:ℝ)|/N) atTop = 0

lemma quot_le (x : ℤ → Bool) (N : ℕ) : |(D x N:ℝ)|/N ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg N)
  have := d_le (wd x 0 N)
  rw [length_wd] at this
  exact_mod_cast this

lemma not_even {x : ℤ → Bool} (h : ¬ Even0 x) : ∃ n : ℕ, 0 < n ∧ (Drift 1 n x ∨ Drift (-1) n x) := by
  have bd : IsBoundedUnder (· ≥ ·) atTop fun N : ℕ => |(D x N:ℝ)|/N :=
    isBoundedUnder_of ⟨0,fun N => by positivity⟩
  have cb : IsCoboundedUnder (· ≥ ·) atTop fun N : ℕ => |(D x N:ℝ)|/N :=
    (isBoundedUnder_of ⟨1,fun N => quot_le x N⟩ :
      IsBoundedUnder (· ≤ ·) atTop fun N : ℕ => |(D x N:ℝ)|/N).isCoboundedUnder_ge
  have l0 : 0 ≤ liminf (fun N : ℕ => |(D x N:ℝ)|/N) atTop :=
    le_liminf_of_le cb (Eventually.of_forall fun N => by positivity)
  have l1 := lt_of_le_of_ne l0 (Ne.symm h)
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt l1
  obtain ⟨M,hM⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hm bd)
  let n := max (m+1) M
  have np : 0 < n := lt_of_lt_of_le m.succ_pos (le_max_left _ _)
  have big : ∀ N ≥ n, (N:ℝ)/n ≤ |(D x N:ℝ)| := fun N hN => by
    have Np : (0:ℝ) < N := by exact_mod_cast lt_of_lt_of_le np hN
    have a := (hM N ((le_max_right _ _).trans hN)).le
    rw [le_div_iff₀ Np] at a
    refine le_trans ?_ a
    rw [div_eq_mul_one_div,mul_comm]
    refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_) Np.le
    exact_mod_cast le_max_left (m+1) M
  have one : ∀ N ≥ n, 1 ≤ |D x N| := fun N hN => by
    have a : (1:ℝ) ≤ (N:ℝ)/n := by
      rw [le_div_iff₀ (by exact_mod_cast np),one_mul]; exact_mod_cast hN
    exact_mod_cast a.trans (big N hN)
  refine ⟨n,np,?_⟩
  rcases le_abs.1 (one n le_rfl) with p | p
  · left
    have pos : ∀ N ≥ n, 1 ≤ D x N := fun N hN => by
      induction N, hN using Nat.le_induction with
      | base => exact p
      | succ N hN ih =>
        have o := one (N+1) (hN.trans N.le_succ)
        rw [le_abs] at o
        rcases D_step x N with e | e <;> omega
    intro N hN
    have a := big N hN
    rw [abs_of_nonneg (by exact_mod_cast (zero_le_one.trans (pos N hN)))] at a
    rwa [one_mul]
  · right
    have neg : ∀ N ≥ n, D x N ≤ -1 := fun N hN => by
      induction N, hN using Nat.le_induction with
      | base => omega
      | succ N hN ih =>
        have o := one (N+1) (hN.trans N.le_succ)
        rw [le_abs] at o
        rcases D_step x N with e | e <;> omega
    intro N hN
    have a := big N hN
    have q : (D x N:ℝ) ≤ 0 := by exact_mod_cast (neg N hN).trans (by norm_num)
    rw [abs_of_nonpos q] at a
    rw [neg_one_mul]; push_cast; exact a

lemma drift_not {x : ℤ → Bool} {κ : ℤ} {n : ℕ} (hκ : κ = 1 ∨ κ = -1) (np : 0 < n)
    (h : Drift κ n x) : ¬ Even0 x := by
  intro e
  have cb : IsCoboundedUnder (· ≥ ·) atTop fun N : ℕ => |(D x N:ℝ)|/N :=
    (isBoundedUnder_of ⟨1,fun N => quot_le x N⟩ :
      IsBoundedUnder (· ≤ ·) atTop fun N : ℕ => |(D x N:ℝ)|/N).isCoboundedUnder_ge
  have a : (1:ℝ)/n ≤ liminf (fun N : ℕ => |(D x N:ℝ)|/N) atTop := by
    refine le_liminf_of_le cb ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    have Np : (0:ℝ) < N := by exact_mod_cast lt_of_lt_of_le np hN
    rw [le_div_iff₀ Np]
    have b := h N hN
    have c : ((κ*D x N : ℤ):ℝ) ≤ |(D x N:ℝ)| := by
      rcases hκ with rfl | rfl
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; push_cast; exact neg_le_abs _
    rw [one_div,inv_mul_eq_div]; exact b.trans c
  unfold Even0 at e
  rw [e] at a
  have : (0:ℝ) < 1/n := by positivity
  linarith

/-- (A): balance along a subsequence is generic. -/
def AltA : Prop := {x : Xs | Even0 x.1} ∈ residual Xs

/-- (B): the word that x shows at a forces a drift of sign κ. -/
def AltB : Prop := ∃ x ∈ Xs, ∃ (a : ℤ) (m n : ℕ) (κ : ℤ), 0 < n ∧ (κ = 1 ∨ κ = -1) ∧
  ∀ y ∈ Xs, wd y a m = wd x a m → Drift κ n y

/-- Topological transitivity of X under the two-sided shift. -/
def Trans : Prop := ∀ U V : Set (ℤ → Bool), IsOpen U → IsOpen V → (U ∩ Xs).Nonempty →
  (V ∩ Xs).Nonempty → ∃ y ∈ U ∩ Xs, ∃ k : ℤ, zsh k y ∈ V

lemma closed_drift (κ : ℤ) (n : ℕ) : IsClosed {x | Drift κ n x} := by
  have : {x | Drift κ n x} = ⋂ N : ℕ, ⋂ _ : N ≥ n,
      {x | (fun w => (N:ℝ)/n ≤ (κ*d w : ℤ)) (wd x 0 N)} := by
    ext x; simp only [Drift,D,mem_iInter,mem_ofPred_eq]
  rw [this]
  exact isClosed_iInter fun N => isClosed_iInter fun _ => 
    (OM.isClosed_wd 0 N fun w => (N:ℝ)/n ≤ (κ*d w : ℤ)).1

lemma a_or_b : AltA ∨ AltB := by
  have : CompactSpace Xs := isCompact_iff_compactSpace.1 DZ.isClosed_Xs.isCompact
  by_cases h : ∃ (κ : ℤ) (n : ℕ), 0 < n ∧ (κ = 1 ∨ κ = -1) ∧
      (interior {x : Xs | Drift κ n x.1}).Nonempty
  · right
    obtain ⟨κ,n,np,hκ,x,hx⟩ := h
    obtain ⟨U,hU,s⟩ := mem_nhds_subtype _ _ _ |>.1 (mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨m,hm⟩ := OM.exists_cylinder hU
    refine ⟨x.1,x.2,-m,2*m,n,κ,np,hκ,fun y hy e => ?_⟩
    have q : (⟨y,hy⟩ : Xs) ∈ {x : Xs | Drift κ n x.1} := s (mem_preimage.2 (hm e))
    exact q
  · left
    push Not at h
    have one : ∀ (κ : ℤ) (n : ℕ), (κ = 1 ∨ κ = -1) →
        {x : Xs | 0 < n → ¬ Drift κ n x.1} ∈ residual Xs := fun κ n hκ => by
      by_cases np : 0 < n
      · have c : IsClosed {x : Xs | Drift κ n x.1} :=
          (closed_drift κ n).preimage continuous_subtype_val
        refine mem_of_superset (residual_of_dense_open c.isOpen_compl
          (interior_eq_empty_iff_dense_compl.1 (h κ n np hκ))) fun x hx _ => hx
      · exact mem_of_superset univ_mem fun x _ q => absurd q np
    have all := (countable_iInter_mem.2 fun n => one 1 n (.inl rfl))
    have all' := (countable_iInter_mem.2 fun n => one (-1) n (.inr rfl))
    refine mem_of_superset (inter_mem all all') fun x hx => ?_
    by_contra e
    obtain ⟨n,np,q | q⟩ := not_even e
    · exact mem_iInter.1 hx.1 n np q
    · exact mem_iInter.1 hx.2 n np q

lemma not_both (a : AltA) (b : AltB) : False := by
  have : CompactSpace Xs := isCompact_iff_compactSpace.1 DZ.isClosed_Xs.isCompact
  obtain ⟨x,hx,p,m,n,κ,np,hκ,h⟩ := b
  have o : IsOpen {y : Xs | wd y.1 p m = wd x p m} :=
    (OM.isClosed_wd p m (· = wd x p m)).isOpen.preimage continuous_subtype_val
  obtain ⟨y,hy,e⟩ := (dense_of_mem_residual a).inter_open_nonempty _ o ⟨⟨x,hx⟩,rfl⟩
  exact drift_not hκ np (h y.1 y.2 hy) e

/-- **Proposition 9**: exactly one of (A) and (B) holds. -/
theorem proposition_nine : Xor AltA AltB :=
  (a_or_b).elim (fun a => .inl ⟨a,not_both a⟩) fun b => .inr ⟨b,fun a => not_both a b⟩

/-- **Proposition 9**: (A) holds if X is transitive. -/
theorem transitive_generic (t : Trans) : AltA := by
  refine a_or_b.resolve_right ?_
  rintro ⟨x,hx,p,m,n,κ,np,hκ,h⟩
  have o := (OM.isClosed_wd p m (· = wd x p m)).isOpen
  obtain ⟨y,⟨hy,yX⟩,k,hk⟩ := t _ _ o (o.preimage OM.continuous_cpl) ⟨x,rfl,hx⟩
    ⟨cpl x,by change wd (cpl (cpl x)) p m = _; rw [OM.cpl_cpl],cpl_mem_Xs hx⟩
  have a := h y yX hy
  have b := h _ (cpl_mem_Xs (zsh_mem_Xs yX k)) hk
  let N := n*(2*k.natAbs+1)
  have hN : N ≥ n := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
  have a' := a N hN
  have b' := b N hN
  have q : (N:ℝ)/n = 2*k.natAbs+1 := by
    have : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
    change ((n*(2*k.natAbs+1) : ℕ):ℝ)/n = _
    push_cast; field_simp
  rw [q] at a' b'
  rw [D_cpl] at b'
  have a2 : 2*(k.natAbs:ℤ)+1 ≤ κ*D y N := (Int.cast_le (R := ℝ)).1 (le_of_eq_of_le
    (by generalize k.natAbs = z; simp) a')
  have b2 : 2*(k.natAbs:ℤ)+1 ≤ κ*(-D (zsh k y) N) := (Int.cast_le (R := ℝ)).1 (le_of_eq_of_le
    (by generalize k.natAbs = z; simp) b')
  have c := D_shift y k N
  rw [abs_le] at c
  have e := Int.natCast_natAbs k
  rcases hκ with rfl | rfl <;> omega

#print axioms proposition_nine
#print axioms transitive_generic
end Kol.Od
