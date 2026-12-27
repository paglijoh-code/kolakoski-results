/-
dekking-zero-one, Lemma 3.1 (ii) and (vi): the density of free steps and the number of phase
strings of first-child paths.
-/
import KolakoskiCore.DZCor

/-!
* `card_le_two_pow`: the tree lemma: strings allowed by an automaton, each with at most `K` forks,
  number at most `2^K`.
* `Phi h n`: the phase strings of first-child paths of length `n` from level `0` of a history.
* `MinLaw.free_density`: Lemma 3.1 (ii), and `q ≤ ½`.
* `MinLaw.card_Phi`: Lemma 3.1 (vi): `2^{f_n} ≤ |Φ_n| ≤ 2^{(q+ε)n}`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-! ### The tree lemma -/

section Tree
variable {σ : Type*} (stp : σ → Bool → σ) (ok : ℕ → σ → Bool → Prop)

/-- The string is allowed from state `s` at time `j`. -/
def Allowed : ℕ → σ → List Bool → Prop
  | _, _, [] => True
  | j, s, b :: v => ok j s b ∧ Allowed (j + 1) (stp s b) v

open Classical in
/-- The number of forks met by the string. -/
noncomputable def forks : ℕ → σ → List Bool → ℕ
  | _, _, [] => 0
  | j, s, b :: v => (if ok j s b ∧ ok j s (!b) then 1 else 0) + forks (j + 1) (stp s b) v

/-- The tree lemma: allowed strings of one length with at most `K` forks number at most `2^K`. -/
lemma card_le_two_pow (n : ℕ) : ∀ (j : ℕ) (s : σ) (K : ℕ) (A : Finset (List Bool)),
    (∀ v ∈ A, v.length = n ∧ Allowed stp ok j s v ∧ forks stp ok j s v ≤ K) → A.card ≤ 2 ^ K := by
  classical
  induction n with
  | zero =>
    intro j s K A hA
    have : A ⊆ {[]} := fun v hv => Finset.mem_singleton.2 (length_eq_zero_iff.1 (hA v hv).1)
    exact (Finset.card_le_card this).trans (by simpa using Nat.one_le_two_pow)
  | succ n ih =>
    intro j s K A hA
    let A' : Bool → Finset (List Bool) := fun b => (A.filter fun v => v.head? = some b).image tail
    have hA' : ∀ b, ∀ v ∈ A' b, b :: v ∈ A := by
      intro b v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      cases u with
      | nil => simp at h2
      | cons a u => simp only [head?_cons, Option.some_inj] at h2; subst h2; exact h1
    have hcard : ∀ b, (A.filter fun v => v.head? = some b).card = (A' b).card := by
      intro b
      refine (Finset.card_image_of_injOn ?_).symm
      intro u hu v hv huv
      have hu := (Finset.mem_filter.1 hu).2
      have hv := (Finset.mem_filter.1 hv).2
      cases u <;> cases v <;> simp_all
    have hsum : A.card ≤ (A' true).card + (A' false).card := by
      rw [← hcard, ← hcard]
      refine (Finset.card_le_card fun v hv => ?_).trans (Finset.card_union_le _ _)
      have h1 := (hA v hv).1
      cases v with
      | nil => simp at h1
      | cons a v => cases a <;> simp [hv]
    by_cases hf : ok j s true ∧ ok j s false
    · rcases K with _ | K
      · have : A = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
          obtain ⟨h1, h2, h3⟩ := hA v hv
          cases v with
          | nil => simp at h1
          | cons a v =>
            rw [forks, ite_eq_left (by cases a <;> simp [hf.1, hf.2])] at h3; omega
        simp [this]
      · have : ∀ b, (A' b).card ≤ 2 ^ K := fun b => ih (j + 1) (stp s b) K _ fun v hv => by
          obtain ⟨h1, h2, h3⟩ := hA _ (hA' b v hv)
          rw [forks, ite_eq_left (by cases b <;> simp [hf.1, hf.2])] at h3
          exact ⟨by simpa using h1, h2.2, by omega⟩
        have a1 := this true; have a2 := this false; rw [pow_succ]; omega
    · have h1 : ∀ b, (A' b).card ≤ 2 ^ K := fun b => ih (j + 1) (stp s b) K _ fun v hv => by
          obtain ⟨h1, h2, h3⟩ := hA _ (hA' b v hv)
          rw [forks] at h3
          exact ⟨by simpa using h1, h2.2, by omega⟩
      have h0 : ∀ b, ¬ ok j s b → (A' b).card = 0 := fun b hb =>
        Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv =>
          hb (hA _ (hA' b v hv)).2.1.1)
      have a1 := h1 true; have a2 := h1 false
      rcases not_and_or.1 hf with h | h
      · have := h0 _ h; omega
      · have := h0 _ h; omega

end Tree

/-! ### Blocks along first-child lifts -/

lemma wd_ext {x y : ℤ → Bool} {a : ℤ} {n : ℕ} (h : ∀ k : ℤ, a ≤ k → k < a + n → x k = y k) :
    wd x a n = wd y a n := by
  rw [wd, wd]; congr 1; funext i; exact h _ (by omega) (by have := i.2; omega)

lemma Bl_iff {M : ℕ} {x y : ℤ → Bool} :
    Bl M x = Bl M y ↔ ∀ k : ℤ, -M ≤ k → k ≤ M → x k = y k := by
  constructor
  · intro h k h1 h2
    have := congrArg (fun w : List Bool => w[(k + M).toNat]?) h
    simp only [Bl] at this
    rw [getElem?_wd _ _ (by omega), getElem?_wd _ _ (by omega), Option.some_inj] at this
    rwa [show -(M : ℤ) + (k + M).toNat = k by omega] at this
  · intro h; exact wd_ext fun k h1 h2 => h k h1 (by push_cast at h2; omega)

/-- Equal blocks have equal, or complementary, expanded blocks. -/
lemma Bl_lift {M : ℕ} {z z' y y' : ℤ → Bool} {b b' : Bool} (h : Bl M z = Bl M z')
    (hy : y ∈ Q b) (hy' : y' ∈ Q b') (e : Dz y = z) (e' : Dz y' = z') :
    Bl M y = if b = b' then Bl M y' else cw (Bl M y') := by
  have hN := noTri_of_mem_Xs hy.1
  have key := (twin hN hy.2.1 (noTri_of_mem_Xs hy'.1) hy'.2.1 (M := M) (e := 0)
    (fun k h1 h2 => by rw [e, e']; exact Bl_iff.1 h k h1 h2) le_rfl
    (by have := rs_lt_succ hN hy.2.1 0; rwa [rs_zero] at this)).2
  simp only [zero_add, hy.2.2, hy'.2.2] at key
  split_ifs with hb
  · subst hb; exact Bl_iff.2 fun k h1 h2 => by rw [key k h1 h2]; simp
  · rw [show cw (Bl M y') = Bl M (cpl y') from (wd_cpl' _ _ _).symm]
    refine Bl_iff.2 fun k h1 h2 => ?_
    rw [key k h1 h2, cpl]
    cases b <;> cases b' <;> simp_all

open Classical in
/-- The block of the lift with colour bit `b`, as a function of the block. -/
noncomputable def stp (M : ℕ) (s : List Bool) (b : Bool) : List Bool :=
  if H : ∃ z ∈ Xs, Bl M z = s then Bl M (lf b H.choose) else []

lemma stp_eq {M : ℕ} {z y : ℤ → Bool} {b : Bool} (hy : y ∈ Q b) (e : Dz y = z) :
    stp M (Bl M z) b = Bl M y := by
  have hz : z ∈ Xs := e ▸ Dz_mem_Xs hy.1 hy.2.1
  have H : ∃ z' ∈ Xs, Bl M z' = Bl M z := ⟨z, hz, rfl⟩
  rw [stp, dite_eq_left H]
  have := Bl_lift H.choose_spec.2 (lf_mem H.choose_spec.1 b) hy (Dz_lf H.choose_spec.1 b) e
  rwa [ite_eq_left rfl] at this

lemma stp_not {M : ℕ} {z y : ℤ → Bool} {b : Bool} (hy : y ∈ Q b) (e : Dz y = z) :
    stp M (Bl M z) (!b) = cw (Bl M y) := by
  have hz : z ∈ Xs := e ▸ Dz_mem_Xs hy.1 hy.2.1
  rw [stp_eq (lf_mem hz (!b)) (Dz_lf hz _)]
  have := Bl_lift (M := M) rfl (lf_mem hz (!b)) hy (Dz_lf hz _) e
  rwa [ite_eq_right (by cases b <;> simp)] at this

/-! ### Phase strings -/

/-- A first-child path of length `n` in a history, with its colour bits. -/
structure IsFC (h : Hi B) (n : ℕ) (z : ℕ → ℤ → Bool) (w : ℕ → Bool) : Prop where
  mem : ∀ j ≤ n, z j ∈ (h.1 j).1
  lift : ∀ j < n, z (j + 1) ∈ Q (w j)
  der : ∀ j < n, Dz (z (j + 1)) = z j

lemma IsFC.path {h : Hi B} {n : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (H : IsFC h n z w) :
    IsPath h n z := ⟨H.mem, fun j hj => by rw [DD_of_mem_Q (H.lift j hj), H.der j hj]⟩

/-- `Φ_n`: the phase strings of first-child paths of length `n` from level `0`. -/
def Phi (h : Hi B) (n : ℕ) : Set (List Bool) :=
  {v | ∃ z w, IsFC h n z w ∧ v = (List.range' 0 n).map w}

lemma length_of_mem_Phi {h : Hi B} {n : ℕ} {v : List Bool} (hv : v ∈ Phi h n) : v.length = n := by
  obtain ⟨z, w, -, rfl⟩ := hv; simp

lemma finite_Phi (h : Hi B) (n : ℕ) : (Phi h n).Finite :=
  (List.finite_length_eq Bool n).subset fun _ hv => length_of_mem_Phi hv

/-- What is allowed at level `j`: the block occurs in level `j + 1`. -/
def okk (h : Hi B) (M : ℕ) (j : ℕ) (s : List Bool) (b : Bool) : Prop :=
  stp M s b ∈ Lg (h.1 (j + 1)).1

open Classical in
lemma allowed_path {h : Hi B} {M n : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (H : IsFC h n z w)
    (m : ℕ) : ∀ i, i + m ≤ n →
      Allowed (stp M) (okk h M) i (Bl M (z i)) ((List.range' i m).map w) ∧
      forks (stp M) (okk h M) i (Bl M (z i)) ((List.range' i m).map w) ≤
        ∑ j ∈ Finset.Ico i (i + m), ((if Sym (h.1 (j + 1)).1 then 1 else 0) +
          if Viol h z M j then 1 else 0) := by
  induction m with
  | zero => intro i _; exact ⟨trivial, by simp [forks]⟩
  | succ m ih =>
    intro i hi
    have hl := H.lift i (by omega)
    have hd := H.der i (by omega)
    have h1 : stp M (Bl M (z i)) (w i) = Bl M (z (i + 1)) := stp_eq hl hd
    have h2 := stp_not (M := M) hl hd
    obtain ⟨a1, a2⟩ := ih (i + 1) (by omega)
    have h3 : Bl M (z (i + 1)) ∈ Lg (h.1 (i + 1)).1 := wd_mem_Lg (H.mem _ (by omega)) _ _
    rw [List.range'_succ, List.map_cons]
    refine ⟨⟨by rw [okk, h1]; exact h3, by rw [h1]; exact a1⟩, ?_⟩
    rw [forks, h1, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    refine Nat.add_le_add ?_ (by rwa [show i + (m + 1) = i + 1 + m by omega])
    by_cases hs : Sym (h.1 (i + 1)).1
    · rw [ite_eq_left hs]; split_ifs <;> omega
    · by_cases hf : okk h M i (Bl M (z i)) (w i) ∧ okk h M i (Bl M (z i)) (!w i)
      · have : Viol h z M i := ⟨hs, by have := hf.2; rwa [okk, h2] at this⟩
        rw [ite_eq_left this]; split_ifs; omega
      · rw [ite_eq_right hf]; exact Nat.zero_le _

open Classical in
/-- `f_n`: the number of free steps among the first `n`. -/
noncomputable def fr (h : Hi B) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => Sym (h.1 (j + 1)).1).card

/-- The free density. -/
noncomputable def qf (μ : Measure (Hi B)) : ℝ := μ.real {h | Sym (ev 0 h).1}

lemma GoodS.fr {μ : Measure (Hi B)} [IsProbabilityMeasure μ] {H : ℕ → Hi B} (hh : GoodS μ H) :
    Tendsto (fun n : ℕ => (fr (H n) n : ℝ) / n) atTop (𝓝 (qf μ)) := by
  classical
  have h1 := hh.2.const_sub 1
  have e : 1 - μ.real {h | ¬ Sym (ev 0 h).1} = qf μ := by
    have := probReal_compl_eq_one_sub (μ := μ) (s := {h : Hi B | Sym (ev 0 h).1})
      (measurable_ev 0 measurableSet_sym)
    rw [show {h : Hi B | ¬ Sym (ev 0 h).1} = {h : Hi B | Sym (ev 0 h).1}ᶜ from rfl, this, qf]; ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn : (n : ℝ) ≠ 0 := by positivity
  have h2 : (DZ.fr (H n) n : ℝ) + ∑ j ∈ Finset.range n, (if ¬ Sym ((H n).1 (j + 1)).1 then (1 : ℝ) else 0)
      = n := by
    rw [DZ.fr, Finset.card_filter]; push_cast
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      fun j _ => by split_ifs <;> simp_all]
    simp
  field_simp
  linarith

lemma Good.fr {μ : Measure (Hi B)} [IsProbabilityMeasure μ] {h : Hi B} (hh : Good μ h) :
    Tendsto (fun n : ℕ => (fr h n : ℝ) / n) atTop (𝓝 (qf μ)) := GoodS.fr hh

lemma fr_le {h : Hi B} (hf : ∀ i, ¬ (Sym (h.1 (i + 1)).1 ∧ Sym (h.1 (i + 2)).1)) (n : ℕ) :
    2 * fr h n ≤ n + 1 := by
  classical
  have e : ∀ n, fr h (n + 1) = fr h n + if Sym (h.1 (n + 1)).1 then 1 else 0 := fun n => by
    simp only [fr, Finset.card_filter, Finset.sum_range_succ]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [fr]
    | 1 => rw [e]; simp only [fr]; split_ifs <;> simp
    | n + 2 =>
      have := ih n (by omega)
      rw [e, e]
      have := hf n
      split_ifs <;> first | omega | tauto

/-- **Lemma 3.1 (ii)**: the free steps have density `q ≤ ½`. -/
theorem MinLaw.free_density {μ : Measure (Hi B)} (hμ : MinLaw μ)
    (hR : ∀ᵐ h ∂μ, ∀ i, FinRank (h.1 i).1) :
    qf μ ≤ 1 / 2 ∧ ∀ᵐ h ∂μ, Tendsto (fun n : ℕ => (fr h n : ℝ) / n) atTop (𝓝 (qf μ)) := by
  have := hμ.prob
  refine ⟨?_, hμ.ae_good.mono fun h hh => hh.fr⟩
  obtain ⟨h, hg, hf⟩ := (hμ.ae_good.and (hμ.ae_no_two_free hR)).exists
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + (1 / 2) / n) atTop (𝓝 (1 / 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at h1
  refine le_of_tendsto_of_tendsto hg.fr h1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 2 * (fr h n : ℝ) ≤ n + 1 := by exact_mod_cast fr_le hf n
  rw [← sub_nonneg]; field_simp; linarith

/-- Taking both children at free steps gives `2^{f_n}` phase strings. -/
lemma two_pow_le (h : Hi B) (n : ℕ) : 2 ^ fr h n ≤ (Phi h n).ncard := by
  classical
  induction n with
  | zero =>
    have : Phi h 0 = {[]} := by
      ext v; constructor
      · rintro ⟨_, _, -, rfl⟩; simp
      · rintro rfl
        obtain ⟨z, hz⟩ := (h.1 0).2.ne
        exact ⟨fun _ => z, fun _ => true, ⟨fun j hj => by
          obtain rfl : j = 0 := by omega
          exact hz, by simp, by simp⟩, by simp⟩
    simp [this, fr]
  | succ n ih =>
    have e : fr h (n + 1) = fr h n + if Sym (h.1 (n + 1)).1 then 1 else 0 := by
      simp only [fr, Finset.card_filter, Finset.sum_range_succ]
    -- extensions
    have ext : ∀ v ∈ Phi h n, ∃ c, v ++ [c] ∈ Phi h (n + 1) ∧
        (Sym (h.1 (n + 1)).1 → v ++ [!c] ∈ Phi h (n + 1)) := by
      rintro _ ⟨z, w, H, rfl⟩
      have hz : z n ∈ (T (h.1 (n + 1))).1 := by rw [h.2]; exact H.mem n le_rfl
      have hzX : z n ∈ Xs := B.sub ((h.1 n).2.sub (H.mem n le_rfl))
      have key : ∀ c, lf c (z n) ∈ (h.1 (n + 1)).1 →
          (List.range' 0 n).map w ++ [c] ∈ Phi h (n + 1) := by
        intro c hc
        refine ⟨Function.update z (n + 1) (lf c (z n)), Function.update w n c, ⟨fun j hj => ?_,
          fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
          · rw [Function.update_of_ne (by omega)]; exact H.mem j (by omega)
          · rw [Function.update_self]; exact hc
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact H.lift j hj
          · rw [Function.update_self, Function.update_self]; exact lf_mem hzX c
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact H.der j hj
          · rw [Function.update_self, Function.update_of_ne (by omega)]; exact Dz_lf hzX c
        · rw [List.range'_concat, List.map_append]
          congr 1
          · refine List.map_congr_left fun j hj => ?_
            rw [Function.update_of_ne]; simp at hj; omega
          · simp
      obtain ⟨c, hc⟩ := lift_or _ hz
      exact ⟨c, key c hc, fun hs => key _ (lift_both hs hz _)⟩
    choose! c hc1 hc2 using ext
    have hfin := finite_Phi h (n + 1)
    have i1 : Set.InjOn (fun v => v ++ [c v]) (Phi h n) := fun u _ v _ huv =>
      (append_inj' huv rfl).1
    have i2 : Set.InjOn (fun v => v ++ [!c v]) (Phi h n) := fun u _ v _ huv =>
      (append_inj' huv rfl).1
    rw [e]
    split_ifs with hs
    · have hd : Disjoint ((fun v => v ++ [c v]) '' Phi h n) ((fun v => v ++ [!c v]) '' Phi h n) := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, _, rfl⟩ ⟨v, _, huv⟩
        obtain ⟨rfl, h2⟩ := append_inj' huv rfl
        simp at h2
      have := Set.ncard_le_ncard (s := (fun v => v ++ [c v]) '' Phi h n ∪
        (fun v => v ++ [!c v]) '' Phi h n) (union_subset (by rintro _ ⟨v, hv, rfl⟩; exact hc1 v hv)
          (by rintro _ ⟨v, hv, rfl⟩; exact hc2 v hv hs)) hfin
      rw [Set.ncard_union_eq hd ((finite_Phi h n).image _) ((finite_Phi h n).image _),
        i1.ncard_image, i2.ncard_image] at this
      rw [pow_succ]; omega
    · have := Set.ncard_le_ncard (s := (fun v => v ++ [c v]) '' Phi h n)
        (by rintro _ ⟨v, hv, rfl⟩; exact hc1 v hv) hfin
      rw [i1.ncard_image] at this
      rw [add_zero]; omega

/-- The upper bound in Lemma 3.1 (vi), along a generic sequence of histories. -/
lemma MinLaw.Phi_leS {μ : Measure (Hi B)} (hμ : MinLaw μ) {G : ℕ → Hi B} (hh : GoodS μ G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ((Phi (G n) n).ncard : ℝ) ≤ 2 ^ ((qf μ + ε) * n) := by
  classical
  have := hμ.prob
  obtain ⟨M, n₁, H⟩ := hμ.local_forcingS hh (ε := ε / 4) (by positivity)
  obtain ⟨n₂, h2⟩ := eventually_atTop.1
    (hh.fr.eventually_le_const (show qf μ < qf μ + ε / 4 by linarith))
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt ((2 * M + 1 : ℝ) / (ε / 4))
  refine ⟨n₁ + n₂ + n₃ + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let K : ℕ := fr (G n) n + ⌊ε / 4 * n⌋₊
  -- strings with a given block at the root
  let S : List Bool → Finset (List Bool) := fun s => (finite_Phi (G n) n).toFinset.filter fun v =>
    ∃ z w, IsFC (G n) n z w ∧ v = (List.range' 0 n).map w ∧ Bl M (z 0) = s
  have hS : ∀ s, (S s).card ≤ 2 ^ K := by
    intro s
    refine card_le_two_pow (stp M) (okk (G n) M) n 0 s K _ fun v hv => ?_
    obtain ⟨hv, z, w, hz, rfl, rfl⟩ := Finset.mem_filter.1 hv
    obtain ⟨a1, a2⟩ := allowed_path (M := M) hz n 0 (by omega)
    refine ⟨by simp, a1, a2.trans ?_⟩
    rw [Finset.sum_add_distrib, zero_add, ← Finset.range_eq_Ico, ← Finset.card_filter,
      ← Finset.card_filter]
    exact Nat.add_le_add_left (Nat.le_floor (H n (by omega) z hz.path)) _
  let R : Finset (List Bool) := (List.finite_length_eq Bool (2 * M + 1)).toFinset
  have hR : R.card = 2 ^ (2 * M + 1) := by
    have : R = Finset.univ.image fun f : Fin (2 * M + 1) → Bool => List.ofFn f := by
      ext v
      simp only [R, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · intro hv; exact ⟨fun i => v[i]'(by omega), by
          exact List.ext_getElem (by rw [length_ofFn, hv]) fun i h1 h2 => by rw [List.getElem_ofFn]; rfl⟩
      · rintro ⟨f, rfl⟩; simp
    rw [this, Finset.card_image_of_injective _ List.ofFn_injective]; simp
  have h3 : (Phi (G n) n).ncard ≤ 2 ^ (2 * M + 1) * 2 ^ K := by
    rw [Set.ncard_eq_toFinset_card _ (finite_Phi (G n) n), ← hR]
    refine (Finset.card_le_card (t := R.biUnion S) fun v hv => ?_).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun s _ => hS s)
    obtain ⟨z, w, hz, e⟩ := (finite_Phi (G n) n).mem_toFinset.1 hv
    exact Finset.mem_biUnion.2 ⟨Bl M (z 0), by simp [R, Bl, length_wd],
      Finset.mem_filter.2 ⟨hv, z, w, hz, e, rfl⟩⟩
  rw [← pow_add] at h3
  have h4 : ((Phi (G n) n).ncard : ℝ) ≤ 2 ^ ((2 * M + 1 + K : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast h3
  refine h4.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have h5 := h2 n (by omega)
  rw [div_le_iff₀ hn0] at h5
  have h6 : (⌊ε / 4 * n⌋₊ : ℝ) ≤ ε / 4 * n := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ (by positivity)] at hn₃
  have h7 : (n₃ : ℝ) ≤ n := by exact_mod_cast (show n₃ ≤ n by omega)
  push_cast [K]
  nlinarith

/-- The upper bound in Lemma 3.1 (vi), for one good history. -/
lemma MinLaw.Phi_le {μ : Measure (Hi B)} (hμ : MinLaw μ) {h : Hi B} (hh : Good μ h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ((Phi h n).ncard : ℝ) ≤ 2 ^ ((qf μ + ε) * n) := hμ.Phi_leS hh hε

/-- **Lemma 3.1 (vi)**, counting: `2^{f_n} ≤ |Φ_n| ≤ 2^{qn + o(n)}`. -/
theorem MinLaw.card_Phi {μ : Measure (Hi B)} (hμ : MinLaw μ) :
    ∀ᵐ h ∂μ, (∀ n, 2 ^ fr h n ≤ (Phi h n).ncard) ∧
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ((Phi h n).ncard : ℝ) ≤ 2 ^ ((qf μ + ε) * n) :=
  hμ.ae_good.mono fun h hh => ⟨two_pow_le h, fun _ hε => hμ.Phi_le hh hε⟩

end DZ
end Kol
