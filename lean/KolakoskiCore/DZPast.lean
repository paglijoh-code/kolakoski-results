import KolakoskiCore.DZGrow
import KolakoskiCore.DZCount
import KolakoskiCore.SmoothHullPeriodic
import KolakoskiCore.DZRow

/-!
# dekking-zero-one §9.3: branching pasts (Lemma 9.3)

* `BrP Y x`: the past of `x ∈ Y` is branching. `exists_brP`: every nonempty subshift of `X` has one.
* `Dist A l`: the pasts of `A` are distinguished by their suffixes of length `l`.
* `pc Y s`: the complexity `p_Y(s)`. `pc_ge`: `p_Y(l + m) ≥ m|A|` for distinguished branching `A`.
* `lift_step`: the lifts of distinguished branching pasts, at distance `(1+r)l + C`.
-/

namespace Kol
namespace DZ
open List TT TZ OM Set FG Filter Topology

variable {Y Y' : Set (ℤ → Bool)} {x y : ℤ → Bool}

/-- The past of `x ∈ Y` is branching. -/
def BrP (Y : Set (ℤ → Bool)) (x : ℤ → Bool) : Prop :=
  x ∈ Y ∧ ∃ y ∈ Y, (∀ k < 0, y k = x k) ∧ y 0 ≠ x 0

/-- **Lemma 9.3(a)**: every nonempty closed invariant `Y ⊆ X` has a branching past. -/
theorem exists_brP (hne : Y.Nonempty) (hc : IsClosed Y) (hi : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y)
    (hX : Y ⊆ Xs) : ∃ x, BrP Y x := by
  by_contra hno
  have hno' : ∀ x ∈ Y, ∀ y ∈ Y, (∀ k < 0, y k = x k) → y 0 = x 0 := fun x hx y hy h => by
    by_contra h0; exact hno ⟨x, hx, y, hy, h, h0⟩
  -- a window determines the next letter
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ x ∈ Y, ∀ y ∈ Y, (∀ k : ℤ, -L ≤ k → k < 0 → y k = x k) →
      y 0 = x 0 := by
    by_contra hcon
    push Not at hcon
    let G : ℕ → Set ((ℤ → Bool) × (ℤ → Bool)) := fun L =>
      (Y ×ˢ Y) ∩ ({q | ∀ k : ℤ, -L ≤ k → k < 0 → q.2 k = q.1 k} ∩ {q | q.2 0 ≠ q.1 0})
    have hG : ∀ L, IsClosed (G L) := fun L => by
      refine (hc.prod hc).inter (IsClosed.inter ?_ ?_)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_eq ((continuous_apply k).comp continuous_snd)
            ((continuous_apply k).comp continuous_fst)
      · have : IsClopen {q : (ℤ → Bool) × (ℤ → Bool) | q.2 0 = q.1 0} := by
          have h2 : Continuous fun q : (ℤ → Bool) × (ℤ → Bool) => (q.2 0, q.1 0) :=
            ((continuous_apply (0 : ℤ)).comp continuous_snd).prodMk
              ((continuous_apply (0 : ℤ)).comp continuous_fst)
          exact (isClopen_discrete {t : Bool × Bool | t.1 = t.2}).preimage h2
        exact this.compl.isClosed
    obtain ⟨⟨a, b⟩, hab⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed G
      (fun L => by
        rintro q ⟨h1, h2, h3⟩
        exact ⟨h1, fun k hk hk0 => h2 k (by push_cast; omega) hk0, h3⟩)
      (fun L => by
        obtain ⟨x, hx, y, hy, h1, h2⟩ := hcon L
        exact ⟨(x, y), ⟨hx, hy⟩, h1, h2⟩)
      (hG 0).isCompact hG
    rw [mem_iInter] at hab
    refine (hab 0).2.2 (hno' a (hab 0).1.1 b (hab 0).1.2 fun k hk => ?_)
    exact (hab k.natAbs).2.1 k (by omega) hk
  -- two equal windows on the right half
  obtain ⟨x, hx⟩ := hne
  have hsh : ∀ (m : ℤ), zsh m x ∈ Y := fun m => (inv_all hi m x).2 hx
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => fun t : Fin L => x ((n : ℤ) - L + t))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (by omega)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  set q := p + 1 with hq
  have hper : ∀ n : ℕ, x (i + n + q) = x (i + n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have := hL (zsh (i + n) x) (hsh _) (zsh (i + n + q) x) (hsh _) fun k hk hk0 => ?_
      · simpa [zsh] using this
      · change x (k + (i + n + q)) = x (k + (i + n))
        by_cases h1 : 0 ≤ k + n
        · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h1
          have := ih m (by omega)
          rw [show k + (i + n + q : ℤ) = i + m + q by omega, this]; congr 1; omega
        · have h2 := congrFun he ⟨(k + n + L).toNat, by omega⟩
          simp only at h2
          rw [show k + (i + n + q : ℤ) = ((i + p + 1 : ℕ) : ℤ) - L + ((k + n + L).toNat : ℕ) by
            push_cast; omega, ← h2]
          congr 1; omega
  -- a periodic point
  let F : ℕ → Set (ℤ → Bool) := fun m => Y ∩ {z | ∀ k : ℤ, -m ≤ k → z (k + q) = z k}
  have hF : ∀ m, IsClosed (F m) := fun m => by
    refine hc.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) (continuous_apply _)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun m => by
      rintro z ⟨h1, h2⟩
      exact ⟨h1, fun k hk => h2 k (by push_cast; omega)⟩)
    (fun m => by
      refine ⟨zsh (i + m) x, hsh _, fun k hk => ?_⟩
      change x (k + q + (i + m)) = x (k + (i + m))
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + m by omega)
      have := hper n
      rw [show k + q + (i + m : ℤ) = i + n + q by omega, this]; congr 1; omega)
    (hF 0).isCompact hF
  rw [mem_iInter] at hz
  refine SH.no_periodic q z (hX (hz 0).1) (by omega) (funext fun k => ?_)
  exact (hz k.natAbs).2 k (by omega)

/-! ### Complexity -/

/-- Words of length `s`. -/
def Lw (Y : Set (ℤ → Bool)) (s : ℕ) : Set (List Bool) := {w | w ∈ Lg Y ∧ w.length = s}

/-- The complexity `p_Y(s)`. -/
noncomputable def pc (Y : Set (ℤ → Bool)) (s : ℕ) : ℕ := (Lw Y s).ncard

lemma finite_Lw (Y : Set (ℤ → Bool)) (s : ℕ) : (Lw Y s).Finite :=
  (List.finite_length_eq Bool s).subset fun _ h => h.2

lemma pc_mono_set (h : Y ⊆ Y') (s : ℕ) : pc Y s ≤ pc Y' s :=
  ncard_le_ncard (fun _ ⟨⟨x, hx, hw⟩, hs⟩ => ⟨⟨x, h hx, hw⟩, hs⟩) (finite_Lw _ _)

/-- The pasts of `A` are distinguished by suffixes of length `l`. -/
def Dist (A : Set (ℤ → Bool)) (l : ℕ) : Prop := InjOn (fun x => wd x (-l) l) A

lemma Dist.mono {A : Set (ℤ → Bool)} {l l' : ℕ} (h : Dist A l) (hl : l ≤ l') : Dist A l' := by
  intro x hx y hy he
  refine h hx hy ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  simp only [wd_add] at he
  have := (append_inj he (by simp)).2
  simpa using this

lemma pc_succ {A : Set (ℤ → Bool)} (hA : ∀ x ∈ A, BrP Y x) {l : ℕ} (hd : Dist A l) :
    pc Y l + A.ncard ≤ pc Y (l + 1) := by
  let R : Bool → Set (List Bool) := fun c => {w | w ++ [c] ∈ Lw Y (l + 1)}
  have hinj : ∀ c, Function.Injective fun w : List Bool => w ++ [c] := fun c a b h =>
    append_cancel_right h
  have hfin : ∀ c, (R c).Finite := fun c =>
    (finite_Lw Y (l + 1)).preimage (hinj c).injOn
  have e1 : Lw Y l = R true ∪ R false := by
    ext w; constructor
    · rintro ⟨⟨x, hx, a, ha⟩, hl⟩
      have h1 : w ++ [x (a + l)] ∈ Lw Y (l + 1) := by
        refine ⟨⟨x, hx, a, ?_⟩, by simp [hl]⟩
        rw [length_append, length_singleton, wd_succ, ha, hl]
      cases h : x (a + l) <;> rw [h] at h1
      · exact .inr h1
      · exact .inl h1
    · rintro (h | h) <;>
      · exact ⟨by
          obtain ⟨⟨x, hx, a, ha⟩, -⟩ := h
          rw [length_append, length_singleton, wd_succ] at ha
          exact ⟨x, hx, a, (append_inj ha (by simp)).1⟩, by simpa using h.2⟩
  have e2 : Lw Y (l + 1) = (fun w => w ++ [true]) '' R true ∪ (fun w => w ++ [false]) '' R false := by
    ext w; constructor
    · intro hw
      have hne : w ≠ [] := by rintro rfl; simpa using hw.2
      have h1 := dropLast_append_getLast hne
      cases h : w.getLast hne <;> rw [h] at h1
      · exact .inr ⟨_, show _ ∈ Lw _ _ by rwa [h1], h1⟩
      · exact .inl ⟨_, show _ ∈ Lw _ _ by rwa [h1], h1⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> exact hv
  have e3 : (Lw Y (l + 1)).ncard = (R true).ncard + (R false).ncard := by
    rw [e2, ncard_union_eq _ ((hfin _).image _) ((hfin _).image _),
      ncard_image_of_injective _ (hinj _), ncard_image_of_injective _ (hinj _)]
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    simpa using (append_inj' h rfl).2
  have e4 : (fun x => wd x (-l) l) '' A ⊆ R true ∩ R false := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxY, y, hy, h1, h2⟩ := hA x hx
    have hw : wd y (-l) l = wd x (-l) l := wd_ext fun k _ hk => h1 k (by omega)
    have h3 : ∀ z ∈ Y, wd z (-l) l = wd x (-l) l → wd x (-l) l ++ [z 0] ∈ Lw Y (l + 1) := by
      intro z hz he
      refine ⟨⟨z, hz, -l, ?_⟩, by simp⟩
      rw [length_append, length_singleton, length_wd, wd_succ, he]; simp
    have h4 := h3 x hxY rfl
    have h5 := h3 y hy hw
    cases ex : x 0 <;> cases ey : y 0 <;> simp [ex, ey] at h2 <;> rw [ex] at h4 <;> rw [ey] at h5
    · exact ⟨h5, h4⟩
    · exact ⟨h4, h5⟩
  have h5 := ncard_le_ncard e4 ((hfin _).inter_of_left _)
  rw [InjOn.ncard_image hd] at h5
  have h6 := ncard_union_add_ncard_inter (R true) (R false) (hfin _) (hfin _)
  unfold pc
  rw [e3, e1]; omega

lemma pc_ge {A : Set (ℤ → Bool)} (hA : ∀ x ∈ A, BrP Y x) {l : ℕ} (hd : Dist A l) (m : ℕ) :
    m * A.ncard ≤ pc Y (l + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := pc_succ hA (hd.mono (Nat.le_add_right l m))
    rw [← add_assoc, add_mul, one_mul]; omega

lemma pc_mono_right {l l' : ℕ} (h : l ≤ l') : pc Y l ≤ pc Y l' := by
  induction h with
  | refl => rfl
  | step _ ih =>
    refine ih.trans ?_
    simpa using pc_succ (A := ∅) (by simp) (injOn_empty _)

/-! ### Lifting pasts -/

/-- The runs before `0` are read from the letters before `0`. -/
lemma past_eq {x x' : ℤ → Bool} {e e' : Bool} (hx : x ∈ Q e) (hx' : x' ∈ Q e') {l : ℕ} {L : ℤ}
    (hL : L ≤ rs x (-l) - 2) (h : ∀ k, L ≤ k → k ≤ 0 → x k = x' k) :
    ∀ j ≤ l, rs x (-j) = rs x' (-j) ∧ ∀ i : ℤ, -j ≤ i → i < 0 → Dz x i = Dz x' i := by
  have hN := noTri_of_mem_Xs hx.1
  have hN' := noTri_of_mem_Xs hx'.1
  intro j
  induction j with
  | zero => exact fun _ => ⟨by simp, fun i h1 h2 => by simp at h1; omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have r1 := rs_succ_eq hN hx.2.1 (-(j + 1 : ℕ))
    have r2 := rs_succ_eq hN' hx'.2.1 (-(j + 1 : ℕ))
    rw [show -((j + 1 : ℕ) : ℤ) + 1 = -j by push_cast; ring] at r1 r2
    have hm := (strictMono_rs hN hx.2.1).monotone (show -(l : ℤ) ≤ -((j + 1 : ℕ) : ℤ) by omega)
    have hm0 := (strictMono_rs hN hx.2.1).monotone (show -(j : ℤ) ≤ 0 by omega)
    rw [rs_zero] at hm0
    have s1 := isRS_rs hN hx.2.1 (-((j + 1 : ℕ) : ℤ))
    have s2 := isRS_rs hN' hx'.2.1 (-((j + 1 : ℕ) : ℤ))
    have key : Dz x (-((j + 1 : ℕ) : ℤ)) = Dz x' (-((j + 1 : ℕ) : ℤ)) := by
      unfold Dz at r1 r2 ⊢
      set a := rs x (-((j + 1 : ℕ) : ℤ))
      set a' := rs x' (-((j + 1 : ℕ) : ℤ))
      by_contra hne
      by_cases c1 : x a = x (a + 1) <;> by_cases c2 : x' a' = x' (a' + 1) <;>
        simp only [c1, c2, decide_true, decide_false, val, ite_true, not_true_eq_false,
          Bool.false_eq_true, ite_false] at hne r1 r2
      · -- `a' = a + 1`
        have e : a' = a + 1 := by push_cast at r1 r2; omega
        apply s2
        rw [e, add_sub_cancel_right, ← h a (by omega) (by push_cast at r1; omega),
          ← h (a + 1) (by omega) (by push_cast at r1; omega)]
        exact c1
      · have e : a = a' + 1 := by push_cast at r1 r2; omega
        apply s1
        rw [e, add_sub_cancel_right, h a' (by omega) (by push_cast at r1; omega),
          h (a' + 1) (by omega) (by push_cast at r1; omega)]
        exact c2
    refine ⟨by rw [key] at r1; omega, fun i h3 h4 => ?_⟩
    by_cases h5 : i = -((j + 1 : ℕ) : ℤ)
    · rw [h5]; exact key
    · exact h2 i (by push_cast at h3 h5; omega) h4

/-- The run starts before `0` measure the expansion of the past. -/
lemma rs_neg {x : ℤ → Bool} {e : Bool} (hx : x ∈ Q e) (l : ℕ) :
    ∃ b, rs x (-l) = -((E b (wd (Dz x) (-l) l)).length : ℤ) := by
  have hN := noTri_of_mem_Xs hx.1
  have h0 := hx.2.1
  set y := zsh (rs x (-l)) x
  have hy0 : IsRS y 0 := isRS_zsh.2 (by simpa using isRS_rs hN h0 (-l))
  refine ⟨y 0, ?_⟩
  have h1 := wd_rs (hN.zsh (rs x (-l))) hy0 l
  have h2 := rs_shift hN h0 (-l) l
  rw [neg_add_cancel, rs_zero, zero_sub] at h2
  have h3 := congrArg length h1
  rw [length_wd, h2, Dz_shift hN h0, wd_zsh, zero_add] at h3
  have h4 := (strictMono_rs hN h0).monotone (show -(l : ℤ) ≤ 0 by omega)
  rw [rs_zero] at h4
  rw [← h3]; omega

/-- The lift of a past `x` with next colour `e`: the shift by one of the lift `E_e x`. -/
noncomputable def lp (q : (ℤ → Bool) × Bool) : ℤ → Bool := zsh 1 (lf q.2 q.1)

/-- **Lemma 9.3(b)**, distinguishing: `(P, γ) ↦ P^γ` is injective, at distance `(1+r)l + C + 3`. -/
lemma lp_dist {r : ℝ} {C : ℝ}
    (hC : ∀ v, DB.Smooth v → ∀ b, ((E b v).length : ℝ) ≤ (1 + r) * v.length + C)
    {A : Set (ℤ → Bool)} (hA : A ⊆ Xs) {l : ℕ} (hd : Dist A l) {L : ℕ}
    (hL : (1 + r) * l + C + 3 ≤ L) : InjOn lp (A ×ˢ univ) ∧ Dist (lp '' (A ×ˢ univ)) L := by
  have key : ∀ q ∈ A ×ˢ (univ : Set Bool), ∀ q' ∈ A ×ˢ (univ : Set Bool),
      wd (lp q) (-L) L = wd (lp q') (-L) L → q = q' := by
    rintro ⟨x, e⟩ ⟨hx, -⟩ ⟨x', e'⟩ ⟨hx', -⟩ he
    simp only at hx hx'
    have hQ := lf_mem (hA hx) e
    have hQ' := lf_mem (hA hx') e'
    have hag : ∀ k : ℤ, -L + 1 ≤ k → k ≤ 0 → lf e x k = lf e' x' k := fun k h1 h2 => by
      have := congrArg (fun w => w[(k - 1 + L).toNat]?) he
      simp only [lp, wd, List.getElem?_ofFn] at this
      rw [dite_eq_left (by omega), dite_eq_left (by omega), Option.some.injEq] at this
      simp only [zsh] at this
      convert this using 2 <;> omega
    have hLL : (3 : ℝ) ≤ L := by
      have := hC _ (by simpa using mem_Lg_Xs.1 (wd_mem_Lg (hA hx) (-l) l)) true
      rw [length_wd] at this
      have h0 : (0 : ℝ) ≤ (E true (wd x (-l) l)).length := by positivity
      linarith
    have hLL' : 3 ≤ L := by exact_mod_cast hLL
    have h0 := hag 0 (by omega) le_rfl
    rw [hQ.2.2, hQ'.2.2] at h0
    subst h0
    obtain ⟨b, hb⟩ := rs_neg hQ l
    rw [Dz_lf (hA hx)] at hb
    have h1 := hC _ (mem_Lg_Xs.1 (wd_mem_Lg (hA hx) (-l) l)) b
    rw [length_wd] at h1
    have h2 : (E b (wd x (-l) l)).length + 3 ≤ L := by
      have : ((E b (wd x (-l) l)).length : ℝ) + 3 ≤ L := by linarith
      exact_mod_cast this
    have h3 := (past_eq hQ hQ' (l := l) (L := -L + 1) (by omega) hag l le_rfl).2
    rw [Dz_lf (hA hx), Dz_lf (hA hx')] at h3
    have := hd hx hx' (wd_ext fun k h4 h5 => h3 k h4 (by omega))
    rw [this]
  refine ⟨fun q hq q' hq' h => key q hq q' hq' (by rw [h]), ?_⟩
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
  rw [key q hq q' hq' h]

/-- Points with the same past have lifts with the same past, and the lifts branch one step later. -/
lemma BrP.lift (hX : Y ⊆ Xs) (hi : ∀ x, zsh 1 x ∈ Y' ↔ x ∈ Y') {e : Bool}
    (hx : x ∈ Y) (hy : y ∈ Y) (h1 : ∀ k < 0, y k = x k) (h2 : y 0 ≠ x 0)
    (hlx : lf e x ∈ Y') (hly : lf e y ∈ Y') : BrP Y' (lp (x, e)) := by
  have hQ := lf_mem (hX hx) e
  have hQ' := lf_mem (hX hy) e
  have hN := noTri_of_mem_Xs hQ.1
  have hN' := noTri_of_mem_Xs hQ'.1
  have hone : ∀ z ∈ Xs, z 0 = decide (lf e z 0 = lf e z 1) := fun z hz => by
    have h := congrFun (Dz_lf hz e) 0
    rw [← h, Dz, rs_zero, zero_add]
  have hzero : lf e x 0 = lf e y 0 := by rw [hQ.2.2, hQ'.2.2]
  refine ⟨(hi _).2 hlx, lp (y, e), (hi _).2 hly, fun k hk => ?_, fun h => h2 ?_⟩
  · change lf e y (k + 1) = lf e x (k + 1)
    rcases eq_or_lt_of_le (show k + 1 ≤ 0 by omega) with h0 | h0
    · rw [h0, hzero]
    obtain ⟨z, hz⟩ := exists_inRun hN (k + 1)
    have hz0 : z < 0 := by
      by_contra h
      have := (strictMono_rs hN hQ.2.1).monotone (show 0 ≤ z by omega)
      have h3 := ((inRun_iff hQ.2.1).1 hz).1
      rw [rs_zero] at this; omega
    have hr : ∀ j, z ≤ j → j ≤ 0 → rs (lf e x) j = rs (lf e y) j := fun j h3 h4 =>
      TZ.rs_congr hN hQ.2.1 hN' hQ'.2.1 (a := z) (b := 0) (fun i _ h6 => by
        rw [Dz_lf (hX hx), Dz_lf (hX hy), h1 i h6]) hz0.le le_rfl h3 h4
    have hz' : InRun (lf e y) (k + 1) z := by
      rw [inRun_iff hQ'.2.1, ← hr z le_rfl hz0.le, ← hr (z + 1) (by omega) (by omega)]
      exact (inRun_iff hQ.2.1).1 hz
    rw [hz.letter hN, hz'.letter hN', hzero]
  · change lf e y (0 + 1) = lf e x (0 + 1) at h
    rw [zero_add] at h
    rw [hone y (hX hy), hone x (hX hx), h, hzero]

/-! ### Counting along a sequence of lifts -/

/-- The distinguishing lengths of the `n`-th lifts. -/
noncomputable def ln (r C : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ⌈(1 + r) * ln r C n + C + 3⌉₊

lemma ln_le {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (n : ℕ) :
    (ln r C n : ℝ) ≤ (C + 4) / r * (1 + r) ^ n := by
  have := affine_iter (L := fun n => (ln r C n : ℝ)) (b := 1 + r) (C := C + 4) (by linarith)
    (by linarith) (fun n => ?_) n
  · simp only [ln, Nat.cast_zero, zero_add, add_sub_cancel_left] at this
    linarith
  · have : (0 : ℝ) ≤ (1 + r) * ln r C n + C + 3 := by positivity
    have := (Nat.ceil_lt_add_one this).le
    simp only [ln]; linarith

/-- A selector at a step: allowed colours that depend only on the past. -/
def HasSel (Y Y' : Set (ℤ → Bool)) : Prop := ∃ β : (ℤ → Bool) → Bool, (∀ x ∈ Y, lf (β x) x ∈ Y') ∧
  ∀ x ∈ Y, ∀ y ∈ Y, (∀ k < 0, y k = x k) → β y = β x

open Classical in
/-- **Branching pasts along lifts**: `2^f` of them after `n` steps with `f` free ones. -/
theorem grow_pasts {r C : ℝ}
    (hC : ∀ v, DB.Smooth v → ∀ b, ((E b v).length : ℝ) ≤ (1 + r) * v.length + C)
    {Y : ℕ → Set (ℤ → Bool)} (hX : ∀ i, Y i ⊆ Xs) (hi : ∀ i x, zsh 1 x ∈ Y i ↔ x ∈ Y i)
    {F : ℕ → Prop} (hF : ∀ i, F i → ∀ x ∈ Y i, ∀ e, lf e x ∈ Y (i + 1))
    (hS : ∀ i, ¬ F i → HasSel (Y i) (Y (i + 1))) (h0 : ∃ x, BrP (Y 0) x) (n : ℕ) :
    ∃ A : Set (ℤ → Bool), (∀ x ∈ A, BrP (Y n) x) ∧ Dist A (ln r C n) ∧
      A.ncard = 2 ^ ((Finset.range n).filter F).card := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := h0
    exact ⟨{x}, by simpa using hx, injOn_singleton _ _, by simp⟩
  | succ n ih =>
    obtain ⟨A, h1, h2, h3⟩ := ih
    have hAX : A ⊆ Xs := fun x hx => hX n (h1 x hx).1
    obtain ⟨i1, i2⟩ := lp_dist hC hAX h2 (L := ln r C (n + 1)) (Nat.le_ceil _)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hf
    · refine ⟨_, ?_, i2, ?_⟩
      · rintro _ ⟨⟨x, e⟩, ⟨hx, -⟩, rfl⟩
        obtain ⟨hxY, y, hy, h4, h5⟩ := h1 x hx
        exact BrP.lift (hX n) (hi (n + 1)) hxY hy h4 h5 (hF n hf x hxY e) (hF n hf y hy e)
      · rw [i1.ncard_image, ncard_prod, h3, Finset.card_insert_of_notMem (by simp), pow_succ]
        congr 1
        rw [ncard_univ]; simp
    · obtain ⟨β, b1, b2⟩ := hS n hf
      have hsub : (fun x => (x, β x)) '' A ⊆ A ×ˢ univ := by
        rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, trivial⟩
      refine ⟨lp '' ((fun x => (x, β x)) '' A), ?_, InjOn.mono (image_mono hsub) i2, ?_⟩
      · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨hxY, y, hy, h4, h5⟩ := h1 x hx
        refine BrP.lift (hX n) (hi (n + 1)) hxY hy h4 h5 (b1 x hxY) ?_
        rw [← b2 x hxY y hy h4]; exact b1 y hy
      · rw [(i1.mono hsub).ncard_image, ncard_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1,
          h3]

/-- From `p(l_n + m) ≥ m qⁿ` with `l_n ≤ K Bⁿ` to `p(s) ≥ c s^{1 + log q / log B}`. -/
lemma pow_bound {p : ℕ → ℕ} (hp1 : ∀ s, 1 ≤ p s) {l : ℕ → ℕ} {K B q : ℝ} (hK : 0 < K) (hB : 1 < B)
    (hq : 1 ≤ q) (hl : ∀ n, (l n : ℝ) ≤ K * B ^ n) (h : ∀ n m : ℕ, (m : ℝ) * q ^ n ≤ p (l n + m)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s → c * (s : ℝ) ^ (1 + Real.log q / Real.log B) ≤ p s := by
  have hlB := Real.log_pos hB
  have hlq := Real.log_nonneg hq
  set ρ := Real.log q / Real.log B
  have hρ : 0 ≤ ρ := by positivity
  have hq0 : 0 < q := by linarith
  refine ⟨min ((2 * K) ^ (-(1 + ρ))) (q⁻¹ / 2 * (2 * K) ^ (-ρ)), by positivity, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rcases le_total (s : ℝ) (2 * K) with h1 | h1
  · calc _ ≤ (2 * K) ^ (-(1 + ρ)) * (s : ℝ) ^ (1 + ρ) := by gcongr; exact min_le_left _ _
      _ ≤ (2 * K) ^ (-(1 + ρ)) * (2 * K) ^ (1 + ρ) := by gcongr
      _ = 1 := by rw [← Real.rpow_add (by positivity)]; simp
      _ ≤ _ := by exact_mod_cast hp1 s
  · set t := (s : ℝ) / (2 * K)
    have ht : 1 ≤ t := (one_le_div (by positivity)).2 h1
    have ht0 : 0 < t := by linarith
    set n := ⌊Real.log t / Real.log B⌋₊
    have hn0 : 0 ≤ Real.log t / Real.log B := div_nonneg (Real.log_nonneg ht) hlB.le
    have hn1 : (n : ℝ) ≤ Real.log t / Real.log B := Nat.floor_le hn0
    have hn2 : Real.log t / Real.log B < n + 1 := Nat.lt_floor_add_one _
    have h2 : B ^ n ≤ t := by
      rw [← Real.log_le_log_iff (by positivity) ht0, Real.log_pow]
      exact (le_div_iff₀ hlB).1 hn1
    have h3 : (l n : ℝ) ≤ s / 2 := by
      refine (hl n).trans ((mul_le_mul_of_nonneg_left h2 hK.le).trans_eq ?_)
      simp only [t]; field_simp
    have h4 : l n ≤ s := by
      have : (l n : ℝ) ≤ s := by linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h4
    have h5 : (s : ℝ) / 2 ≤ m := by
      have : (s : ℝ) = l n + m := by exact_mod_cast hm
      linarith
    have h6 : q⁻¹ * t ^ ρ ≤ q ^ n := by
      rw [inv_mul_le_iff₀ hq0, ← pow_succ', ← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_rpow ht0, Real.log_pow]
      calc ρ * Real.log t = Real.log t / Real.log B * Real.log q := by simp only [ρ]; ring
        _ ≤ _ := by push_cast; gcongr
    have h7 := h n m
    rw [← hm] at h7
    calc _ ≤ q⁻¹ / 2 * (2 * K) ^ (-ρ) * (s : ℝ) ^ (1 + ρ) := by gcongr; exact min_le_right _ _
      _ = (s : ℝ) / 2 * (q⁻¹ * t ^ ρ) := by
          rw [Real.rpow_add hs0, Real.rpow_one, Real.div_rpow hs0.le (by positivity),
            Real.rpow_neg (by positivity)]
          ring
      _ ≤ m * q ^ n := by gcongr
      _ ≤ _ := h7

/-- The lower complexity exponent `liminf log p_Y(s) / log s`, in the extended reals. -/
noncomputable def eLow (Y : Set (ℤ → Bool)) : EReal :=
  liminf (fun s : ℕ => ((Real.log (pc Y s) / Real.log s : ℝ) : EReal)) atTop

/-- The upper complexity exponent `limsup log p_Y(s) / log s`, in the extended reals. -/
noncomputable def eUp (Y : Set (ℤ → Bool)) : EReal :=
  limsup (fun s : ℕ => ((Real.log (pc Y s) / Real.log s : ℝ) : EReal)) atTop

lemma pc_le_two_pow (Y : Set (ℤ → Bool)) (s : ℕ) : pc Y s ≤ 2 ^ s := by
  have h : Lw Y s ⊆ range (fun f : Fin s → Bool => ofFn f) := by
    rintro w ⟨-, rfl⟩; exact ⟨fun i => w[i], by simp⟩
  refine (ncard_le_ncard h (finite_range _)).trans ?_
  rw [← image_univ]
  refine (ncard_image_le finite_univ).trans ?_
  rw [ncard_univ]; simp

lemma one_le_pc (hne : Y.Nonempty) (s : ℕ) : 1 ≤ pc Y s := by
  obtain ⟨x, hx⟩ := hne
  exact (ncard_pos (finite_Lw _ _)).2 ⟨wd x 0 s, wd_mem_Lg hx 0 s, length_wd _ _ _⟩

lemma le_eLow {c e : ℝ} (hc : 0 < c) (h : ∀ s : ℕ, 1 ≤ s → c * (s : ℝ) ^ e ≤ pc Y s) :
    (e : EReal) ≤ eLow Y := by
  have hlog : Tendsto (fun s : ℕ => Real.log (s : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun s : ℕ => ((Real.log c / Real.log s + e : ℝ) : EReal)) atTop
      (𝓝 ((0 + e : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((hlog.const_div_atTop _).add_const e)
  rw [zero_add] at h1
  rw [← h1.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hs0 : (0 : ℝ) < s := by positivity
  have hl : 0 < Real.log s := Real.log_pos (by exact_mod_cast hs)
  rw [EReal.coe_le_coe_iff, div_add' _ _ _ hl.ne']
  gcongr
  rw [← Real.log_rpow hs0, ← Real.log_mul hc.ne' (by positivity)]
  exact Real.log_le_log (by positivity) (h s (by omega))

lemma eUp_le {c e : ℝ} (h : ∀ᶠ s : ℕ in atTop, (pc Y s : ℝ) ≤ c * (s : ℝ) ^ e)
    (hne : Y.Nonempty) : eUp Y ≤ e := by
  have hc : 0 < c := by
    obtain ⟨s, h1, h2⟩ := (h.and (eventually_ge_atTop 1)).exists
    have h3 : (1 : ℝ) ≤ pc Y s := by exact_mod_cast one_le_pc hne s
    by_contra h0
    have : c * (s : ℝ) ^ e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hlog : Tendsto (fun s : ℕ => Real.log (s : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun s : ℕ => ((Real.log c / Real.log s + e : ℝ) : EReal)) atTop
      (𝓝 ((0 + e : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((hlog.const_div_atTop _).add_const e)
  rw [zero_add] at h1
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 2, h] with s hs h
  have hs0 : (0 : ℝ) < s := by positivity
  have hl : 0 < Real.log s := Real.log_pos (by exact_mod_cast hs)
  have h3 : (1 : ℝ) ≤ pc Y s := by exact_mod_cast one_le_pc hne s
  rw [EReal.coe_le_coe_iff, div_add' _ _ _ hl.ne']
  gcongr
  rw [← Real.log_rpow hs0, ← Real.log_mul hc.ne' (by positivity)]
  exact Real.log_le_log (by positivity) h

/-- **Lemma 9.3(c)** for any admissible letter bound `r`. -/
theorem Bnd.pc_Xs {r : ℝ} (h : Bnd r) (hr : 0 < r) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s →
    c * (s : ℝ) ^ (1 + Real.log 2 / Real.log (1 + r)) ≤ pc Xs s := by
  obtain ⟨C, hC, H⟩ := h.length_le
  refine pow_bound (fun s => one_le_pc nonempty_Xs s) (l := ln r C) (K := (C + 4) / r)
    (by positivity) (by linarith) one_le_two (ln_le hr hC) fun n m => ?_
  obtain ⟨A, h1, h2, h3⟩ := grow_pasts (fun v hv b => (H v hv b).2) (Y := fun _ => Xs)
    (fun _ => subset_rfl) (fun _ => Xs_inv) (F := fun _ => True)
    (fun _ _ x hx e => (lf_mem hx e).1) (fun _ h => absurd trivial h)
    (exists_brP nonempty_Xs isClosed_Xs Xs_inv subset_rfl) n
  have := pc_ge h1 h2 m
  rw [h3, Finset.filter_true, Finset.card_range] at this
  exact_mod_cast this

/-- **Theorem 5(a)**, with the explicit power bound. -/
theorem theorem5a_pow : ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s →
    c * (s : ℝ) ^ (1 + Real.log 2 / Real.log (79 / 50)) ≤ pc Xs s := by
  have := fr_29.pc_Xs (by norm_num)
  norm_num at this ⊢; exact this

lemma num_5a : 2.515 < 1 + Real.log 2 / Real.log (79 / 50) := by
  have h : 0 < Real.log (79 / 50) := Real.log_pos (by norm_num)
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ h]
  have h1 : Real.log ((79 / 50) ^ 50) < Real.log (2 ^ 33) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1; linarith

/-- **Theorem 5(a)**: `e̲(X) ≥ 1 + log 2 / log(79/50) > 2.515`. -/
theorem theorem5a : ((1 + Real.log 2 / Real.log (79 / 50) : ℝ) : EReal) ≤ eLow Xs ∧
    2.515 < 1 + Real.log 2 / Real.log (79 / 50) := by
  obtain ⟨c, hc, h⟩ := theorem5a_pow
  exact ⟨le_eLow hc h, num_5a⟩

end DZ
end Kol
