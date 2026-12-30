import RetLevels
import RetChainTest

/-!
# Four cuts four levels apart

`p₀, p₁, p₂, p₃` are cuts in the rows 12, 8, 4, 0 of a smooth row over `{1,2}`, and each is the
fourth ancestor of the next.

* `chain_waits`: if all four first returns take more than 54 letters, then `d(p₃) = 254`.
* `chain_U`: the smallest of the four waits is at most 254.
* `chain_V`: the smallest of `d(p₃), e₄(p₃), e₈(p₃), e₁₂(p₃)` is at most 894.
* `thirteen`: at most three of thirteen consecutive cuts on a chain have a wait above 254.
-/

namespace Kol.Ret
open List

lemma Row.up_up (S : Row 1 2) (m k : ℕ) : (S.up m).up k = S.up (m + k) := by
  simp only [Row.up, add_assoc]

variable (S : Row 1 2)

/-- One of the listed blocks (level and left end) ends `n` letters after `p`. -/
def Hit (L : List (ℕ × ℤ)) (p : ℤ) (n : ℕ) : Prop :=
  ∃ a ∈ L, ∃ m : ℕ, wait (S.x a.1) a.2 = m ∧ S.R a.1 (a.2 + m) = p + n

/-- What a state of the program says about a cut. -/
structure Seen (L : List (ℕ × ℤ)) (p : ℤ) (s : List Bool × Bool) : Prop where
  pos : 0 < s.1.length
  word : s.1 = wd (S.x 0) p s.1.length
  hit : s.2 = true → Hit S L p s.1.length

variable {S}

lemma Seen.clip {L : List (ℕ × ℤ)} {p : ℤ} {s : List Bool × Bool} (h : Seen S L p s)
    (hL : (0, p) ∈ L) : Seen S L p (clip s) := by
  unfold Ret.clip
  split
  · exact h
  · next m hm =>
    rw [h.word] at hm
    have h1 := ret_wd_wait (hm ▸ Nat.succ_ne_zero m)
    rw [hm] at h1
    have hl : (s.1.take (m + 1)).length = m + 1 := by rw [length_take]; exact min_eq_left h1.1
    refine ⟨?_, ?_, fun _ => ⟨_, hL, m + 1, h1.2, ?_⟩⟩
    · change 0 < (s.1.take (m + 1)).length; omega
    · change s.1.take (m + 1) = _
      rw [hl]; conv_lhs => rw [h.word]
      exact take_wd _ _ h1.1
    · change p + ((m + 1 : ℕ) : ℤ) = p + ((s.1.take (m + 1)).length : ℤ)
      rw [hl]

/-- The levels of a list of blocks, counted from four rows below. -/
def low4 (L : List (ℕ × ℤ)) : List (ℕ × ℤ) := L.map fun a => (4 + a.1, a.2)

lemma Hit.down {L : List (ℕ × ℤ)} {p p' : ℤ} {n n' : ℕ} (h : Hit (S.up 4) L p' n)
    (e : S.R 4 (p' + n) = p + n') : Hit S ((0, p) :: low4 L) p n' := by
  obtain ⟨a, ha, m, h1, h2⟩ := h
  exact ⟨(4 + a.1, a.2), mem_cons_of_mem _ (mem_map.mpr ⟨a, ha, rfl⟩), m, h1, by
    change S.R (4 + a.1) _ = _; rw [Row.up_R, h2, e]⟩

/-- The state four levels down, at offset `j` of the first image. -/
lemma Seen.image {L : List (ℕ × ℤ)} {p p' : ℤ} {s : List Bool × Bool}
    (h : Seen (S.up 4) L p' s) (ha : S.Anc 4 p' p) :
    Seen S ((0, p) :: low4 L) p
      ((exs (S.ph 4 p') s.1).drop (p - S.R 4 p').toNat, s.2) := by
  obtain ⟨hI, h1, h2⟩ := ha
  have h0 := h.pos
  have hR := Row.R_le one_pos two_pos 4 hI.succ (show p' + 1 ≤ p' + s.1.length by omega)
  have e : (exs (S.ph 4 p') s.1).drop (p - S.R 4 p').toNat =
      wd (S.x 0) p (S.R 4 (p' + s.1.length) - p).toNat := by
    conv_lhs => rw [h.word]
    change drop _ (exs _ (wd (S.x 4) _ _)) = _
    rw [Row.wd_R 4 _ hI, drop_wd _ _ (by omega)]
    congr 1 <;> omega
  rw [e]
  have hl := length_wd (S.x 0) p (S.R 4 (p' + s.1.length) - p).toNat
  refine ⟨by simp only [hl]; omega, by simp only [hl], fun hs => (h.hit hs).down ?_⟩
  simp only [hl]; omega

lemma Seen.step {L : List (ℕ × ℤ)} {p p' : ℤ} {s : List Bool × Bool}
    (h : Seen (S.up 4) L p' s) (ha : S.Anc 4 p' p)
    (hf : S.x 3 (S.r 3 p') = false ∧ S.x 2 (S.r 2 (S.r 3 p')) = false ∧
      S.x 1 (S.r 1 (S.r 2 (S.r 3 p'))) = false ∧ p = S.R 4 p' + 3) :
    ∃ c, Seen S ((0, p) :: low4 L) p (stp c s) := by
  have h1 := h.image ha
  obtain ⟨e1, e2, e3, e4⟩ := hf
  rw [show (p - S.R 4 p').toNat = 3 by omega] at h1
  simp only [Row.ph] at h1
  rw [e1, e2, e3] at h1
  exact ⟨_, h1.clip (by simp)⟩

lemma Seen.low_ne {L : List (ℕ × ℤ)} {p : ℤ} {s : List Bool × Bool} (h : Seen S L p s)
    (hp : S.x 0 p = true) : low s.1 = false := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  have := h.word
  rw [hn, Nat.succ_eq_add_one, wd_cons, hp] at this
  rw [this]; rfl

lemma Seen.fin {L : List (ℕ × ℤ)} {p : ℤ} {s : List Bool × Bool} {N : ℕ} (h : Seen S L p s)
    (hf : fin N s = true) : ∃ a ∈ L, S.far a.1 a.2 p ≤ N := by
  unfold Ret.fin at hf
  rw [Bool.and_eq_true] at hf
  obtain ⟨a, ha, m, h1, h2⟩ := h.hit hf.1
  refine ⟨a, ha, ?_⟩
  rw [Row.far_eq h1, h2]
  have := Nat.le_of_ble_eq_true hf.2
  exact_mod_cast (show (p + (s.1.length : ℤ) - p).toNat ≤ N by omega)

/-- Images four levels down have at most nine letters for each letter. -/
lemma R_nine {q : ℤ} (hq : S.In q) (m : ℕ) : S.R 4 (q + m) ≤ S.R 4 q + 9 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Row.wd_R 4 1 (hq.add m)
    have h2 := congrArg length h1
    rw [length_wd] at h2
    have h3 := List.all_eq_true.mp tile9_ok (S.ph 4 (q + m)) (by
      have := mem_cube (S.ph 4 (q + m)); rwa [Row.length_ph] at this)
    rw [Bool.and_eq_true] at h3
    have h4 : (exs (S.ph 4 (q + m)) (wd (S.x 4) (q + m) 1)).length ≤ 9 := by
      cases e : S.x 4 (q + m) <;> simp only [wd, range_one, map_cons, map_nil, Nat.cast_zero,
        add_zero, e]
      · exact Nat.le_of_ble_eq_true h3.1
      · exact Nat.le_of_ble_eq_true h3.2
    rw [h2] at h4
    push_cast at h4 ⊢; rw [← add_assoc]; omega

section
variable {p₀ p₁ p₂ p₃ : ℤ} (h₁ : (S.up 8).Anc 4 p₀ p₁) (h₂ : (S.up 4).Anc 4 p₁ p₂)
  (h₃ : S.Anc 4 p₂ p₃)
include h₁ h₂ h₃

/-- **Theorem 3, first part.** If all four waits exceed 54, then `d(p₃) = 254`. -/
theorem chain_waits (w₀ : (54 : ℕ) < wait (S.x 12) p₀) (w₁ : (54 : ℕ) < wait (S.x 8) p₁)
    (w₂ : (54 : ℕ) < wait (S.x 4) p₂) (w₃ : (54 : ℕ) < wait (S.x 0) p₃) :
    wait (S.x 0) p₃ = (254 : ℕ) := by
  have f1 := forced (S.up 8) h₁
    (lt_min w₁ (w₀.trans_le (Row.wait_le_far (S := S.up 8) one_pos two_pos h₁)))
  have f2 := forced (S.up 4) h₂
    (lt_min w₂ (w₁.trans_le (Row.wait_le_far (S := S.up 4) one_pos two_pos h₂)))
  have f3 := forced S h₃ (lt_min w₃ (w₂.trans_le (Row.wait_le_far one_pos two_pos h₃)))
  have t0 : S.x 12 p₀ = true := f1.1
  have t1 : S.x 12 (p₀ + 1) = true := by
    by_contra hc
    have : wait (S.x 12) p₀ ≤ (2 : ℕ) := wait_le two_pos (by
      rw [bal_succ, bal_succ, bal_zero]; push_cast
      rw [add_zero, t0, show S.x 12 (p₀ + 1) = false by simpa using hc]; rfl)
    exact absurd (w₀.trans_le this) (by norm_num)
  -- one step: the word below is `TT c` of the word above
  have key : ∀ (S : Row 1 2) (p' p : ℤ) (v : List Bool) (n : ℕ), 0 < n →
      v = wd (S.x 4) p' n → S.Anc 4 p' p →
      (S.x 3 (S.r 3 p') = false ∧ S.x 2 (S.r 2 (S.r 3 p')) = false ∧
        S.x 1 (S.r 1 (S.r 2 (S.r 3 p'))) = false ∧ p = S.R 4 p' + 3) →
      ∃ c n', 0 < n' ∧ TT c v = wd (S.x 0) p n' := by
    intro S p' p v n hn hv ha hf
    obtain ⟨hI, h1, h2⟩ := ha
    obtain ⟨e1, e2, e3, e4⟩ := hf
    have hR := Row.R_le one_pos two_pos 4 hI.succ (show p' + 1 ≤ p' + n by omega)
    have := Row.wd_R 4 n hI
    simp only [Row.ph] at this
    rw [e1, e2, e3, ← hv] at this
    refine ⟨S.x 0 (S.r 0 (S.r 1 (S.r 2 (S.r 3 p')))), (S.R 4 (p' + n) - S.R 4 p').toNat - 3,
      by omega, ?_⟩
    rw [TT, this, drop_wd _ _ (by omega), e4]; rfl
  have lowf : ∀ {t : ℤ → Bool} {p : ℤ} {n : ℕ} {v : List Bool}, 0 < n → v = wd t p n →
      t p = true → low v = false := by
    intro t p n v hn hv ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hv, Nat.succ_eq_add_one, wd_cons, ht]; rfl
  obtain ⟨a, n1, m1, g1⟩ := key (S.up 8) p₀ p₁ [true, true] 2 two_pos
    (by
      change _ = wd (S.x 12) p₀ 2
      rw [wd_cons, wd_cons, t0, t1]; rfl) h₁ f1.2
  obtain ⟨b, n2, m2, g2⟩ := key (S.up 4) p₁ p₂ _ n1 m1 g1 h₂ f2.2
  obtain ⟨c, n3, m3, g3⟩ := key S p₂ p₃ _ n2 m2 g2 h₃ f3.2
  have l1 := lowf m1 g1 f2.1
  have l2 := lowf m2 g2 f3.1
  have hU := chkU_ok
  unfold chkU at hU
  have u1 := List.all_eq_true.mp hU a (by cases a <;> simp)
  rw [l1, Bool.false_or] at u1
  have u2 := List.all_eq_true.mp u1 b (by cases b <;> simp)
  rw [l2, Bool.false_or] at u2
  have u3 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp u2 c (by cases c <;> simp))
  rw [g3] at u3
  have := (ret_wd_wait (u3 ▸ (by norm_num : (254 : ℕ) ≠ 0))).2
  rw [this, u3]

/-- **Theorem 3, `U ≤ 254`.** -/
theorem chain_U : min (wait (S.x 12) p₀) (min (wait (S.x 8) p₁)
    (min (wait (S.x 4) p₂) (wait (S.x 0) p₃))) ≤ (254 : ℕ) := by
  by_contra hc
  simp only [not_le, lt_min_iff] at hc
  obtain ⟨a, b, c, d⟩ := hc
  have h : ((54 : ℕ) : ℕ∞) < (254 : ℕ) := by norm_num
  rw [chain_waits h₁ h₂ h₃ (h.trans a) (h.trans b) (h.trans c) (h.trans d)] at d
  exact lt_irrefl _ d

/-- **Theorem 3, `V ≤ 894`.** -/
theorem chain_V : min (wait (S.x 0) p₃) (min (S.far 4 p₂ p₃)
    (min (S.far 8 p₁ p₃) (S.far 12 p₀ p₃))) ≤ (894 : ℕ) := by
  by_contra hc
  simp only [not_le, lt_min_iff] at hc
  obtain ⟨v0, v4, v8, v12⟩ := hc
  have h54 : ((54 : ℕ) : ℕ∞) < (894 : ℕ) := by norm_num
  have f3 := forced S h₃ (lt_min (h54.trans v0) (h54.trans v4))
  have f2 := forced (S.up 4) h₂ (by
    by_contra hc
    rcases min_le_iff.mp (not_lt.mp hc) with hc | hc
    · rcases wait_spec (S.x 4) p₂ with e | ⟨m, e, -, -, -⟩
      · change wait (S.x 4) p₂ ≤ _ at hc; rw [e] at hc; simp at hc
      · change wait (S.x 4) p₂ ≤ _ at hc
        rw [e] at hc
        have hm : m ≤ 54 := by exact_mod_cast hc
        rw [Row.far_eq e] at v4
        have h1 := R_nine h₃.1 m
        have h2 := h₃.2.1
        have : 894 < (S.R 4 (p₂ + m) - p₃).toNat := by exact_mod_cast v4
        omega
    · rcases wait_spec (S.x 8) p₁ with e | ⟨m, e, m0, -, -⟩
      · have : (S.up 4).far 4 p₁ p₂ = ⊤ := by
          unfold Row.far; exact ite_eq_left e
        rw [this] at hc; simp at hc
      · rw [Row.far_eq (S := S.up 4) (k := 4) e] at hc
        have hm : ((S.up 4).R 4 (p₁ + m) - p₂).toNat ≤ 54 := by exact_mod_cast hc
        rw [Row.far_eq e, show S.R 8 (p₁ + m) = S.R 4 ((S.up 4).R 4 (p₁ + m)) from
          Row.up_R 4 4 _] at v8
        have : 894 < (S.R 4 ((S.up 4).R 4 (p₁ + m)) - p₃).toNat := by exact_mod_cast v8
        have h0 : p₂ ≤ (S.up 4).R 4 (p₁ + m) := by
          have := Row.R_le (S := S.up 4) one_pos two_pos 4 h₂.1.succ
            (show p₁ + 1 ≤ p₁ + m by omega)
          have := h₂.2.2; omega
        have h1 := R_nine h₃.1 ((S.up 4).R 4 (p₁ + m) - p₂).toNat
        rw [show p₂ + ((((S.up 4).R 4 (p₁ + m) - p₂).toNat : ℕ) : ℤ) = (S.up 4).R 4 (p₁ + m)
          by omega] at h1
        have h2 := h₃.2.1
        omega)
  -- the first step
  set α := (S.up 8).ph 4 p₀ with hα
  have hc := List.all_eq_true.mp chkV_ok α (by
    have := mem_cube α; rwa [hα, Row.length_ph] at this)
  rw [Bool.and_eq_true] at hc
  have h1 : srchV (chkV 894 α) 13 (wd (S.x 12) p₀ 1) = true := by
    cases e : S.x 12 p₀ <;> simp [wd, e, hc]
  have hsm : ∀ n, DB.Smooth (wd (S.x 12) p₀ n) := fun n => S.smooth_wd 12 n h₁.1
  have spec : ∀ (n m : ℕ), srchV (chkV 894 α) n (wd (S.x 12) p₀ m) = true →
      ∃ m', m ≤ m' ∧ chkV 894 α (wd (S.x 12) p₀ m') = true := by
    intro n; induction n with
    | zero => exact fun m h => ⟨m, le_rfl, h⟩
    | succ n ih =>
      intro m h
      rw [srchV, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · exact ⟨m, le_rfl, h⟩
      · have hs := tst_of_smooth 9 (hsm (m + 1))
        have : srchV (chkV 894 α) n (wd (S.x 12) p₀ (m + 1)) = true := by
          rw [wd_succ] at hs ⊢
          cases e : S.x 12 (p₀ + m) <;> rw [e] at hs
          · simpa [hs] using h1
          · simpa [hs] using h2
        obtain ⟨m', h3, h4⟩ := ih (m + 1) this
        exact ⟨m', by omega, h4⟩
  obtain ⟨m, hm, hk⟩ := spec 13 1 h1
  have s0 : Seen ((S.up 8).up 4) [(0, p₀)] p₀ (ini (wd (S.x 12) p₀ m)) :=
    Seen.clip ⟨by simp only [length_wd]; omega, by simp only [length_wd]; rfl,
      fun h => by simp at h⟩ (by simp)
  have offs : ∀ (n : ℕ) (v : List Bool) (b : Bool), offV 894 b n v = true → ∀ i < n,
      two 894 (clip (v.drop i, b)) = true := by
    intro n; induction n with
    | zero => intro _ _ _ i hi; omega
    | succ n ih =>
      intro v b h i hi
      rw [offV, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i => simpa [← drop_one, drop_drop, add_comm] using ih _ _ h.2 i (by omega)
  have hj : (p₁ - (S.up 8).R 4 p₀).toNat < (exs α ((wd (S.x 12) p₀ m).take 1)).length := by
    have := congrArg length ((S.up 8).wd_R 4 1 h₁.1)
    rw [length_wd] at this
    rw [take_wd _ _ hm]
    change _ < (exs _ (wd ((S.up 8).x 4) p₀ 1)).length
    rw [this]; have := h₁.2; push_cast; omega
  have s1 := (s0.image h₁).clip (by simp)
  have t0 := offs _ _ _ hk _ hj
  obtain ⟨s, hs⟩ : ∃ s, s = clip ((exs α (ini (wd (S.x 12) p₀ m)).1).drop
    (p₁ - (S.up 8).R 4 p₀).toNat, (ini (wd (S.x 12) p₀ m)).2) := ⟨_, rfl⟩
  have s1' : Seen (S.up 8) [(0, p₁), (4, p₀)] p₁ s := by rw [hs]; exact s1
  replace t0 : two 894 s = true := by rw [hs]; exact t0
  rw [show S.up 8 = (S.up 4).up 4 from (Row.up_up S 4 4).symm] at s1'
  unfold two at t0
  rw [s1'.low_ne f2.1, Bool.false_or, Bool.and_eq_true] at t0
  obtain ⟨b, s2⟩ := s1'.step h₂ f2.2
  have t1 : mid 894 (stp b s) = true := by cases b; exacts [t0.1, t0.2]
  unfold mid at t1
  rw [s2.low_ne f3.1, Bool.false_or, Bool.and_eq_true] at t1
  obtain ⟨c, s3⟩ := s2.step h₃ f3.2
  obtain ⟨a, ha, hf⟩ := s3.fin (N := 894) (by cases c; exacts [t1.1, t1.2])
  simp only [low4, map_cons, map_nil, mem_cons, not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · have : S.far 0 p₃ p₃ = wait (S.x 0) p₃ := by
      rcases wait_spec (S.x 0) p₃ with e | ⟨m, e, -, -, -⟩
      · simp [Row.far, e]
      · rw [Row.far_eq e, e]; simp [Row.R]
    rw [this] at hf; exact absurd v0 (not_lt.mpr hf)
  · exact absurd v4 (not_lt.mpr hf)
  · exact absurd v8 (not_lt.mpr hf)
  · exact absurd v12 (not_lt.mpr hf)

end

/-- **Corollary 4.** On a chain of ancestors, at most three of thirteen consecutive cuts have a
wait greater than 254. -/
theorem thirteen (S : Row 1 2) {q : ℕ → ℤ} (hq : ∀ i, (S.up i).Anc 1 (q (i + 1)) (q i)) (n : ℕ) :
    ((Finset.range 13).filter fun i => (254 : ℕ) < wait (S.x (n + i)) (q (n + i))).card ≤ 3 := by
  have anc : ∀ k i, (S.up i).Anc k (q (i + k)) (q i) := by
    intro k i; induction k with
    | zero =>
      have h := Row.R_in (S := S.up i) one_pos two_pos 1 (hq i).1
      exact ⟨h.mono (hq i).2.1, le_rfl, by simp [Row.R]⟩
    | succ k ih =>
      refine Row.Anc.trans one_pos two_pos ih ?_
      rw [Row.up_up]; exact hq (i + k)
  by_contra hc
  set F := (Finset.range 13).filter fun i => (254 : ℕ) < wait (S.x (n + i)) (q (n + i))
  have h4 : 4 ≤ F.card := by omega
  set e := F.orderEmbOfCardLe h4
  have he : ∀ i, e i < 13 ∧ (254 : ℕ) < wait (S.x (n + e i)) (q (n + e i)) := fun i =>
    have h := Finset.mem_filter.mp (F.orderEmbOfCardLe_mem h4 i)
    ⟨Finset.mem_range.mp h.1, h.2⟩
  have h82 : ((82 : ℕ) : ℕ∞) < (254 : ℕ) := by norm_num
  have h54 : ((54 : ℕ) : ℕ∞) < (254 : ℕ) := by norm_num
  have gap : ∀ i j, i < j → e i + 4 ≤ e j := by
    intro i j hij
    have hl : e i < e j := e.strictMono hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hl
    have hd' : n + e j = n + e i + (d + 1) := by omega
    have := spacing (S := S) (m := n + e i) (k := d + 1) (by omega) (anc _ _)
      (h82.trans (he i).2) (by rw [← hd']; exact h82.trans (he j).2)
    omega
  have g1 := gap 0 1 (by decide)
  have g2 := gap 1 2 (by decide)
  have g3 := gap 2 3 (by decide)
  have b3 := (he 3).1
  have w0 := (he 0).2
  have w1 := (he 1).2
  have w2 := (he 2).2
  have w3 := (he 3).2
  rw [show e 0 = 0 by omega] at w0
  rw [show e 1 = 4 by omega] at w1
  rw [show e 2 = 8 by omega] at w2
  rw [show e 3 = 12 by omega] at w3
  have a1 : ((S.up n).up 8).Anc 4 (q (n + 12)) (q (n + 8)) := by rw [Row.up_up]; exact anc 4 (n + 8)
  have a2 : ((S.up n).up 4).Anc 4 (q (n + 8)) (q (n + 4)) := by rw [Row.up_up]; exact anc 4 (n + 4)
  have := chain_waits (S := S.up n) a1 a2 (anc 4 n) (h54.trans w3) (h54.trans w2)
    (h54.trans w1) (h54.trans w0)
  have w0' : ((254 : ℕ) : ℕ∞) < wait ((S.up n).x 0) (q n) := w0
  rw [this] at w0'; exact lt_irrefl _ w0'

end Kol.Ret

#print axioms Kol.Ret.chain_waits
#print axioms Kol.Ret.chain_U
#print axioms Kol.Ret.chain_V
#print axioms Kol.Ret.thirteen
