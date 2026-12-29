import PpmTable

/-!
# Density search with a finite past: the search is correct

`past_of_left`: if `left` succeeds from all `2^29` start states, then `Past` holds.
`left_of_search`: what one run of `search` says about `left`.
`adm_of_seed`: a starting cut from one run of `seedRun`.
-/

namespace Kol.Ppm
open Kol List Kol.DS
open Kol.DB (Smooth)

variable {a : ℤ} {L : ℕ} {T J : ByteArray} {L' : UInt64}

lemma cx_nil (a : ℤ) : ∀ ts : List Bool, cx a ts [] = 0
  | [] => rfl
  | t :: ts => by simp [cx, E, d, cx_nil a ts]

lemma Bf_nl : ∀ ts : List Bool, Bf [] ts = ts
  | [] => rfl
  | t :: ts => by simp [Bf_cons, E, Bf_nl ts]

/-- A successful node has a successful child for each letter that keeps the word smooth. -/
lemma kids_ok {S st : UInt64} {K : UInt64 → UInt64 → UInt64 → UInt64}
    (h : kids T J L' S st K ≠ 0) (b : Bool) (hb : push 16 st (if b then 1 else 0) ≠ 0) :
    K (nxt T J L' S b).1 (nxt T J L' S b).2 (push 16 st (if b then 1 else 0)) ≠ 0 := by
  unfold kids at h
  unfold nxt
  simp only [] at h ⊢
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hb ⊢
    rw [ite_eq_right (show ¬ (push 16 st 0 == 0) = true by simpa using hb)] at h
    intro h0
    rw [h0] at h
    exact h rfl
  · simp only [ite_true] at hb ⊢
    rw [ite_eq_right (show ¬ (push 16 st 1 == 0) = true by simpa using hb)] at h
    intro h0
    rw [h0] at h
    simp at h

lemma top_ne {f : UInt64} (h : ¬ (f == top) = true) : f ≠ top := by simpa using h

lemma go_ok (hL : L ≤ 26) (hT : TabX a L T) (hJ : JOk a J) (hL' : L'.toNat = L) :
    ∀ (n : ℕ) (S v st : UInt64) (ts p : List Bool), ts.length = L + 3 → S.toNat = DS.enc ts →
      v.toNat + n * 2 ^ 36 < 2 ^ 62 → Desc 16 st.toNat p → go T J L' n S v st ≠ 0 →
      ∀ x, Smooth (p ++ x) → (∀ y z, x = y ++ z → y ≠ [] → 0 < (v.toNat : ℤ) + cx a ts y) →
        x.length < n
  | 0, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, S, v, st, ts, p, hts, hS, hv, hst, h => by
    rintro (_ | ⟨b, x⟩) hsm hlive
    · simp
    have hsb : Smooth (p ++ [b]) := DB.smooth_prefix ⟨x, by simp⟩ hsm
    obtain ⟨q1, q2⟩ := push_ok 16 le_rfl st p b hst hsb
    have hc := hlive [b] x rfl (by simp)
    unfold go at h
    have key := kids_ok h b q1
    obtain ⟨e1, e2, e3⟩ := nxt_ok hL hT hJ hL' hts hS b
    generalize (nxt T J L' S b).1 = S' at e1 key
    generalize (nxt T J L' S b).2 = f at e2 e3 key
    generalize push 16 st (if b then 1 else 0) = q at key q2
    simp only [] at key
    split_ifs at key with h1 h2 h3
    · exact absurd rfl key
    · have e3 := e3.resolve_left (top_ne h1)
      have hh : (v + f).toNat ≤ bias.toNat := h2
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), bias_toNat] at hh
      exfalso; push_cast at *; omega
    · exact absurd rfl key
    · have e3 := e3.resolve_left (top_ne h1)
      have h3 : go T J L' n S' (v + f - bias) q ≠ 0 := by simpa using h3
      have hadd : (v + f).toNat = v.toNat + f.toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have hle : bias.toNat ≤ (v + f).toNat := by
        have : ¬ (v + f).toNat ≤ bias.toNat := h2
        omega
      have hsub : (v + f - bias).toNat = v.toNat + f.toNat - 2 ^ 35 := by
        rw [UInt64.toNat_sub_of_le _ _ hle, hadd, bias_toNat]
      rw [hadd, bias_toNat] at hle
      have hsub' : ((v + f - bias).toNat : ℤ) = v.toNat + cx a ts [b] := by rw [hsub]; omega
      have ih := go_ok hL hT hJ hL' n S' _ q (Bf [b] ts) (p ++ [b]) ((DB.length_Bf _ _).trans hts) e1
        (by have : (n + 1) * 2 ^ 36 = n * 2 ^ 36 + 2 ^ 36 := by ring
            omega) q2 h3 x (by simpa using hsm) (by
          intro y z hyz hy
          have := hlive (b :: y) z (by rw [hyz]; rfl) (by simp)
          rw [← singleton_append, cx_append] at this
          rw [hsub']; linarith)
      simpa using ih

/-- The new value of the largest suffix cost. -/
lemma suf_ok {w f : UInt64} {c : ℤ} (hw : w.toNat < 2 ^ 62) (hf : Ex f c) (ht : f ≠ top) :
    ((if w + f ≤ bias then 0 else w + f - bias : UInt64).toNat : ℤ) = max 0 ((w.toNat : ℤ) + c) := by
  obtain ⟨h1, h2⟩ := hf
  have h2 := h2.resolve_left ht
  have hadd : (w + f).toNat = w.toNat + f.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  by_cases h : w + f ≤ bias
  · rw [ite_eq_left h]
    have hh : (w + f).toNat ≤ bias.toNat := h
    rw [hadd, bias_toNat] at hh
    show ((0 : ℕ) : ℤ) = _
    omega
  · rw [ite_eq_right h]
    have hh : ¬ (w + f).toNat ≤ bias.toNat := h
    have hle : bias.toNat ≤ (w + f).toNat := by omega
    rw [UInt64.toNat_sub_of_le _ _ hle, hadd]
    rw [hadd] at hh
    rw [bias_toNat] at hh ⊢
    omega

lemma left_ok (hL : L ≤ 26) (hT : TabX a L T) (hJ : JOk a J) (hL' : L'.toNat = L) {m : ℕ}
    (hm : m * 2 ^ 36 < 2 ^ 62) :
    ∀ (n : ℕ) (S w st : UInt64) (ts p : List Bool), ts.length = L + 3 → S.toNat = DS.enc ts →
      w.toNat + n * 2 ^ 36 < 2 ^ 62 → Desc 16 st.toNat p → left T J L' m n S w st ≠ 0 →
      ∀ u v, u.length = n → Smooth (p ++ (u ++ v)) → (w.toNat : ℤ) + cx a ts u ≤ 0 →
        (∀ y z, u = y ++ z → cx a (Bf y ts) z ≤ 0) →
        (∀ y z, v = y ++ z → y ≠ [] → 0 < cx a (Bf u ts) y) → v.length < m
  | 0, S, w, st, ts, p, hts, hS, _, hst, h => by
    intro u v hu hsm hw _ hlive
    obtain rfl := List.length_eq_zero_iff.mp hu
    rw [cx_nil] at hw
    have hw0 : w = 0 := UInt64.toNat_inj.mp (by show w.toNat = 0; omega)
    unfold left at h
    rw [hw0, ite_eq_left (by rfl)] at h
    refine go_ok hL hT hJ hL' m S 0 st ts p hts hS (by simpa using hm) hst h v (by simpa using hsm) ?_
    intro y z hyz hy
    have := hlive y z hyz hy
    rw [Bf_nl] at this
    simpa using this
  | n + 1, S, w, st, ts, p, hts, hS, hv, hst, h => by
    rintro (_ | ⟨b, u⟩) v hu hsm hw hsuf hlive
    · simp at hu
    have hsb : Smooth (p ++ [b]) := DB.smooth_prefix ⟨u ++ v, by simp⟩ hsm
    obtain ⟨q1, q2⟩ := push_ok 16 le_rfl st p b hst hsb
    unfold left at h
    have key := kids_ok h b q1
    obtain ⟨e1, e2⟩ := nxt_ok hL hT hJ hL' hts hS b
    generalize (nxt T J L' S b).1 = S' at e1 key
    generalize (nxt T J L' S b).2 = f at e2 key
    generalize push 16 st (if b then 1 else 0) = q at key q2
    by_cases h1 : (f == top) = true
    · rw [ite_eq_left h1] at key; exact absurd rfl key
    rw [ite_eq_right h1] at key
    have hw' := suf_ok (w := w) (by omega) e2 (top_ne h1)
    have hb36 : ((if w + f ≤ bias then 0 else w + f - bias : UInt64).toNat : ℤ) ≤
        w.toNat + 2 ^ 36 := by
      rw [hw']
      have := e2.2.resolve_left (top_ne h1)
      have := e2.1
      omega
    generalize (if w + f ≤ bias then 0 else w + f - bias : UInt64) = w' at hw' hb36 key
    refine left_ok hL hT hJ hL' hm n S' w' q (Bf [b] ts) (p ++ [b])
      ((DB.length_Bf _ _).trans hts) e1
      (by have : (n + 1) * 2 ^ 36 = n * 2 ^ 36 + 2 ^ 36 := by ring
          omega) q2 key u v (by simpa using hu) (by simpa using hsm) ?_ ?_ ?_
    · have g1 := hsuf [b] u rfl
      rw [← singleton_append, cx_append] at hw
      rw [hw']
      rcases max_choice (0 : ℤ) ((w.toNat : ℤ) + cx a ts [b]) with g | g <;> rw [g] <;> linarith
    · intro y z hyz
      have := hsuf (b :: y) z (by rw [hyz]; rfl)
      rwa [← singleton_append, Bf_append] at this
    · intro y z hyz hy
      have := hlive y z hyz hy
      rwa [← singleton_append, Bf_append] at this

lemma desc_nil : Desc 16 (0 : UInt64).toNat [] := by
  have : ∀ n, Desc n 0 [] := by
    intro n; induction n with
    | zero => trivial
    | succ n ih => exact ⟨rfl, ih⟩
  exact this 16

/-- All start states succeed: the checked statement holds. -/
theorem past_of_left (hL : L ≤ 26) (hT : TabX a L T) (hJ : JOk a J) (hL' : L'.toNat = L) {m : ℕ}
    (hm : m * 2 ^ 36 < 2 ^ 62)
    (h : ∀ S : ℕ, S < 2 ^ (L + 3) → left T J L' m 6 (UInt64.ofNat S) 0 0 ≠ 0) :
    Past a (L + 3) m := by
  intro ts hts u v hu hsm hsuf hlive
  have he : DS.enc ts < 2 ^ (L + 3) := hts ▸ enc_lt ts
  have hp : (2 : ℕ) ^ (L + 3) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine left_ok hL hT hJ hL' hm 6 (UInt64.ofNat (DS.enc ts)) 0 0 ts [] hts
    (by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)) (by decide) desc_nil
    (h _ he) u v hu (by simpa using hsm) ?_ hsuf hlive
  have := hsuf [] u rfl
  rw [Bf_nl] at this
  simpa using this

/-! ### Runs -/

/-- Cost fields of the two letters for the sign `σ = -1` (`neg`) or `σ = +1`. -/
def cost1 (A : ℕ) (neg : Bool) : UInt64 := if neg then DS.up A else dn A
def cost2 (A : ℕ) (neg : Bool) : UInt64 := if neg then dn A else DS.up A

/-- The two tables of a run. -/
def tabT (L A : ℕ) (neg : Bool) : ByteArray := tableX (cost1 A neg) (cost2 A neg) L
def tabJ (A : ℕ) (neg : Bool) : ByteArray :=
  fill (feedE (cost1 A neg) (cost2 A neg)) 8 0 (ByteArray.emptyWithCapacity 64)

lemma starts_ok (L' : UInt64) (fuel : ℕ) : ∀ (n : ℕ) (s acc : UInt64),
    starts T J L' fuel n s acc ≠ 0 → ∀ k < n, left T J L' fuel 6 (s + UInt64.ofNat k) 0 0 ≠ 0
  | 0, _, _, _, _, hk => absurd hk (by omega)
  | n + 1, s, acc, h, k, hk => by
    unfold starts at h
    simp only [] at h
    split_ifs at h with h1
    · exact absurd rfl h
    · rcases k with _ | k
      · simpa using h1
      · have := starts_ok L' fuel n _ _ h k (by omega)
        rwa [show s + UInt64.ofNat (k + 1) = s + 1 + UInt64.ofNat k by
          rw [Nat.add_comm, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl]

lemma left_of_search {A : ℕ} {neg : Bool} {fuel lo n per : ℕ} (h : search L A neg fuel lo n per ≠ 0)
    {S : ℕ} (h1 : lo ≤ S) (h2 : S < lo + n * per) :
    left (tabT L A neg) (tabJ A neg) (UInt64.ofNat L) fuel 6 (UInt64.ofNat S) 0 0 ≠ 0 := by
  have hper : 0 < per := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hk : (S - lo) / per < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  have hj : (S - lo) % per < per := Nat.mod_lt _ hper
  have := collect_ok _ _ h (Task.spawn (fun _ => starts (tabT L A neg) (tabJ A neg) (UInt64.ofNat L)
    fuel per (UInt64.ofNat (lo + (S - lo) / per * per)) 1) Task.Priority.dedicated)
    (mem_map.mpr ⟨_, mem_range.mpr hk, rfl⟩)
  have := starts_ok _ _ _ _ _ this _ hj
  rw [← UInt64.ofNat_add] at this
  have e := Nat.div_add_mod (S - lo) per
  rw [mul_comm] at e
  rwa [show lo + (S - lo) / per * per + (S - lo) % per = S by omega] at this

/-- The sign used by a run. -/
def sg (neg : Bool) : ℤ := if neg then -25000 else 25000

lemma costs_ok (neg : Bool) : Ex (cost1 25000 neg) (-sg neg - 1) ∧ Ex (cost2 25000 neg) (sg neg - 1) := by
  have hu : Ex (DS.up 25000) 24999 := ⟨by rw [show (DS.up 25000).toNat = 34359763367 from rfl]; norm_num,
    Or.inr (by rw [show (DS.up 25000).toNat = 34359763367 from rfl]; norm_num)⟩
  have hd : Ex (dn 25000) (-25001) := ⟨by rw [show (dn 25000).toNat = 34359713367 from rfl]; norm_num,
    Or.inr (by rw [show (dn 25000).toNat = 34359713367 from rfl]; norm_num)⟩
  cases neg
  · exact ⟨by simpa [cost1, sg] using hd, by simpa [cost2, sg] using hu⟩
  · exact ⟨by simpa [cost1, sg] using hu, by simpa [cost2, sg] using hd⟩

/-- **Correctness of the search.** -/
theorem past_of_search (neg : Bool) (h : ∀ S : ℕ, S < 2 ^ 29 →
      left (tabT 26 25000 neg) (tabJ 25000 neg) 26 4096 6 (UInt64.ofNat S) 0 0 ≠ 0) :
    Past (sg neg) 29 4096 :=
  past_of_left (L := 26) le_rfl (tableX_ok _ (costs_ok neg).1 (costs_ok neg).2 26 (by norm_num))
    (J_ok (costs_ok neg).1 (costs_ok neg).2) rfl (by norm_num) h

/-! ### The starting cuts -/

lemma seed_ok (hL : L ≤ 26) (hT : TabX a L T) (hJ : JOk a J) (hL' : L'.toNat = L) :
    ∀ (u : List Bool) (S w : UInt64) (ts : List Bool), ts.length = L + 3 → S.toNat = DS.enc ts →
      w.toNat + u.length * 2 ^ 36 < 2 ^ 62 → seed T J L' u S w = true →
      (w.toNat : ℤ) + cx a ts u ≤ 0 ∧ ∀ y z, u = y ++ z → cx a (Bf y ts) z ≤ 0
  | [], S, w, ts, _, _, _, h => by
    have hw : w = 0 := by simpa [seed] using h
    refine ⟨by rw [hw, cx_nil]; simp, fun y z hyz => ?_⟩
    obtain ⟨-, rfl⟩ := append_eq_nil_iff.mp hyz.symm
    rw [cx_nil]
  | b :: u, S, w, ts, hts, hS, hv, h => by
    unfold seed at h
    simp only [] at h
    obtain ⟨e1, e2⟩ := nxt_ok hL hT hJ hL' hts hS b
    generalize (nxt T J L' S b).1 = S' at e1 h
    generalize (nxt T J L' S b).2 = f at e2 h
    by_cases h1 : (f == top) = true
    · rw [ite_eq_left h1] at h; exact absurd h (by simp)
    rw [ite_eq_right h1] at h
    rw [length_cons] at hv
    have hv' : (u.length + 1) * 2 ^ 36 = u.length * 2 ^ 36 + 2 ^ 36 := by ring
    have hw' := suf_ok (w := w) (by omega) e2 (top_ne h1)
    have hb36 : ((if w + f ≤ bias then 0 else w + f - bias : UInt64).toNat : ℤ) ≤
        w.toNat + 2 ^ 36 := by
      rw [hw']
      have := e2.2.resolve_left (top_ne h1)
      have := e2.1
      omega
    generalize (if w + f ≤ bias then 0 else w + f - bias : UInt64) = w' at hw' hb36 h
    obtain ⟨g1, g2⟩ := seed_ok hL hT hJ hL' u S' w' (Bf [b] ts) ((DB.length_Bf _ _).trans hts) e1
      (by omega) h
    have m1 := le_max_left (0 : ℤ) ((w.toNat : ℤ) + cx a ts [b])
    have m2 := le_max_right (0 : ℤ) ((w.toNat : ℤ) + cx a ts [b])
    rw [← hw'] at m1 m2
    have hall : (w.toNat : ℤ) + cx a ts (b :: u) ≤ 0 := by
      rw [← singleton_append, cx_append]; linarith
    refine ⟨hall, fun y z hyz => ?_⟩
    rcases y with _ | ⟨b', y⟩
    · rw [nil_append] at hyz
      rw [Bf_nl, ← hyz]
      have : (0 : ℤ) ≤ w.toNat := Int.natCast_nonneg _
      linarith
    · rw [cons_append, cons.injEq] at hyz
      obtain ⟨rfl, hyz⟩ := hyz
      rw [← singleton_append, Bf_append]
      exact g2 y z hyz

lemma skip_ok (hL : L ≤ 26) (hT : TabX a L T) (hJ : JOk a J) (hL' : L'.toNat = L) :
    ∀ (u : List Bool) (S : UInt64) (ts : List Bool), ts.length = L + 3 → S.toNat = DS.enc ts →
      (u.foldl (fun S b => (nxt T J L' S b).1) S).toNat = DS.enc (Bf u ts)
  | [], S, ts, _, hS => by rw [Bf_nl]; exact hS
  | b :: u, S, ts, hts, hS => by
    rw [foldl_cons, ← singleton_append, Bf_append]
    exact skip_ok hL hT hJ hL' u _ _ ((DB.length_Bf _ _).trans hts) (nxt_ok hL hT hJ hL' hts hS b).1

/-- The six letters before `x` are checked by `seedRun`, after the first `x − 6` letters. -/
theorem adm_of_seed (neg : Bool) {x : ℕ} (hx : 6 ≤ x)
    (h : seedRun 26 25000 neg (seg 0 (x - 6)) (seg (x - 6) x) = true) : Adm (sg neg) 29 x := by
  have hT := tableX_ok _ (costs_ok neg).1 (costs_ok neg).2 26 (by norm_num)
  have hJ := J_ok (costs_ok neg).1 (costs_ok neg).2
  have h0 : phs 29 0 = replicate 29 false := by
    refine eq_replicate_of_mem fun b hb => ?_
    · simp only [phs, mem_map, DB.P_iter_zero] at hb
      obtain ⟨_, _, rfl⟩ := hb; rfl
  have he : (0 : UInt64).toNat = DS.enc (phs 29 0) := by rw [h0]; decide
  have h1 := skip_ok (L := 26) (L' := 26) le_rfl hT hJ rfl (seg 0 (x - 6)) 0 (phs 29 0)
    (length_phs _ _) he
  rw [Bf_seg 29 (Nat.zero_le _)] at h1
  refine adm_of hx ?_
  exact (seed_ok (L := 26) (L' := 26) le_rfl hT hJ rfl (seg (x - 6) x) _ 0 (phs 29 (x - 6))
    (length_phs _ _) h1 (by rw [length_seg, show x - (x - 6) = 6 by omega]; decide) h).2

end Kol.Ppm

#print axioms Kol.Ppm.past_of_search
#print axioms Kol.Ppm.left_of_search
#print axioms Kol.Ppm.adm_of_seed
