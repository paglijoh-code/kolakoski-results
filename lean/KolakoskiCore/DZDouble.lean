import KolakoskiCore.DZHitting

/-!
# dekking-zero-one §10.2, §10.4: the growing double and the markers

* `bounded_start`: **Lemma 10.2(a)**.
* `Grow.step`, `Tr.root`: **Lemma 10.2(b)**; every cut of the descendant interval of the root is a
  transition with its ray in the orbit, or becomes one in the next row.
* `marker_hit`: an occurrence of the central block of `C z_K` in the descendant interval certifies
  a hit.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-! ### Lemma 10.2(a) -/

/-- The alternating ray. -/
def altR (c : Bool) : R := fun n => n.bodd ^^ c

lemma Ups_altR : Agr 3 (Ups (altR true)) (fun n => decide (n ≠ 0)) := by unfold Agr; decide

/-- **Lemma 10.2(a).** -/
theorem bounded_start (r : R) : ∃ a ≤ 4, ∃ r', Orb r a r' ∧ r' 0 = r' 1 := by
  by_cases h : ∃ k ≤ 4, r k = r (k + 1)
  · obtain ⟨k, hk, he⟩ := h
    have : ∀ k, Orb r k (fun n => r (n + k)) := by
      intro k
      induction k with
      | zero => exact .refl
      | succ k ih =>
        have := ih.sh
        rwa [show tl (fun n => r (n + k)) = fun n => r (n + (k + 1)) by
          funext n; change r (n + 1 + k) = _; congr 1; omega] at this
    exact ⟨k, hk, _, this k, by simpa [add_comm] using he⟩
  · push Not at h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    have h3 := h 3 (by omega); have h4 := h 4 (by omega)
    simp only [zero_add, Nat.reduceAdd] at h0 h1 h2 h3 h4
    have key : ∀ s : R, Agr 5 s (altR true) → ∃ r', Orb s 3 r' ∧ r' 0 = r' 1 := by
      intro s hs
      refine ⟨_, (Orb.refl (r := s)).up.sh, ?_⟩
      have := Ups_congr (n := 3) hs
      change Ups s 1 = Ups s 2
      rw [this 1 (by omega), this 2 (by omega), Ups_altR 1 (by omega), Ups_altR 2 (by omega)]
      rfl
    cases hc : r 0
    · obtain ⟨r', h5, h6⟩ := key (tl r) (by
        intro k hk
        change r (k + 1) = _
        rw [hc] at h0
        interval_cases k <;> simp only [altR, Nat.bodd_succ, Nat.bodd_zero] <;>
          revert h0 h1 h2 h3 h4 <;> cases r 1 <;> cases r 2 <;> cases r 3 <;> cases r 4 <;>
          cases r 5 <;> simp)
      exact ⟨4, le_rfl, r', h5.tl_head, h6⟩
    · obtain ⟨r', h5, h6⟩ := key r (by
        intro k hk
        rw [hc] at h0
        interval_cases k <;> simp only [altR, Nat.bodd_succ, Nat.bodd_zero] <;>
          revert h0 h1 h2 h3 h4 hc <;> cases r 0 <;> cases r 1 <;> cases r 2 <;> cases r 3 <;>
          cases r 4 <;> cases r 5 <;> simp)
      exact ⟨3, by omega, r', h5, h6⟩

/-! ### Rays at the cuts of later rows -/

lemma Cut.tr {z : ℕ → ℤ → Bool} {s : R} (h : Cut z s) (h0 : IsRS (z 0) 0) :
    Tr z (cons (z 0 0) s) := by
  refine ⟨fun j => ?_, h.der⟩
  cases j with
  | zero => exact ⟨h.zero, h0, rfl⟩
  | succ j => exact h.lift j

/-- The rows from `j` on, recentred at the cut `e` of row `j`. -/
def Rg (x : ℕ → ℤ → Bool) (j : ℕ) (e : ℤ) : ℕ → ℤ → Bool := Mv (fun k => x (j + k)) e

section
variable {x : ℕ → ℤ → Bool} {b : ℕ → Bool}

lemma Rg_zero (e : ℤ) : Rg x 0 e = Mv x e := by simp [Rg]

lemma Rg_apply_zero (j : ℕ) (e : ℤ) : Rg x j e 0 = zsh e (x j) := rfl

lemma Rg_succ (j : ℕ) (e : ℤ) :
    (fun k => Rg x j e (k + 1)) = Rg x (j + 1) (rs (x (j + 1)) e) := by
  rw [Rg, Mv_tail, Rg]
  have : (fun k => x (j + (k + 1))) = fun k => x (j + 1 + k) := by
    funext k; congr 1; omega
  rw [this]

lemma Em.cut (h : Em b x) (j : ℕ) : Cut (fun k => x (j + k)) (fun k => b (j + k)) :=
  ⟨h.mem_Xs j, fun k => h.mem (j + k), fun k => h.der (j + k)⟩

lemma Em.Rg_add (h : Em b x) (j : ℕ) (e a : ℤ) : Mv (Rg x j e) a = Rg x j (e + a) :=
  (Ray.Em.cut h j).Mv_Mv e a

lemma Tr.Rg_sh {j : ℕ} {e : ℤ} {ρ : R} (h : Tr (Rg x j e) ρ) :
    Tr (Rg x (j + 1) (rs (x (j + 1)) e)) (tl ρ) := by
  rw [← Rg_succ]; exact h.sh

/-- The new cut inside the double of a transition. -/
lemma Tr.Rg_ups (h : Em b x) {j : ℕ} {e : ℤ} {ρ : R} (hT : Tr (Rg x j e) ρ) :
    ∃ a : ℤ, a = (if ρ 0 then 1 else -1) ∧ ¬ IsRS (x (j + 1)) (rs (x (j + 1)) e + a) ∧
      Tr (Rg x (j + 2) (rs (x (j + 2)) (rs (x (j + 1)) e + a))) (Ups ρ) := by
  obtain ⟨a, ha, h1, h2⟩ := hT.ups
  refine ⟨a, ha, ?_, ?_⟩
  · have e1 : Rg x j e 1 = zsh (rs (x (j + 1)) e) (x (j + 1)) := congrFun (Rg_succ j e) 0
    rw [e1, isRS_zsh, add_comm a] at h1; exact h1
  · rw [Rg_succ, Ray.Em.Rg_add h, Rg_succ] at h2; exact h2

/-- **Lemma 10.2(b), the invariant** at the cut `e` of row `j`. `S` is a family of sets of rays. -/
def Gr (x : ℕ → ℤ → Bool) (S : ℕ → R → Prop) (j : ℕ) (e : ℤ) : Prop :=
  (IsRS (x j) e → ∃ ρ, Tr (Rg x j e) ρ ∧ S j ρ) ∧
    ∃ ρ, Tr (Rg x (j + 1) (rs (x (j + 1)) e)) ρ ∧ S (j + 1) ρ

lemma Em.rs_len (h : Em b x) (j : ℕ) :
    TT.rs (x (j + 1)) (Wt b j).length = (Wt b (j + 1)).length := by
  rw [h.rs j le_rfl, Wt, len_E]

/-- **Lemma 10.2(b), induction.** -/
theorem Em.grow (h : Em b x) {S : ℕ → R → Prop} (h1 : ∀ t u, S t u → S (t + 1) (tl u))
    (h2 : ∀ t u, S t u → S (t + 2) (Ups u)) (h0 : ∀ e : ℤ, 0 ≤ e → e ≤ 1 → Gr x S 0 e) (j : ℕ) :
    ∀ e : ℤ, 0 ≤ e → e ≤ (Wt b j).length → Gr x S j e := by
  induction j with
  | zero => intro e h3 h4; exact h0 e h3 (by simpa [Wt] using h4)
  | succ j ih =>
    intro e' h3 h4
    have hN := h.noTri j
    have hR := h.rs0 j
    have hm := strictMono_rs hN hR
    rw [← Ray.Em.rs_len h j] at h4
    obtain ⟨e, he1, he2⟩ := exists_idx (rs_lt_succ hN hR) e'
    have e0 : 0 ≤ e := by
      by_contra hc
      have := hm.monotone (show e + 1 ≤ 0 by omega)
      rw [rs_zero] at this; omega
    have eL : e ≤ (Wt b j).length := hm.le_iff_le.1 (he1.trans h4)
    rcases he1.eq_or_lt with rfl | hlt
    · obtain ⟨ρ, h5, h6⟩ := (ih e e0 eL).2
      exact ⟨fun _ => ⟨ρ, h5, h6⟩, _, h5.Rg_sh, h1 _ _ h6⟩
    · have hv := rs_succ_eq hN hR e
      rw [h.der] at hv
      have hx : x j e = true := by
        cases hc : x j e
        · rw [hc] at hv; simp [val] at hv; omega
        · rfl
      have he' : e' = rs (x (j + 1)) e + 1 := by rw [hx] at hv; simp [val] at hv; omega
      have eL' : e + 1 ≤ (Wt b j).length := by
        rcases eL.eq_or_lt with rfl | h'
        · omega
        · omega
      have hor : IsRS (x j) e ∨ IsRS (x j) (e + 1) := by
        by_contra! hc
        obtain ⟨h5, h6⟩ := hc
        simp only [IsRS, not_not, add_sub_cancel_right] at h5 h6
        exact noTri_of_mem_Xs (h.mem_Xs j) (e - 1)
          ⟨by rw [sub_add_cancel]; exact h5, by
            rw [sub_add_cancel, show e - 1 + 2 = e + 1 by ring]; exact h6⟩
      obtain ⟨ρ, h5, h6, h7⟩ : ∃ ρ, S j ρ ∧ ¬ IsRS (x (j + 1)) e' ∧
          Tr (Rg x (j + 2) (rs (x (j + 2)) e')) (Ups ρ) := by
        rcases hor with h' | h'
        · obtain ⟨ρ, h5, h6⟩ := (ih e e0 eL).1 h'
          have h8 : ρ 0 = true := by
            have := (h5.mem 0).2.2
            rw [Rg_apply_zero, zsh_apply, zero_add, hx] at this; exact this.symm
          obtain ⟨a, ha, h9, h10⟩ := h5.Rg_ups h
          rw [h8, ite_eq_left rfl] at ha
          rw [ha, ← he'] at h9 h10
          exact ⟨ρ, h6, h9, h10⟩
        · obtain ⟨ρ, h5, h6⟩ := (ih (e + 1) (by omega) eL').1 h'
          have h8 : ρ 0 = false := by
            have := (h5.mem 0).2.2
            rw [Rg_apply_zero, zsh_apply, zero_add] at this
            rw [IsRS, add_sub_cancel_right, hx, this] at h'
            revert h'; cases ρ 0 <;> simp
          obtain ⟨a, ha, h9, h10⟩ := h5.Rg_ups h
          rw [h8] at ha
          have ha : a = -1 := by simpa using ha
          have : rs (x (j + 1)) (e + 1) + a = e' := by
            rw [hv, hx, ha, he']; simp [val]; ring
          rw [this] at h9 h10
          exact ⟨ρ, h6, h9, h10⟩
      exact ⟨fun h' => absurd h' h6, _, h7, h2 _ _ h5⟩

end

/-- **Lemma 10.2(b), the root.** At a transition with `r₀ = r₁` the root is the member of the `22`
in the next row nearest to the transition. -/
theorem Tr.root {z : ℕ → ℤ → Bool} {r : R} (h : Tr z r) (hr : r 0 = r 1) :
    ∃ b x, Em b x ∧ ∀ j, ∀ e : ℤ, 0 ≤ e → e ≤ (Wt b j).length →
      Gr x (fun t ρ => Orb r (t + 1) ρ) j e := by
  let z' : ℕ → ℤ → Bool := fun j => z (j + 1)
  let c : ℤ := if r 0 then 0 else -1
  have hC : Cut z' _ := h.sh.cut
  have hC' := hC.mv c
  have hz1 := h.mem 1
  have h00 : z 1 c = true := by
    cases hc : r 0
    · have : c = -1 := by simp [c, hc]
      rw [this]
      have h1 := hz1.2.1
      rw [IsRS, hz1.2.2, zero_sub, ← hr, hc] at h1
      simpa using h1
    · have : c = 0 := by simp [c, hc]
      rw [this, hz1.2.2, ← hr, hc]
  have hE : Em _ (Mv z' c) := ⟨by rw [Mv_zero, zsh_apply, zero_add]; exact h00, hC'.lift, hC'.der⟩
  refine ⟨_, _, hE, Ray.Em.grow hE (fun t u hu => hu.sh) (fun t u hu => hu.up) ?_⟩
  -- the outer cut
  have outer : Gr (Mv z' c) (fun t ρ => Orb r (t + 1) ρ) 0 (-c) := by
    have h1 : Tr (Rg (Mv z' c) 0 (-c)) (tl r) := by
      rw [Rg_zero, hC.Mv_Mv, add_neg_cancel, Mv_zero']; exact h.sh
    exact ⟨fun _ => ⟨_, h1, Orb.refl.sh⟩, _, h1.Rg_sh, Orb.refl.sh.sh⟩
  have inner : Gr (Mv z' c) (fun t ρ => Orb r (t + 1) ρ) 0 (c + 1) := by
    obtain ⟨a, ha, h1, h2⟩ := h.ups
    have hac : c + (c + 1) = a := by
      rw [ha]; simp only [c]; cases r 0 <;> simp
    refine ⟨fun h' => absurd ?_ h1, Ups r, ?_, Orb.refl.up⟩
    · rw [Mv_zero, isRS_zsh, add_comm (c + 1) c, hac] at h'; exact h'
    · rw [← Rg_succ, Rg_zero, hC.Mv_Mv, hac]; exact h2
  intro e h1 h2
  have hc : c = 0 ∨ c = -1 := by simp only [c]; cases r 0 <;> simp
  rcases hc with hc | hc <;> rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · simpa [hc] using outer
  · simpa [hc] using inner
  · simpa [hc] using inner
  · simpa [hc] using outer

/-! ### Decoding -/

lemma Dz_agree_nat {x y : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (hy : NoTri y) (h0' : IsRS y 0)
    {M : ℕ} (h : ∀ k : ℤ, 0 ≤ k → k ≤ 2 * M + 1 → x k = y k) :
    ∀ n : ℕ, n ≤ M → rs x n = rs y n ∧ 0 ≤ rs x n ∧ rs x n ≤ 2 * n ∧ Dz x n = Dz y n := by
  have step : ∀ n : ℕ, n ≤ M → rs x n = rs y n → 0 ≤ rs x n → rs x n ≤ 2 * n → Dz x n = Dz y n := by
    intro n hn h1 h2 h3
    have g : ∀ y : ℤ → Bool, Dz y n = decide (y (rs y n) = y (rs y n + 1)) := fun _ => rfl
    rw [g, g, ← h1, h _ h2 (by omega), h _ (by omega) (by omega)]
  intro n
  induction n with
  | zero =>
    intro _
    have := step 0 (by omega) (by simp) (by simp) (by simp)
    exact ⟨by simp, by simp, by simp, this⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have a1 := rs_succ_eq hx h0 n
    have a2 := rs_succ_eq hy h0' n
    have a3 := rs_succ_le hx h0 n
    have a4 := rs_lt_succ hx h0 n
    rw [h4, h1] at a1
    push_cast
    have b1 : rs x (n + 1) = rs y (n + 1) := a1.trans a2.symm
    refine ⟨b1, by omega, by omega, ?_⟩
    exact_mod_cast step (n + 1) hn (by exact_mod_cast b1) (by push_cast; omega) (by push_cast; omega)

/-- The derivatives of points agreeing on `[-(2M+1), 2M+1]` agree on `[-M, M]`. -/
lemma Dz_agree {x y : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (hy : NoTri y) (h0' : IsRS y 0)
    {M : ℕ} (h : ∀ k : ℤ, -(2 * M + 1 : ℕ) ≤ k → k ≤ (2 * M + 1 : ℕ) → x k = y k) :
    ∀ k : ℤ, -M ≤ k → k ≤ M → Dz x k = Dz y k := by
  intro k h1 h2
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact (Dz_agree_nat hx h0 hy h0' (M := M)
      (fun k h1 h2 => h k (by omega) (by push_cast; omega)) n (by omega)).2.2.2
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - k by omega)
    have := (Dz_agree_nat (noTri_rf hx) (isRS_rf.2 h0) (noTri_rf hy) (isRS_rf.2 h0') (M := M - 1)
      (fun k h1 h2 => h (-1 - k) (by push_cast; omega) (by push_cast; omega)) n (by omega)).2.2.2
    rw [Dz_rf hx h0, Dz_rf hy h0', ← hn] at this
    simpa [rf] using this

/-- The marker `U_d`: the central block of `C z_K` of radius `2^(d+1) - 1`. -/
noncomputable def Ud (d : ℕ) : List Bool := Bl (2 ^ (d + 1) - 1) (cpl Kz)

lemma Ud_mem (d : ℕ) : Ud d ∈ Lg Xs := wd_mem_Lg (cpl_mem_Xs Kz_mem_Xs) _ _

lemma length_Wt_le (b : ℕ → Bool) (n : ℕ) : (Wt b n).length ≤ 2 ^ n := by
  induction n with
  | zero => simp [Wt]
  | succ n ih =>
    rw [Wt, length_E']
    have := List.count_le_length (a := true) (l := Wt b n)
    rw [pow_succ]; omega

lemma IsRS_cplKz : IsRS (cpl Kz) 0 := by
  have := isRS_Kz; simp only [IsRS, cpl] at this ⊢; simpa using this

/-- An occurrence of the marker in the descendant interval of a root certifies a transition `d` rows
earlier, at a cut of the interval, whose ray begins with `1^d 2`. -/
theorem Em.decode {x : ℕ → ℤ → Bool} {b : ℕ → Bool} (h : Em b x) {d s : ℕ}
    (hU : Ud d <:+: Wt b s) : ∃ q e, q + d = s ∧ 0 ≤ e ∧ e ≤ ((Wt b q).length : ℤ) ∧
      IsRS (x q) e ∧ Beg d fun k => Rg x q e k 0 := by
  have hlen := hU.length_le
  have h2s := length_Wt_le b s
  have hp : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hUl : (Ud d).length = 2 * (2 ^ (d + 1) - 1) + 1 := by simp [Ud, Bl]
  have hds : d ≤ s := by
    by_contra hc
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show s + 1 ≤ d + 1 by omega)
    rw [pow_succ] at this
    omega
  -- the occurrence
  obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c : ℤ, 0 ≤ c ∧ c ≤ (Wt b s).length ∧
      ∀ k : ℤ, -(2 ^ (d + 1) - 1 : ℕ) ≤ k → k ≤ (2 ^ (d + 1) - 1 : ℕ) → zsh c (x s) k = cpl Kz k := by
    obtain ⟨p, q, hpq⟩ := hU
    set N := 2 ^ (d + 1) - 1 with hN
    have hl : p.length + (2 * N + 1) + q.length = (Wt b s).length := by
      rw [← hpq]; simp [hUl]; omega
    refine ⟨p.length + N, by omega, by omega, fun k h1 h2 => ?_⟩
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + N by omega)
    have e1 := h.get s (i := p.length + m) (by omega)
    rw [← hpq, append_assoc, getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      getElem?_append_left (by rw [hUl]; omega), Ud, Bl, ← hN, getElem?_wd _ _ (by omega),
      Option.some_inj] at e1
    rw [zsh_apply, show k + (p.length + N) = ((p.length + m : ℕ) : ℤ) by push_cast; omega, ← e1]
    congr 1; omega
  -- descent
  have key : ∀ k ≤ d, ∀ q, q + k = s → ∃ e : ℤ, 0 ≤ e ∧ e ≤ (Wt b q).length ∧
      (∀ i : ℤ, -(2 ^ (d - k + 1) - 1 : ℕ) ≤ i → i ≤ (2 ^ (d - k + 1) - 1 : ℕ) →
        zsh e (x q) i = (if k = 0 then cpl Kz else Kz) i) ∧ Beg k fun j => Rg x q e j 0 := by
    intro k
    induction k with
    | zero =>
      intro _ q hq
      obtain rfl : q = s := by omega
      refine ⟨c, hc1, hc2, by simpa using hc3, fun i hi => absurd hi (by omega), ?_⟩
      change zsh c (x q) 0 = true
      rw [hc3 0 (by omega) (by omega)]; decide
    | succ k ih =>
      intro hk q hq
      obtain ⟨e, h1, h2, h3, h4⟩ := ih (by omega) (q + 1) (by omega)
      have hN := h.noTri q
      have hR := h.rs0 q
      set C : ℤ → Bool := if k = 0 then cpl Kz else Kz with hC
      have hCN : NoTri C := by
        rw [hC]; split_ifs
        · exact noTri_of_mem_Xs (cpl_mem_Xs Kz_mem_Xs)
        · exact noTri_Kz
      have hCR : IsRS C 0 := by rw [hC]; split_ifs; exacts [IsRS_cplKz, isRS_Kz]
      have hCD : Dz C = Kz := by rw [hC]; split_ifs; exacts [by rw [Dz_cpl, Dz_Kz], Dz_Kz]
      set M := 2 ^ (d - (k + 1) + 1) - 1 with hM
      have hp : 2 ≤ 2 ^ (d - (k + 1) + 1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := d - (k + 1)); omega
      have hMM : 2 ^ (d - k + 1) - 1 = 2 * M + 1 := by
        rw [show d - k + 1 = d - (k + 1) + 1 + 1 by omega, pow_succ]; omega
      rw [hMM] at h3
      have hRS : IsRS (x (q + 1)) e := by
        have : IsRS (zsh e (x (q + 1))) 0 := by
          rw [IsRS, h3 _ (by push_cast; omega) (by push_cast; omega),
            h3 _ (by push_cast; omega) (by push_cast; omega)]
          exact hCR
        simpa using isRS_zsh.1 this
      obtain ⟨e', rfl⟩ := exists_rs_eq hN hR hRS
      have hm := strictMono_rs hN hR
      rw [← Ray.Em.rs_len h q] at h2
      refine ⟨e', hm.le_iff_le.1 (by rwa [rs_zero]), hm.le_iff_le.1 h2, fun i h5 h6 => ?_, ?_⟩
      · have := Dz_agree (hN.zsh _) (isRS_zsh.2 (by simpa using isRS_rs hN hR e')) hCN hCR h3 i h5 h6
        rw [Dz_shift hN hR, h.der, hCD] at this
        rw [this]; simp
      · have h0 : Rg x q e' 0 0 = false := by
          have := Dz_agree (hN.zsh _) (isRS_zsh.2 (by simpa using isRS_rs hN hR e')) hCN hCR h3 0
            (by omega) (by omega)
          rw [Dz_shift hN hR, h.der, hCD] at this
          exact this.trans (by decide)
        have hs : ∀ j, Rg x q e' (j + 1) 0 = Rg x (q + 1) (rs (x (q + 1)) e') j 0 := fun j =>
          congrFun (congrFun (Rg_succ q e') j) 0
        refine ⟨fun i hi => ?_, ?_⟩
        · cases i with
          | zero => exact h0
          | succ i => exact (hs i).trans (h4.1 i (by omega))
        · exact (hs k).trans h4.2
  obtain ⟨e, h1, h2, h3, h4⟩ := key d le_rfl (s - d) (by omega)
  refine ⟨s - d, e, by omega, h1, h2, ?_, h4⟩
  have : IsRS (zsh e (x (s - d))) 0 := by
    rw [IsRS, h3 _ (by simp) (by simp), h3 _ (by simp) (by simp)]
    split_ifs; exacts [IsRS_cplKz, isRS_Kz]
  simpa using isRS_zsh.1 this

/-- **Markers.** For every ray there are a bounded offset `a` and a string `b` such that an occurrence
of `U_d` in the tile `W_s(b)` certifies that `s + a - d` hits `d`. -/
theorem marker_hit (r : R) : ∃ a ≤ 5, ∃ b : ℕ → Bool, ∀ d s, Ud d <:+: Wt b s →
    ∃ q, q + d = s ∧ Hit d (a + q) r := by
  obtain ⟨a, ha, r', hr', h01⟩ := bounded_start r
  obtain ⟨z, hz⟩ := exists_tr r'
  obtain ⟨b, x, hE, hG⟩ := hz.root h01
  refine ⟨a + 1, by omega, b, fun d s hU => ?_⟩
  obtain ⟨q, e, hq, h1, h2, h3, h4⟩ := Ray.Em.decode hE hU
  obtain ⟨ρ, h5, h6⟩ := (hG q e h1 h2).1 h3
  refine ⟨q, hq, ρ, ?_, ?_⟩
  · have := hr'.trans h6
    rwa [show a + 1 + q = a + (q + 1) by omega]
  · have : (fun k => Rg x q e k 0) = ρ := funext fun k => (h5.mem k).2.2
    rwa [this] at h4

end Ray
end DZ
end Kol
