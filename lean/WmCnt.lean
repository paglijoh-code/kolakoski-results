import WmWord

/-!
# structure/self-reading-model, 4.1: counting boundaries and bad cuts (Theorem 1 (a))
-/

namespace Kol.Wm
open Finset

variable {D j1 : ℕ} {X : St}

lemma clog_mm {p : Par} (q : ℕ) : Nat.clog 2 (4*mm p (q+1)) ≤ 10+(p.E+1)*Nat.clog 2 (q+2) := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  calc 4*mm p (q+1) ≤ 4*(130*(q+1+1)^(p.E+1)) := Nat.mul_le_mul_left _ (mm_le _)
    _ ≤ 2^10*(2^Nat.clog 2 (q+2))^(p.E+1) := by
      have := Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by norm_num) (q+2)) (p.E+1)
      rw [show q+1+1 = q+2 by ring]; omega
    _ = _ := by rw [← pow_mul,← pow_add,mul_comm (Nat.clog _ _)]

lemma hh_le {p : Par} (q : ℕ) : hh p q ≤ (40+6*(p.E+1))*(q+1) := by
  have a := clog_mm (p := p) q
  have b : Nat.clog 2 (q+2) ≤ q+2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have c := Nat.mul_le_mul_left (p.E+1) b
  unfold hh; nlinarith

lemma J_le {p : Par} (q : ℕ) : J p q ≤ (40+6*(p.E+1))*q^2 := by
  induction q with
  | zero => simp [J]
  | succ q ih => rw [J]; have := hh_le (p := p) q; nlinarith

/-- The blocks of level j have at least a multiple of (j+1)^D letters. -/
lemma mm_lower (D j1 : ℕ) : ∃ C > 0, ∀ j, (j+1)^D ≤ C*mm (par D j1) (rd (par D j1) j) := by
  refine ⟨(4*(40+6*(2*D+1)))^D,by positivity,fun j => ?_⟩
  obtain ⟨-,b⟩ := rd_spec (par D j1) j
  set q := rd (par D j1) j
  have a := J_le (p := par D j1) (q+1)
  change _ ≤ (40+6*(2*D+1))*(q+1)^2 at a
  calc (j+1)^D ≤ ((40+6*(2*D+1))*(q+1)^2)^D := Nat.pow_le_pow_left (by omega) _
    _ = (40+6*(2*D+1))^D*((q+1)^(2*D)) := by rw [mul_pow,← pow_mul]
    _ ≤ (40+6*(2*D+1))^D*(4^D*mm (par D j1) q) := by
      refine Nat.mul_le_mul_left _ ?_
      have e : mm (par D j1) q = 128+2*q^(2*D+1) := rfl
      rcases Nat.eq_zero_or_pos q with h | h
      · have e0 : 128 ≤ mm (par D j1) q := mm_ge q
        have : 0 < 4^D := by positivity
        have : 1*128 ≤ 4^D*mm (par D j1) q := Nat.mul_le_mul this e0
        rw [h,zero_add,one_pow,← h]; omega
      · calc (q+1)^(2*D) ≤ (2*q)^(2*D) := Nat.pow_le_pow_left (by omega) _
          _ = 4^D*q^(2*D) := by rw [mul_pow,pow_mul 2]; norm_num
          _ ≤ _ := by
            refine Nat.mul_le_mul_left _ ?_
            rw [e]
            have := Nat.pow_le_pow_right h (show 2*D ≤ 2*D+1 by omega)
            omega
    _ = _ := by rw [mul_pow]; ring

lemma sparse {S : Finset ℕ} {m : ℝ} (hm : 0 < m) {N : ℕ} (h : ∀ b ∈ S, b < N)
    (g : ∀ b ∈ S, ∀ b' ∈ S, b < b' → (b:ℝ)+m ≤ b') : (#S : ℝ)*m ≤ N+m := by
  have : #S ≤ #(range (⌊(N:ℝ)/m⌋₊+1)) := by
    refine card_le_card_of_injOn (fun b => ⌊(b:ℝ)/m⌋₊) (fun b hb => ?_) ?_
    · have := h b hb
      refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)))
      gcongr
    · have aux : ∀ b ∈ S, ∀ b' ∈ S, b < b' → ⌊(b:ℝ)/m⌋₊ ≠ ⌊(b':ℝ)/m⌋₊ := by
        intro b hb b' hb' l
        have := g b hb b' hb' l
        have k : (b:ℝ)/m+1 ≤ b'/m := by rw [div_add_one hm.ne']; gcongr
        have := Nat.floor_le_floor k
        rw [Nat.floor_add_one (by positivity)] at this
        omega
      intro b hb b' hb' e
      rcases Nat.lt_trichotomy b b' with q | q | q
      · exact absurd e (aux b hb b' hb' q)
      · exact q
      · exact absurd e.symm (aux b' hb' b hb q)
  rw [card_range] at this
  have k : (#S : ℝ) ≤ N/m+1 := by
    calc (#S : ℝ) ≤ ((⌊(N:ℝ)/m⌋₊+1 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := by push_cast; gcongr; exact Nat.floor_le (by positivity)
  calc _ ≤ ((N:ℝ)/m+1)*m := by gcongr
    _ = _ := by field_simp

lemma log_pow_le (D : ℕ) : ∃ C > 0, ∀ x : ℝ, 1 ≤ x → Real.log x^D ≤ C*√x := by
  refine ⟨(2*(D+1))^D,by positivity,fun x hx => ?_⟩
  have e : (0:ℝ) < 1/(2*(D+1)) := by positivity
  have a := Real.log_le_rpow_div (show 0 ≤ x by linarith) e
  calc Real.log x^D ≤ (x^(1/(2*((D:ℝ)+1)))/(1/(2*(D+1))))^D := pow_le_pow_left₀ (Real.log_nonneg hx) a _
    _ = (2*(D+1))^D*x^((1/(2*((D:ℝ)+1)))*D) := by
      rw [div_div_eq_mul_div,div_one,mul_pow,Real.rpow_mul (by linarith),Real.rpow_natCast]; ring
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity)
      · rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

open Classical in
/-- The number of boundaries below N. -/
noncomputable def cB (X : St) (N : ℕ) : ℕ := #{b ∈ range N | X.B b}

section
variable (h : Full (par D j1) X)
include h

lemma Full.lev (z : ℕ) (hz : 256 ≤ z) : ∃ j, A X.W j ≤ z ∧ z < A X.W (j+1) := by
  obtain ⟨i,-,b⟩ := find_level (W := X.W) (n := z) hz (by have := (h.pre 0).1.A_ge (z+1); omega)
  exact ⟨i,b⟩

lemma Full.nx {z : ℕ} (hz : 256 ≤ z) : ∃ b b', Nx X.B b b' ∧ 256 ≤ b ∧ b ≤ z ∧ z < b' := by
  obtain ⟨j,j1,j2⟩ := h.lev z hz
  obtain ⟨b,b',k,k1,k2,k3,k4⟩ := (h.pre j).nx le_rfl j1 j2
  exact ⟨b,b',k,(A_ge _ _).trans k1,k2,k3⟩

/-- The length of a block is at least a multiple of (log b)^D. -/
lemma Full.gap : ∃ c > 0, ∀ b b', Nx X.B b b' → 256 ≤ b → (b:ℝ)+c*Real.log b^D ≤ b' := by
  obtain ⟨C,C0,hC⟩ := mm_lower D j1
  refine ⟨1/(9^D*C),by positivity,fun b b' k k1 => ?_⟩
  obtain ⟨j,a,b1⟩ := h.lev b k1
  have hb' : b' ≤ A X.W (j+1) := by
    by_contra f
    exact k.2.2.2 _ b1 (by omega) ((h.pre j).bA le_rfl)
  have s := ((h.pre j).size le_rfl k a hb').1
  have l : Real.log b ≤ 9*(j+1) := by
    have : (b:ℝ) ≤ 2^(j+9) := by exact_mod_cast b1.le.trans (A_le _ _)
    calc Real.log b ≤ Real.log (2^(j+9)) := Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) this
      _ = (j+9)*Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (j+9)*1 := by gcongr; linarith [Real.log_two_lt_d9]
      _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have l0 : 0 ≤ Real.log b := Real.log_natCast_nonneg _
  have m : Real.log b^D ≤ 9^D*C*mm (par D j1) (rd (par D j1) j) := by
    calc _ ≤ (9*((j:ℝ)+1))^D := pow_le_pow_left₀ l0 l _
      _ = 9^D*((j:ℝ)+1)^D := mul_pow _ _ _
      _ ≤ 9^D*(C*mm (par D j1) (rd (par D j1) j)) := by gcongr; exact_mod_cast hC j
      _ = _ := by ring
  have s' : (b:ℝ)+mm (par D j1) (rd (par D j1) j) ≤ b' := by exact_mod_cast s
  refine le_trans ?_ s'
  gcongr
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith

/-- The number of boundaries below N is O(N/(log N)^D). -/
theorem Full.nbd : ∃ C > 0, ∀ N : ℕ, 2 ≤ N → (cB X N : ℝ)*Real.log N^D ≤ C*N := by
  classical
  obtain ⟨c,c0,hc⟩ := h.gap
  obtain ⟨C,C0,hC⟩ := log_pow_le D
  refine ⟨258*C+2^D/c+C,by positivity,fun N hN => ?_⟩
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have L0 : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have sq : √(N:ℝ)*√N = N := Real.mul_self_sqrt (by linarith)
  have sq1 : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.2 N1
  set S := {b ∈ range N | X.B b} with hS
  set S1 := S.filter fun b : ℕ => (b:ℝ) ≤ √N ∨ b < 256 with hS1
  set S2 := S.filter fun b : ℕ => ¬ ((b:ℝ) ≤ √N ∨ b < 256) with hS2
  have e : cB X N = #S1+#S2 := by unfold cB; rw [card_filter_add_card_filter_not]
  have a1 : (#S1 : ℝ) ≤ 258*√N := by
    have : S1 ⊆ range (⌊√(N:ℝ)⌋₊+1) ∪ range 256 := by
      intro b hb
      rw [mem_union,mem_range,mem_range]
      rcases (mem_filter.1 hb).2 with q | q
      · exact Or.inl (Nat.lt_succ_of_le (Nat.le_floor q))
      · exact Or.inr q
    have := (card_le_card this).trans (card_union_le _ _)
    rw [card_range,card_range] at this
    have f := Nat.floor_le (Real.sqrt_nonneg (N:ℝ))
    have : (#S1 : ℝ) ≤ (⌊√(N:ℝ)⌋₊:ℝ)+1+256 := by exact_mod_cast this
    linarith
  set m := c*(Real.log N/2)^D with hm
  have m0 : 0 < m := by positivity
  have a2 : (#S2 : ℝ)*m ≤ N+m := by
    refine sparse m0 (fun b hb => mem_range.1 (mem_filter.1 (mem_filter.1 hb).1).1) ?_
    intro b hb b' hb' l
    obtain ⟨hb,q⟩ := mem_filter.1 hb
    obtain ⟨hb',-⟩ := mem_filter.1 hb'
    push Not at q
    obtain ⟨d,d',k,k1,k2,k3,k4⟩ := exists_nx (mem_filter.1 hb).2 (mem_filter.1 hb').2 le_rfl l
    have : d = b := by omega
    subst this
    have g := hc d d' k q.2
    have lg : Real.log N/2 ≤ Real.log d := by
      rw [← Real.log_sqrt (by linarith)]
      exact Real.log_le_log (by linarith) q.1.le
    have : (d':ℝ) ≤ b' := by exact_mod_cast k4
    have : m ≤ c*Real.log d^D := by rw [hm]; gcongr
    linarith
  have a3 : (#S2 : ℝ)*Real.log N^D ≤ 2^D/c*N+Real.log N^D := by
    have : Real.log N^D = 2^D/c*m := by rw [hm,div_pow]; field_simp
    calc _ = 2^D/c*(#S2*m) := by rw [this]; ring
      _ ≤ 2^D/c*(N+m) := by gcongr
      _ = _ := by rw [this]; ring
  have b1 := hC N N1
  have b2 : C*√N ≤ C*N := by gcongr; nlinarith
  rw [e]; push_cast
  calc _ = (#S1:ℝ)*Real.log N^D+#S2*Real.log N^D := by ring
    _ ≤ (258*√N)*(C*√N)+(2^D/c*N+C*N) := by
      refine add_le_add (mul_le_mul a1 b1 (by positivity) (by positivity)) (by linarith)
    _ = 258*C*(√N*√N)+(2^D/c*N+C*N) := by ring
    _ = _ := by rw [sq]; ring

omit h in
open Classical in
/-- The number of bad cuts below N. -/
noncomputable def cBad (W : ℕ → Bool) (N : ℕ) : ℕ := #{p ∈ range N | ¬ Good W p}

/-- Boundaries behind the start begin repaired blocks. -/
lemma Full.blk_at {b : ℕ} (hb : X.B b) (h0 : 384 ≤ b) : ∃ b' s, Nx X.B b b' ∧ Blk X.W (X.β b) b b' s := by
  obtain ⟨b',s,k,-,hs⟩ := (h.pre b).blk_at hb h0 (by have := (h.pre 0).1.A_ge (b+1); omega)
  exact ⟨b',s,k,hs⟩

lemma Full.nx' {z : ℕ} (hz : 384 ≤ z) : ∃ b b', Nx X.B b b' ∧ 384 ≤ b ∧ b ≤ z ∧ z < b' := by
  obtain ⟨b,b',k,k1,k2,k3⟩ := h.nx (z := z) (by omega)
  refine ⟨b,b',k,?_,k2,k3⟩
  by_contra f
  exact k.2.2.2 384 (by omega) (by omega) (((h.pre 0).1.b 384 le_rfl).2 (Or.inr rfl))

lemma Full.P256 : PW X.W 256 = 384 := by rw [← (h.pre 0).1.A1,A_succ]; rfl

/-- 4.1: at most 41 bad cuts for each boundary below 2N. -/
theorem Full.bad_le (N : ℕ) : cBad X.W N ≤ 256+41*cB X (2*N) := by
  classical
  have bl : ∀ b, ∃ b' s, X.B b → 384 ≤ b → Nx X.B b b' ∧ Blk X.W (X.β b) b b' s := by
    intro b
    by_cases c : X.B b ∧ 384 ≤ b
    · obtain ⟨b',s,k⟩ := h.blk_at c.1 c.2; exact ⟨b',s,fun _ _ => k⟩
    · exact ⟨0,0,fun a b => absurd ⟨a,b⟩ c⟩
  choose e s hes using bl
  have ch : ∀ p, ∃ z b c, 256 ≤ p → ¬ Good X.W p → PW X.W p ≤ z ∧ z < PW X.W (p+1) ∧ X.B b ∧ b ≤ z ∧ c < 41 ∧
      b+22 ≤ s b ∧ s b+21 ≤ e b ∧
      ((z < b+21 ∧ c = z-b) ∨ (s b ≤ z ∧ z < s b+9 ∧ c = 21+(z-s b)) ∨
        (z < e b ∧ e b ≤ z+11 ∧ c = 30+(e b-1-z))) := by
    intro p
    by_cases c : 256 ≤ p ∧ ¬ Good X.W p
    swap
    · exact ⟨0,0,0,fun a b => absurd ⟨a,b⟩ c⟩
    obtain ⟨c1,c2⟩ := c
    rw [good_iff] at c2; push Not at c2
    obtain ⟨z,z1,z2,z3⟩ := c2
    have z0 : 384 ≤ z := by
      rw [← h.P256]; exact (PW_strict.monotone c1).trans z1
    obtain ⟨b,b',k,k1,k2,k3⟩ := h.nx' z0
    obtain ⟨k',hs⟩ := hes b k.1 k1
    have s1 := hs.s1; have s2 := hs.s2
    have k4 : z < e b := by
      by_contra f; exact k.2.2.2 (e b) k'.2.2.1 (by omega) k'.2.1
    by_cases d1 : z < b+21
    · exact ⟨z,b,z-b,fun _ _ => ⟨z1,z2,k.1,k2,by omega,s1,s2,Or.inl ⟨d1,rfl⟩⟩⟩
    by_cases d2 : s b ≤ z ∧ z < s b+9
    · exact ⟨z,b,21+(z-s b),fun _ _ => ⟨z1,z2,k.1,k2,by omega,s1,s2,Or.inr (Or.inl ⟨d2.1,d2.2,rfl⟩)⟩⟩
    have d3 : e b ≤ z+11 := by
      by_contra f
      exact z3 (hs.same z (by omega) (by omega) (by omega))
    exact ⟨z,b,30+(e b-1-z),fun _ _ => ⟨z1,z2,k.1,k2,by omega,s1,s2,Or.inr (Or.inr ⟨k4,d3,rfl⟩)⟩⟩
  choose z b c hz using ch
  have key : ∀ p q, 256 ≤ p → 256 ≤ q → ¬ Good X.W p → ¬ Good X.W q → b p = b q → c p = c q → p = q := by
    intro p q p0 q0 hp hq e1 e2
    obtain ⟨a1,a2,-,a4,-,a5,a6,a7⟩ := hz p p0 hp
    obtain ⟨c1,c2,-,c4,-,c5,c6,c7⟩ := hz q q0 hq
    rw [← e1] at c4 c5 c6 c7
    have ez : z p = z q := by omega
    rw [← up_unique a1 a2,← up_unique c1 c2,ez]
  set T := {p ∈ range N | ¬ Good X.W p} with hT
  have s1 : T ⊆ range 256 ∪ T.filter fun p => 256 ≤ p := by
    intro p hp
    rw [mem_union,mem_range,mem_filter]
    rcases Nat.lt_or_ge p 256 with q | q
    · exact Or.inl q
    · exact Or.inr ⟨hp,q⟩
  have s2 : #(T.filter fun p => 256 ≤ p) ≤ #({b ∈ range (2*N) | X.B b} ×ˢ range 41) := by
    refine card_le_card_of_injOn (fun p => (b p,c p)) (fun p hp => ?_) fun p hp q hq ee => ?_
    · obtain ⟨hp,p0⟩ := mem_filter.1 hp
      obtain ⟨p1,p2⟩ := mem_filter.1 hp
      obtain ⟨a1,a2,a3,a4,a5,-⟩ := hz p p0 p2
      have := (PW_le (W := X.W) (p+1))
      have := mem_range.1 p1
      exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 (by change b p < 2*N; omega),a3⟩,mem_range.2 a5⟩)
    · obtain ⟨hp,p0⟩ := mem_filter.1 hp
      obtain ⟨hq,q0⟩ := mem_filter.1 hq
      simp only [Prod.mk.injEq] at ee
      exact key p q p0 q0 (mem_filter.1 hp).2 (mem_filter.1 hq).2 ee.1 ee.2
  have s3 := (card_le_card s1).trans (card_union_le _ _)
  rw [card_product,card_range] at s2
  rw [card_range] at s3
  change #T ≤ 256+41*#({b ∈ range (2*N) | X.B b})
  omega

/-- The cut p is good to depth k. -/
def GoodTo (W : ℕ → Bool) (k p : ℕ) : Prop := ∀ i < k, ∀ q, it W i p ≤ q → q < it W i (p+1) → Good W q

omit h in
open Classical in
/-- The number of cuts below N that are not good to depth k. -/
noncomputable def cBadTo (W : ℕ → Bool) (k N : ℕ) : ℕ := #{p ∈ range N | ¬ GoodTo W k p}

omit h in
lemma badTo_le (W : ℕ → Bool) (k N : ℕ) : cBadTo W k N ≤ ∑ i ∈ range k, cBad W (2^i*N) := by
  classical
  have ch : ∀ i p, ∃ q, (∃ q, it W i p ≤ q ∧ q < it W i (p+1) ∧ ¬ Good W q) →
      it W i p ≤ q ∧ q < it W i (p+1) ∧ ¬ Good W q := by
    intro i p
    by_cases c : ∃ q, it W i p ≤ q ∧ q < it W i (p+1) ∧ ¬ Good W q
    · obtain ⟨q,hq⟩ := c; exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun f => absurd f c⟩
  choose q hq using ch
  have sub : {p ∈ range N | ¬ GoodTo W k p} ⊆ (range k).biUnion fun i =>
      {p ∈ range N | ∃ q, it W i p ≤ q ∧ q < it W i (p+1) ∧ ¬ Good W q} := by
    intro p hp
    obtain ⟨p1,p2⟩ := mem_filter.1 hp
    unfold GoodTo at p2; push Not at p2
    obtain ⟨i,i1,r,r1,r2,r3⟩ := p2
    exact mem_biUnion.2 ⟨i,mem_range.2 i1,mem_filter.2 ⟨p1,r,r1,r2,r3⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
  refine card_le_card_of_injOn (q i) (fun p hp => ?_) fun p hp p' hp' e => ?_
  · obtain ⟨p1,p2⟩ := mem_filter.1 hp
    obtain ⟨a,b,c⟩ := hq i p p2
    have := it_le (W := W) i (p+1)
    have := Nat.mul_le_mul_left (2^i) (show p+1 ≤ N from mem_range.1 p1)
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega),c⟩)
  · obtain ⟨a,b,-⟩ := hq i p (mem_filter.1 hp).2
    obtain ⟨a',b',-⟩ := hq i p' (mem_filter.1 hp').2
    rw [e] at a b
    have := (it_strict (W := W) i).lt_iff_lt.1 (a.trans_lt b')
    have := (it_strict (W := W) i).lt_iff_lt.1 (a'.trans_lt b)
    omega

/-- Theorem 1 (a), first part. -/
theorem Full.bad : ∃ C > 0, ∀ N : ℕ, 2 ≤ N → (cBad X.W N : ℝ)*Real.log N^D ≤ C*N := by
  obtain ⟨C,C0,hC⟩ := h.nbd
  obtain ⟨C',C0',hC'⟩ := log_pow_le D
  refine ⟨256*C'+82*C,by positivity,fun N hN => ?_⟩
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have a : (cBad X.W N : ℝ) ≤ 256+41*cB X (2*N) := by exact_mod_cast h.bad_le N
  have b := hC (2*N) (by omega)
  have l : Real.log N^D ≤ Real.log ((2*N : ℕ):ℝ)^D := by
    refine pow_le_pow_left₀ (Real.log_nonneg N1) (Real.log_le_log (by linarith) ?_) _
    push_cast; linarith
  have d := hC' N N1
  have e : √(N:ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  push_cast at b l
  have l0 : 0 ≤ Real.log (N:ℝ)^D := by have := Real.log_nonneg N1; positivity
  calc _ ≤ (256+41*(cB X (2*N):ℝ))*Real.log N^D := by gcongr
    _ = 256*Real.log N^D+41*(cB X (2*N)*Real.log N^D) := by ring
    _ ≤ 256*(C'*N)+41*(C*(2*N)) := by
      have x1 : Real.log (N:ℝ)^D ≤ C'*N := d.trans (by gcongr)
      have x2 : (cB X (2*N):ℝ)*Real.log N^D ≤ C*(2*N) := le_trans (by gcongr) b
      linarith
    _ = _ := by ring

/-- Theorem 1 (a), second part. -/
theorem Full.badTo : ∃ C > 0, ∀ k N : ℕ, 2 ≤ N → (cBadTo X.W k N : ℝ)*Real.log N^D ≤ C*2^k*N := by
  obtain ⟨C,C0,hC⟩ := h.bad
  refine ⟨C,C0,fun k N hN => ?_⟩
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have a : (cBadTo X.W k N : ℝ) ≤ ∑ i ∈ range k, (cBad X.W (2^i*N) : ℝ) := by exact_mod_cast badTo_le X.W k N
  have l0 : 0 ≤ Real.log (N:ℝ)^D := by have := Real.log_nonneg N1; positivity
  calc _ ≤ (∑ i ∈ range k, (cBad X.W (2^i*N) : ℝ))*Real.log N^D := by gcongr
    _ = ∑ i ∈ range k, (cBad X.W (2^i*N) : ℝ)*Real.log N^D := sum_mul _ _ _
    _ ≤ ∑ i ∈ range k, C*(2^i*N) := by
      refine sum_le_sum fun i _ => ?_
      have p : 1 ≤ 2^i := Nat.one_le_two_pow
      have := hC (2^i*N) (by nlinarith)
      push_cast at this
      refine le_trans ?_ this
      have : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
      gcongr
      nlinarith
    _ = C*N*∑ i ∈ range k, (2:ℝ)^i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ C*N*2^k := by
      gcongr
      rw [geom_sum_eq (by norm_num)]; norm_num
    _ = _ := by ring

end

end Kol.Wm
