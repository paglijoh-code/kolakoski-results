import RmDense

/-! structure/rate-and-morphicity, §6.2: windows of a tile and their images; (K2), Lemmas 7 and 8, (6.6), (6.7). -/
namespace Kol.Rm
open Finset Filter Topology Kol.Lc.Cut
open Kol.Tr (dd gg)
open Kol.Hist (Col)
variable {a b s e p n d L h : ℕ} {ε t τ β : ℝ}

/-- The bias of the factor K(a,b]. -/
noncomputable def bI (a b : ℕ) : ℝ := (dd b-dd a)/((b:ℝ)-a)

lemma bI_mul (h : a < b) : bI a b*((b:ℝ)-a) = dd b-dd a := by
  have : (a:ℝ) < b := by exact_mod_cast h
  exact div_mul_cancel₀ _ (by linarith)

lemma bI_be (h : a ≤ b) : be (seg a b) = bI a b := by
  unfold be bI; rw [Tr.dd_seg h,length_seg,Nat.cast_sub h]

lemma bI_abs (h : a ≤ b) : |bI a b| ≤ 1 := by rw [← bI_be h]; exact be_abs _

lemma bI_psi {q : ℕ} (hq : k q = true) (n : ℕ) : bI (P^[n] q) (P^[n] (q+1)) = psi n (Col q) := by
  rw [psi_be,tileK hq,bI_be ((Tr.it_le n).2 (Nat.le_succ q))]

lemma bI_gg (h : a < b) (β : ℝ) : (bI a b-β)*((b:ℝ)-a) = gg β b-gg β a := by
  rw [sub_mul,bI_mul h]; unfold gg; ring

/-- K(a,b] is a 2-tile of K: an image of a letter 2. -/
def Tile (a b : ℕ) : Prop := ∃ s q, k q = true ∧ a = P^[s] q ∧ b = P^[s] (q+1)

lemma Tile.lt (h : Tile a b) : a < b := by
  obtain ⟨s,q,_,rfl,rfl⟩ := h; exact (Tr.it_lt s).2 (Nat.lt_succ_self q)

lemma Tile.up (h : Tile a b) (i : ℕ) : Tile (P^[i] a) (P^[i] b) := by
  obtain ⟨s,q,hq,rfl,rfl⟩ := h
  exact ⟨i+s,q,hq,(Function.iterate_add_apply ..).symm,(Function.iterate_add_apply ..).symm⟩

/-- (K2) with a given exponent. -/
def K2t (τ : ℝ) : Prop := ∀ t > 0, ∃ C : ℝ, ∀ a b, Tile a b → ∀ n : ℕ, 1 ≤ n → n ≤ b-a →
  (((Ico a b).filter fun s => s+n ≤ b ∧ t ≤ |bI s (s+n)-bI a b|).card:ℝ) ≤ C*(n:ℝ)^(-τ)*((b:ℝ)-a)

/-- **(K2).** -/
def K2 : Prop := ∃ τ > 0, K2t τ

theorem k2_of_F (hF : CondF) (hτ : 0 < τ) : K2t τ := by
  intro t t0
  obtain ⟨C,hC⟩ := five_two hF t0 hτ
  refine ⟨C,?_⟩
  rintro _ _ ⟨H,q,hq,rfl,rfl⟩ n n1 n2
  have l := (Tr.it_le H).2 (Nat.le_succ q)
  have c := hC H n (Col q) n1 (by rw [tileK hq,length_seg]; exact n2)
  rw [bI_psi hq]
  rw [tileK hq,length_seg,Nat.cast_sub l] at c
  refine le_trans (Nat.cast_le.2 ?_) c
  refine card_le_card_of_injOn (fun s => s-P^[H] q) (fun s hs => ?_) (fun x hx y hy e => ?_)
  · obtain ⟨h1,h2,h3⟩ := mem_filter.1 hs
    have h4 := (mem_Ico.1 h1).1
    refine mem_filter.2 ⟨mem_range.2 (by dsimp only; omega),?_⟩
    dsimp only
    have e : ((seg (P^[H] q) (P^[H] (q+1))).drop (s-P^[H] q)).take n = seg s (s+n) := by
      rw [← seg_append h4 (show s ≤ P^[H] (q+1) by omega)]
      rw [List.drop_append_of_le_length (by rw [length_seg]),List.drop_eq_nil_of_le (by rw [length_seg]),
        List.nil_append,← seg_append (Nat.le_add_right s n) h2]
      exact List.take_left' (by rw [length_seg]; omega)
    rw [e,bI_be (Nat.le_add_right s n)]; exact h3
  · have h1 := (mem_Ico.1 (mem_filter.1 hx).1).1
    have h2 := (mem_Ico.1 (mem_filter.1 hy).1).1
    dsimp only at e; omega

lemma tele (f : ℕ → ℝ) (d m : ℕ) : ∑ s ∈ range m, (f (s+d)-f s) = ∑ i ∈ range d, (f (m+i)-f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    have := sum_range_sub (fun i => f (m+i)) d
    rw [← add_zero m] at this ⊢
    simp only [add_zero] at this ⊢
    rw [← this,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show m+1+i = m+(i+1) by omega]; ring

/-- **Lemma 7 (trimming)** for factors of K. -/
theorem lemma_seven (hβ : |β| ≤ 1) (t0 : 0 < t) (h : t ≤ |bI p (p+n)-β|) (d1 : 1 ≤ d) (d2 : 16*(d:ℝ) ≤ t*n) :
    t*n/8 ≤ ((range n).filter fun s => s+d ≤ n ∧ t/2 ≤ |bI (p+s) (p+s+d)-β|).card := by
  have d0 : (1:ℝ) ≤ d := by exact_mod_cast d1
  have t2 : t ≤ 2 := h.trans ((abs_sub _ _).trans (by linarith [bI_abs (Nat.le_add_right p n)]))
  have dn : d ≤ n := by
    have : (d:ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact_mod_cast this
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' dn
  set G : ℕ → ℝ := fun x => gg β (p+x) with hG
  have Gd (x y : ℕ) (l : x ≤ y) : |G y-G x| ≤ 2*((y:ℝ)-x) := by
    have := Tr.gg_seg hβ (Nat.add_le_add_left l p)
    push_cast at this; simpa only [add_sub_add_left_eq_sub] using this
  have win (s : ℕ) : (bI (p+s) (p+s+d)-β)*d = G (s+d)-G s := by
    have := bI_gg (show p+s < p+s+d by omega) β
    push_cast at this
    rw [show (p:ℝ)+s+d-(p+s) = d by ring] at this
    rw [this,hG]; simp only [add_assoc]
  set B := (range (m+d)).filter fun s => s+d ≤ m+d ∧ t/2 ≤ |bI (p+s) (p+s+d)-β| with hB
  -- upper bound for the sum
  have up : |∑ s ∈ range m, (G (s+d)-G s)| ≤ (B.card:ℝ)*(2*d)+m*(t/2*d) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have pt : ∀ s ∈ range m, |G (s+d)-G s| ≤ (if s ∈ B then 2*(d:ℝ) else 0)+t/2*d := by
      intro s hs
      have hs := mem_range.1 hs
      have pos : 0 ≤ t/2*(d:ℝ) := by positivity
      by_cases c : s ∈ B
      · rw [ite_eq_left c]
        have := Gd s (s+d) (by omega)
        push_cast at this; linarith
      · rw [ite_eq_right c,zero_add,← win,abs_mul,Nat.abs_cast]
        refine mul_le_mul_of_nonneg_right (le_of_lt ?_) (by linarith)
        by_contra g
        exact c (mem_filter.2 ⟨mem_range.2 (by omega),by omega,not_lt.1 g⟩)
    refine (sum_le_sum pt).trans ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
    have : ((range m).filter fun s => s ∈ B).card ≤ B.card :=
      card_le_card fun s hs => (mem_filter.1 hs).2
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 this) (show (0:ℝ) ≤ 2*d by linarith)
    linarith
  have low : |(d:ℝ)*(G (m+d)-G 0)-∑ s ∈ range m, (G (s+d)-G s)| ≤ d*(4*d) := by
    have e : (d:ℝ)*(G (m+d)-G 0)-∑ i ∈ range d, (G (m+i)-G i) =
        ∑ i ∈ range d, (G (m+d)-G 0-(G (m+i)-G i)) := by
      simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]; ring
    rw [tele,e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have c := sum_le_card_nsmul (range d) (fun i => |G (m+d)-G 0-(G (m+i)-G i)|) (4*(d:ℝ)) ?_
    · rwa [card_range,nsmul_eq_mul] at c
    intro i hi
    have hi := mem_range.1 hi
    have a1 := Gd (m+i) (m+d) (by omega)
    have a2 := Gd 0 i (by omega)
    have a3 := abs_add_le (G (m+d)-G (m+i)) (G i-G 0)
    rw [show G (m+d)-G 0-(G (m+i)-G i) = G (m+d)-G (m+i)+(G i-G 0) by ring]
    have i1 : (i:ℝ) ≤ d := by exact_mod_cast hi.le
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    push_cast at a1 a2
    linarith
  have tot : t*((m+d:ℕ):ℝ) ≤ |G (m+d)-G 0| := by
    have := bI_gg (show p < p+(m+d) by omega) β
    rw [show ((p+(m+d):ℕ):ℝ)-p = ((m+d:ℕ):ℝ) by push_cast; ring] at this
    change _ = G (m+d)-G 0 at this
    rw [← this,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  have key : (d:ℝ)*|G (m+d)-G 0| ≤ d*(4*d)+((B.card:ℝ)*(2*d)+m*(t/2*d)) := by
    have := abs_sub_abs_le_abs_sub ((d:ℝ)*(G (m+d)-G 0)) (∑ s ∈ range m, (G (s+d)-G s))
    rw [abs_mul,Nat.abs_cast] at this
    linarith
  have key2 : |G (m+d)-G 0| ≤ 4*d+(B.card:ℝ)*2+m*(t/2) := by
    refine le_of_mul_le_mul_left (key.trans (le_of_eq (by ring))) (show (0:ℝ) < d by linarith)
  push_cast at tot d2 ⊢
  nlinarith

/-- One step down: the image of a word against the image of its tile. -/
lemma one_step (e4 : ε ≤ 1/4) (e0 : 0 < ε) (ab : a+8 ≤ b) (se : s < e) (h : |bI s e-bI a b| < ε) :
    (5/4-ε/2)*((e:ℝ)-s) ≤ (P e:ℝ)-P s ∧
      (1-2*ε/5)*((e:ℝ)-s)*((P b:ℝ)-P a) ≤ ((P e:ℝ)-P s)*((b:ℝ)-a) := by
  have u0 : (0:ℝ) < (e:ℝ)-s := sub_pos.2 (by exact_mod_cast se)
  have T0 : (8:ℝ) ≤ (b:ℝ)-a := by have : ((a+8:ℕ):ℝ) ≤ b := Nat.cast_le.2 ab
                                  push_cast at this; linarith
  have f (x y : ℕ) (l : x < y) : (P y:ℝ)-P x = ((y:ℝ)-x)*((3+bI x y)/2) := by
    have h1 := Tr.P_dd x
    have h2 := Tr.P_dd y
    have h3 := bI_mul l
    linear_combination (h2-h1)/2-h3/2
  have g : (5/4:ℝ) ≤ (3+bI a b)/2 := by
    have := P_growth (show a ≤ b by omega)
    have r : (4:ℝ)*((b:ℝ)-a) ≤ 3*((P b:ℝ)-P a)+2 := by
      rw [← Nat.cast_sub (show a ≤ b by omega),← Nat.cast_sub (P_mono (show a ≤ b by omega))]
      exact_mod_cast this
    rw [f a b (by omega)] at r
    by_contra c
    push Not at c
    nlinarith
  rw [f a b (by omega),f s e se]
  have hh := (abs_lt.1 h).1
  constructor
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) u0.le
  · have k1 : (1-2*ε/5)*((3+bI a b)/2) ≤ (3+bI s e)/2 := by nlinarith
    have := mul_le_mul_of_nonneg_left k1 (mul_nonneg u0.le (show (0:ℝ) ≤ (b:ℝ)-a by linarith))
    linarith

/-- The distance of the h-th images. -/
noncomputable def Dv (a b L h s : ℕ) : ℝ := |bI (P^[h] s) (P^[h] (s+L))-bI (P^[h] a) (P^[h] b)|

lemma big_up (ab : a+8 ≤ b) (h : ℕ) : P^[h] a+8 ≤ P^[h] b := by
  induction h with
  | zero => exact ab
  | succ h ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (PL.P_add_le _ _).trans (P_mono ih)

lemma many_steps (e4 : ε ≤ 1/4) (e0 : 0 < ε) (ab : a+8 ≤ b) (L0 : 1 ≤ L) (hD : ∀ i < h, Dv a b L i s < ε) :
    (5/4-ε/2)^h*L ≤ (P^[h] (s+L):ℕ)-(P^[h] s:ℕ) ∧
      (1-2*ε/5)^h*L*((P^[h] b:ℕ)-(P^[h] a:ℕ)) ≤ ((P^[h] (s+L):ℕ)-(P^[h] s:ℕ))*((b:ℝ)-a) := by
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨i1,i2⟩ := ih fun i hi => hD i (by omega)
    obtain ⟨j1,j2⟩ := one_step e4 e0 (big_up ab h) ((Tr.it_lt h).2 (show s < s+L by omega)) (hD h (Nat.lt_succ_self h))
    have T0 : (0:ℝ) < (P^[h] b:ℕ)-(P^[h] a:ℕ) := by
      have : ((P^[h] a+8:ℕ):ℝ) ≤ (P^[h] b:ℕ) := Nat.cast_le.2 (big_up ab h)
      push_cast at this; linarith
    have T1 : (0:ℝ) < (P^[h+1] b:ℕ)-(P^[h+1] a:ℕ) := by
      have : ((P^[h+1] a+8:ℕ):ℝ) ≤ (P^[h+1] b:ℕ) := Nat.cast_le.2 (big_up ab (h+1))
      push_cast at this; linarith
    have B0 : (0:ℝ) < (b:ℝ)-a := by
      have : ((a+8:ℕ):ℝ) ≤ b := Nat.cast_le.2 ab
      push_cast at this; linarith
    rw [← Function.iterate_succ_apply' P,← Function.iterate_succ_apply' P] at j1
    rw [← Function.iterate_succ_apply' P,← Function.iterate_succ_apply' P,← Function.iterate_succ_apply' P,
      ← Function.iterate_succ_apply' P] at j2
    constructor
    · refine le_trans ?_ j1
      have := mul_le_mul_of_nonneg_left i1 (show 0 ≤ 5/4-ε/2 by linarith)
      rw [pow_succ]; linarith
    · refine le_of_mul_le_mul_right ?_ T0
      have r0 : 0 ≤ 1-2*ε/5 := by linarith
      have m1 := mul_le_mul_of_nonneg_left i2 (mul_nonneg r0 T1.le)
      have m2 := mul_le_mul_of_nonneg_left j2 B0.le
      rw [pow_succ]; linarith

/-- r(ε). -/
noncomputable def rr' (ε τ : ℝ) : ℝ := (1-2*ε/5)⁻¹*(5/4-ε/2)^(-τ)

/-- **Lemma 8 (first failures).** -/
theorem lemma_eight (hK : K2t τ) (hτ : 0 < τ) (e4 : ε ≤ 1/4) (e0 : 0 < ε) (t0 : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L → ∀ a b, Tile a b → a+8 ≤ b → ∀ h : ℕ, 16 ≤ t*L*(5/4-ε/2)^h →
      (((Ico a b).filter fun s => s+L ≤ b ∧ (∀ i < h, Dv a b L i s < ε) ∧ t ≤ Dv a b L h s).card:ℝ) ≤
        C*(L:ℝ)^(-τ)*rr' ε τ^h*((b:ℝ)-a) := by
  obtain ⟨C0,h0⟩ := hK (t/2) (by positivity)
  let C := max C0 0
  have C1 : 0 ≤ C := le_max_right _ _
  refine ⟨8*C/t*(t/32)^(-τ),by positivity,fun L L1 a b hT ab h hh => ?_⟩
  set Bd := (Ico a b).filter fun s => s+L ≤ b ∧ (∀ i < h, Dv a b L i s < ε) ∧ t ≤ Dv a b L h s with hBd
  have B0 : (0:ℝ) < (b:ℝ)-a := sub_pos.2 (by exact_mod_cast hT.lt)
  have κ0 : 0 < 5/4-ε/2 := by linarith
  have ρ0 : 0 < 1-2*ε/5 := by linarith
  have L0 : (0:ℝ) < L := by exact_mod_cast L1
  have r0 : 0 ≤ rr' ε τ := mul_nonneg (inv_nonneg.2 ρ0.le) (Real.rpow_nonneg κ0.le _)
  rcases Bd.eq_empty_or_nonempty with em | ⟨s0,hs0⟩
  · rw [em]; simp only [card_empty,Nat.cast_zero]; positivity
  set x := t*L*(5/4-ε/2)^h/16 with hx
  have x1 : 1 ≤ x := by rw [hx]; linarith
  set d := ⌊x⌋₊ with hd
  have d1 : 1 ≤ d := Nat.one_le_floor_iff _ |>.2 x1
  have dx : (d:ℝ) ≤ x := Nat.floor_le (by linarith)
  have xd : x/2 ≤ d := by have := Nat.lt_floor_add_one x
                          have : (1:ℝ) ≤ d := by exact_mod_cast d1
                          linarith
  set Th : ℝ := (P^[h] b:ℕ)-(P^[h] a:ℕ) with hTh
  have Th0 : 0 < Th := sub_pos.2 (Nat.cast_lt.2 (hT.up h).lt)
  -- windows found inside the image of a counted word
  let W := (Ico (P^[h] a) (P^[h] b)).filter fun y => y+d ≤ P^[h] b ∧ t/2 ≤ |bI y (y+d)-bI (P^[h] a) (P^[h] b)|
  let R : ℕ → ℕ → Prop := fun s y => P^[h] s ≤ y ∧ y+d ≤ P^[h] (s+L)
  classical
  have each : ∀ s ∈ Bd, t/8*((1-2*ε/5)^h*L*Th/((b:ℝ)-a)) ≤ ((bipartiteAbove R W s).card:ℝ) ∧ d ≤ P^[h] b-P^[h] a := by
    intro s hs
    obtain ⟨s1,s2,s3,s4⟩ := mem_filter.1 hs
    have s1 := (mem_Ico.1 s1).1
    obtain ⟨m1,m2⟩ := many_steps e4 e0 ab L1 s3
    have l1 := (Tr.it_le h).2 s1
    have l2 := (Tr.it_le h).2 s2
    have l3 := (Tr.it_le h).2 (Nat.le_add_right s L)
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le l3
    have nr : ((P^[h] (s+L):ℕ):ℝ)-(P^[h] s:ℕ) = n := by rw [hn]; push_cast; ring
    rw [nr] at m1 m2
    have d2 : 16*(d:ℝ) ≤ t*n := by
      have := mul_le_mul_of_nonneg_left m1 t0.le
      rw [hx] at dx; linarith
    unfold Dv at s4
    rw [hn] at s4
    have t2 : t ≤ 2 := s4.trans ((abs_sub _ _).trans (by
      linarith [bI_abs (Nat.le_add_right (P^[h] s) n),bI_abs (hT.up h).lt.le]))
    have dn : d ≤ n := by
      have : (d:ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact_mod_cast this
    have sv := lemma_seven (bI_abs (hT.up h).lt.le) t0 s4 d1 d2
    refine ⟨le_trans ?_ (sv.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun j => P^[h] s+j) ?_ ?_))),by omega⟩
    · have : (1-2*ε/5)^h*L*Th/((b:ℝ)-a) ≤ n := (div_le_iff₀ B0).2 m2
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ t/8 by positivity)
      linarith
    · intro j hj
      obtain ⟨j1,j2,j3⟩ := mem_filter.1 hj
      have j1 := mem_range.1 j1
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Ico.2 ⟨by dsimp only; omega,by dsimp only; omega⟩,by dsimp only; omega,j3⟩,?_,?_⟩
      · dsimp only; omega
      · dsimp only; rw [hn]; omega
    · intro x _ y _ e
      dsimp only at e; omega
  have few : ∀ y ∈ W, (bipartiteBelow R Bd y).card ≤ L := by
    intro y _
    obtain ⟨z,z1,z2⟩ := cov h y
    have : bipartiteBelow R Bd y ⊆ Ico (z+1-L) (z+1) := by
      intro s hs
      obtain ⟨_,r1,r2⟩ := mem_filter.1 hs
      have a1 : s < z+1 := (Tr.it_lt h).1 (by omega)
      have a2 : z < s+L := (Tr.it_lt h).1 (by omega)
      exact mem_Ico.2 ⟨by omega,a1⟩
    exact (card_le_card this).trans (by rw [Nat.card_Ico]; omega)
  have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := Bd) (t := W)
  have c1 : (Bd.card:ℝ)*(t/8*((1-2*ε/5)^h*L*Th/((b:ℝ)-a))) ≤ (W.card:ℝ)*L := by
    calc _ ≤ ∑ s ∈ Bd, ((bipartiteAbove R W s).card:ℝ) := by
          rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun s hs => (each s hs).1
      _ = ((∑ y ∈ W, (bipartiteBelow R Bd y).card:ℕ):ℝ) := by rw [← dbl]; push_cast; rfl
      _ ≤ _ := by
          have := sum_le_card_nsmul W _ L few
          rw [smul_eq_mul] at this
          exact_mod_cast this
  have c2 : (W.card:ℝ) ≤ C*(d:ℝ)^(-τ)*Th := by
    refine (h0 _ _ (hT.up h) d d1 (each s0 hs0).2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)) Th0.le
  have c3 : (d:ℝ)^(-τ) ≤ (t/32)^(-τ)*(L:ℝ)^(-τ)*((5/4-ε/2)^(-τ))^h := by
    rw [Real.rpow_pow_comm κ0.le,← Real.mul_rpow (by positivity) L0.le,← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [hx] at xd; linarith
  have c4 : (Bd.card:ℝ)*(t/8*((1-2*ε/5)^h*L*Th/((b:ℝ)-a))) ≤
      C*((t/32)^(-τ)*(L:ℝ)^(-τ)*((5/4-ε/2)^(-τ))^h)*Th*L := by
    refine c1.trans (mul_le_mul_of_nonneg_right (c2.trans ?_) L0.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c3 C1) Th0.le
  have pos : 0 < t/8*((1-2*ε/5)^h*L*Th/((b:ℝ)-a)) := by positivity
  refine le_of_mul_le_mul_right (c4.trans (le_of_eq ?_)) pos
  unfold rr'
  rw [mul_pow,inv_pow]
  generalize ((5/4-ε/2)^(-τ))^h = z
  have ρh : (1-2*ε/5)^h ≠ 0 := (pow_pos ρ0 h).ne'
  generalize (1-2*ε/5)^h = y at *
  field_simp

lemma rate_lt (hτ : 0 < τ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), rr' ε τ < 1 := by
  have c : ContinuousAt (fun ε : ℝ => rr' ε τ) 0 := by
    unfold rr'
    refine ContinuousAt.mul (ContinuousAt.inv₀ (f := fun ε : ℝ => 1-2*ε/5) (by fun_prop) (by norm_num)) ?_
    exact ContinuousAt.rpow_const (by fun_prop) (.inl (by norm_num))
  have v : rr' 0 τ < 1 := by
    unfold rr'
    have := Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 5/4 by norm_num) (neg_lt_zero.2 hτ)
    simpa using this
  exact (c.eventually_lt continuousAt_const v).filter_mono nhdsWithin_le_nhds

/-- A choice of ε below a given bound. -/
lemma pick (hτ : 0 < τ) {x : ℝ} (x0 : 0 < x) : ∃ ε, 0 < ε ∧ ε ≤ 1/4 ∧ ε ≤ x ∧ rr' ε τ < 1 := by
  obtain ⟨ε,h1,h2,h3⟩ := ((rate_lt hτ).and ((Ioc_mem_nhdsGT (show (0:ℝ) < min (1/4) x by positivity)))).exists
  exact ⟨ε,h2,h3.trans (min_le_left _ _),h3.trans (min_le_right _ _),h1⟩

/-- **(6.6) and (6.7)**: starts of words of L letters which never fail. -/
theorem starts (hK : K2t τ) (hτ : 0 < τ) (e4 : ε ≤ 1/4) (e0 : 0 < ε) (hr : rr' ε τ < 1) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ H : ℕ → ℕ, ∀ a b, Tile a b → a+max 8 (2*L) ≤ b → ∃ s, a ≤ s ∧ s+L ≤ b ∧
      (∀ h, Dv a b L h s < ε) ∧ ∀ i h, H i ≤ h → Dv a b L h s < ε/(i+1) := by
  set r := rr' ε τ with hrd
  have κ1 : 1 < 5/4-ε/2 := by linarith
  have r0 : 0 ≤ r := mul_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have q0 : 0 < 1-r := by linarith
  have ti (i : ℕ) : 0 < ε/((i:ℝ)+1) := by positivity
  choose C C0 hC using fun i : ℕ => lemma_eight hK hτ e4 e0 (ti i)
  obtain ⟨L,L1,L2,L3⟩ : ∃ L : ℕ, 1 ≤ L ∧ 16 ≤ ε*L ∧ C 0*(L:ℝ)^(-τ)/(1-r) ≤ 1/8 := by
    have a1 : Tendsto (fun L : ℕ => C 0*(L:ℝ)^(-τ)/(1-r)) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop hτ).comp tendsto_natCast_atTop_atTop).const_mul (C 0)).div_const (1-r)
    have a2 : Tendsto (fun L : ℕ => ε*(L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop e0
    obtain ⟨L,h1,h2,h3⟩ := ((eventually_ge_atTop 1).and ((a2.eventually_ge_atTop 16).and
      (a1.eventually (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num))))).exists
    exact ⟨L,h1,h2,h3⟩
  have L0 : (0:ℝ) < L := by exact_mod_cast L1
  have ex (i : ℕ) : ∃ m : ℕ, (i = 0 → m = 0) ∧ (∀ h, m ≤ h → 16 ≤ ε/((i:ℝ)+1)*L*(5/4-ε/2)^h) ∧
      C i*(L:ℝ)^(-τ)*(r^m/(1-r)) ≤ 1/8*(1/2)^i := by
    by_cases i0 : i = 0
    · subst i0
      refine ⟨0,fun _ => rfl,fun h _ => ?_,?_⟩
      · have := one_le_pow₀ (n := h) κ1.le
        rw [Nat.cast_zero,zero_add,div_one]
        nlinarith
      · rw [pow_zero,pow_zero,mul_one_div]; linarith
    · have a1 : Tendsto (fun h : ℕ => ε/((i:ℝ)+1)*L*(5/4-ε/2)^h) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt κ1).const_mul_atTop (mul_pos (ti i) L0)
      have a2 : Tendsto (fun m : ℕ => C i*(L:ℝ)^(-τ)*(r^m/(1-r))) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 hr).div_const (1-r)).const_mul (C i*(L:ℝ)^(-τ))
      obtain ⟨m,h1,h2⟩ := ((eventually_forall_ge_atTop.2 (a1.eventually_ge_atTop 16)).and
        (a2.eventually (ge_mem_nhds (show (0:ℝ) < 1/8*(1/2)^i by positivity)))).exists
      exact ⟨m,fun e => absurd e i0,h1,h2⟩
  choose H H0 H1 H2 using ex
  refine ⟨L,L1,H,fun a b hT ab => ?_⟩
  have B0 : (0:ℝ) < (b:ℝ)-a := sub_pos.2 (by exact_mod_cast hT.lt)
  let F : ℕ × ℕ → Finset ℕ := fun v => (Ico a b).filter fun s =>
    s+L ≤ b ∧ (∀ i < v.2, Dv a b L i s < ε) ∧ ε/((v.1:ℝ)+1) ≤ Dv a b L v.2 s
  let St := Ico a (b-L+1)
  by_contra no
  have bad : ∀ s ∈ St, ∃ v : ℕ × ℕ, H v.1 ≤ v.2 ∧ s ∈ F v := by
    intro s hs
    have hs := mem_Ico.1 hs
    have s1 : s ∈ Ico a b := mem_Ico.2 ⟨hs.1,by omega⟩
    by_cases c : ∃ h, ε ≤ Dv a b L h s
    · classical
      refine ⟨(0,Nat.find c),by dsimp only; rw [H0 0 rfl]; exact Nat.zero_le _,mem_filter.2 ⟨s1,by omega,
        fun i hi => not_le.1 (Nat.find_min c hi),?_⟩⟩
      have := Nat.find_spec c
      dsimp only; rwa [Nat.cast_zero,zero_add,div_one]
    · push Not at c
      by_contra g
      refine no ⟨s,hs.1,by omega,c,fun i h hi => not_le.1 fun l => g ⟨(i,h),hi,mem_filter.2 ⟨s1,by omega,
        fun j _ => c j,l⟩⟩⟩
  choose! w w1 w2 using bad
  obtain ⟨I,hI⟩ := (St.image w).image Prod.fst |>.exists_nat_subset_range
  obtain ⟨J,hJ⟩ := (St.image w).image Prod.snd |>.exists_nat_subset_range
  have sub : St ⊆ (range I).biUnion fun i => (Ico (H i) J).biUnion fun h => F (i,h) := by
    intro s hs
    have i1 := mem_range.1 (hI (mem_image_of_mem Prod.fst (mem_image_of_mem w hs)))
    have i2 := mem_range.1 (hJ (mem_image_of_mem Prod.snd (mem_image_of_mem w hs)))
    exact mem_biUnion.2 ⟨(w s).1,mem_range.2 i1,mem_biUnion.2 ⟨(w s).2,mem_Ico.2 ⟨w1 s hs,i2⟩,w2 s hs⟩⟩
  have cnt : (St.card:ℝ) ≤ ∑ i ∈ range I, 1/8*(1/2)^i*((b:ℝ)-a) := by
    refine (Nat.cast_le.2 ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)))).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Nat.cast_sum]
    calc _ ≤ ∑ h ∈ Ico (H i) J, C i*(L:ℝ)^(-τ)*((b:ℝ)-a)*r^h := sum_le_sum fun h hh => by
          refine (hC i L L1 a b hT (by omega) h (H1 i h (mem_Ico.1 hh).1)).trans (le_of_eq (by ring))
      _ = C i*(L:ℝ)^(-τ)*((b:ℝ)-a)*∑ h ∈ Ico (H i) J, r^h := by rw [mul_sum]
      _ ≤ C i*(L:ℝ)^(-τ)*((b:ℝ)-a)*(r^(H i)/(1-r)) := by
          refine mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one r0 hr) ?_
          have := C0 i
          positivity
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right (H2 i) B0.le; linarith
  have geo : ∑ i ∈ range I, (1/2:ℝ)^i ≤ 2 := by
    have := geom_sum_Ico_le_of_lt_one (x := (1/2:ℝ)) (m := 0) (n := I) (by norm_num) (by norm_num)
    rw [← range_eq_Ico] at this; norm_num at this ⊢; exact this
  rw [← sum_mul,← mul_sum] at cnt
  have : (St.card:ℝ) ≤ 1/4*((b:ℝ)-a) := cnt.trans (mul_le_mul_of_nonneg_right (by linarith) B0.le)
  have sc : (b:ℝ)-a ≤ 2*St.card := by
    rw [← Nat.cast_sub hT.lt.le]
    have : b-a ≤ 2*St.card := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  linarith

end Kol.Rm
