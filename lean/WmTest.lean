import WmMark
import WmCoin

/-!
# structure/self-reading-model, Section 5: some choice of the bits of a level passes all tests
-/

namespace Kol.Wm
open Finset

variable {p : Par} {X X' : St} {n : ℕ}

variable (p) in
/-- The two inequalities between the numbers of the construction that the tests need. -/
structure Num : Prop where
  one : ∀ j ≥ p.j1, ∀ M : ℕ, ((4:ℝ)/3)^j ≤ M → M ≤ 2^(j+10) →
    (((dep p j+1)*(2*2^(dep p j+1))*(M+1) : ℕ) : ℝ)*
      (2*Real.exp (-(((M:ℝ)/((j:ℝ)+1)^p.D)^2/(2*(hi p j*M))))) < 1/2
  two : ∀ j ≥ p.j1, hi p j*(2*j+24)+30 ≤ (j+2)^p.K

lemma Opn.congr {N y : ℕ} {B B' : ℕ → Prop} (g : ∀ z ≤ N, B z ↔ B' z) (hN : B N) (hy : y < N) :
    Opn B y ↔ Opn B' y := by
  constructor
  · rintro ⟨b,b',⟨h1,h2,h3,h4⟩,h5,h6⟩
    have : b' ≤ N := by
      by_contra f
      exact h4 N (by omega) (by omega) hN
    exact ⟨b,b',⟨(g _ (by omega)).1 h1,(g _ this).1 h2,h3,fun c c1 c2 hc => h4 c c1 c2 ((g _ (by omega)).2 hc)⟩,h5,h6⟩
  · rintro ⟨b,b',⟨h1,h2,h3,h4⟩,h5,h6⟩
    have : b' ≤ N := by
      by_contra f
      exact h4 N (by omega) (by omega) ((g _ le_rfl).1 hN)
    exact ⟨b,b',⟨(g _ (by omega)).2 h1,(g _ this).2 h2,h3,fun c c1 c2 hc => h4 c c1 c2 ((g _ (by omega)).1 hc)⟩,h5,h6⟩

lemma it_congr' {W W' : ℕ → Bool} {N : ℕ} (h : ∀ i < N, W i = W' i) (i x : ℕ) (hx : it W i x ≤ N) :
    it W i x = it W' i x := by
  rcases i with _ | i
  · rfl
  · exact it_congr h i x ((it_mono_left (by omega) x).trans hx)

lemma Tst.congr {j : ℕ} (h : Tst p X j) (g : Ag (A X.W (j+2)) X X') (hN : X.B (A X.W (j+2))) :
    Tst p X' j := by
  set N := A X.W (j+2) with hNd
  have gw : ∀ z < N, X.W z = X'.W z := fun z hz => (g.1 z hz).1
  have eA : ∀ i ≤ j+2, A X'.W i = A X.W i := fun i hi => (g.A_eq' (A_mono _ hi)).symm
  constructor
  · intro i i1 i2 a u q
    have t := h.one i i1 i2 a u q
    rw [eA _ le_rfl]
    have e : tset X' j i a u q = tset X j i a u q := by
      ext x
      simp only [tset,mem_filter,mem_range]
      rw [eA _ (by omega),eA _ (by omega)]
      refine and_congr_right fun _ => and_congr_right fun x1 => and_congr_right fun x2 => ?_
      obtain ⟨r1,r2⟩ := it_range x1 x2 i
      rw [show j+1-i+i+1 = j+2 by omega] at r2
      have r3 : x < N := (le_it i x).trans_lt r2
      rw [← gw x r3,← it_congr' gw i x r2.le,← Opn.congr g.2 hN r2]
      refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun m hm => ?_
      rw [← it_congr' gw m x ((it_mono_left hm x).trans r2.le)]
    rw [e]
    convert t using 2
    refine sum_congr rfl fun x hx => ?_
    simp only [tset,mem_filter,mem_range] at hx
    obtain ⟨r1,r2⟩ := it_range hx.2.1 hx.2.2.1 i
    rw [show j+1-i+i+1 = j+2 by omega] at r2
    rw [it_congr gw i x r2.le]
  · intro x e
    rw [eA _ (by omega),eA _ le_rfl]
    intro x1 x2 e1 e2
    obtain ⟨z,z1,z2⟩ := h.two x e x1 x2 e1 e2
    exact ⟨z,z1,by rwa [← gw _ (by omega),← gw _ (by omega)]⟩

lemma sum_sg_congr {ι : Type} {s : Finset ι} {f g : ι → Bool} (h : ∀ i ∈ s, f i = g i) :
    ∑ i ∈ s, sg (f i) = ∑ i ∈ s, sg (g i) := sum_congr rfl fun i hi => by rw [h i hi]

/-- Section 5: some choice of the bits of the level n+1 passes both lists of tests. -/
theorem Pre.choose_bits (h : Pre p X n) (hp : Num p) (hn : p.j1 ≤ n) :
    ∃ X' : St, Ag (A X.W (n+1)) X X' ∧ Pre p X' (n+1) ∧ Tst p X' n := by
  classical
  obtain ⟨F,kap,lam,ex⟩ := h.next
  set N := A X.W (n+1) with hN
  set M := A X.W (n+2) with hM
  have M0 : 0 < M := (by norm_num : 0 < 256).trans_le (A_ge _ _)
  have e2 : ∀ Y, Ag N X Y → A Y.W (n+2) = M := fun Y g => (g.A_eq le_rfl).symm
  have e1 : ∀ Y, Ag N X Y → ∀ i ≤ n+1, A Y.W i = A X.W i := fun Y g i hi => (g.A_eq' (A_mono _ hi)).symm
  have eN : ∀ Y, Ag N X Y → A Y.W (n+1) = N := fun Y g => (g.A_eq' le_rfl).symm
  set xt : (Fin M → Bool) → ℕ → Bool := fun β y => if hy : y < M then β ⟨y,hy⟩ else false with hxt
  have xt1 : ∀ β (i : Fin M), xt β i = β i := fun β i => by simp [hxt]
  choose Y g P' hB hβ hlet using fun β => ex (xt β)
  -- facts on F
  obtain ⟨Y0,g0,P0,B0,-⟩ := ex fun _ => false
  have FN : F N := by rw [← B0,← eN _ g0]; exact P0.bA (by omega)
  have FM : F M := by rw [← B0,← e2 _ g0]; exact P0.bA (by omega)
  have FS : ∀ b b', Nx F b b' → N ≤ b → b' ≤ M → b' ≤ b+hi p n := fun b b' k k1 k2 => by
    have := P0.size (j := n+1) (b := b) (b' := b') le_rfl (by rw [B0]; exact k)
      (by rw [eN _ g0]; exact k1) (by rw [show n+1+1 = n+2 by ring,e2 _ g0]; exact k2)
    exact this.2
  -- the block of an open cut
  have lex : ∀ y, ∃ b, N ≤ y → y < M → Opn F y → b < M ∧ N ≤ b ∧ b ≤ y ∧ y < b+hi p n ∧
      ∃ b', Nx F b b' ∧ b' ≤ M ∧ b+21 ≤ y ∧ y+12 ≤ b' := by
    intro y
    by_cases c : N ≤ y ∧ y < M ∧ Opn F y
    · obtain ⟨c1,c2,b,b',k,k1,k2⟩ := c
      have k3 : N ≤ b := by
        by_contra f
        exact k.2.2.2 N (by omega) (by omega) FN
      have k4 : b' ≤ M := by
        by_contra f
        exact k.2.2.2 M (by omega) (by omega) FM
      have := FS b b' k k3 k4
      exact ⟨b,fun _ _ _ => ⟨by omega,k3,by omega,by omega,b',k,k4,k1,k2⟩⟩
    · exact ⟨0,fun a b d => absurd ⟨a,b,d⟩ c⟩
  choose l hl using lex
  -- Test 1
  set dp := dep p n with hdp
  set T : Finset (ℕ × Bool × (Fin (dp+1) → Bool) × ℕ) :=
    range (dp+1) ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset (Fin (dp+1) → Bool)) ×ˢ range (M+1) with hT
  set lm : ℝ := (M:ℝ)/((n:ℝ)+1)^p.D with hlm
  have lm0 : 0 ≤ lm := by positivity
  set ux : (Fin (dp+1) → Bool) → ℕ → Bool := fun u m => if hm : m < dp+1 then u ⟨m,hm⟩ else false with hux
  set E1 : (ℕ × Bool × (Fin (dp+1) → Bool) × ℕ) → (Fin M → Bool) → Prop := fun t β =>
    t.1 ≤ n+1 ∧ lm < |∑ x ∈ tset (Y β) n t.1 t.2.1 (ux t.2.2.1) t.2.2.2, sg (it (Y β).W (t.1+1) x).bodd| with hE1
  have h1 : ∀ t ∈ T, ∀ Z : Finset (Fin M → Bool), (∀ β ∈ Z, E1 t β) →
      (#Z : ℝ) ≤ 2^M*(2*Real.exp (-(lm^2/(2*(hi p n*M))))) := by
    rintro ⟨i,a,u,q⟩ - Z hZ
    by_cases i2 : i ≤ n+1
    swap
    · have : Z = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro β hβ; exact i2 (hZ β hβ).1
      rw [this]; simp; positivity
    set S0 : Finset ℕ := (range q).filter fun x => A X.W (n+1-i) ≤ x ∧ x < A X.W (n+1-i+1) ∧
      (if i = 0 then lam x else X.W x) = a ∧ (∀ m ≤ i, (it X.W m x).bodd = ux u m) ∧ Opn F (it X.W i x) with hS0
    have key : ∀ β, tset (Y β) n i a (ux u) q = S0 ∧ ∀ x ∈ S0, it (Y β).W i x = it X.W i x := by
      intro β
      have gw : ∀ z < N, X.W z = (Y β).W z := fun z hz => ((g β).1 z hz).1
      have eA : ∀ i ≤ n+2, A (Y β).W i = A X.W i := fun i hi => by
        rcases hi.eq_or_lt with e | e
        · rw [e]; exact e2 _ (g β)
        · exact e1 _ (g β) i (by omega)
      have it' : ∀ x, x < A X.W (n+1-i+1) → ∀ m ≤ i, it (Y β).W m x = it X.W m x := by
        intro x x2 m hm
        rcases m with _ | m
        · rfl
        · refine (it_congr gw m x ?_).symm
          have : x < A X.W (n+1-m) := x2.trans_le (A_mono _ (by omega))
          have := it_strict (W := X.W) m this
          rw [← A_add,show m+(n+1-m) = n+1 by omega] at this
          exact this.le
      constructor
      · ext x
        simp only [tset,hS0,mem_filter,mem_range]
        rw [eA _ (by omega),eA _ (by omega),hB β]
        refine and_congr_right fun _ => and_congr_right fun x1 => and_congr_right fun x2 => ?_
        rw [it' x x2 i le_rfl]
        have dg : (∀ m ≤ i, (it (Y β).W m x).bodd = ux u m) ↔ ∀ m ≤ i, (it X.W m x).bodd = ux u m :=
          forall₂_congr fun m hm => by rw [it' x x2 m hm]
        rw [dg]
        by_cases o : Opn F (it X.W i x)
        swap
        · simp [o]
        simp only [o,and_true]
        refine and_congr_left fun _ => ?_
        rcases i with _ | i
        · rw [ite_eq_left rfl]
          obtain ⟨c1,c2,c3,c4,b',k,k1,k2,k3⟩ := hl x x1 x2 o
          rw [(hlet β _ b' k c2 k1 x k2 k3).1]
        · rw [ite_eq_right (by omega),gw x (x2.trans_le (A_mono _ (by omega)))]
      · intro x hx
        simp only [hS0,mem_filter,mem_range] at hx
        exact it' x hx.2.2.1 i le_rfl
    have inS : ∀ y ∈ S0.image (it X.W i), N ≤ y ∧ y < M ∧ Opn F y := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.1 hy
      simp only [hS0,mem_filter,mem_range] at hx
      obtain ⟨r1,r2⟩ := it_range hx.2.1 hx.2.2.1 i
      rw [show n+1-i+i = n+1 by omega] at r1 r2
      exact ⟨r1,r2,hx.2.2.2.2.2⟩
    refine block_tail (S0.image (it X.W i)) l (fun y hy => ?_) kap (hi_pos p n) (fun b => ?_) ?_ M0 lm0 Z xt
      xt1 fun β hβ' => ?_
    · obtain ⟨a1,a2,a3⟩ := inS y hy; exact (hl y a1 a2 a3).1
    · calc _ ≤ #(Ico b (b+hi p n)) := card_le_card fun y hy => by
            obtain ⟨hy,e⟩ := mem_filter.1 hy
            obtain ⟨a1,a2,a3⟩ := inS y hy
            have := hl y a1 a2 a3
            rw [mem_Ico]; omega
        _ = _ := by simp
    · calc _ ≤ #(range M) := card_le_card fun y hy => mem_range.2 (inS y hy).2.1
        _ = _ := card_range _
    · obtain ⟨-,b⟩ := hZ β hβ'
      obtain ⟨k1,k2⟩ := key β
      change lm < |∑ x ∈ tset (Y β) n i a (ux u) q, sg (it (Y β).W (i+1) x).bodd| at b
      rw [k1] at b
      rw [sum_image fun x _ y _ e => (it_strict i).injective e]
      refine b.trans_eq (congrArg _ (sum_sg_congr fun x hx => ?_))
      obtain ⟨a1,a2,a3⟩ := inS _ (mem_image_of_mem _ hx)
      obtain ⟨c1,c2,c3,c4,b',k,l1,l2,l3⟩ := hl _ a1 a2 a3
      rw [it_succ,k2 x hx]
      exact (hlet β _ b' k c2 l1 _ l2 l3).2
  -- Test 2
  set Lw := (n+2)^p.K with hLw
  set T' : Finset (ℕ × ℕ) := range (M+1) ×ˢ range (M+1) with hT'
  set E2 : ℕ × ℕ → (Fin M → Bool) → Prop := fun t β => N ≤ t.1 ∧ t.1+Lw ≤ M ∧ 1 ≤ t.2 ∧ t.2 ≤ t.1 ∧
    ∀ z < Lw, (Y β).W (t.1+z) = (Y β).W (t.1+z-t.2) with hE2
  set R := 2*n+24 with hR
  have LR : hi p n*R+30 ≤ Lw := hp.two n hn
  have h2 : ∀ t ∈ T', ∀ Z : Finset (Fin M → Bool), (∀ β ∈ Z, E2 t β) → (#Z : ℝ) ≤ 2^M*(1/2)^R := by
    rintro ⟨x,e⟩ - Z hZ
    by_cases c : N ≤ x ∧ x+Lw ≤ M ∧ 1 ≤ e ∧ e ≤ x
    swap
    · have : Z = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro β hβ
        obtain ⟨a1,a2,a3,a4,-⟩ := hZ β hβ
        exact c ⟨a1,a2,a3,a4⟩
      rw [this]; simp
    obtain ⟨c1,c2,c3,c4⟩ := c
    have N384 : 384 ≤ N := by rw [← h.1.A1]; exact A_mono _ (by omega)
    set Sb : Finset (Fin M) := univ.filter fun b => F b ∧ x+1 ≤ b ∧ b+21 ≤ x+Lw with hSb
    have cS : R ≤ #Sb := by
      have pt : ∀ i : ℕ, ∃ b : ℕ, i < R → F b ∧ x+1+i*hi p n ≤ b ∧ b < x+1+(i+1)*hi p n := by
        intro i
        by_cases hi' : i < R
        · have m1 := Nat.mul_le_mul_right (hi p n) (show i+1 ≤ R by omega)
          have m2 : (i+1)*hi p n = i*hi p n+hi p n := by ring
          rw [mul_comm R] at m1
          obtain ⟨b,b',k,k1,k2,k3,k4⟩ := exists_nx FN FM (z := x+i*hi p n) (by omega) (by omega)
          have := FS b b' k k1 k4
          exact ⟨b',fun _ => ⟨k.2.1,by omega,by omega⟩⟩
        · exact ⟨0,fun f => absurd f hi'⟩
      choose b hb using pt
      have hlt : ∀ i < R, b i+21 ≤ x+Lw ∧ x+1 ≤ b i := by
        intro i hi'
        have m1 := Nat.mul_le_mul_right (hi p n) (show i+1 ≤ R by omega)
        rw [mul_comm R] at m1
        have := hb i hi'
        constructor
        · omega
        · have : 0 ≤ i*hi p n := Nat.zero_le _
          omega
      calc R = #(range R) := (card_range _).symm
        _ ≤ #Sb := by
          refine card_le_card_of_injOn (fun i => if hi' : b i < M then ⟨b i,hi'⟩ else ⟨0,M0⟩) ?_ ?_
          · intro i hi'
            have hi' := mem_range.1 (mem_coe.1 hi')
            obtain ⟨a1,a2⟩ := hlt i hi'
            have : b i < M := by omega
            simp only [this,dite_true]
            exact mem_coe.2 (mem_filter.2 ⟨mem_univ _,(hb i hi').1,a2,a1⟩)
          · intro i hi' i' hi'' ee
            have hi' := mem_range.1 (mem_coe.1 hi')
            have hi'' := mem_range.1 (mem_coe.1 hi'')
            have a := hlt i hi'; have a' := hlt i' hi''
            have l1 : b i < M := by omega
            have l2 : b i' < M := by omega
            simp only [l1,l2,dite_true,Fin.mk.injEq] at ee
            have f := hb i hi'; have f' := hb i' hi''
            rcases Nat.lt_trichotomy i i' with q | q | q
            · have := Nat.mul_le_mul_right (hi p n) (show i+1 ≤ i' by omega); omega
            · exact q
            · have := Nat.mul_le_mul_right (hi p n) (show i'+1 ≤ i by omega); omega
    set gs : Fin M → (Fin M → Bool) → Bool := fun b β => if (b:ℕ)-e < N then X.β (b-e) else xt β (b-e) with hgs
    have G := guess_count Sb gs (by
      intro b hb β β' hh
      simp only [hgs]
      split_ifs with q
      · rfl
      · have lt : (b:ℕ)-e < b := by omega
        have : (b:ℕ)-e < M := lt.trans b.2
        simp only [hxt,this,dite_true]
        exact hh ⟨_,this⟩ lt)
    calc (#Z : ℝ) ≤ (#{β : Fin M → Bool | ∀ b ∈ Sb, β b = gs b β} : ℝ) := by
          refine Nat.cast_le.2 (card_le_card fun β hβ' => mem_filter.2 ⟨mem_univ _,fun b hb => ?_⟩)
          obtain ⟨-,f1,f2,f3⟩ := mem_filter.1 hb
          obtain ⟨-,-,-,-,w⟩ := hZ β hβ'
          have eM : A (Y β).W (n+1+1) = M := e2 _ (g β)
          have := (P' β).copy (b := b) (e := e) (by rw [hB β]; exact f1) (by omega) (by rw [eM]; exact b.2)
            (by omega) (fun i hi' => by
              have := w (b-1+i-x) (by omega)
              rwa [show x+((b:ℕ)-1+i-x) = b-1+i by omega,show (b:ℕ)-1+i-e = b-1-e+i by omega] at this)
          have t := this.2.2
          rw [hβ β b (by omega),xt1] at t
          rw [t]; simp only [hgs]
          split_ifs with q
          · exact ((g β).1 _ q).2.symm
          · exact hβ β _ (by omega)
      _ ≤ 2^M*(1/2)^#Sb := G
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) cS
  -- all together
  have Mle : M ≤ 2^(n+10) := A_le _ _
  obtain ⟨β,b1,b2⟩ := union_two T T' E1 E2 h1 h2 (by
    have a := hp.one n hn M (by
      have := P0.A_grow' (j := n+2) le_rfl
      rw [e2 _ g0] at this
      exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans this) Mle
    have cT : #T = (dp+1)*(2*2^(dp+1))*(M+1) := by
      rw [hT,card_product,card_product,card_product]; simp; ring
    have cT' : #T' = (M+1)*(M+1) := by rw [hT',card_product]; simp
    have b : (#T' : ℝ)*(1/2)^R ≤ 1/4 := by
      have l : M+1 ≤ 2^(n+11) := by
        have : 2^(n+11) = 2*2^(n+10) := by ring
        have : 0 < 2^(n+10) := by positivity
        omega
      have l2 : (#T' : ℝ) ≤ 2^(2*n+22) := by
        rw [cT',show 2*n+22 = (n+11)+(n+11) by ring,pow_add]
        exact_mod_cast Nat.mul_le_mul l l
      calc _ ≤ (2:ℝ)^(2*n+22)*(1/2)^R := by gcongr
        _ = 1/4 := by
          rw [hR,show 2*n+24 = (2*n+22)+2 by ring,pow_add (1/2:ℝ),← mul_assoc,← mul_pow]; norm_num
    rw [cT]
    linarith)
  refine ⟨Y β,g β,P' β,?_,?_⟩
  · intro i i1 i2 a u q
    rw [e2 _ (g β)]
    by_contra f
    refine b1 (i,a,(fun m => u m),min q M) ?_ ⟨i2,?_⟩
    · simp only [hT,mem_product,mem_range,mem_univ,true_and]; omega
    · push Not at f
      refine f.trans_eq ?_
      have : tset (Y β) n i a (ux fun m => u m) (min q M) = tset (Y β) n i a u q := by
        ext x
        simp only [tset,mem_filter,mem_range]
        have dg : (∀ m ≤ i, (it (Y β).W m x).bodd = ux (fun m => u m) m) ↔ ∀ m ≤ i, (it (Y β).W m x).bodd = u m :=
          forall₂_congr fun m hm => by simp only [hux,show m < dp+1 by omega,dite_true]
        rw [dg]
        constructor
        · rintro ⟨a1,a2⟩; exact ⟨by omega,a2⟩
        · rintro ⟨a1,a2⟩
          refine ⟨lt_min a1 (a2.2.1.trans_le ?_),a2⟩
          rw [← e2 _ (g β)]; exact A_mono _ (by omega)
      change _ = |∑ x ∈ tset (Y β) n i a (ux fun m => u m) (min q M), sg (it (Y β).W (i+1) x).bodd|
      rw [this]
  · intro x e
    rw [e2 _ (g β),eN _ (g β)]
    intro x1 x2 e1 e2
    by_contra f
    push Not at f
    exact b2 (x,e) (by simp only [hT',mem_product,mem_range]; omega) ⟨x1,x2,e1,e2,f⟩

end Kol.Wm
