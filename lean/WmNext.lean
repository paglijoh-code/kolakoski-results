import WmIns

/-!
# structure/self-reading-model, Section 3: the next level, for all choices of its bits

`Pre.next`: over the finished levels 0, …, n, the level n+1 can be written for every choice of its bits; its
boundaries, the letters `lam` of the open cuts and the parities `kap` do not depend on the bits.
`Pre.mark`: (21)^7 occurs only at the beginnings of blocks.
-/

namespace Kol.Wm
open List

variable {p : Par} {X X' : St} {n : ℕ}

/-- X and X' agree up to the cut N. -/
def Ag (N : ℕ) (X X' : St) : Prop :=
  (∀ z < N, X.W z = X'.W z ∧ X.β z = X'.β z) ∧ ∀ z ≤ N, X.B z ↔ X'.B z

lemma Ag.A_eq {N : ℕ} (g : Ag N X X') {i : ℕ} (hi : A X.W i ≤ N) : A X.W (i+1) = A X'.W (i+1) :=
  it_congr (fun z hz => (g.1 z hz).1) i 256 hi

lemma Ag.A_eq' {N : ℕ} (g : Ag N X X') {i : ℕ} (hi : A X.W i ≤ N) : A X.W i = A X'.W i := by
  rcases i with _ | i
  · rfl
  · exact g.A_eq ((A_mono _ (by omega)).trans hi)

lemma Ag.nx {N : ℕ} (g : Ag N X X') {b b' : ℕ} (hb : b' ≤ N) : Nx X.B b b' ↔ Nx X'.B b b' := by
  constructor
  · rintro ⟨a,c,d,e⟩
    exact ⟨(g.2 _ (by omega)).1 a,(g.2 _ hb).1 c,d,fun x x1 x2 hx => e x x1 x2 ((g.2 _ (by omega)).2 hx)⟩
  · rintro ⟨a,c,d,e⟩
    exact ⟨(g.2 _ (by omega)).2 a,(g.2 _ hb).2 c,d,fun x x1 x2 hx => e x x1 x2 ((g.2 _ (by omega)).1 hx)⟩

lemma Blk.congr {W W' : ℕ → Bool} {t : Bool} {b b' s : ℕ} (h : Blk W t b b' s) (g : ∀ z < b', W z = W' z) :
    Blk W' t b b' s := by
  have s1 := h.s1; have s2 := h.s2
  refine ⟨s1,s2,fun z a c d => ?_,fun z a c => ?_,?_,fun i hi => ?_,?_,?_,?_,?_,fun z a c => ?_⟩
  · rw [← g z (by omega),h.same z a c d]
    exact raw_congr g ((show z < b' by omega).trans_le (le_PW _))
  · rw [← g z (by omega),← g _ (by omega),← g _ c]; exact h.noT z a c
  · rw [← PW_congr g le_rfl,← PW_congr g (by omega : b ≤ b')]; exact h.even
  · rw [← g _ (by omega)]; exact h.begin i hi
  · rw [← g _ (by omega),← g _ (by omega)]; exact h.begin2
  · rw [← g _ (by omega),← g _ (by omega)]; exact h.last
  · rw [← ws_ext fun i hi => g (b+12+i) (by omega)]; exact h.coin
  · rw [← ws_ext fun i hi => g (b+i) (by omega)]; exact h.bal
  · obtain ⟨j,j1,j2,j3⟩ := h.alt z a c
    exact ⟨j,j1,j2,by rw [← g _ (by omega),← g _ (by omega)]; exact j3⟩

lemma Lev.congr {N j : ℕ} (h : Lev p X j) (g : Ag N X X') (hN : A X.W (j+2) ≤ N) : Lev p X' j := by
  have m1 := A_mono X.W (show j+1 ≤ j+2 by omega)
  have m0 := A_mono X.W (show j ≤ j+2 by omega)
  have e2 := g.A_eq' hN
  have e1 := g.A_eq' (m1.trans hN)
  have e0 := g.A_eq' (m0.trans hN)
  have gw : ∀ z < N, X.W z = X'.W z := fun z hz => (g.1 z hz).1
  constructor
  · rw [← e2]; exact (g.2 _ hN).1 h.bM
  · intro b b' k k1 k2
    rw [← e1] at k1; rw [← e2] at k2
    obtain ⟨s,hs⟩ := h.blk b b' ((g.nx (k2.trans hN)).2 k) k1 k2
    rw [← (g.1 b (by have := k.2.2.1; omega)).2]
    exact ⟨s,hs.congr fun z hz => gw z (by omega)⟩
  · intro b k k1 k2
    rw [← e1] at k1; rw [← e2] at k2
    exact h.ev b ((g.2 _ (k2.trans hN)).2 k) k1 k2
  · intro b k k1 k2
    rw [← e0] at k1; rw [← e1] at k2
    rw [← PW_congr gw (by omega)]
    refine (g.2 _ (le_trans ?_ hN)).1 (h.im b ((g.2 _ (by omega)).2 k) k1 k2)
    rw [A_succ _ (j+1)]; exact PW_strict.monotone k2
  · intro b b' k k1 k2
    rw [← e1] at k1; rw [← e2] at k2
    exact h.sz b b' ((g.nx (k2.trans hN)).2 k) k1 k2
  · intro c b k k1 k2
    rw [← e1] at k1; rw [← e2] at k2
    obtain ⟨a,a1,a2,a3,a4⟩ := h.ni c b ((g.2 _ (k2.trans hN)).2 k) k1 k2
    exact ⟨a,(g.2 _ (by omega)).1 a1,by rwa [← e0],by rwa [← e1],by rw [← PW_congr gw (by omega)]; exact a4⟩
  · intro q hq x x1 x2 x3
    set s := J p (3*(q/3)) with hs
    have sj : s < j+1 := by rw [hq]; exact J_strict p (by omega)
    have ms := A_mono X.W (show s+1 ≤ j+2 by omega)
    have ms' := A_mono X.W (show s ≤ s+1 by omega)
    rw [← g.A_eq' (by omega)] at x1; rw [← g.A_eq' (by omega)] at x2
    have c := h.cp q hq x x1 x2 x3
    rw [← hs] at c
    obtain ⟨r1,r2⟩ := it_range x1 x2 (j+1-s)
    obtain ⟨r3,r4⟩ := it_range x1 x2 (j-s)
    rw [show s+(j+1-s)+1 = j+2 by omega] at r2
    rw [show s+(j-s)+1 = j+1 by omega] at r4
    have e := it_congr gw (j-s) x (by omega)
    rw [show j-s+1 = j+1-s by omega] at e
    rw [← e]
    rcases c with c | ⟨b,c,c'⟩
    · exact Or.inl ((g.2 _ (by omega)).1 c)
    · exact Or.inr ⟨b,(g.2 _ (by omega)).1 c,c'⟩

lemma Pre.congr (h : Pre p X n) (g : Ag (A X.W (n+1)) X X') : Pre p X' n := by
  have m : 384 ≤ A X.W (n+1) := by rw [← h.1.A1]; exact A_mono _ (by omega)
  exact ⟨⟨fun i hi => by rw [← (g.1 i (by omega)).1]; exact h.1.w i hi,
    fun i hi => (g.2 i (by omega)).symm.trans (h.1.b i hi)⟩,
    fun j hj => (h.2 j hj).congr g (A_mono _ (by omega))⟩

/-- The next level, for every choice of its bits. -/
theorem Pre.next (h : Pre p X n) : ∃ (F : ℕ → Prop) (kap lam : ℕ → Bool), ∀ β : ℕ → Bool, ∃ X' : St,
    Ag (A X.W (n+1)) X X' ∧ Pre p X' (n+1) ∧ X'.B = F ∧
    (∀ z, A X.W (n+1) ≤ z → X'.β z = β z) ∧
    ∀ b b', Nx F b b' → A X.W (n+1) ≤ b → b' ≤ A X.W (n+2) → ∀ y, b+21 ≤ y → y+12 ≤ b' →
      X'.W y = lam y ∧ (PW X'.W y).bodd = (β b ^^ kap y) := by
  classical
  obtain ⟨F,FN,FM,fe,im,sz,ni,cp⟩ := h.next_F
  set N := A X.W (n+1) with hN
  have MN : A X.W (n+2) = PW X.W N := A_succ _ _
  obtain ⟨kap,lam,ext⟩ := extend (W := X.W) (N := N) h.noTr (F := F) FN (by rw [← MN]; exact FM)
    (fun b b' k k1 k2 => by
      have := (sz b b' k k1 (by rw [MN]; exact k2)).1
      have := mm_ge (p := p) (rd p (n+1)); omega)
  refine ⟨fun b => if b ≤ N then X.B b else F b,kap,lam,fun β => ?_⟩
  obtain ⟨W',w1,w2⟩ := ext β
  set X' : St := ⟨W',fun b => if b ≤ N then X.B b else F b,fun b => if b < N then X.β b else β b⟩ with hX
  have g : Ag N X X' := ⟨fun z hz => ⟨(w1 z hz).symm,by simp [hX,hz]⟩,fun z hz => by simp [hX,hz]⟩
  have bN : X.B N := h.bA (by omega)
  have bf : ∀ b, N ≤ b → (X'.B b ↔ F b) := fun b hb => by
    rcases hb.eq_or_lt with e | e
    · subst e; simp [hX,bN,FN]
    · simp [hX,show ¬ b ≤ N by omega]
  have nf : ∀ b b', N ≤ b → (Nx X'.B b b' ↔ Nx F b b') := fun b b' hb => by
    constructor
    · rintro ⟨a,c,d,e⟩
      exact ⟨(bf _ hb).1 a,(bf _ (by omega)).1 c,d,fun x x1 x2 hx => e x x1 x2 ((bf _ (by omega)).2 hx)⟩
    · rintro ⟨a,c,d,e⟩
      exact ⟨(bf _ hb).2 a,(bf _ (by omega)).2 c,d,fun x x1 x2 hx => e x x1 x2 ((bf _ (by omega)).1 hx)⟩
  have e1 : A X'.W (n+1) = N := (g.A_eq' le_rfl).symm
  have e2 : A X'.W (n+2) = A X.W (n+2) := (g.A_eq le_rfl).symm
  have e0 : A X'.W n = A X.W n := (g.A_eq' (A_mono _ (by omega))).symm
  have pw : ∀ b ≤ N, PW X'.W b = PW X.W b := fun b hb => (PW_congr (fun z hz => (g.1 z hz).1) hb).symm
  have P' := h.congr g
  have NM : N < A X.W (n+2) := by
    rw [MN]
    have m := A_mono X.W (show 1 ≤ n+1 by omega)
    rw [h.1.A1] at m
    have h0 : X.B 256 := h.bA (show 0 ≤ n+1 by omega)
    have := h.after h0 (by omega)
    obtain ⟨u,hu⟩ : ∃ u, u = 256 := ⟨_,rfl⟩
    rw [← hu] at this
    have c := PW_grow (W := X.W) (show u+1+1 ≤ N by omega)
    have d : PW X.W (u+1+1) = PW X.W u+3 := by
      rw [PW_succ,PW_succ,this.1,this.2]; rfl
    have := le_PW (W := X.W) u
    omega
  have L : Lev p X' n := by
    constructor
    · rw [e2]; exact (bf _ NM.le).2 FM
    · intro b b' k k1 k2
      rw [e1] at k1; rw [e2] at k2
      obtain ⟨s,hs,-⟩ := w2 b b' ((nf _ _ k1).1 k) k1 (by rw [← MN]; exact k2)
      refine ⟨s,?_⟩
      have : X'.β b = β b := by simp [hX,show ¬ b < N by omega]
      rw [this]; exact hs
    · intro b k k1 k2
      rw [e1] at k1; rw [e2] at k2
      exact fe b ((bf _ k1).1 k) k1 k2
    · intro b k k1 k2
      rw [e0] at k1; rw [e1] at k2
      rw [pw b k2]
      refine (bf _ ?_).2 (im b ((g.2 _ k2).2 k) k1 k2)
      rw [hN,A_succ]; exact PW_strict.monotone k1
    · intro b b' k k1 k2
      rw [e1] at k1; rw [e2] at k2
      exact sz b b' ((nf _ _ k1).1 k) k1 k2
    · intro c b k k1 k2
      rw [e1] at k1; rw [e2] at k2
      obtain ⟨a,a1,a2,a3,a4⟩ := ni c b ((bf _ k1).1 k) k1 k2
      exact ⟨a,(g.2 _ a3).1 a1,by rwa [e0],by rwa [e1],by rw [pw a a3]; exact a4⟩
    · intro q hq x x1 x2 x3
      set s := J p (3*(q/3)) with hs
      have sj : s < n+1 := by rw [hq]; exact J_strict p (by omega)
      have ms := A_mono X.W (show s+1 ≤ n+1 by omega)
      have ms' := A_mono X.W (show s ≤ s+1 by omega)
      rw [← g.A_eq' (by omega)] at x1; rw [← g.A_eq' (by omega)] at x2
      have c := cp q hq x x1 x2 x3
      rw [← hs] at c
      obtain ⟨r1,r2⟩ := it_range x1 x2 (n+1-s)
      obtain ⟨r3,r4⟩ := it_range x1 x2 (n-s)
      rw [show s+(n+1-s) = n+1 by omega] at r1
      rw [show s+(n-s)+1 = n+1 by omega] at r4
      have e := it_congr (fun z hz => (g.1 z hz).1) (n-s) x (by omega)
      rw [show n-s+1 = n+1-s by omega] at e
      rw [← e]
      rcases c with c | ⟨b,c,c'⟩
      · exact Or.inl ((bf _ r1).2 c)
      · rcases Nat.lt_or_ge b N with f | f
        · have eN : it X.W (n+1-s) x = N := by omega
          rw [eN]
          exact Or.inl ((bf _ le_rfl).2 FN)
        · exact Or.inr ⟨b,(bf _ f).2 c,c'⟩
  refine ⟨X',g,⟨P'.1,fun j hj => ?_⟩,rfl,fun z hz => by simp [hX,show ¬ z < N by omega],?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with k | rfl
    · exact P'.2 j k
    · exact L
  · intro b b' k k1 k2 y y1 y2
    have k' : Nx F b b' := (nf b b' k1).1 k
    obtain ⟨s,hs,hy⟩ := w2 b b' k' k1 (by rw [← MN]; exact k2)
    obtain ⟨a,c⟩ := hy y y1 y2
    refine ⟨a,?_⟩
    have Pn : Pre p X' (n+1) := ⟨P'.1,fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with k | rfl
      · exact P'.2 j k
      · exact L⟩
    have := Pn.sum_even (b := b) k.1 (by
      rw [show n+1+1 = n+2 by ring,e2]; have := k.2.2.1; omega)
    change (PW X'.W y).bodd = _
    change (PW X'.W y).bodd = ((PW X'.W b).bodd ^^ β b ^^ kap y) at c
    rw [c,this]; simp

end Kol.Wm
