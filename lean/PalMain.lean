import PalTail
import KolakoskiCore.DZCor
import KolakoskiCore.DZDouble

/-!
parity-palindromes, the theorem: K contains every finite smooth word if and only if the
parities of the positions of its successive 2s contain odd palindromes of every length.
-/
namespace Kol.PP
open TT TZ Set Forced FG Filter Topology
open DZ
open FC (Yh)
open OM (cpl)

/-- The 0-based site of the `i`-th 2 of K. -/
noncomputable def tw (i : ℕ) : ℕ := Nat.nth (fun n => k n = true) i

/-- The parity of the (one-based) position of the `i`-th 2 of K. -/
noncomputable def Q (i : ℕ) : ℕ := (tw i+1) % 2

/-- An odd palindrome of radius `r` in the word of parities. -/
def OddPal (r : ℕ) : Prop := ∃ c, r ≤ c ∧ ∀ j ≤ r, Q (c-j) = Q (c+j)

lemma inf_two : (Set.ofPred fun n => k n = true).Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨b,hb⟩ => ?_
  have N := noTri_of_mem_Xs Kz_mem_Xs ((b+1:ℕ):ℤ)
  have f (i : ℕ) (h : b < i) : k i = false := by
    by_contra c
    rw [Bool.not_eq_false] at c
    exact absurd (hb c) (by omega)
  rw [show ((b+1:ℕ):ℤ)+1 = ((b+2:ℕ):ℤ) by push_cast; ring,
    show ((b+1:ℕ):ℤ)+2 = ((b+3:ℕ):ℤ) by push_cast; ring,Kz_nat,Kz_nat,Kz_nat,
    f _ (by omega),f _ (by omega),f _ (by omega)] at N
  exact N ⟨rfl,rfl⟩

lemma tw_mono : StrictMono tw := Nat.nth_strictMono inf_two
lemma tw_mem (i : ℕ) : k (tw i) = true := Nat.nth_mem_of_infinite inf_two i
lemma tw_all {n : ℕ} (h : k n = true) : ∃ i, tw i = n := by
  classical
  exact ⟨_,Nat.nth_count (p := fun n => k n = true) h⟩
lemma tw_pos (i : ℕ) : 0 < tw i := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := tw_mem i
  rw [h] at this; exact absurd this (by decide)

/-- The 2s of the two-sided row of K. -/
noncomputable def ev (i : ℤ) : ℤ := if 0 ≤ i then tw i.toNat else -tw (-1-i).toNat

lemma ev_nat (i : ℕ) : ev i = tw i := by simp [ev]
lemma ev_neg {i : ℤ} (h : i < 0) : ev i < 0 := by
  rw [ev,ite_eq_right (by omega)]
  have := tw_pos (-1-i).toNat; omega

lemma ev_Ev : Ev Kz ev where
  mono i j l := by
    have p := tw_pos (-1-i).toNat
    unfold ev
    split_ifs with a b b
    · have := tw_mono (show i.toNat < j.toNat by omega); omega
    · omega
    · omega
    · have := tw_mono (show (-1-j).toNat < (-1-i).toNat by omega); omega
  mem i := by
    unfold ev
    split_ifs
    · rw [Kz_nat]; exact tw_mem _
    · rw [Kz_neg]; exact tw_mem _
  all j h := by
    obtain ⟨i,e⟩ := tw_all (n := j.natAbs) h
    rcases le_or_gt 0 j with z | z
    · exact ⟨i,by rw [ev_nat,e]; omega⟩
    · refine ⟨-1-i,?_⟩
      rw [ev,ite_eq_right (by omega),show (-1-(-1-(i:ℤ))).toNat = i by omega,e]; omega

variable {x y : ℤ → Bool} {p q : ℤ → ℤ}

/-- Equal rows on a window have the same events there. -/
lemma Ev.same_nat (h : Ev x p) (h' : Ev y q) (p0 : p 0 = 0) (q0 : q 0 = 0) {N : ℤ}
    (H : ∀ j, 0 ≤ j → j ≤ N → x j = y j) (n : ℕ) (hn : p n ≤ N) : q n = p n := by
  induction n with
  | zero => rw [Nat.cast_zero,p0,q0]
  | succ n ih =>
    push_cast at hn ⊢
    have l := h.lt n
    have l' := h'.lt n
    have e := ih (by omega)
    have z : 0 ≤ p n := p0 ▸ h.mono.monotone (Int.natCast_nonneg n)
    obtain ⟨j,hj⟩ := h'.all (p (n+1)) (by rw [← H _ (by omega) hn]; exact h.mem _)
    have jn : (n:ℤ)+1 ≤ j := h'.mono.lt_iff_lt.1 (show q n < q j by omega)
    have a := h'.mono.monotone jn
    by_contra c
    have t := h'.mem (n+1)
    rw [← H _ (by omega) (by omega),h.no (i := n) (by omega) (by omega)] at t
    exact absurd t (by decide)

lemma Ev.same (h : Ev x p) (h' : Ev y q) (p0 : p 0 = 0) (q0 : q 0 = 0) {N : ℤ}
    (H : ∀ j, -N ≤ j → j ≤ N → x j = y j) (n : ℕ) (hn : p n ≤ N) (hm : -N ≤ p (-n)) :
    q n = p n ∧ q (-n) = p (-n) := by
  refine ⟨h.same_nat h' p0 q0 (fun j a b => H j (by omega) b) n hn,?_⟩
  have := h.mir.same_nat h'.mir (by simp [p0]) (by simp [q0]) (N := N)
    (fun j a b => H (-j) (by omega) (by omega)) n (by omega)
  omega

/-- The row of K seen from its `c`-th 2. -/
lemma ev_at (c : ℕ) : Ev (zsh (tw c) Kz) (fun i => ev (i+c)-tw c) := by
  have := (ev_Ev.move c).shift (-(tw c:ℤ))
  rw [neg_neg] at this
  exact this

lemma ev_at0 (c : ℕ) : ev (0+c)-tw c = 0 := by rw [zero_add,ev_nat,sub_self]

lemma Q_iff {c j : ℕ} (h : j ≤ c) : Q (c-j) = Q (c+j) ↔
    (ev (-j+c)-tw c) % 2 = (ev (j+c)-tw c) % 2 := by
  rw [show -(j:ℤ)+c = ((c-j:ℕ):ℤ) by omega,show (j:ℤ)+c = ((c+j:ℕ):ℤ) by omega,ev_nat,ev_nat,Q,Q]
  omega

/-! ### The limit row -/

theorem limit_row (H : ∀ r, OddPal r) : ∃ x ∈ Yh, ∃ p, Ev x p ∧ p 0 = 0 ∧
    ∀ i, p i % 2 = -p (-i) % 2 := by
  choose c h1 h2 using H
  let y : ℕ → ℤ → Bool := fun n => zsh (tw (c n)) Kz
  obtain ⟨x,hx⟩ : ∃ x, Tendsto y (hyperfilter ℕ : Ultrafilter ℕ) (𝓝 x) :=
    ⟨_,(Ultrafilter.map y (hyperfilter ℕ)).le_nhds_lim⟩
  have near (a : ℤ) (n b : ℕ) : ∃ m, b ≤ m ∧ wd (y m) a n = wd x a n := by
    have h1 : ∀ᶠ m in (hyperfilter ℕ : Ultrafilter ℕ), wd (y m) a n = wd x a n :=
      hx.eventually ((OM.isClosed_wd a n (· = wd x a n)).isOpen.mem_nhds rfl)
    have h2 : ∀ᶠ m in (hyperfilter ℕ : Ultrafilter ℕ), b ≤ m :=
      (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite : (hyperfilter ℕ : Filter ℕ) ≤ atTop)
        (eventually_ge_atTop b)
    obtain ⟨m,h3,h4⟩ := (h1.and h2).exists
    exact ⟨m,h4,h3⟩
  have mY : x ∈ Yh := by
    intro a n
    obtain ⟨m,hm,e⟩ := near a n a.natAbs
    have t := tw_mono.le_apply (x := c m)
    have := h1 m
    refine ⟨(a+tw (c m)).toNat,?_⟩
    rw [← e,← TT.ofFn_k,wd]
    congr 1; funext i
    change Kz _ = k _
    rw [Kz_of_nonneg (by omega)]; congr 1; omega
  have x0 : x 0 = true := by
    obtain ⟨m,-,e⟩ := near 0 1 0
    rw [wd_one,wd_one,List.singleton_inj] at e
    rw [← e]; change Kz _ = true
    rw [zero_add,Kz_nat]; exact tw_mem _
  obtain ⟨p,hp,p0⟩ := exists_ev (noTri_of_mem_Xs (OM.Yh_sub_Xs mY)) x0
  have key (n : ℕ) : p n % 2 = p (-n) % 2 := by
    obtain ⟨N,hN⟩ : ∃ N : ℕ, N = (p n).natAbs+(p (-n)).natAbs := ⟨_,rfl⟩
    obtain ⟨m,hm,e⟩ := near (-N) (2*N+1) n
    have s := hp.same (ev_at (c m)) p0 (ev_at0 _) (N := N) (fun j a b => by
      rw [wd,wd,List.ofFn_inj] at e
      have := congrFun e ⟨(j+N).toNat,by omega⟩
      dsimp only at this
      rw [show -(N:ℤ)+(j+N).toNat = j by omega] at this
      exact this.symm) n (by omega) (by omega)
    have := (Q_iff (hm.trans (h1 m))).1 (h2 m n hm)
    rw [s.1,s.2] at this
    exact this.symm
  refine ⟨x,mY,p,hp,p0,fun i => ?_⟩
  have := key i.natAbs
  rcases le_or_gt 0 i with z | z
  · rw [show ((i.natAbs:ℕ):ℤ) = i by omega] at this; omega
  · rw [show ((i.natAbs:ℕ):ℤ) = -i by omega,neg_neg] at this; omega

/-! ### Its tail -/

lemma tail_one (hx : x ∈ Xs) (hp : Ev x p) (p0 : p 0 = 0) (a : p (-1) = -1) (b : p 1 = 3)
    (H : ∀ i, i ≠ 0 → p i+p (-i) = 2) : (∀ j : ℕ, 2 ≤ j → x (1+j) = x (1-j)) ∧
      ∀ j : ℕ, 3 ≤ j → x (1+j) = !k (j-1) := by
  have S (j : ℤ) (j0 : j ≠ 0) (h : x j = true) : x (2-j) = true := by
    obtain ⟨i,e⟩ := hp.all j h
    have i0 : i ≠ 0 := by rintro rfl; omega
    rw [show 2-j = p (-i) by have := H i i0; omega]; exact hp.mem _
  have S' (j : ℕ) (h : 2 ≤ j) : x (1+j) = x (1-j) := by
    have u := S (1+j) (by omega)
    have v := S (1-j) (by omega)
    rw [show (2:ℤ)-(1+j) = 1-j by ring] at u
    rw [show (2:ℤ)-(1-j) = 1+j by ring] at v
    exact Bool.eq_iff_iff.2 ⟨u,v⟩
  have xm := hp.mem (-1); rw [a] at xm
  have x0 := hp.mem 0; rw [p0] at x0
  have x3 := hp.mem 1; rw [b] at x3
  have x1 : x 1 = false := hp.no (i := 0) (by omega) (by rw [zero_add]; omega)
  have x2 : x 2 = false := hp.no (i := 0) (by omega) (by rw [zero_add]; omega)
  have C : CA (cpl (zsh 1 x)) := by
    refine ⟨cpl_mem_Xs (zsh_mem_Xs hx 1),?_,?_,?_,?_,?_,fun j hj => ?_⟩
    · change (!x (-1)) = _; rw [xm]; rfl
    · change (!x 0) = _; rw [x0]; rfl
    · change (!x 1) = _; rw [x1]; rfl
    · change (!x 2) = _; rw [x2]; rfl
    · change (!x 3) = _; rw [x3]; rfl
    · change (!x (j+1)) = !x (-j+1)
      rw [show (j:ℤ)+1 = 1+j by ring,show -(j:ℤ)+1 = 1-j by ring,S' j hj]
  refine ⟨S',fun j hj => ?_⟩
  have := CA.tail j C j hj le_rfl
  change (!x (j+1)) = _ at this
  rw [← this,Bool.not_not,add_comm]

/-- **Both cases give a complemented tail of K.** -/
theorem tail (hx : x ∈ Xs) (hp : Ev x p) (p0 : p 0 = 0) (H : ∀ i, p i % 2 = -p (-i) % 2) :
    ∃ D : ℤ, ∀ j : ℕ, 3 ≤ j → x (j+D) = !k j := by
  have R : Rec x (mir x) p (fun i => -p (-i)) := ⟨hp,hp.mir,hx,mir_mem hx,H⟩
  obtain ⟨D,h | ⟨e,m,B,h⟩⟩ := R.events
  · have D0 : D = 0 := by have := h 0; simp only [neg_zero,p0] at this; omega
    subst D0
    have E : x = mir x := hp.ext (by
      have := hp.mir
      rwa [show (fun i => -p (-i)) = p from funext fun i => by rw [h i,add_zero]] at this)
    have s (j : ℤ) : x (-j) = x j := (congrFun E j).symm
    have x0 : x 0 = true := by have := hp.mem 0; rwa [p0] at this
    have N := noTri_of_mem_Xs hx
    have r : IsRS x 0 := by
      intro z
      rw [zero_sub] at z
      apply N (-1)
      rw [show (-1:ℤ)+1 = 0 by rfl,show (-1:ℤ)+2 = 1 by rfl]
      exact ⟨z,by rw [← z,s]⟩
    have d : Dz x = Kz := by rw [← DD_of_isRS r]; exact DZ.Ray.sym_site hx s
    have e : x = cpl Kz := lift_unique (c := true) ⟨hx,r,x0⟩
      ⟨cpl_mem_Xs Kz_mem_Xs,DZ.Ray.IsRS_cplKz,by decide⟩ (by rw [OM.Dz_cpl,Dz_Kz,d])
    refine ⟨0,fun j _ => ?_⟩
    rw [add_zero,e]; rfl
  · have g (i : ℤ) : cc p (fun i => -p (-i)) (-1-i) = ((cc p (fun i => -p (-i)) i).2,
        (cc p (fun i => -p (-i)) i).1) := by
      simp only [cc,gp]
      rw [show -(-1-i+1) = i by ring,show -(-1-i) = i+1 by ring,show -1-i+1 = -i by ring,
        show -(i+1) = -1-i by ring]
      congr 2 <;> ring
    have eq (i : ℤ) (h1 : i ≠ e) (h2 : i ≠ e+m) : (cc p (fun i => -p (-i)) i).1 =
        (cc p (fun i => -p (-i)) i).2 := by
      by_cases c : i < e ∨ e+m < i
      · have a := h i (by omega)
        have b := h (i+1) (by omega)
        simp only [cc,gp]; congr 1; omega
      · have m2 : m = 2 := by have := B.m12; omega
        rw [show i = e+1 by omega]
        rcases B.mid m2 with z | z <;> rw [z]
    have ne : (cc p (fun i => -p (-i)) (-1-e)).1 ≠ (cc p (fun i => -p (-i)) (-1-e)).2 := by
      rw [g]; rcases B.fst with z | z <;> rw [z] <;> decide
    have pos : -1-e = e+m := by
      by_contra c
      exact ne (eq _ (by omega) c)
    have m1 : m = 1 ∧ e = -1 := by rcases B.m12 with z | z <;> omega
    obtain ⟨rfl,rfl⟩ := m1
    have hD := h (-1) (.inl le_rfl)
    rw [neg_neg] at hD
    have H' (i : ℤ) (i0 : i ≠ 0) : p i+p (-i) = p (-1)+p 1 := by
      have := h i (by push_cast; omega); omega
    have l0 := hp.lt 0
    have l1 := hp.lt (-1)
    rw [zero_add] at l0
    rw [show (-1:ℤ)+1 = 0 by rfl] at l1
    have f := B.fst
    simp only [cc,gp,Prod.mk.injEq] at f
    rw [show (-1:ℤ)+1 = 0 by rfl,neg_zero,neg_neg,p0] at f
    rcases f with f | f
    · have T := (tail_one hx hp p0 (by omega) (by omega) fun i i0 => by rw [H' i i0]; omega).2
      refine ⟨2,fun j hj => ?_⟩
      have := T (j+1) (by omega)
      rw [add_tsub_cancel_right] at this
      rw [← this]; congr 1; push_cast; ring
    · have T := tail_one (mir_mem hx) hp.mir (by simp [p0]) (by rw [neg_neg]; omega) (by omega)
        fun i i0 => by have := H' i i0; rw [neg_neg]; omega
      refine ⟨0,fun j hj => ?_⟩
      have a := T.1 (j+1) (by omega)
      have b := T.2 (j+1) (by omega)
      rw [add_tsub_cancel_right] at b
      rw [← b,a,mir]; congr 1; push_cast; ring

/-! ### Dekking -/

theorem dekking_of_tail (hx : x ∈ Yh) {D : ℤ} (h : ∀ j : ℕ, 3 ≤ j → x (j+D) = !k j) :
    Tgt.Dekking := by
  have sy : DZ.Sym Yh := by
    intro y hy a n
    obtain ⟨s,e⟩ := hy (a-3) (n+3)
    obtain ⟨t,ht⟩ := hx (((s+3:ℕ):ℤ)+D) n
    refine ⟨t,?_⟩
    rw [← ht,wd,wd]
    congr 1; funext i
    rw [← TT.ofFn_k,wd,List.ofFn_inj] at e
    have := congrFun e ⟨i+3,by omega⟩
    dsimp only at this
    rw [show (((s+3:ℕ):ℤ)+D+(i:ℕ)) = ((s+3+i:ℕ):ℤ)+D by push_cast; ring,h _ (by omega)]
    change (!y _) = _
    rw [show s+3+(i:ℕ) = s+(i+3) by ring,← this]
    congr 2; push_cast; ring
  let Y : Sh BX := ⟨Yh,nonempty_Yh,OM.isClosed_Yh,OM.Yh_inv,OM.Yh_sub_Xs⟩
  have E : Yh = Xs := DZ.Ray.eq_Xs_of_sym_fixed (Y := Y) sy (Subtype.ext DD_Yh)
  intro w hw
  obtain ⟨p,hp⟩ := OM.Lg_Yh (E ▸ mem_Lg_Xs.2 hw)
  exact ⟨p,hp⟩

theorem pal_of_dekking (h : Tgt.Dekking) (r : ℕ) : OddPal r := by
  have hu := cpl_mem_Xs Kz_mem_Xs
  obtain ⟨p,hp,p0⟩ := exists_ev (noTri_of_mem_Xs hu) (by decide)
  have sm : mir (cpl Kz) = cpl Kz := by
    funext j; change (!Kz (-j)) = !Kz j; rw [DZ.Ray.Kz_symm]
  have sy (n : ℕ) : p (-n) = -p n := by
    have := hp.same_nat (sm ▸ hp.mir) p0 (by simp [p0]) (N := p n) (fun _ _ _ => rfl) n le_rfl
    omega
  obtain ⟨N,hN⟩ : ∃ N : ℕ, N = (p r).natAbs := ⟨_,rfl⟩
  obtain ⟨s,hs⟩ := h _ (hu (-N) (2*N+1))
  rw [length_wd,← TT.ofFn_k,wd,List.ofFn_inj] at hs
  have W (j : ℤ) (a : -N ≤ j) (b : j ≤ N) : cpl Kz j = k (s+(j+N).toNat) := by
    have := congrFun hs ⟨(j+N).toNat,by omega⟩
    dsimp only at this
    rw [this]; congr 1; omega
  obtain ⟨c,hc⟩ : ∃ c, tw c = s+N := tw_all (by
    have := W 0 (by omega) (by omega)
    rw [zero_add,Int.toNat_natCast] at this
    rw [← this]; decide)
  have K (n : ℕ) (hn : n ≤ r) := hp.same (ev_at c) p0 (ev_at0 _) (N := N) (fun j a b => by
      rw [W j a b,zsh_apply,Kz_of_nonneg (by omega)]; congr 1; omega) n
    (by have := hp.mono.monotone (show (n:ℤ) ≤ r by omega); omega)
    (by have := hp.mono.monotone (show (n:ℤ) ≤ r by omega); rw [sy]; omega)

  have rc : r ≤ c := by
    by_contra z
    have a := (K r le_rfl).2
    have b := ev_neg (show -(r:ℤ)+c < 0 by omega)
    rw [sy] at a; omega
  refine ⟨c,rc,fun j hj => (Q_iff (hj.trans rc)).2 ?_⟩
  rw [(K j hj).1,(K j hj).2,sy]; omega

/-- **The theorem.** K contains every finite smooth word if and only if the parities of the
positions of its 2s contain odd palindromes of every length. -/
theorem dekking_iff_palindromes : Tgt.Dekking ↔ ∀ r, OddPal r := by
  refine ⟨pal_of_dekking,fun h => ?_⟩
  obtain ⟨x,hx,p,hp,p0,H⟩ := limit_row h
  obtain ⟨D,hD⟩ := tail (OM.Yh_sub_Xs hx) hp p0 H
  exact dekking_of_tail hx hD

#print axioms dekking_iff_palindromes
end Kol.PP
