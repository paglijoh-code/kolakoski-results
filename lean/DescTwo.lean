import DescGap

/-! descendant-shares: two gap paths in the same rows stay a fixed proportion apart. -/
namespace Kol.Desc
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Filter Topology
variable {D i j m n q s s₀ s₁ s₂ t x y z M : ℕ} {C p p₁ p₂ : ℝ} {a v a₁ v₁ a₂ v₂ : ℕ → ℕ}
  {c : ℕ → ℕ → ℝ} {T : ℕ → ℕ}

/-- A gap path: a chain of gaps `(a s, a s+4]` of four bad sites, each the padded expansion of the
one before, and in each gap a central site `v s+1` with letter 2. The next central site is a child
of it, and in successive pairs of steps the two choices are opposite. Both lie in the `D` rows
from `I_s` on. -/
structure Track (D s₀ : ℕ) (a v : ℕ → ℕ) : Prop where
  next : ∀ s ≥ s₀, a (s+1) = right (a s) ∧ a (s+1)+4 = left (a s+4)
  bad : ∀ s ≥ s₀, ∀ i < 4, ¬ Supply (a s+i) (a s+i+1)
  mem : ∀ s ≥ s₀, a s ≤ v s ∧ v s < a s+4
  two : ∀ s ≥ s₀, k (v s) = true
  child : ∀ s ≥ s₀, P (v s) ≤ v (s+1) ∧ v (s+1) < P (v s+1)
  opp : ∀ j, (v (s₀+2*j+1) = P (v (s₀+2*j)) ∧ v (s₀+2*j+2) = P (v (s₀+2*j+1))+1) ∨
    (v (s₀+2*j+1) = P (v (s₀+2*j))+1 ∧ v (s₀+2*j+2) = P (v (s₀+2*j+1)))
  row : ∀ s ≥ s₀, Kol.u s ≤ v s ∧ v s < Kol.u (s+D)

/-- The chains of the preceding section give gap paths, with `D = 1`. -/
theorem Chain.track (h : Chain s₀ a) : Track 1 s₀ a fun s => cen (a s) where
  next := h.next
  bad := h.bad
  mem s _ := by unfold cen; omega
  two _ hs := h.cen_two hs
  child _ hs := h.child hs
  opp j := (h.pair j).2.2
  row _ hs := h.row hs

/-- The final level for two paths. -/
noncomputable def Tw (D M n : ℕ) : ℕ := Jn n+(D+3)*(M-1)
/-- The constant for two paths. -/
noncomputable def δw (D M : ℕ) : ℝ := 1/(48*2^((D+3)*M))

lemma δw_pos (D M : ℕ) : 0 < δw D M := by unfold δw; positivity

/-! ### Last occurrences at the two ends of a gap -/

lemma P_sub (h : x ≤ z) : P x+(z-x) ≤ P z := by
  have := P_add_ge x (z-x)
  rwa [show x+(z-x) = z by omega] at this

lemma width_le_succ (xz : x ≤ z) (t : ℕ) : width x z t ≤ width x z (t+1) := by
  have := pads_le xz t
  have := P_sub this
  unfold width
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  change _ ≤ P (right^[t] z)+1-(P (left^[t] x)-1)
  omega

lemma right_lt (xz : x < z) (t : ℕ) : right^[t] x < right^[t] z := by
  induction t with
  | zero => exact xz
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact Nat.add_lt_add_right (RO.P_lt_iff.mpr ih) 1

lemma left_le_iter (x t : ℕ) : left^[t] x ≤ P^[t] x := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (Nat.sub_le _ _).trans (P_mono ih)

/-- The empty cut before a bad site, expanded together with its right exterior letter. -/
lemma first_last (hx : 3 ≤ x) (bad : ¬ Supply x (x+1)) :
    ∃ T, ∀ t ≥ T, ¬ Hit 0 (left^[t] x) (right^[t] x+1) := by
  obtain ⟨T,h⟩ := no_hit (Nat.le_succ x) bad
  refine ⟨T,fun t l g => ?_⟩
  have up := upper hx le_rfl (h t l) (left_iter_mono hx (Nat.lt_succ_self x) t)
  have := (le_E (by have := pads_le (le_refl x) t; omega)).mpr g
  have := Nat.cast_le.mp (this.trans up)
  omega

/-- The empty cut after a bad site, expanded together with its left exterior letter. -/
lemma last_last (hx : 3 ≤ x) (bad : ¬ Supply x (x+1)) :
    ∃ T, ∀ t ≥ T, ¬ Hit 0 (left^[t] (x+1)-1) (right^[t] (x+1)) := by
  obtain ⟨T,h⟩ := no_hit (Nat.le_succ x) bad
  refine ⟨T,fun t l g => ?_⟩
  have := left_iter_ge (show 3 ≤ x+1 by omega) t
  have up := upper (x := left^[t] (x+1)-1) hx le_rfl (h t l) (by omega)
  have := (le_E (by have := pads_le (le_refl (x+1)) t; omega)).mpr g
  have := Nat.cast_le.mp (this.trans up)
  have : right^[t] x < right^[t] (x+1) := right_lt (Nat.lt_succ_self x) t
  omega

/-- Late rows have length at least seven. -/
lemma row_seven (hs : 19 ≤ s) : Kol.u s+7 ≤ Kol.u (s+1) := by
  have c := P_extra (Kol.u s)
  have d := row_iter s 1
  rw [Function.iterate_one] at d
  have := u_ge s
  omega

/-- **One end of a gap** keeps a fixed share of the final rows. -/
theorem one_end {e : ℕ} (he : e ≤ 1) (hM : 2*C+1 < M) (hs : 1 ≤ s) (lo : Kol.u (s-1)+3 ≤ q)
    (hi : q ≤ Kol.u (s+D+1))
    (no : ∃ T, ∀ t ≥ T, ¬ Hit 0 (left^[t] q-e) (right^[t] q+1-e)) :
    ∃ n₀, ∀ n ≥ n₀, (F n : ℝ) ≤ C*n →
      δw D M*Kol.u (Tw D M n+D+2) ≤ (right^[Tw D M n-s] q:ℝ)+1-left^[Tw D M n-s] q := by
  obtain ⟨T,no⟩ := no
  refine ⟨Kol.u (s+T),fun n hn cnt => ?_⟩
  have J := Jn_large hn
  have n1 : 1 ≤ n := by have := u_ge (s+T); omega
  have big (i : ℕ) : Kol.u (Jn n-1+(D+3)*i)+3 ≤ left^[Jn n-s+(D+3)*i] q := by
    have := pad_left3 lo (Jn n-s+(D+3)*i)
    rwa [row_iter,show s-1+(Jn n-s+(D+3)*i) = Jn n-1+(D+3)*i by omega] at this
  have top (i : ℕ) : left^[Jn n-s+(D+3)*i] q ≤ Kol.u (Jn n+D+1+(D+3)*i) := by
    have := (left_le_iter q (Jn n-s+(D+3)*i)).trans (iter_mono _ hi)
    rwa [row_iter,show s+D+1+(Jn n-s+(D+3)*i) = Jn n+D+1+(D+3)*i by omega] at this
  have g0 := Jn_ge n
  have g1 : 6*n ≤ Kol.u (Jn n-1) := by
    have := u_double (Jn n-1) 1
    rw [show Jn n-1+1 = Jn n by omega] at this
    omega
  have full (t : ℕ) : left^[t] q-e+(width q q t+1) = right^[t] q+1-e := by
    have := pads_le (le_refl q) t
    have := left_iter_ge (show 3 ≤ q by omega) t
    unfold width; omega
  obtain ⟨i,hi,w⟩ := one_long (M := M) n1 hM cnt (fun i => left^[Jn n-s+(D+3)*i] q-e)
    (fun i => width q q (Jn n-s+(D+3)*i)+1) (fun i _ => by
      have := big i
      have : Kol.u (Jn n-1) ≤ Kol.u (Jn n-1+(D+3)*i) := row_mono (by omega)
      omega) (fun i _ => by
      have b := big (i+1)
      have t := top i
      rw [show Jn n-1+(D+3)*(i+1) = Jn n+D+1+(D+3)*i+1 by
        rw [Nat.mul_succ]; omega] at b
      have d := row_iter (Jn n+D+1+(D+3)*i) 1
      rw [Function.iterate_one] at d
      have x := P_extra (Kol.u (Jn n+D+1+(D+3)*i))
      have : Kol.u (Jn n) ≤ Kol.u (Jn n+D+1+(D+3)*i) := row_mono (by omega)
      omega) (fun i _ => by
      rw [full]
      exact no _ (by omega))
  have mono : Monotone (width q q) := monotone_nat_of_le_succ (width_le_succ le_rfl)
  have wm : width q q (Jn n-s+(D+3)*i) ≤ width q q (Tw D M n-s) := mono (by
    have := Nat.mul_le_mul_left (D+3) (show i ≤ M-1 by omega)
    unfold Tw; omega)
  have g := share_of n1 (w := width q q (Tw D M n-s)+1) (p := (D+3)*(M-1)+D+2) (q := (D+3)*M)
    (by omega) (by
      obtain ⟨r,rfl⟩ : ∃ r, M = r+1 := ⟨M-1,by omega⟩
      rw [Nat.add_sub_cancel,Nat.mul_succ]; omega)
  have f : (left^[Tw D M n-s] q:ℝ)+width q q (Tw D M n-s) = right^[Tw D M n-s] q := by
    have := pads_le (le_refl q) (Tw D M n-s)
    exact_mod_cast (show left^[Tw D M n-s] q+width q q (Tw D M n-s) = right^[Tw D M n-s] q by
      unfold width; omega)
  rw [show Jn n+((D+3)*(M-1)+D+2) = Tw D M n+D+2 by unfold Tw; omega] at g
  change δw D M*_ ≤ _ at g
  push_cast at g
  linarith

/-! ### One path -/

namespace Track
variable (h : Track D s₀ a v)
include h

lemma iter (hs : s₀ ≤ s) (d : ℕ) :
    a (s+d) = right^[d] (a s) ∧ a (s+d)+4 = left^[d] (a s+4) := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨l,r⟩ := h.next (s+d) (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih.1,← ih.2]
    exact ⟨l,r⟩

/-- After `2m` steps the path has at least `m` sites of its old cell on either side. -/
lemma inner (j m : ℕ) : P^[2*m] (v (s₀+2*j))+m ≤ v (s₀+2*(j+m)) ∧
    v (s₀+2*(j+m))+1+m ≤ P^[2*m] (v (s₀+2*j)+1) := by
  induction m with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ m ih =>
    obtain ⟨l,r⟩ := ih
    have t1 := P_two' (h.two (s₀+2*(j+m)) (by omega))
    have t2 := P_two' (h.two (s₀+2*(j+m)+1) (by omega))
    rw [show 2*(m+1) = 2*m+1+1 by ring,Function.iterate_succ_apply',
      Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',
      show s₀+2*(j+(m+1)) = s₀+2*(j+m)+2 by ring]
    have l1 := (P_add_ge _ m).trans (P_mono l)
    have r1 := (P_add_ge _ m).trans (P_mono r)
    rcases h.opp (j+m) with ⟨e,f⟩ | ⟨e,f⟩
    · have l2 := (P_add_ge _ m).trans (P_mono (l1.trans_eq e.symm))
      have r2 := (P_add_ge _ (m+1)).trans (P_mono (show v (s₀+2*(j+m)+1)+1+(m+1) ≤ _ by
        refine le_trans ?_ r1; omega))
      omega
    · have l2 := (P_add_ge _ (m+1)).trans (P_mono (show P _+(m+1) ≤ v (s₀+2*(j+m)+1) by
        rw [e]; exact Nat.succ_le_succ l1))
      have r2 := (P_add_ge _ m).trans (P_mono (show v (s₀+2*(j+m)+1)+1+m ≤ _ by
        refine le_trans ?_ r1; omega))
      omega

variable (hc : Prof T (D+2) c)
include hc

lemma l_step (hs : s₀ ≤ s) : c s (v s) ≤ c (s+1) (v (s+1)) := by
  have b := (h.row s hs).2
  have b' := (h.row (s+1) (by omega)).2
  have m : Kol.u (s+D) ≤ Kol.u (s+(D+2)) := row_mono (by omega)
  have m' : Kol.u (s+1+D) ≤ Kol.u (s+1+(D+2)) := row_mono (by omega)
  rw [← hc.next (by omega)]
  exact hc.mono (h.child s hs).1 (by omega)

lemma r_step (hs : s₀ ≤ s) : c (s+1) (v (s+1)+1) ≤ c s (v s+1) := by
  have b := (h.row s hs).2
  have m : Kol.u (s+D) ≤ Kol.u (s+(D+2)) := row_mono (by omega)
  rw [← hc.next (x := v s+1) (by omega)]
  exact hc.mono (h.child s hs).2 (cut_le (by omega))

lemma nested (hs : s₀ ≤ s) (st : s ≤ t) :
    c s (v s) ≤ c t (v t) ∧ c t (v t+1) ≤ c s (v s+1) := by
  induction t, st using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ t ht ih =>
    exact ⟨ih.1.trans (h.l_step hc (by omega)),(h.r_step hc (by omega)).trans ih.2⟩

omit h in
lemma next_iter (hx : x ≤ Kol.u (s+(D+2))) (d : ℕ) : c (s+d) (P^[d] x) = c s x ∧
    P^[d] x ≤ Kol.u (s+d+(D+2)) := by
  induction d with
  | zero => exact ⟨rfl,hx⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(hc.next ih.2).trans ih.1,cut_le ih.2⟩

/-- Every cell of the path contains, at arbitrarily late levels, the site of the path together
with seven sites on either side. -/
lemma guarded (hs : s₀ ≤ s) (N : ℕ) : ∃ r ≥ N, s₀ ≤ r ∧ 7 ≤ v r ∧
    v r+8 ≤ Kol.u (r+(D+2)) ∧ c s (v s) ≤ c r (v r-7) ∧ c r (v r+8) ≤ c s (v s+1) := by
  let j := s
  have hj : s ≤ s₀+2*j := by change s ≤ s₀+2*s; omega
  obtain ⟨n1,n2⟩ := h.nested hc hs hj
  obtain ⟨l,r⟩ := h.inner j (N+7)
  have b := (h.row (s₀+2*j) (by omega)).2
  have m : Kol.u (s₀+2*j+D) ≤ Kol.u (s₀+2*j+(D+2)) := row_mono (by omega)
  obtain ⟨e1,-⟩ := next_iter hc (show v (s₀+2*j) ≤ Kol.u (s₀+2*j+(D+2)) by omega) (2*(N+7))
  obtain ⟨e2,f2⟩ := next_iter hc (show v (s₀+2*j)+1 ≤ Kol.u (s₀+2*j+(D+2)) by omega) (2*(N+7))
  rw [show s₀+2*j+2*(N+7) = s₀+2*(j+(N+7)) by ring] at e1 e2 f2
  refine ⟨s₀+2*(j+(N+7)),by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [← e1] at n1
    exact n1.trans (hc.mono (by omega) (by omega))
  · rw [← e2] at n2
    exact (hc.mono (by omega) f2).trans n2

/-- The neighbours within seven sites lose all their limiting weight. -/
theorem guards_vanish : Tendsto (fun s => c s (v s+8)-c s (v s-7)-share c s (v s)) atTop
    (𝓝 0) := by
  have mu {s : ℕ} (hs : s₀ ≤ s) : v s+1 ≤ Kol.u (s+(D+2)) := by
    have := (h.row s hs).2
    have m : Kol.u (s+D) ≤ Kol.u (s+(D+2)) := row_mono (by omega)
    omega
  have L : ∃ l, Tendsto (fun d => c (s₀+d) (v (s₀+d))) atTop (𝓝 l) :=
    ⟨_,tendsto_atTop_ciSup (monotone_nat_of_le_succ fun d => h.l_step hc (Nat.le_add_right _ _))
      ⟨1,by rintro _ ⟨d,rfl⟩; exact hc.le_one ((Nat.le_succ _).trans (mu (by omega)))⟩⟩
  have R : ∃ l, Tendsto (fun d => c (s₀+d) (v (s₀+d)+1)) atTop (𝓝 l) :=
    ⟨_,tendsto_atTop_ciInf (antitone_nat_of_succ_le fun d => h.r_step hc (Nat.le_add_right _ _))
      ⟨0,by rintro _ ⟨d,rfl⟩; exact hc.nonneg (mu (by omega))⟩⟩
  obtain ⟨l,L⟩ := L
  obtain ⟨r,R⟩ := R
  refine (tendsto_add_atTop_iff_nat (s₀+16)).mp ?_
  have up : Tendsto (fun d => (c (s₀+(d+16)) (v (s₀+(d+16)))-c (s₀+d) (v (s₀+d)))+
      (c (s₀+d) (v (s₀+d)+1)-c (s₀+(d+16)) (v (s₀+(d+16))+1))) atTop (𝓝 0) := by
    have L' := (tendsto_add_atTop_iff_nat 16).mpr L
    have R' := (tendsto_add_atTop_iff_nat 16).mpr R
    simpa using (L'.sub L).add (R.sub R')
  have key (d : ℕ) : c (s₀+d) (v (s₀+d)) ≤ c (s₀+(d+16)) (v (s₀+(d+16))-7) ∧
      c (s₀+(d+16)) (v (s₀+(d+16))+8) ≤ c (s₀+d) (v (s₀+d)+1) ∧
      v (s₀+(d+16))+8 ≤ Kol.u (s₀+(d+16)+(D+2)) := by
    obtain ⟨j,o,ho,ed⟩ : ∃ j o, o ≤ 1 ∧ d+o = 2*j := ⟨(d+1)/2,(d+1)/2*2-d,by omega,by omega⟩
    obtain ⟨n1,n2⟩ := h.nested hc (s := s₀+d) (t := s₀+2*j) (by omega) (by omega)
    obtain ⟨l,r⟩ := h.inner j 7
    have ch (t : ℕ) (ht : t ≤ 2) : P^[14+t] (v (s₀+2*j))+7 ≤ v (s₀+2*(j+7)+t) ∧
        v (s₀+2*(j+7)+t)+8 ≤ P^[14+t] (v (s₀+2*j)+1) := by
      induction t with
      | zero => exact ⟨l,by omega⟩
      | succ t ih =>
        obtain ⟨p,q⟩ := ih (by omega)
        obtain ⟨x,y⟩ := h.child (s₀+2*(j+7)+t) (by omega)
        have p := (P_add_ge _ 7).trans (P_mono p)
        have q := (P_add_ge (v (s₀+2*(j+7)+t)+1) 7).trans (P_mono q)
        rw [← Nat.add_assoc 14 t 1,Function.iterate_succ_apply',Function.iterate_succ_apply']
        change _ ≤ v (s₀+2*(j+7)+t+1) ∧ v (s₀+2*(j+7)+t+1)+8 ≤ _
        omega
    obtain ⟨p,q⟩ := ch (2-o) (by omega)
    obtain ⟨e1,-⟩ := next_iter hc ((Nat.le_succ _).trans (mu (s := s₀+2*j) (by omega)))
      (14+(2-o))
    obtain ⟨e2,f2⟩ := next_iter hc (mu (s := s₀+2*j) (by omega)) (14+(2-o))
    rw [show s₀+2*j+(14+(2-o)) = s₀+(d+16) by omega] at e1 e2 f2
    rw [show s₀+2*(j+7)+(2-o) = s₀+(d+16) by omega] at p q
    refine ⟨?_,?_,q.trans f2⟩
    · rw [← e1] at n1
      exact n1.trans (hc.mono (by omega) (by omega))
    · rw [← e2] at n2
      exact (hc.mono q f2).trans n2
  refine squeeze_zero (fun d => ?_) (fun d => ?_) up
  · obtain ⟨-,-,f⟩ := key d
    rw [show d+(s₀+16) = s₀+(d+16) by omega]
    have := hc.mono (s := s₀+(d+16)) (x := v (s₀+(d+16))-7) (y := v (s₀+(d+16))) (by omega)
      (by omega)
    have := hc.mono (s := s₀+(d+16)) (x := v (s₀+(d+16))+1) (y := v (s₀+(d+16))+8) (by omega) f
    unfold share
    linarith
  · obtain ⟨p,q,-⟩ := key d
    rw [show d+(s₀+16) = s₀+(d+16) by omega]
    unfold share
    linarith

end Track

/-- **Both sides of a gap path carry positive length** in all its cells. -/
theorem both_sides {n : ℕ → ℕ} (h : Track D s₀ a v) (hM : 2*C+1 < M)
    (hn : Tendsto n atTop atTop) (cnt : ∀ j, (F (n j):ℝ) ≤ C*n j)
    (hc : Prof (fun j => Tw D M (n j)) (D+2) c)
    (hp : Tendsto (fun j => (v (Tw D M (n j)):ℝ)/Kol.u (Tw D M (n j)+(D+2))) atTop (𝓝 p))
    (hs : s₀ ≤ s) : c s (v s)+δw D M ≤ p ∧ p ≤ c s (v s+1)-δw D M := by
  obtain ⟨r,hr,hr0,v7,v8,l1,l2⟩ := h.guarded hc hs 20
  obtain ⟨m1,m2⟩ := h.mem r hr0
  obtain ⟨w1,w2⟩ := h.row r hr0
  have r1 := row_seven (s := r-1) (by omega)
  rw [show r-1+1 = r by omega] at r1
  have r2 := row_seven (s := r+D) (by omega)
  have ur := u_ge r
  have b0 := h.bad r hr0 0 (by omega)
  have b3 := h.bad r hr0 3 (by omega)
  obtain ⟨n1,g1⟩ := one_end (D := D) (e := 0) (s := r) (q := a r) (by omega) hM (by omega)
    (by omega) (by omega) (first_last (by omega) b0)
  obtain ⟨n2,g2⟩ := one_end (D := D) (e := 1) (s := r) (q := a r+4) le_rfl hM (by omega)
    (by omega) (by omega) (last_last (x := a r+3) (by omega) b3)
  have ev := (tendsto_atTop.mp hn n1).and ((tendsto_atTop.mp hn n2).and
    (tendsto_atTop.mp hc.top r))
  constructor
  · have lim := (hc.lim r (a r-3) (by omega)).add_const (δw D M)
    refine le_trans ?_ (le_of_tendsto_of_tendsto lim hp ?_)
    · have := hc.mono (s := r) (x := v r-7) (y := a r-3) (by omega) (by omega)
      linarith
    · filter_upwards [ev] with j ⟨h1,_,h3⟩
      have g := g1 (n j) h1 (cnt j)
      have it := (h.iter hr0 (Tw D M (n j)-r)).1
      rw [show r+(Tw D M (n j)-r) = Tw D M (n j) by omega] at it
      rw [← it] at g
      have q := (h.mem (Tw D M (n j)) (by omega)).1
      have o := pad_left3 (lo := a r-3) (x := a r) (by omega) (Tw D M (n j)-r)
      have q' : (a (Tw D M (n j)):ℝ) ≤ v (Tw D M (n j)) := by exact_mod_cast q
      have o' : (P^[Tw D M (n j)-r] (a r-3):ℝ)+3 ≤ left^[Tw D M (n j)-r] (a r) := by
        exact_mod_cast o
      rw [div_add' _ _ _ (u_pos _).ne']
      refine div_le_div_of_nonneg_right ?_ (u_pos _).le
      rw [Nat.add_assoc] at g
      linarith
  · have lim := (hc.lim r (a r+4+3) (by omega)).sub_const (δw D M)
    refine le_trans (le_of_tendsto_of_tendsto hp lim ?_) ?_
    · filter_upwards [ev] with j ⟨_,h2,h3⟩
      have g := g2 (n j) h2 (cnt j)
      have it := (h.iter hr0 (Tw D M (n j)-r)).2
      rw [show r+(Tw D M (n j)-r) = Tw D M (n j) by omega] at it
      rw [← it] at g
      have q := (h.mem (Tw D M (n j)) (by omega)).2
      have o := pad_right3 (z := a r+4) le_rfl (Tw D M (n j)-r)
      have q' : (v (Tw D M (n j)):ℝ)+1 ≤ (a (Tw D M (n j))+4:ℕ) := by exact_mod_cast q
      have o' : (right^[Tw D M (n j)-r] (a r+4):ℝ)+3 ≤ P^[Tw D M (n j)-r] (a r+4+3) := by
        exact_mod_cast o
      rw [div_sub' (u_pos _).ne']
      refine div_le_div_of_nonneg_right ?_ (u_pos _).le
      rw [Nat.add_assoc _ D 2] at g
      linarith
    · have := hc.mono (s := r) (x := a r+4+3) (y := v r+8) (by omega) v8
      linarith

/-- Every fixed earlier cut stays outside the open cells of the path. -/
theorem outside (h : Track D s₀ a v) (hc : Prof T (D+2) c) (hs : s₀ ≤ s) (st : s ≤ t)
    (hx : x ≤ Kol.u (s+(D+2))) : c s x ≤ c t (v t) ∨ c t (v t+1) ≤ c s x := by
  obtain ⟨p,q⟩ := h.nested hc hs st
  have := (h.row s hs).2
  have m : Kol.u (s+D) ≤ Kol.u (s+(D+2)) := row_mono (by omega)
  rcases Nat.lt_or_ge (v s) x with l | l
  · exact .inr (q.trans (hc.mono l hx))
  · exact .inl ((hc.mono l (by omega)).trans p)

/-- **Two gap paths in the same rows.** Their limits are at least `2δ` apart, and the stretch
between the two gaps has the limiting proportion `p₂-p₁`. -/
theorem separated {n : ℕ → ℕ} (h₁ : Track D s₁ a₁ v₁) (h₂ : Track D s₂ a₂ v₂)
    (order : ∃ S, ∀ s ≥ S, v₁ s < v₂ s) (hM : 2*C+1 < M)
    (hn : Tendsto n atTop atTop) (cnt : ∀ j, (F (n j):ℝ) ≤ C*n j)
    (hc : Prof (fun j => Tw D M (n j)) (D+2) c)
    (hp₁ : Tendsto (fun j => (v₁ (Tw D M (n j)):ℝ)/Kol.u (Tw D M (n j)+(D+2))) atTop (𝓝 p₁))
    (hp₂ : Tendsto (fun j => (v₂ (Tw D M (n j)):ℝ)/Kol.u (Tw D M (n j)+(D+2))) atTop (𝓝 p₂)) :
    2*δw D M ≤ p₂-p₁ ∧ Tendsto (fun j => ((a₂ (Tw D M (n j)):ℝ)-(a₁ (Tw D M (n j))+4))/
      Kol.u (Tw D M (n j)+(D+2))) atTop (𝓝 (p₂-p₁)) := by
  obtain ⟨S,ord⟩ := order
  constructor
  · have x := (both_sides h₁ hM hn cnt hc hp₁ (s := s₁+s₂+S) (by omega)).2
    have y := (both_sides h₂ hM hn cnt hc hp₂ (s := s₁+s₂+S) (by omega)).1
    have o := ord (s₁+s₂+S) (by omega)
    have b := (h₂.row (s₁+s₂+S) (by omega)).2
    have m : Kol.u (s₁+s₂+S+D) ≤ Kol.u (s₁+s₂+S+(D+2)) := row_mono (by omega)
    have := hc.mono (s := s₁+s₂+S) (x := v₁ (s₁+s₂+S)+1) (y := v₂ (s₁+s₂+S)) o (by omega)
    linarith
  · have big : Tendsto (fun j => (Kol.u (Tw D M (n j)+(D+2)):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => by
        have := u_ge (Tw D M (n j)+(D+2)); omega) hc.top)
    have small := (tendsto_const_nhds (x := (8:ℝ))).div_atTop big
    have main := hp₂.sub hp₁
    have lo := main.sub small
    have hi := main.add small
    rw [sub_zero] at lo
    rw [add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    all_goals
      filter_upwards [tendsto_atTop.mp hc.top (s₁+s₂)] with j hj
      obtain ⟨x1,x2⟩ := h₁.mem (Tw D M (n j)) (by omega)
      obtain ⟨y1,y2⟩ := h₂.mem (Tw D M (n j)) (by omega)
      have x1' : (a₁ (Tw D M (n j)):ℝ) ≤ v₁ (Tw D M (n j)) := by exact_mod_cast x1
      have x2' : (v₁ (Tw D M (n j)):ℝ) < a₁ (Tw D M (n j))+4 := by exact_mod_cast x2
      have y1' : (a₂ (Tw D M (n j)):ℝ) ≤ v₂ (Tw D M (n j)) := by exact_mod_cast y1
      have y2' : (v₂ (Tw D M (n j)):ℝ) < a₂ (Tw D M (n j))+4 := by exact_mod_cast y2
    · rw [← sub_div,← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (u_pos _).le
    · rw [← sub_div,← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (u_pos _).le

/-- The simultaneous limits exist along a further sequence of lengths. -/
theorem exists_limits (hF : ∀ N, ∃ n ≥ N, (F n:ℝ) ≤ C*n) (h₁ : Track D s₁ a₁ v₁)
    (h₂ : Track D s₂ a₂ v₂) (M : ℕ) : ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j, (F (n j):ℝ) ≤ C*n j) ∧
      (∃ c, Prof (fun j => Tw D M (n j)) (D+2) c) ∧
      (∃ p₁, Tendsto (fun j => (v₁ (Tw D M (n j)):ℝ)/Kol.u (Tw D M (n j)+(D+2))) atTop
        (𝓝 p₁)) ∧
      ∃ p₂, Tendsto (fun j => (v₂ (Tw D M (n j)):ℝ)/Kol.u (Tw D M (n j)+(D+2))) atTop
        (𝓝 p₂) := by
  obtain ⟨n,hn,cn⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hF)
  have t : Tendsto (fun j => Tw D M (n j)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right _ _) (Jn_tendsto hn.tendsto_atTop)
  obtain ⟨φ,hφ,c,hc⟩ := exists_prof t (D+2)
  let f : ℕ → ℝ × ℝ := fun j =>
    ((v₁ (Tw D M (n (φ j))):ℝ)/Kol.u (Tw D M (n (φ j))+(D+2)),
      (v₂ (Tw D M (n (φ j))):ℝ)/Kol.u (Tw D M (n (φ j))+(D+2)))
  have unit {s₀ : ℕ} {a v : ℕ → ℕ} (h : Track D s₀ a v) {s : ℕ} (hs : s₀ ≤ s) :
      (v s:ℝ)/Kol.u (s+(D+2)) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (u_pos _).le,(div_le_one (u_pos _)).mpr ?_⟩
    exact_mod_cast (h.row s hs).2.le.trans (row_mono (by omega))
  have fr : ∃ᶠ j in atTop, f j ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
    refine Eventually.frequently ?_
    filter_upwards [tendsto_atTop.mp hc.top (s₁+s₂)] with j hj
    change s₁+s₂ ≤ Tw D M (n (φ j)) at hj
    exact ⟨unit h₁ (by omega),unit h₂ (by omega)⟩
  obtain ⟨p,-,ψ,hψ,l⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' fr
  refine ⟨n ∘ φ ∘ ψ,hn.comp (hφ.comp hψ),fun j => cn _,⟨c,?_⟩,⟨p.1,?_⟩,⟨p.2,?_⟩⟩
  · exact ⟨hc.top.comp hψ.tendsto_atTop,fun s x hx => (hc.lim s x hx).comp hψ.tendsto_atTop⟩
  · exact (continuous_fst.tendsto p).comp l
  · exact (continuous_snd.tendsto p).comp l

#print axioms Chain.track
#print axioms Track.guards_vanish
#print axioms both_sides
#print axioms outside
#print axioms separated
#print axioms exists_limits
end Kol.Desc
