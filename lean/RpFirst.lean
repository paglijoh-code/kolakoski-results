import RpPath
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! split-recovery-path: comparing first losses after a common high run. -/
namespace Kol.Rp
open Kol.OM Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Ages hiding one
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.Place Function
variable {a b c x y i j k q r s t d m n L M N B b0 v w : ℕ} {z l h : ℕ → ℕ} {C : Set ℕ}

/-- Nested intervals about the sites of a path: the seeds that are compared. -/
structure Nested (z : ℕ → ℕ) (b0 : ℕ) (l h : ℕ → ℕ) : Prop where
  bd : ∀ b ≥ b0, Bd b (l b) (h b)
  lo : ∀ b ≥ b0, l b ≤ z b-1
  hi : ∀ b ≥ b0, z b ≤ h b
  nl : ∀ b ≥ b0, P (l b) ≤ l (b+1)
  nh : ∀ b ≥ b0, h (b+1) ≤ P (h b)

/-- The radius-d interval about site z_b. -/
def Jl (z : ℕ → ℕ) (d b : ℕ) := z b-1-d
def Jh (z : ℕ → ℕ) (d b : ℕ) := z b+d

lemma aa_row (h : 7 ≤ b) : aa b ≤ Kol.u (b-1) := by
  induction b, h using Nat.le_induction with
  | base => decide +kernel
  | succ b hb ih =>
    have := P_mono ih
    have e := u_succ (b-1)
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [aa_succ,Nat.add_sub_cancel]; unfold left; omega

lemma bb_row (h : 7 ≤ b) : Kol.u (b+2) ≤ bb b := by
  induction b, h using Nat.le_induction with
  | base => decide +kernel
  | succ b hb ih =>
    have := P_mono ih
    have e := u_succ (b+2)
    rw [bb_succ,show b+1+2 = b+2+1 by omega,e]; unfold right; omega

/-- Every radius gives nested seeds from some level on. -/
theorem radius (hz : Path z) (d : ℕ) : Nested z (3*d+7) (Jl z d) (Jh z d) := by
  have room (b : ℕ) (hb : 3*d+7 ≤ b) : d ≤ Kol.u b-Kol.u (b-1) ∧ d ≤ Kol.u (b+2)-Kol.u (b+1) := by
    have a1 := row_length (b-1)
    have a2 := row_length (b+1)
    rw [Nat.sub_add_cancel (by omega)] at a1
    rw [show b+1+1 = b+2 by omega] at a2
    omega
  have big (b : ℕ) (hb : 3*d+7 ≤ b) : d+2 ≤ z b := by have := hz.ge b; omega
  refine ⟨fun b hb => ?_,fun b _ => Nat.sub_le _ _,fun b _ => Nat.le_add_right _ _,
    fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨r1,r2⟩ := hz.row b
    have := aa_row (show 7 ≤ b by omega)
    have := bb_row (show 7 ≤ b by omega)
    have := room b hb
    have o := u_step (b-1)
    rw [Nat.sub_add_cancel (by omega)] at o
    have := u_step (b+1)
    unfold Jl Jh
    exact ⟨by omega,by omega,by rw [show b+1+1 = b+2 by omega] at *; omega⟩
  · have e := sub_le_P_sub (z b-1-d) d
    rw [Nat.sub_add_cancel (by have := big b hb; omega)] at e
    have := P_mono (Nat.sub_le (z b-1) d)
    have := hz.lo b
    unfold Jl; omega
  · have e := sub_le_P_sub (z b) d
    have := P_mono (Nat.le_add_right (z b) d)
    have := hz.hi b
    unfold Jh; omega

/-- The path sites themselves are nested seeds. -/
theorem sites (hz : Path z) : Nested z 2 (fun b => z b-1) z :=
  ⟨fun _ hb => hz.bd hb,fun _ _ => le_rfl,fun _ _ => le_rfl,
    fun b _ => by have := hz.lo b; omega,fun b _ => hz.hi b⟩

lemma Nested.iter (E : Nested z b0 l h) (hb : b0 ≤ b) (m n : ℕ) :
    P^[m+n] (l b) ≤ P^[n] (l (b+m)) ∧ P^[n] (h (b+m)) ≤ P^[m+n] (h b) := by
  induction m generalizing n with
  | zero => rw [Nat.zero_add]; exact ⟨le_rfl,le_rfl⟩
  | succ m ih =>
    obtain ⟨i1,i2⟩ := ih (n+1)
    rw [iterate_succ_apply] at i1 i2
    rw [show m+1+n = m+(n+1) by omega,← Nat.add_assoc b m 1]
    exact ⟨i1.trans (P_iter_mono n (E.nl _ (by omega))),(P_iter_mono n (E.nh _ (by omega))).trans i2⟩

/-! ### Nested classes of initial phase -/

/-- Successive bits can be fixed keeping infinitely many levels each time. -/
theorem prefixes (hC : C.Infinite) (X : ℕ → ℕ → Bool) :
    ∃ η : ℕ → Bool, ∀ q, {b ∈ C | ∀ j < q, X b j = η j}.Infinite := by
  classical
  have ne : (Filter.cofinite ⊓ Filter.principal C).NeBot :=
    Filter.cofinite_inf_principal_neBot_iff.2 hC
  let U := @Ultrafilter.of _ (Filter.cofinite ⊓ Filter.principal C) ne
  have le : (U : Filter ℕ) ≤ Filter.cofinite ⊓ Filter.principal C :=
    @Ultrafilter.of_le _ (Filter.cofinite ⊓ Filter.principal C) ne
  have one (j : ℕ) : ∃ e, {b | X b j = e} ∈ U := by
    by_cases g : {b | X b j = true} ∈ U
    · exact ⟨true,g⟩
    · refine ⟨false,?_⟩
      have := Ultrafilter.compl_mem_iff_notMem.2 g
      have e : {b | X b j = false} = {b | X b j = true}ᶜ := by
        ext b; change X b j = false ↔ ¬ X b j = true; simp
      rwa [e]
  choose η hη using one
  refine ⟨η,fun q => ?_⟩
  have big : {b ∈ C | ∀ j < q, X b j = η j} ∈ U := by
    have cC : C ∈ U := le (Filter.mem_inf_of_right (Filter.mem_principal_self C))
    have all : ∀ q, {b | ∀ j < q, X b j = η j} ∈ U := by
      intro q
      induction q with
      | zero => exact Filter.mem_of_superset cC (fun b _ => by intro j hj; omega)
      | succ q ih =>
        refine Filter.mem_of_superset (Filter.inter_mem ih (hη q)) ?_
        rintro b ⟨h1,h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
        · exact h1 j g
        · exact h2
    exact Filter.inter_mem cC (all q)
  intro fin
  have : {b ∈ C | ∀ j < q, X b j = η j}ᶜ ∈ U :=
    le (Filter.mem_inf_of_left (Filter.mem_cofinite.2 (by rwa [compl_compl])))
  exact Ultrafilter.compl_mem_iff_notMem.1 this big

/-- Levels whose seeds agree with fixed letters κ and phase bits η in the first q places. -/
def Cls (C : Set ℕ) (l : ℕ → ℕ) (κ η : ℕ → Bool) (q : ℕ) : Set ℕ :=
  {b ∈ C | ∀ j < q, Kol.k (l b+j) = κ j ∧ (P^[j] (l b)).bodd = η j}

lemma Cls.anti {κ η : ℕ → Bool} (le : q ≤ r) : Cls C l κ η r ⊆ Cls C l κ η q :=
  fun _ hb => ⟨hb.1,fun j hj => hb.2 j (by omega)⟩

theorem classes (hC : C.Infinite) (l : ℕ → ℕ) :
    ∃ κ η : ℕ → Bool, ∀ q, (Cls C l κ η q).Infinite := by
  obtain ⟨κ,h1⟩ := prefixes hC fun b j => Kol.k (l b+j)
  -- both sequences at once, interleaved
  obtain ⟨θ,h⟩ := prefixes hC fun b j => if j % 2 = 0 then Kol.k (l b+j/2) else (P^[j/2] (l b)).bodd
  clear h1 κ
  refine ⟨fun j => θ (2*j),fun j => θ (2*j+1),fun q => (h (2*q)).mono ?_⟩
  rintro b ⟨hb,g⟩
  refine ⟨hb,fun j hj => ⟨?_,?_⟩⟩
  · have := g (2*j) (by omega)
    rwa [ite_eq_left (by omega),show 2*j/2 = j by omega] at this
  · have := g (2*j+1) (by omega)
    rwa [ite_eq_right (by omega),show (2*j+1)/2 = j by omega] at this

lemma Cls.phase {κ η : ℕ → Bool} (h : b ∈ Cls C l κ η q) (h' : c ∈ Cls C l κ η q) :
    phs q (l b) = phs q (l c) := by
  unfold phs
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [(h.2 j this).2,(h'.2 j this).2]

lemma Cls.word {κ η : ℕ → Bool} (h : b ∈ Cls C l κ η q) (h' : c ∈ Cls C l κ η q) :
    seg (l b) (l b+q) = seg (l c) (l c+q) := by
  rw [SQ.seg_eq_map,SQ.seg_eq_map]
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [(h.2 j this).1,(h'.2 j this).1]

/-- An infinite set has levels with prescribed gaps. -/
lemma spaced (hC : C.Infinite) (b0 D : ℕ) : ∃ β : ℕ → ℕ, ∀ i, β i ∈ C ∧ b0 ≤ β i ∧ β i+D ≤ β (i+1) := by
  have ex : ∀ N, ∃ b ∈ C, N < b := fun N => hC.exists_gt N
  choose ν h1 h2 using ex
  let β := fun i => (fun x => ν (x+D))^[i] (ν b0)
  have e (i : ℕ) : β (i+1) = ν (β i+D) := iterate_succ_apply' _ _ _
  refine ⟨β,fun i => ?_⟩
  have up : β i+D ≤ β (i+1) := by rw [e]; exact (h2 _).le
  refine ⟨?_,?_,up⟩
  · cases i with
    | zero => exact h1 _
    | succ i => rw [e]; exact h1 _
  · induction i with
    | zero => exact (h2 _).le
    | succ i ih =>
      have := ih (by rw [e]; exact (h2 _).le)
      rw [e]; have := h2 (β i+D); omega

/-- M disjoint copies of K(v,w] with its mark in (x,y]. -/
def Holds (M q v w x y : ℕ) := ∃ c : ℕ → ℕ, ∀ r < M, x ≤ c r ∧ c r+(w-v) ≤ y ∧ At q v w (c r) ∧
  ∀ r' < r, c r'+(w-v) ≤ c r

lemma Holds.mono (H : Holds M q v w x y) (l : a ≤ x) (u : y ≤ b) : Holds M q v w a b := by
  obtain ⟨c,h⟩ := H
  exact ⟨c,fun r hr => ⟨l.trans (h r hr).1,(h r hr).2.1.trans u,(h r hr).2.2⟩⟩

/-- F is the first age at or after n at which the image is low. -/
def Loss (s x y n F : ℕ) := n ≤ F ∧ (∀ j, n ≤ j → j < F → Hi s P P x y j) ∧ ¬ Hi s P P x y F

lemma loss_exists (S : Unb) (T : Top s) (H : Bd i x y) (n : ℕ) : ∃ F, Loss s x y n F := by
  classical
  have ex : ∃ F, n ≤ F ∧ ¬ Hi s P P x y F := by
    obtain ⟨F,h1,h2⟩ := low_ages S T whole H n; exact ⟨F,h1,h2⟩
  refine ⟨Nat.find ex,(Nat.find_spec ex).1,fun j h1 h2 => ?_,(Nat.find_spec ex).2⟩
  by_contra g
  exact Nat.find_min ex h2 ⟨h1,g⟩

lemma Loss.least {F G : ℕ} (H : Loss s x y n F) (nG : n ≤ G) (g : ¬ Hi s P P x y G) : F ≤ G := by
  by_contra! l
  exact g (H.2.1 G nG l)

/-- **Common high ages with separated first losses.** From any infinite class of levels, m seeds
are selected once; at arbitrarily late ages n all are high for L steps and contain the marked word
M times disjointly at each step, and their first losses from n on are at least D apart. -/
theorem compare (S : Unb) (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Nested z b0 l h)
    (hC : C.Infinite) (m D L M q : ℕ) (hV : ∃ i, Bd i v w) :
    ∃ β : ℕ → ℕ, (∀ i, β i ∈ C ∧ b0 ≤ β i ∧ β i+D ≤ β (i+1)) ∧ ∀ N, ∃ n ≥ N,
      (∀ i < m, ∀ j < L, Hi s P P (l (β i)) (h (β i)) (n+j) ∧
        Holds M q v w (P^[n+j] (l (β i))) (P^[n+j] (h (β i)))) ∧
      ∃ F : ℕ → ℕ, (∀ i < m, Loss s (l (β i)) (h (β i)) n (F i)) ∧
        ∀ i, i+1 < m → F (i+1)+D ≤ F i := by
  classical
  obtain ⟨β,hβ⟩ := spaced hC b0 D
  refine ⟨β,hβ,fun N => ?_⟩
  have mono : Monotone β := monotone_nat_of_le_succ fun i => by have := (hβ i).2.2; omega
  obtain ⟨i0,g⟩ := T.hit
  let B := β m
  obtain ⟨n0,hn,f,h1,h2,h3⟩ := requests hz hs B [(0,Kol.u i0,Kol.u (i0+1)),(q,v,w)]
    (by simpa using ⟨⟨i0,row_bd (two_le g)⟩,hV⟩) (L+B+1) (M+1) (N+B)
  have b0B : β 0 ≤ B := mono (Nat.zero_le _)
  have at_age (i : ℕ) (hi : i ≤ m) (e : ℕ) (e1 : n0-β 0 ≤ e) (e2 : e+β i ≤ n0+L+B) :
      Hi s P P (l (β i)) (h (β i)) e ∧ Holds M q v w (P^[e] (l (β i))) (P^[e] (h (β i))) := by
    have bi : β i ≤ B := mono hi
    have bi0 : β 0 ≤ β i := mono (Nat.zero_le _)
    let j := e+β i-n0
    have ej : e = j+(n0-β i) := by omega
    have pk := h1 (β i) bi
    have lo := E.lo _ (hβ i).2.1
    have up := E.hi _ (hβ i).2.1
    have cover (r : ℕ) (hr : r < M+1) : P^[e] (l (β i)) ≤ P^[j] (f r).1 ∧
        P^[j] (f r).2 ≤ P^[e] (h (β i)) := by
      obtain ⟨p1,-,p3,-⟩ := pk r hr
      rw [ej,iterate_add_apply,iterate_add_apply]
      exact ⟨P_iter_mono j ((P_iter_mono _ lo).trans p1),P_iter_mono j (p3.trans (P_iter_mono _ up))⟩
    constructor
    · obtain ⟨c,c1,c2,c3⟩ := h3 0 (Nat.succ_pos _) j (by omega) _ List.mem_cons_self
      dsimp only at c2 c3
      obtain ⟨k1,k2⟩ := cover 0 (Nat.succ_pos _)
      have g := g
      rw [Place.row,← c3.word] at g
      exact High.mono g (k1.trans c1) (by omega) (c2.trans k2)
    · have ex : ∀ r, r < M → ∃ c, P^[j] (f r).1 ≤ c ∧ c+(w-v) ≤ P^[j] (f r).2 ∧ At q v w c :=
        fun r hr => h3 r (by omega) j (by omega) (q,v,w) (List.mem_cons_of_mem _ List.mem_cons_self)
      choose! c c1 c2 c3 using ex
      refine ⟨c,fun r hr => ⟨(cover r (by omega)).1.trans (c1 r hr),
        (c2 r hr).trans (cover r (by omega)).2,c3 r hr,fun r' hr' => ?_⟩⟩
      exact ((c2 r' (by omega)).trans (h2 j r (by omega) r' hr')).trans (c1 r hr)
  have ex : ∀ i, ∃ F, Loss s (l (β i)) (h (β i)) (n0-β 0) F := fun i =>
    loss_exists S T (E.bd _ (hβ i).2.1) _
  choose F hF using ex
  refine ⟨n0-β 0,by omega,fun i hi j hj => at_age i hi.le _ (by omega) ?_,F,fun i _ => hF i,
    fun i hi => ?_⟩
  · have : β i ≤ B := mono hi.le
    omega
  · have bi : β (i+1) ≤ B := mono hi.le
    have gap := (hβ i).2.2
    have late : n0-β 0+β (i+1) ≤ F i+β i := by
      by_contra! l
      exact (hF i).2.2 (at_age i (by omega) _ (hF i).1 (by omega)).1
    have := (hF (i+1)).least (G := F i+β i-β (i+1)) (by omega) (fun g => (hF i).2.2 (by
      have := E.iter (hβ i).2.1 (β (i+1)-β i) (F i+β i-β (i+1))
      rw [show β i+(β (i+1)-β i) = β (i+1) by omega,
        show β (i+1)-β i+(F i+β i-β (i+1)) = F i by omega] at this
      exact High.mono g this.1 (P_iter_mono _ (E.bd _ (hβ (i+1)).2.1).le) this.2))
    omega

/-- **One letter with many loss ages.** Fixed letters κ and phase bits η exist so that for every
precision Q, number m, separation D, length L, multiplicity M and marked band word, m sites of the
path have the same first Q letters and phase bits, and satisfy the conclusion of `compare`. -/
theorem common_high (S : Unb) (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (hC : C.Infinite) :
    ∃ κ η : ℕ → Bool, ∀ Q m D L M q v w, (∃ i, Bd i v w) →
      ∃ β : ℕ → ℕ, (∀ i, β i ∈ Cls C (fun b => z b-1) κ η Q ∧ 2 ≤ β i ∧ β i+D ≤ β (i+1)) ∧
        ∀ N, ∃ n ≥ N, (∀ i < m, ∀ j < L, Hi s P P (z (β i)-1) (z (β i)) (n+j) ∧
          Holds M q v w (P^[n+j] (z (β i)-1)) (P^[n+j] (z (β i)))) ∧
        ∃ F : ℕ → ℕ, (∀ i < m, Loss s (z (β i)-1) (z (β i)) n (F i)) ∧
          ∀ i, i+1 < m → F (i+1)+D ≤ F i := by
  obtain ⟨κ,η,h⟩ := classes hC fun b => z b-1
  exact ⟨κ,η,fun Q m D L M q _ _ V => compare S T hz hs (sites hz) (h Q) m D L M q V⟩

/-- **Simultaneous realization**: every finite list of seeds occurs, with q further mark digits at
each age through H, inside one descendant of a fixed site of the path; the whole high/low schedules
through age H are reproduced. -/
theorem realize (hz : Path z) (hs : ∀ b, Suf (z b)) (B : ℕ) (R : List (ℕ × ℕ))
    (hR : ∀ v ∈ R, ∃ i, Bd i v.1 v.2) (H q N : ℕ) : ∃ n ≥ N, ∀ v ∈ R, ∃ c,
      P^[n] (z B-1) ≤ c ∧ c+(v.2-v.1) ≤ P^[n] (z B) ∧ ∀ m ≤ H,
        At q (P^[m] v.1) (P^[m] v.2) (P^[m] c) ∧
        P^[m] c+(P^[m] v.2-P^[m] v.1) = P^[m] (c+(v.2-v.1)) ∧
        (Hi s P P c (c+(v.2-v.1)) m ↔ Hi s P P v.1 v.2 m) := by
  obtain ⟨n,hn,f,h1,-,h3⟩ := requests hz hs B (R.map fun v => (q+H,v.1,v.2)) (by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hv
    exact hR w hw) 1 1 (N+B)
  obtain ⟨p1,-,p3,-⟩ := h1 B le_rfl 0 one_pos
  refine ⟨n-B,by omega,fun v hv => ?_⟩
  obtain ⟨i,hi⟩ := hR v hv
  obtain ⟨c,c1,c2,c3⟩ := h3 0 one_pos 0 one_pos _ (List.mem_map.2 ⟨v,hv,rfl⟩)
  exact ⟨c,p1.trans c1,c2.trans p3,fun m hm =>
    ⟨(P_it hi.le (c3.weaken (by dsimp only; omega))).1,(P_it (r := q) hi.le (c3.weaken (by dsimp only; omega))).2,
      same_past hi.le c3 (by dsimp only; omega)⟩⟩

/-- Equal starting cuts and lengths have equal schedules: different schedules do not collapse. -/
theorem apart_starts {v w v' w' c c' : ℕ}
    (h1 : Hi s P P c (c+(w-v)) m ↔ Hi s P P v w m) (h2 : Hi s P P c' (c'+(w'-v')) m ↔ Hi s P P v' w' m)
    (len : w-v = w'-v') (ne : ¬ (Hi s P P v w m ↔ Hi s P P v' w' m)) : c ≠ c' := by
  rintro rfl
  rw [len] at h1
  exact ne (h1.symm.trans h2)

/-! ### What can be required of the initial word -/

/-- r is the first high age after f. -/
def Back (s x y f r : ℕ) := f < r ∧ Hi s P P x y r ∧ ∀ j, f < j → j < r → ¬ Hi s P P x y j

lemma back_exists (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Nested z b0 l h)
    (hb : b0 ≤ b) (f : ℕ) : ∃ r, Back s (l b) (h b) f r := by
  classical
  have ex : ∃ r, f < r ∧ Hi s P P (l b) (h b) r := by
    obtain ⟨n,hn,g⟩ := site_runs T hz hs b 1 (f+b+1)
    have := g b le_rfl 0 one_pos
    exact ⟨n-b+0,by omega,High.mono this (P_iter_mono _ (E.lo b hb))
      (P_iter_mono _ (Nat.sub_le _ _)) (P_iter_mono _ (E.hi b hb))⟩
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,fun j h1 h2 g => Nat.find_min ex h2 ⟨h1,g⟩⟩

/-- Alternative 1: some fixed radius is high infinitely often. -/
def Often (s : ℕ) (z : ℕ → ℕ) := ∃ d ≥ 3, {b | High s (Jl z d b) (Jh z d b)}.Infinite
/-- Alternative 2: every fixed radius is eventually low. -/
def Rare (s : ℕ) (z : ℕ → ℕ) := ∀ d, ∃ b1, ∀ b ≥ b1, ¬ High s (Jl z d b) (Jh z d b)

theorem alternatives (hz : Path z) : Often s z ∨ Rare s z := by
  by_cases c : Often s z
  · exact Or.inl c
  · refine Or.inr fun d => ?_
    unfold Often at c
    push Not at c
    have fin := c (max d 3) (le_max_right _ _)
    obtain ⟨b1,h1⟩ := fin.bddAbove
    refine ⟨b1+1,fun b hb g => ?_⟩
    have := hz.ge b
    have := h1 (show b ∈ {b | High s (Jl z (max d 3) b) (Jh z (max d 3) b)} from
      High.mono g (by unfold Jl; omega) (by unfold Jl Jh; omega) (by unfold Jh; omega))
    omega

/-- **Alternative 1.** One high word at one start parity occurs infinitely often, with one common
first loss f. Either infinitely many of these seeds have one common first recovery age, or there is
a sequence of them with strictly increasing first recovery ages, agreeing with fixed initial phase
bits through ever longer prefixes. -/
theorem often (S : Unb) (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (O : Often s z) :
    ∃ d ≥ 3, ∃ C : Set ℕ, C.Infinite ∧ ∃ f ≥ 1, (∀ b ∈ C, 3*d+7 ≤ b ∧
      Life s P P (Jl z d b) (Jh z d b) f) ∧
      (∀ b ∈ C, ∀ c ∈ C, seg (Jl z d b) (Jh z d b) = seg (Jl z d c) (Jh z d c) ∧
        (Jl z d b).bodd = (Jl z d c).bodd) ∧
      ((∃ r, {b ∈ C | Back s (Jl z d b) (Jh z d b) f r}.Infinite) ∨
        ∃ κ η : ℕ → Bool, (∀ q, (Cls C (Jl z d) κ η q).Infinite) ∧ ∃ β r : ℕ → ℕ, StrictMono β ∧
          StrictMono r ∧ ∀ i, β i ∈ Cls C (Jl z d) κ η i ∧
            Back s (Jl z d (β i)) (Jh z d (β i)) f (r i)) := by
  classical
  obtain ⟨d,d3,inf⟩ := O
  have E := radius hz d
  have inf' : ({b | High s (Jl z d b) (Jh z d b)} \ Set.Iio (3*d+7)).Infinite :=
    inf.sdiff (Set.finite_Iio _)
  obtain ⟨κ0,η0,hc⟩ := classes inf' (Jl z d)
  let C := Cls ({b | High s (Jl z d b) (Jh z d b)} \ Set.Iio (3*d+7)) (Jl z d) κ0 η0 (2*d+1)
  have ge (b : ℕ) (hb : b ∈ C) : 3*d+7 ≤ b := by
    have := hb.1.2; simpa using this
  have hh (b : ℕ) (hb : b ∈ C) : High s (Jl z d b) (Jh z d b) := hb.1.1
  have len (b : ℕ) (hb : b ∈ C) : Jh z d b = Jl z d b+(2*d+1) := by
    have := hz.ge b; have := ge b hb; unfold Jl Jh; omega
  have word (b c : ℕ) (hb : b ∈ C) (hc : c ∈ C) :
      seg (Jl z d b) (Jh z d b) = seg (Jl z d c) (Jh z d c) := by
    rw [len b hb,len c hc]; exact Cls.word hb hc
  have par (b c : ℕ) (hb : b ∈ C) (hc : c ∈ C) : (Jl z d b).bodd = (Jl z d c).bodd :=
    ((hb.2 0 (by omega)).2).trans ((hc.2 0 (by omega)).2).symm
  have Cinf : C.Infinite := hc _
  obtain ⟨b1,hb1⟩ := Cinf.nonempty
  obtain ⟨f,hf⟩ := life_exists S T whole (E.bd b1 (ge b1 hb1))
  have f1 : 1 ≤ f := by
    by_contra! l
    obtain rfl : f = 0 := by omega
    exact hf.2 (hh b1 hb1)
  have life (b : ℕ) (hb : b ∈ C) : Life s P P (Jl z d b) (Jh z d b) f := by
    have e1 := len b1 hb1
    have e := len b hb
    have e2 : Jh z d b = Jl z d b+(Jh z d b1-Jl z d b1) := by omega
    have B := E.bd b (ge b hb)
    rw [e2] at B ⊢
    exact life_eq S T whole (E.bd b1 (ge b1 hb1)) B
      ⟨by rw [← e2]; exact word b b1 hb hb1,by rw [one,one,par b b1 hb hb1]⟩ hf
  refine ⟨d,d3,C,Cinf,f,f1,fun b hb => ⟨ge b hb,life b hb⟩,fun b hb c hc => ⟨word b c hb hc,par b c hb hc⟩,?_⟩
  by_cases c : ∃ r, {b ∈ C | Back s (Jl z d b) (Jh z d b) f r}.Infinite
  · exact Or.inl c
  refine Or.inr ?_
  push Not at c
  obtain ⟨κ,η,cl⟩ := classes Cinf (Jl z d)
  refine ⟨κ,η,cl,?_⟩
  have low (R : ℕ) : {b ∈ C | ∃ r ≤ R, Back s (Jl z d b) (Jh z d b) f r}.Finite := by
    refine ((Set.finite_Iic R).biUnion fun r _ => c r).subset ?_
    rintro b ⟨hb,r,hr,g⟩
    exact Set.mem_biUnion (Set.mem_Iic.2 hr) ⟨hb,g⟩
  have next (i N R : ℕ) : ∃ p : ℕ × ℕ, N < p.1 ∧ R < p.2 ∧ p.1 ∈ Cls C (Jl z d) κ η i ∧
      Back s (Jl z d p.1) (Jh z d p.1) f p.2 := by
    have := (cl i).sdiff ((low R).union (Set.finite_Iic N))
    obtain ⟨b,hb,no⟩ := this.nonempty
    obtain ⟨r,hr⟩ := back_exists T hz hs E (ge b hb.1) f
    refine ⟨(b,r),?_,?_,hb,hr⟩
    · by_contra! g; exact no (Or.inr g)
    · by_contra! g; exact no (Or.inl ⟨hb.1,r,g,hr⟩)
  choose ν n1 n2 n3 n4 using next
  let σ : ℕ → ℕ × ℕ := fun i => Nat.rec (ν 0 0 0) (fun i p => ν (i+1) p.1 p.2) i
  have st (i : ℕ) : σ (i+1) = ν (i+1) (σ i).1 (σ i).2 := rfl
  refine ⟨fun i => (σ i).1,fun i => (σ i).2,strictMono_nat_of_lt_succ fun i => ?_,
    strictMono_nat_of_lt_succ fun i => ?_,fun i => ?_⟩
  · rw [st]; exact n1 _ _ _
  · rw [st]; exact n2 _ _ _
  · cases i with
    | zero => exact ⟨n3 _ _ _,n4 _ _ _⟩
    | succ i => dsimp only; rw [st]; exact ⟨n3 _ _ _,n4 _ _ _⟩

lemma iter_width (xy : x ≤ y) (m : ℕ) : P^[m] y-P^[m] x ≤ 2^m*(y-x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply',Nat.pow_succ]
    have := P_sub_le (P_iter_mono m xy)
    calc _ ≤ 2*(P^[m] y-P^[m] x) := this
      _ ≤ 2*(2^m*(y-x)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- **Alternative 2.** The first H images of late path sites are all low; first high ages exist and
tend to infinity. -/
theorem rare (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (R : Rare s z) :
    (∀ H, ∃ b1, ∀ b ≥ b1, ∀ m < H, ¬ Hi s P P (z b-1) (z b) m) ∧
    ∃ g : ℕ → ℕ, (∀ b, Hi s P P (z b-1) (z b) (g b) ∧ ∀ m < g b, ¬ Hi s P P (z b-1) (z b) m) ∧
      ∀ H, ∃ b1, ∀ b ≥ b1, H ≤ g b := by
  classical
  have first : ∀ H, ∃ b1, ∀ b ≥ b1, ∀ m < H, ¬ Hi s P P (z b-1) (z b) m := by
    intro H
    induction H with
    | zero => exact ⟨0,fun _ _ _ h => by omega⟩
    | succ H ih =>
      obtain ⟨b1,h1⟩ := ih
      obtain ⟨b2,h2⟩ := R (2^H)
      refine ⟨max b1 b2,fun b hb m hm g => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with l | rfl
      · exact h1 b (by omega) m l g
      · have e := hz.nest b m 0
        rw [Nat.add_zero] at e
        have w := iter_width (Nat.sub_le (z b) 1) m
        have g3 := hz.ge b
        rw [show z b-(z b-1) = 1 by omega,Nat.mul_one] at w
        have e1 : P^[m] (z b-1) ≤ z (b+m)-1 := e.1
        have e2 : z (b+m) ≤ P^[m] (z b) := e.2
        have := hz.ge (b+m)
        exact h2 (b+m) (by omega) (High.mono g (by unfold Jl; omega)
          (P_iter_mono m (Nat.sub_le (z b) 1)) (by unfold Jh; omega))
  refine ⟨first,?_⟩
  have ex : ∀ b, ∃ r, Hi s P P (z b-1) (z b) r := by
    intro b
    obtain ⟨n,-,g⟩ := site_runs T hz hs b 1 0
    exact ⟨_,g b le_rfl 0 one_pos⟩
  refine ⟨fun b => Nat.find (ex b),fun b => ⟨Nat.find_spec (ex b),fun m hm => Nat.find_min (ex b) hm⟩,
    fun H => ?_⟩
  obtain ⟨b1,h1⟩ := first H
  refine ⟨b1,fun b hb => ?_⟩
  by_contra! l
  exact h1 b hb _ l (Nat.find_spec (ex b))

end Kol.Rp
