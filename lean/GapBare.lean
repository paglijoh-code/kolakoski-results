import GapEnds
import SupInst

/-! signed-gaps, towards conclusion 3: bare endpoint orbits and the finite number of exact
occurrences of a bare cut without strong supply. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
open Finset
variable {a b c d x y z r q n m N M B K L t i j u v a' b' c' d' : ℕ} {S : ℕ → ℕ → Prop}

section
variable (A : ¬ Supply 3 3) (H : Sup S)
include H

lemma ends_pad (hx : 4 ≤ x) (s : S x x) : S (right x) (right x) ∧ S (left x) (left x) := by
  have p := H.pad x x hx le_rfl s
  have o : left x ≤ right x := by unfold left right; omega
  exact ⟨H.sub _ _ _ _ p o le_rfl le_rfl,H.sub _ _ _ _ p le_rfl le_rfl o⟩

omit H in
lemma stay {f : ℕ → ℕ} (hf : ∀ x, 4 ≤ x → S x x → S (f x) (f x)) (big : ∀ i, 1 ≤ i → 4 ≤ f^[i] x)
    (hi : 1 ≤ i) (s : S (f^[i] x) (f^[i] x)) (ij : i ≤ j) : S (f^[j] x) (f^[j] x) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le ij
  clear ij
  induction e with
  | zero => exact s
  | succ e ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply']
    exact hf _ (big _ (by omega)) ih

variable (G : Good S M)
include A G

theorem bare_right (hx : 3 ≤ x) : ∃ I, ∀ i ≥ I, S (right^[i] x) (right^[i] x) := by
  by_contra! no
  obtain ⟨N,hN⟩ := G.between
  have all (i : ℕ) (hi : 1 ≤ i) : ¬ S (right^[i] x) (right^[i] x) := by
    intro s
    obtain ⟨j,ij,g⟩ := no i
    exact g (stay (fun y hy s => (ends_pad H hy s).1)
      (fun i hi => by have := right_far' x i; omega) hi s ij)
  obtain ⟨p,q,p',q',g,l,lo,hi⟩ := hN (right^[N+1] x) (by have := right_far' x (N+1); omega)
  obtain ⟨e,_⟩ := right_edge H G A (fun s t => by
    rw [← Function.iterate_add_apply] at t
    exact all _ (by omega) (H.sub _ _ _ _ t le_rfl le_rfl (Nat.le_succ _))) g l lo hi
  exact all (N+1) (by omega) (H.sub _ _ _ _ g.1.2.2.1 lo le_rfl e.le)

theorem bare_left (hx : 3 ≤ x) : ∃ I, ∀ i ≥ I, S (left^[i] x) (left^[i] x) := by
  by_contra! no
  obtain ⟨N,hN⟩ := G.between
  have all (i : ℕ) (hi : 1 ≤ i) : ¬ S (left^[i] x) (left^[i] x) := by
    intro s
    obtain ⟨j,ij,g⟩ := no i
    exact g (stay (fun y hy s => (ends_pad H hy s).2)
      (fun i hi => by have := left_iter_ge hx i; omega) hi s ij)
  have big := left_iter_ge hx (N+1)
  obtain ⟨p,q,p',q',g,l,lo,hi⟩ := hN (left^[N+1] x-1) (by omega)
  obtain ⟨e,_⟩ := left_edge H G A (x := left^[N+1] x) (fun s t => by
    rw [← Function.iterate_add_apply] at t
    exact all _ (by omega) (H.sub _ _ _ _ t (Nat.sub_le _ _) le_rfl le_rfl)) g l
      (by omega) (by omega)
  apply all (N+1) (by omega)
  rw [e]
  exact H.sub _ _ _ _ g.2.1.2.2.1 le_rfl le_rfl g.2.1.2.1

omit A H in
/-- A four-letter gap persists. -/
lemma gap_stays (h : Nx S a b a' b') (l : M ≤ a) (pos : b < a') (t : ℕ) :
    right^[t] b < left^[t] a' := by
  induction t with
  | zero => exact pos
  | succ t ih =>
    have g := G.iter h l t
    have := (kinds ((G.shape g.2 g.1).resolve_left (by omega))).2.1
    simp only [Function.iterate_succ_apply']
    omega
end

lemma pull (n : ℕ) : ∀ b c, seg b (b+n) = seg c (c+n) → ceq (b+n) (c+n) → ceq b c := by
  induction n with
  | zero => exact fun b c _ h => h
  | succ n ih =>
    intro b c w h
    rw [seg_cons (show b < b+(n+1) by omega),seg_cons (show c < c+(n+1) by omega)] at w
    obtain ⟨e,w⟩ := List.cons.inj w
    have g := ih (b+1) (c+1)
      (by rwa [show b+1+n = b+(n+1) by omega,show c+1+n = c+(n+1) by omega])
      (by rwa [show b+1+n = b+(n+1) by omega,show c+1+n = c+(n+1) by omega])
    exact all_bits.mpr fun m => (Dek.phs_step_iff e).mp (all_bits.mp g m)

/-- Equal histories have equal right pad itineraries. -/
lemma ceq_iter_right (h : ceq x y) (t : ℕ) : (right^[t] x).bodd = (right^[t] y).bodd := by
  have go : ceq (right^[t] x) (right^[t] y) := by
    induction t with
    | zero => exact h
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      refine all_bits.mpr fun m => ?_
      have p := all_bits.mp (ceq_P ih) m
      have e : k (P (right^[t] x)) = k (P (right^[t] y)) := by rw [k_P,k_P]; exact ih 0
      exact (Dek.phs_step_iff e).mpr p
  exact go 0

lemma full_iff : Full x x y ↔ ceq y x := by
  refine ⟨fun h => all_bits.mpr fun r => (h r).bits,fun h r => ⟨?_,all_bits.mp h r⟩⟩
  rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self]

lemma strong_ceq (h : ceq y x) (s : Strong y y) : Strong x x := by
  refine strong_at le_rfl (full_iff.mpr h) ?_
  rwa [Nat.sub_self,Nat.add_zero]

/-- A bare cut without strong supply has boundedly many exact occurrences, uniformly. -/
theorem few (A : ¬ Supply 3 3) (R : Rows Strong B) : ∃ K, ∀ x, ¬ Strong x x →
    ∀ T : Finset ℕ, (∀ c ∈ T, ceq c x) → T.card ≤ K := by
  classical
  obtain ⟨M,G⟩ := good A sup_strong R
  obtain ⟨N,hN⟩ := roots A sup_strong R
  obtain ⟨W,hW⟩ := G.between
  refine ⟨W+(N+1)*(4*3),fun x nx T hT => ?_⟩
  have bad {c : ℕ} (h : c ∈ T) : ¬ Strong c c := fun s => nx (strong_ceq (hT c h) s)
  have dat (c : ℕ) : ∃ q : ℕ × ℕ × Fin 3, c ∈ T → W ≤ c → ∃ t a b a' b', q.1 ≤ N ∧
      Nx Strong q.1 b a' b' ∧ M ≤ left^[t] q.1 ∧
      Nx Strong (left^[t] q.1) (right^[t] b) a (right^[t] b') ∧ q.2.1 < 4 ∧
      right^[t] b < a ∧
      c = right^[t] b+q.2.1 ∧ seg (right^[t] b) a = ![Gap.D,Gap.X,Gap.Y] q.2.2 := by
    by_cases h : c ∈ T ∧ W ≤ c
    · obtain ⟨a,b,a',b',g,l,lo,hi⟩ := hW c h.2
      have i0 := g.bare sup_strong lo hi.le (bad h.1)
      have sh := (G.shape g l).resolve_left (by omega)
      have four := (kinds sh).1
      obtain ⟨t,p,q,p',q',hp,al,e,f,e',f'⟩ := ancestor A sup_strong hN g
      have g0 : Nx Strong p q p' q' := al 0 (Nat.zero_le _)
      have ew : ∃ w : Fin 3, seg b a' = ![Gap.D,Gap.X,Gap.Y] w := by
        rcases sh.1 with s | s | s
        · exact ⟨0,s⟩
        · exact ⟨1,s⟩
        · exact ⟨2,s⟩
      obtain ⟨w,hw⟩ := ew
      refine ⟨(p,c-b,w),fun _ _ => ⟨t,a',q,p',q',hp,g0,?_,?_,?_,?_,?_,?_⟩⟩
      · dsimp only; omega
      · dsimp only; rwa [e,f,f']
      · dsimp only; omega
      · omega
      · dsimp only; omega
      · rwa [f]
    · exact ⟨(0,0,0),fun a b => (h ⟨a,b⟩).elim⟩
  choose f hf using dat
  have split := card_filter_add_card_filter_not (s := T) (fun c => c < W)
  have e1 : (T.filter fun c => c < W).card ≤ W := by
    have := card_le_card (show (T.filter fun c => c < W) ⊆ range W from fun c h =>
      mem_range.mpr (mem_filter.mp h).2)
    rwa [card_range] at this
  have inj : Set.InjOn f (T.filter fun c => ¬ c < W : Set ℕ) := by
    have go {c c' : ℕ} (hc : c ∈ T) (hc' : c' ∈ T) (w : W ≤ c) (w' : W ≤ c') (e : f c = f c')
        (l : c < c') : False := by
      obtain ⟨t,a,b,a',b',_,g,m,g1,_,p,x1,s1⟩ := hf c hc w
      obtain ⟨t',u,v,u',v',_,h,m',h1,lt,p',x2,s2⟩ := hf c' hc' w'
      rw [← e] at h h1 lt x2 s2 m'
      obtain ⟨rfl,rfl,rfl⟩ := g.first h
      have tt : t < t' := by
        by_contra! w
        obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le w
        have := right_far' (right^[t'] b) s
        rw [← Function.iterate_add_apply,Nat.add_comm s t'] at this
        omega
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le tt.le
      have four {p q : ℕ} (e : seg p q = ![Gap.D,Gap.X,Gap.Y] (f c).2.2) : q = p+4 := by
        generalize (f c).2.2 = i at e
        fin_cases i
        · exact (isD e).1
        · exact (isX e).1
        · exact (isY e).1
      have f1 := four s1
      have f2 := four s2
      have word : seg (right^[t] b) (right^[t] b+(f c).2.1) =
          seg (right^[t+s] b) (right^[t+s] b+(f c).2.1) := by
        have e := s1.trans s2.symm
        rw [f1,f2,← seg_append (Nat.le_add_right _ (f c).2.1) (by omega),
          ← seg_append (Nat.le_add_right (right^[t+s] b) (f c).2.1) (by omega)] at e
        exact List.append_inj_left e (by rw [length_seg,length_seg]; omega)
      have eq : ceq (right^[t] b) (right^[t+s] b) := by
        apply pull (f c).2.1 _ _ word
        rw [← x1,← x2]
        exact fun i => (hT c hc i).trans (hT c' hc' i).symm
      refine nonperiodic (x := right^[t] b) (q := s) (fun n st => ?_) (by omega) 0 fun n _ => ?_
      · have g2 := G.iter g1 m n
        exact g2.2.cut sup_strong A (Nat.le_succ _) (by omega) (gap_stays G g1 m p n)
          (g2.2.1.1.trans g2.2.1.2.1) st
      · rw [Function.iterate_add_apply,← Function.iterate_add_apply right s t,Nat.add_comm s t]
        exact (ceq_iter_right eq n).symm
    intro c hc c' hc' e
    have hc := mem_filter.mp (mem_coe.mp hc)
    have hc' := mem_filter.mp (mem_coe.mp hc')
    rcases lt_trichotomy c c' with l | l | l
    · exact (go hc.1 hc'.1 (not_lt.mp hc.2) (not_lt.mp hc'.2) e l).elim
    · exact l
    · exact (go hc'.1 hc.1 (not_lt.mp hc'.2) (not_lt.mp hc.2) e.symm l).elim
  have e2 : (T.filter fun c => ¬ c < W).card ≤ (N+1)*(4*3) := by
    have := card_le_card_of_injOn f (t := range (N+1) ×ˢ (range 4 ×ˢ (univ : Finset (Fin 3))))
      (fun c h => by
        have h := mem_filter.mp (mem_coe.mp h)
        obtain ⟨t,a,b,a',b',p,_,_,_,q,_⟩ := hf c h.1 (not_lt.mp h.2)
        exact mem_coe.mpr (mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_product.mpr ⟨mem_range.mpr q,mem_univ _⟩⟩)) inj
    rwa [card_product,card_product,card_range,card_range,card_univ,Fintype.card_fin] at this
  omega

#print axioms bare_right
#print axioms bare_left
#print axioms few
end Kol.Pairs
