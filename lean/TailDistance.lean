import TailReverse

/-! Linear return distances for three-predecessors D1 and D2. -/
namespace Kol.TailTwo
open Kol.Seeds Kol.ReturnGaps Kol.FirstStart Kol.ReturnPads

def Recurrent := ∀ a b : ℕ, a ≤ b → ∀ N, ∃ x y, N ≤ x ∧ x ≤ y ∧ seg x y = seg a b

def Both (C : ℕ) := ∀ l : ℕ, 1 ≤ l → ∃ n, 3 ≤ n ∧ n ≤ C*(l+1) ∧
  (seg 2 (2+l)).reverse <:+: pre n ∧ seg n (n+l) = seg 2 (2+l)

def Initial (C : ℕ) := ∀ l : ℕ, 1 ≤ l → ∃ d, 0 < d ∧ d ≤ C*(l+1) ∧
  seg d (d+l) = pre l

lemma scale (l : ℕ) : ∃ i, 2+l ≤ u i ∧ u i ≤ 2*(l+1) := by
  have ex : ∃ i, 2+l ≤ u i := ⟨l,by have := Dek.u_ge l; omega⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => simp [u]
  | succ i =>
    have t := Nat.find_min ex (show i < Nat.find ex by omega)
    rw [u_succ]
    have := PR.P_le_two (u i)
    omega

lemma high (i : ℕ) : u i ≤ endCut i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [u_succ,end_step]; exact (P_mono ih).trans (Nat.le_succ _)

lemma dist_bound {x m : ℕ} (hx : x ≤ u m) (i : ℕ) :
    left^[i] x ≤ 2^m * u i := by
  have q : left^[i] x ≤ P^[i] x := by
    induction i with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (Nat.sub_le _ _).trans (P_mono ih)
  apply (q.trans (P_iter_mono i hx)).trans
  unfold u
  rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
  exact PR.P_iter_le _ _

lemma prefix_back {n : ℕ} (hn : 2 ≤ n)
    (t : [true,false] <+: W n) : seg (n-2) n = pre 2 := by
  obtain ⟨w,eq⟩ := t
  unfold W at eq
  have q := congrArg List.length eq
  simp [length_pre] at q
  have r := congrArg List.reverse eq
  simp only [List.reverse_reverse,List.reverse_append] at r
  rw [seg,← r,show n-2 = w.reverse.length by simp; omega,List.drop_left]
  rfl

variable {M : ℕ}

lemma copies (h : 2 < M) (e : Same M) (i l : ℕ) (hl : 2+l ≤ u i) :
    ∃ d, i ≤ d ∧ 0 < d ∧ 2+d = left^[3+i] M ∧
      (seg 2 (2+l)).reverse <:+: pre (2+d) ∧
      Shift 0 2 (2+l) d ∧ (k (M-1) = true → Shift 0 0 (2+l) d) := by
  obtain ⟨d,s,dl,_⟩ := grow_copy h (e (3+i))
  have ge := grows h (3+i)
  have big : u i ≤ endCut (3+i) := by
    have mono : Monotone endCut := monotone_nat_of_le_succ (fun j => by
      rw [end_step]; have := le_P (endCut j); omega)
    exact (high i).trans (mono (by omega))
  have p := s.inner le_rfl (Nat.le_add_right 2 l) (hl.trans big)
  obtain ⟨b,t⟩ := mirror h e i
  rw [← dl] at t
  refine ⟨d,by omega,s.pos,dl,?_,p,?_⟩
  · obtain ⟨w,r⟩ := t
    unfold W at r
    have z := congrArg List.reverse r
    rw [List.reverse_reverse,← seg_append (Nat.le_add_right 2 l) hl] at z
    simp only [List.reverse_append] at z
    exact ⟨w.reverse ++ (seg (2+l) (u i)).reverse,(Z (k (M-1)) b).reverse,
      by rw [← z]; simp only [List.append_assoc]⟩
  · intro km
    rw [km] at t
    have a : [true,false] <+: W (2+d) :=
      (show [true,false] <+: Z true b from ⟨[true],rfl⟩).trans
        ((List.prefix_append _ _).trans t)
    have back := prefix_back (by omega) a
    rw [show 2+d-2 = d by omega] at back
    refine ⟨s.pos,?_,by simp [phs]⟩
    rw [Nat.zero_add,← seg_append (show d ≤ 2+d by omega) (by omega),← p.eq,back,
      pre_append_seg (by omega)]
    rfl

theorem D1 (h : 2 < M) (e : Same M) :
    ∃ C, Both C ∧ (k (M-1) = true → Initial C ∧ Recurrent) := by
  let m := left^[3] M
  have bd (i l : ℕ) (q : u i ≤ 2*(l+1)) : left^[3+i] M ≤ 2^m*2*(l+1) := by
    rw [Nat.add_comm 3 i,Function.iterate_add_apply,mul_assoc]
    exact (dist_bound (show m ≤ u m by have := Dek.u_ge m; omega) i).trans
      (Nat.mul_le_mul_left _ q)
  refine ⟨2^m*2,?_,?_⟩
  · intro l _
    obtain ⟨i,lo,hi⟩ := scale l
    obtain ⟨d,_,pos,eq,r,p,_⟩ := copies h e i l lo
    exact ⟨2+d,by omega,eq.le.trans (bd i l hi),r,by rw [show 2+d+l = 2+l+d by omega,p.eq]⟩
  · intro km
    constructor
    · intro l _
      obtain ⟨i,lo,hi⟩ := scale l
      obtain ⟨d,_,pos,eq,_,_,q⟩ := copies h e i l lo
      have t := ((q km).inner le_rfl (Nat.zero_le l) (by omega)).eq
      rw [Nat.zero_add,add_comm l d] at t
      exact ⟨d,pos,by have := bd i l hi; omega,t.symm⟩
    · intro a b ab N
      obtain ⟨d,lo,_,_,_,_,q⟩ := copies h e (N+b) b (by have := Dek.u_ge (N+b); omega)
      exact ⟨a+d,b+d,by omega,by omega,((q km).inner (Nat.zero_le a) ab (by omega)).eq.symm⟩

theorem D2 (r : TailRec) : {w | RO.IsFactor w} = {w | Lang w} ∨ ∃ C, Both C := by
  rcases published_D.mp r with eq|⟨M,h,e⟩
  · exact Or.inl eq
  obtain ⟨C,p,_⟩ := D1 h e
  exact Or.inr ⟨C,p⟩

theorem no_match (no : ¬ ExactTwo) :
    (TailRec ↔ Recurrent) ∧ (Recurrent ↔ {w | RO.IsFactor w} = {w | Lang w}) := by
  have a : TailRec ↔ Universal := theoremD.trans (or_iff_left no)
  have b : Recurrent → TailRec := fun r x y _ => r x y
  exact ⟨⟨fun r => universal_recurrent (a.mp r),b⟩,
    ⟨fun r => language_eq.mpr (a.mp (b r)),fun e => universal_recurrent (language_eq.mp e)⟩⟩

#print axioms D1
#print axioms D2
#print axioms no_match
end Kol.TailTwo
