import TailDistance

/-! The cut-1 remark after Theorem D3, using the existing prefix and anchor results. -/
namespace Kol.TailTwo
open Kol.Seeds

lemma long_ones (r : Recurrent) (j : ℕ) : ∃ m, m ∈ PR.A j := by
  let L := PR.H (j+1)
  obtain ⟨a,b,ha,ab,t⟩ := r 0 (0+L) (Nat.zero_le _) 1
  have len := congrArg List.length t
  rw [length_seg,length_seg] at len
  have q : a ∈ PR.S L := by
    refine ⟨ha,fun i hi => ?_⟩
    rw [show b = a+L by omega] at t
    have z := congrArg (·[i]?) t
    rw [RO.seg_get _ _ _ hi,RO.seg_get _ _ _ hi,Nat.zero_add] at z
    exact Option.some.inj z
  obtain ⟨m,h,_⟩ := (PR.thm2 j (PR.H_strictMono (Nat.lt_succ_self j)) le_rfl a).mp q
  exact ⟨m,h⟩

lemma through {m j : ℕ} (p : ∀ i < j, (P^[i] m).bodd = true) :
    phs j m = List.replicate j true := by
  unfold phs
  have t : (List.range j).map (fun i => (P^[i] m).bodd) =
      (List.range j).map (fun _ => true) :=
    List.map_congr_left (fun i hi => p i (List.mem_range.mp hi))
  rw [t,List.map_const',List.length_range]

theorem cut_one (r : Recurrent) (o : ¬ Universal) : ∃ m, PR.allOne m := by
  by_contra no
  apply o
  apply Dek.dekking_of_anchor
  intro j
  obtain ⟨m,l,k2,t⟩ := long_ones r j
  have ex : ∃ i, (P^[i] m).bodd ≠ true := by
    by_contra! z
    exact no ⟨m,l,k2,z⟩
  let i := Nat.find ex
  have bad : (P^[i] m).bodd ≠ true := Nat.find_spec ex
  have eq : (P^[i] m).bodd = false := by simpa using bad
  have p := through (m := m) (j := i) (fun a ha => not_not.mp (Nat.find_min ex ha))
  refine ⟨i,by by_contra! lt; exact bad (t _ lt.le),m,?_⟩
  have sn : phs (i+1) m = phs i m ++ [(P^[i] m).bodd] := by simp [phs,List.range_succ]
  rw [keyK,k2,sn,eq,p,anchorKey]

theorem infinitely_many (r : Recurrent) (o : ¬ Universal) (N : ℕ) :
    ∃ n, N ≤ n ∧ n < P n ∧ ∀ i, (P^[i] n).bodd = true := by
  obtain ⟨m,h,_,t⟩ := cut_one r o
  have l := (PR.iter_ge N).trans (P_iter_mono N h)
  refine ⟨P^[N] m,by omega,PR.P_gt (by omega),fun i => ?_⟩
  rw [← Function.iterate_add_apply]
  exact t _

theorem before_match {M : ℕ} (h : 2 < M) (e : Same M) (s : k (M-1) = true) :
    PR.allOne (M-1) := by
  refine ⟨by omega,s,fun i => ?_⟩
  have q := (Dek.phs_step_iff (m := i+1) (i := 1)
    (s.trans (show true = k 1 by decide))).mp (by rw [Nat.sub_add_cancel (by omega),e _])
  rw [phs_one] at q
  have sn : phs (i+1) (M-1) = phs i (M-1) ++ [(P^[i] (M-1)).bodd] := by
    simp [phs,List.range_succ]
  rw [sn,List.replicate_succ'] at q
  exact (List.append_inj q (by simp [length_phs])).2 |> List.cons.inj |> And.left

#print axioms cut_one
#print axioms infinitely_many
#print axioms before_match
end Kol.TailTwo
