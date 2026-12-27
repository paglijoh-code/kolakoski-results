import SeedLate

/-! Recover one fixed signed seed from hits at unbounded precisions. -/
namespace Kol.Seeds
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Dek

def Seen (s : Bool) (a w n : ℕ) := ∃ u, a < u ∧ Match s n a (a+w) u (u+w)

def Four (s : Bool) (n : ℕ) :=
  Seen s 8 0 n ∨ Seen s 9 0 n ∨ Seen s 10 1 n ∨ Seen s 11 1 n

lemma singleton {x a n : ℕ} {s : Bool} (hx : a < x) (hk : k x = k a)
    (he : (if s then phs n (x+1) else phs n x) = if s then flip (phs n a) else phs n a) :
    Seen s a 1 n := by
  refine ⟨x,hx,?_,he⟩
  rw [seg_single,seg_single,hk]
  cases s <;> simp [orient]

lemma bare {x a n : ℕ} {s : Bool} (hx : a < x)
    (he : phs n x = if s then flip (phs n a) else phs n a) : Seen s a 0 n := by
  refine ⟨x,hx,?_,?_⟩
  · simp [seg_self,orient]
  · simpa using he

lemma through {x n : ℕ} {s : Bool} (hx : 13 ≤ x)
    (h : phs (n+1) x ∈ (targets (n+1) false).map (fun w => if s then flip w else w)) :
    Four s n := by
  have hp := le_P x
  have hl : k (P x-1) = !x.bodd := SQ.k_pred_P (by omega)
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
  have e := eq.symm
  simp only [targets,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false,
    Nat.add_sub_cancel] at hv
  rcases hv with rfl|rfl|hv
  · obtain ⟨u,hu,p⟩ := bare (s := s) (show 9 < x by omega) e
    exact Or.inr (Or.inl ⟨u,hu,truncate p (by omega)⟩)
  · obtain ⟨u,hu,p⟩ := bare (s := s) (show 8 < x by omega) e
    exact Or.inl ⟨u,hu,truncate p (by omega)⟩
  have tail : phs n (P x) = if s then flip (phs n 11) else phs n 11 := by
    rcases hv with rfl|rfl <;> cases s <;> rw [phs_succ] at e <;> exact (List.cons.inj e).2
  right; right
  cases b : x.bodd
  · have k2 : k (P x-1) = true := by rw [hl,b]; rfl
    cases s
    · left
      have hk := k2.trans small.2.2.1.symm
      apply singleton (show 10 < P x-1 by omega) hk
      change phs n (P x-1) = phs n 10
      apply (phs_step_iff hk).mp
      rw [Nat.sub_add_cancel (by omega)]
      exact tail
    · right
      apply singleton (show 11 < P x-1 by omega) (k2.trans small.2.2.2.symm)
      change phs n (P x-1+1) = flip (phs n 11)
      rw [Nat.sub_add_cancel (by omega)]
      exact tail
  · have k2 := (k_P x).trans b
    cases s
    · exact Or.inr (singleton (show 11 < P x by omega) (k2.trans small.2.2.2.symm) tail)
    · left
      have hk := k2.trans small.2.2.1.symm
      apply singleton (show 10 < P x by omega) hk
      exact (reflect_step hk.symm).mpr tail

def Down (Q : ℕ → Prop) := ∀ {n m}, m ≤ n → Q n → Q m

lemma split {Q R : ℕ → Prop} (q : Down Q) (r : Down R) (h : ∀ n, Q n ∨ R n) :
    (∀ n, Q n) ∨ (∀ n, R n) := by
  by_cases f : ∀ n, Q n
  · exact Or.inl f
  push Not at f
  obtain ⟨n,hn⟩ := f
  exact Or.inr fun m => r (le_max_right n m)
    ((h (max n m)).resolve_left fun t => hn (q (le_max_left _ _) t))

lemma down_or {Q R : ℕ → Prop} (q : Down Q) (r : Down R) :
    Down (fun n => Q n ∨ R n) := fun le h => h.imp (q le) (r le)

lemma down_seen {s : Bool} {a w : ℕ} : Down (Seen s a w) := by
  rintro n m le ⟨u,h,p⟩
  exact ⟨u,h,truncate p le⟩

lemma down_four {s : Bool} : Down (Four s) :=
  down_or down_seen (down_or down_seen (down_or down_seen down_seen))

lemma eight (h : Cofinal 8 0) : Cofinal 11 1 := by
  intro n N
  obtain ⟨d,p,lo⟩ := h (n+1) (N+13)
  have q : Match false (n+1) 8 8 (8+d) (8+d) := ⟨p.eq.symm,p.bits.symm⟩
  have m := q.pad (by decide) le_rfl (by omega) le_rfl
  have w := m.word
  have e := m.hist
  change seg (P (8+d)-1) (P (8+d)+1) = seg (P 8-1) (P 8+1) at w
  change phs n (P (8+d)-1) = phs n (P 8-1) at e
  rw [small.2.1] at w e
  have := le_P (8+d)
  have z : Shift n 11 13 (P (8+d)-12) := by
    constructor
    · omega
    · rw [show 11+(P (8+d)-12) = P (8+d)-1 by omega,
          show 13+(P (8+d)-12) = P (8+d)+1 by omega]
      exact w.symm
    · rw [show 11+(P (8+d)-12) = P (8+d)-1 by omega]
      exact e.symm
  exact ⟨_, z.inner le_rfl (by decide) (by decide), by omega⟩

lemma fixed {s : Bool} (h : ∀ n, Four s n) : AnySeed Cofinal := by
  have c := seeds_cofinal (s := s)
  rcases split down_seen (down_or down_seen (down_or down_seen down_seen)) h with e|f
  · exact Or.inr (Or.inr (eight (c.1 e)))
  rcases split down_seen (down_or down_seen down_seen) f with e|g
  · exact Or.inl (c.2.1 e)
  exact Or.inr ((split down_seen down_seen g).imp c.2.2.1 c.2.2.2)

theorem signed (h : ∀ n, ∃ x, 13 ≤ x ∧ phs n x ∈ targets n true) : AnySeed Cofinal := by
  apply Or.elim (split (down_four (s := false)) (down_four (s := true)) _) fixed fixed
  intro n
  obtain ⟨x,hx,h⟩ := h (n+1)
  change phs (n+1) x ∈ targets (n+1) false ++ (targets (n+1) false).map flip at h
  rcases List.mem_append.mp h with pos|neg
  · exact Or.inl (through hx (by simpa using pos))
  · exact Or.inr (through hx neg)

#print axioms signed
end Kol.Seeds
