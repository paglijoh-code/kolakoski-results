import SeedFibre
import SeedHit

/-! Exact survivor semantics and a single strategy for the independent relaxation. -/
namespace Kol.Seeds
variable {w : Word} {n j : ℕ} {both : Bool}

lemma move_len (d : Dir) (w : Word) : (move d w).length = w.length-1 := by
  cases w with
  | nil => rfl
  | cons b u =>
    cases d <;> simp [move,ginv,Binv,inv_len,length_g]

lemma move_take (d : Dir) (w : Word) (n : ℕ) :
    move d (w.take (n+1)) = (move d w).take n := by
  cases w with
  | nil => simp [move]
  | cons b u => cases d <;> simp [move,ginv,Binv,g,cross_take,inv_take]

lemma follow_take (p : Path) (w : Word) (n : ℕ) :
    follow (w.take (n+p.length)) p = (follow w p).take n := by
  induction p generalizing n with
  | nil => rfl
  | cons d p ih =>
    rw [List.length_cons,show n+(p.length+1)=n+1+p.length by omega,follow,ih,move_take,follow]

lemma first_move (p : Path) (d : Dir) (w : Word) :
    follow w (p ++ [d]) = follow (move d w) p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [follow,ih]

def Avoid (n : ℕ) (both : Bool) (j : ℕ) (w : Word) :=
  ∀ p : Path, p.length ≤ j → (follow w p).take n ∉ targets n both

lemma avoid_short (h : Avoid n both j w) (le : j ≤ i) : Avoid n both j (w.take (n+i)) := by
  intro p hp
  have a := follow_take p (w.take (n+i)) n
  rw [List.take_take,min_eq_left (by omega),follow_take] at a
  rw [← a]
  exact h p hp

lemma all_moves (hw : w.length = j+1) (q : Word → Prop) :
    (∀ v ∈ children j w, q v) ↔ ∀ d, q (move d w) := by
  cases w with
  | nil => simp at hw
  | cons b u =>
    obtain rfl : j = u.length := by simpa using hw.symm
    rw [moves]
    constructor
    · intro h d; cases d <;> apply h <;> simp
    · intro h; simp [h]

lemma pool_step (hw : w.length = n+j+1) :
    w ∈ pool n both (j+1) ↔ w.take (n+j) ∈ pool n both j ∧
      ∀ d, move d w ∈ pool n both j := by
  rw [pool,← all_moves hw]
  constructor
  · unfold step
    rw [(select (n+j) (pool n both j) _ ∅ []).property]
    simp only [List.reverse_nil,List.nil_append,Std.HashSet.mem_ofList,List.contains_iff_mem,
      List.mem_filter,List.mem_flatMap,Std.HashSet.mem_toList,List.all_eq_true]
    rintro ⟨⟨u,hu,h⟩,ok⟩
    refine ⟨?_,by simpa using ok⟩
    simp only [extend,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp at hw <;> rw [← hw,List.take_left] <;> exact hu
  · rintro ⟨prev,ok⟩
    have h : n+j < w.length := by omega
    have e : (w.take (n+j)) ++ [w[n+j]] = w := by
      rw [← List.take_succ_eq_append_getElem h,← hw,List.take_length]
    rw [← e] at ok ⊢
    exact survives _ _ _ _ prev ok

theorem survivor (hw : w.length = n+j) : w ∈ pool n both j ↔ Avoid n both j w := by
  induction j generalizing w with
  | zero =>
    have c := covers w
    rw [hw,Nat.add_zero] at c
    simp only [Nat.add_zero] at hw
    simp [pool,start,c,Avoid,follow,List.take_of_length_le hw.le]
  | succ j ih =>
    rw [pool_step hw,ih (by simp [hw])]
    constructor
    · rintro ⟨prev,kids⟩ p hp
      induction p using List.reverseRecOn with
      | nil =>
        have e := prev [] (by simp)
        simpa [follow,List.take_take] using e
      | append_singleton q d _ =>
        rw [first_move]
        exact (ih (by rw [move_len,hw]; omega)).mp (kids d) q (by simpa using hp)
    · intro h
      exact ⟨avoid_short (j := j) (fun p hp => h p (by omega)) le_rfl,fun d =>
        (ih (by rw [move_len,hw]; omega)).mpr fun p hp => by
          rw [← first_move]; exact h _ (by simp; omega)⟩
/-- One bit choice per live word works at every subsequent visit. -/
theorem strategy (hn : n = 7 ∨ n = 8) :
    ∃ choose : Word → Bool, ∀ w : Word, w.length = n → w ∉ targets n true →
      ∀ d, let v := move d (w ++ [choose w]); v.length = n ∧ v ∉ targets n true := by
  classical
  have h (w : Word) : ∃ b : Bool, w.length = n → w ∉ targets n true →
      ∀ d, let v := move d (w ++ [b]); v.length = n ∧ v ∉ targets n true := by
    by_cases a : w.length = n ∧ w ∉ targets n true
    · have t := relaxed_forever n hn 1 w a.1 a.2
      rw [Relax] at t
      obtain ⟨b,hb⟩ := t.2
      refine ⟨b,fun _ _ d => ?_⟩
      have y := (all_moves (w := w ++ [b]) (j := n) (by simp [a.1])
        (fun v => Relax n 0 v)).mp hb d
      refine ⟨by simp [move_len,a.1],?_⟩
      simp [Relax,start] at y
      exact y.2
    exact ⟨false,fun e t => (a ⟨e,t⟩).elim⟩
  choose f hf using h
  exact ⟨f,hf⟩

#print axioms survivor
#print axioms strategy
end Kol.Seeds
