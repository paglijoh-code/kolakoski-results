import HitTurn

namespace Kol.Columns
open Kol.HitPaths
abbrev Word := List Bool

def move (r : Bool) : Word → Word
  | [] => []
  | b :: w => if r then Bf [b] w else w

def run : Word → Word → Word
  | [], w => w
  | r :: rs, w => run rs (move r w)

def cut : Word → ℕ → ℕ
  | [], x => x
  | r :: rs, x => cut rs (if r then P x + 1 else P x)

lemma actual (rs : Word) (n x : ℕ) :
    run rs (phs (n + rs.length) x) = phs n (cut rs x) := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons, ← Nat.add_assoc,phs_succ,run,move,cut]
    cases r
    · exact ih _
    · simp only [ite_true, ← k_P x,step,ih]

lemma size (rs w : Word) : (run rs w).length = w.length - rs.length := by
  induction rs generalizing w with
  | nil => simp [run]
  | cons r rs ih =>
    rw [run,ih,List.length_cons]
    cases w <;> cases r <;> simp [move,Bf_length]

lemma last (rs w : Word) (h : rs.length ≤ w.length) :
    ∃ d : Bool, ∀ b : Bool, run rs (w ++ [b]) = run rs w ++ [b ^^ d] := by
  induction rs generalizing w with
  | nil => exact ⟨false,by simp [run]⟩
  | cons r rs ih =>
    cases w with
    | nil => simp at h
    | cons a w =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      cases r
      · simpa [run,move] using ih w h
      · obtain ⟨d,hd⟩ := ih (Bf [a] w) (by rwa [Bf_length])
        refine ⟨(Wf [a] w).length.bodd ^^ d, fun b => ?_⟩
        simp only [run,List.cons_append,move,ite_true,Bf_snoc,hd,Bool.xor_assoc]

lemma extend (rs w s : Word) (h : rs.length ≤ w.length) :
    ∃ t : Word, t.length = s.length ∧ run rs (w ++ s) = run rs w ++ t := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨[],rfl,by simp⟩
  | append_singleton s b ih =>
    obtain ⟨t,ht,e⟩ := ih
    obtain ⟨d,hd⟩ := last rs (w ++ s) (by simp; omega)
    exact ⟨t ++ [b ^^ d],by simp [ht],by rw [← List.append_assoc,hd,e,List.append_assoc]⟩

def Transfer (a : Word) (n m : ℕ) (t : Word) :=
  ∀ s : Word, s.length = n → ∃ rs : Word, rs.length = m ∧ run rs (a ++ s) = t

lemma chain {a b c : Word} {n m j k : ℕ} (h : Transfer a n m b)
    (g : Transfer b j k c) (l : m ≤ a.length + n) : Transfer a (n+j) (m+k) c := by
  intro s hs
  obtain ⟨rs,hr,e⟩ := h (s.take n) (by simp [hs])
  obtain ⟨t,ht,f⟩ := extend rs (a ++ s.take n) (s.drop n) (by simp [hr,hs,l])
  obtain ⟨qs,hq,u⟩ := g t (by simp [ht,hs])
  have app (p q w : Word) : run (p ++ q) w = run q (run p w) := by
    induction p generalizing w <;> simp_all only [List.nil_append,run,List.cons_append]
  refine ⟨rs ++ qs,by simp [hr,hq],?_⟩
  rw [List.append_assoc,List.take_append_drop,e] at f
  rw [app,f,u]

abbrev ones (n : ℕ) : Word := List.replicate n true
abbrev Seed := Transfer [] 85 73 (ones 12)
abbrev Fixed (t : Word) := Transfer (ones 12) 30 29 t

lemma seed (a : Transfer [] 31 22 (ones 9)) (b : Transfer (ones 9) 27 25 (ones 11))
    (c : Transfer (ones 11) 27 26 (ones 12)) : Seed :=
  chain (chain a b (by decide)) c (by decide)

lemma full {t : Word} (h : Seed) (g : Fixed t) : Transfer [] 115 102 t :=
  chain h g (by decide)

lemma neighbour {w : Word} {b : Bool} (g : Fixed (w ++ [b])) : Fixed (w ++ [!b]) := by
  intro s hs
  let z := s.take 29
  have hz : z.length = 29 := by simp [z,hs]
  obtain ⟨a,ha⟩ : ∃ a : Bool, s = z ++ [a] := by
    have h : (s.drop 29).length = 1 := by simp [hs]
    obtain ⟨a,e⟩ := List.length_eq_one_iff.mp h
    exact ⟨a,by rw [← e]; exact (List.take_append_drop 29 s).symm⟩
  obtain ⟨rs,hr,e⟩ := g (z ++ [!a]) (by simp [hz])
  obtain ⟨d,hd⟩ := last rs (ones 12 ++ z) (by simp [hr,hz,ones])
  rw [← List.append_assoc,hd] at e
  have e := List.append_inj e (by simpa using congrArg List.length e)
  refine ⟨rs,hr,?_⟩
  rw [ha,← List.append_assoc,hd,e.1]
  have f : (!a ^^ d) = b := by simpa using e.2
  rw [← f]
  cases a <;> cases d <;> rfl

end Kol.Columns
