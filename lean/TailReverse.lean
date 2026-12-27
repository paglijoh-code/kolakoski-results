import TailD

/-! Three-predecessors D1. Read the prefix backwards at even cuts. -/
namespace Kol.TailTwo
open Kol.ReturnGaps Kol.FirstStart Kol.RO

def W (n : ℕ) := (pre n).reverse
def F (w : List Bool) := (E true w).drop 1
def Z (a b : Bool) : List Bool :=
  if a then [true,false,true] else if b then [false,true,true,false,false]
  else [false,false,true,true,false]

lemma F_mono {w v : List Bool} (h : w <+: v) : F w <+: F v :=
  (E_prefix h true).drop 1

lemma centre (a b : Bool) (v : List Bool) :
    F (Z a b ++ v) = Z a (!b) ++ true :: E false v := by
  cases a <;> cases b <;> rfl

lemma launch : ∀ a b c d : Bool, c = true ∨ b = true ∨ a = true →
    Z a (!b && !a) <+: F (F (F [a,b,c,d])) := by decide

variable {M : ℕ}
def Same (M : ℕ) := ∀ i, phs i M = phs i 2

lemma even_at (h : 2 < M) (e : Same M) (i : ℕ) : (left^[i] M).bodd = false := by
  have p := (chain h i 1 (e _)).hist
  simpa [phs] using p

lemma W_step {n : ℕ} (hn : 2 < n) (ev : n.bodd = false) :
    W (left n) = F (W n) := by
  have p := le_P n
  unfold F W
  have z := reverse_E false (pre n)
  rw [length_pre,ev,E_pre] at z
  change (pre (P n)).reverse = E true (pre n).reverse at z
  have l : pre (P n) = pre (left n) ++ [k (left n)] := by
    rw [← pre_succ,show left n + 1 = P n by unfold left; omega]
  rw [← z,l,List.reverse_append]
  rfl

lemma walk (h : 2 < M) (e : Same M) (i : ℕ) :
    W (left^[i+1] M) = F (W (left^[i] M)) := by
  rw [Function.iterate_succ_apply']
  exact W_step (by have := grows h i; omega) (even_at h e i)

lemma start (h : 2 < M) (e : Same M) :
    ∃ b, Z (k (M-1)) b <+: W (left^[3] M) := by
  have four : 4 ≤ M := by
    have ev : M.bodd = false := even_at h e 0
    by_contra! lt
    obtain rfl : M = 3 := by omega
    contradiction
  obtain ⟨n,rfl⟩ : ∃ n, M = n+4 := ⟨M-4,by omega⟩
  have pre4 : [k (n+3),k (n+2),k (n+1),k n] <+: W (n+4) := by
    refine ⟨(pre n).reverse,?_⟩
    simp [W,pre_succ,List.append_assoc]
  have z := launch _ _ _ (k n) (no_111 (n+1))
  rw [walk h e 2,walk h e 1,walk h e 0]
  exact ⟨_,z.trans (F_mono (F_mono (F_mono pre4)))⟩

lemma tail_step (i : ℕ) : seg 2 (u (i+1)) = true :: E false (seg 2 (u i)) := by
  have := Dek.u_ge i
  have p := P_mono (show 2 ≤ u i by omega)
  rw [P_two] at p
  rw [u_succ,seg_cons (by omega)]
  have q := E_seg (show 2 ≤ u i by omega)
  rw [P_two] at q
  rw [show k 2 = true by decide]
  exact congrArg (List.cons true) q.symm

theorem mirror (h : 2 < M) (e : Same M) (i : ℕ) :
    ∃ b, Z (k (M-1)) b ++ seg 2 (u i) <+: W (left^[3+i] M) := by
  induction i with
  | zero =>
    rw [show u 0 = 2 from rfl,seg_self]
    simpa using start h e
  | succ i ih =>
    obtain ⟨b,t⟩ := ih
    have q := F_mono t
    rw [centre,← tail_step] at q
    rw [← Nat.add_assoc,walk h e]
    exact ⟨_,q⟩

#print axioms mirror
end Kol.TailTwo
