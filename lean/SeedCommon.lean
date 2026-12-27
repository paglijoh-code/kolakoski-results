import SeedGeneration
import KolakoskiCore.Crossing

/-! Common artificial completions, transported from the history at zero. -/
namespace Kol.Seeds
open Kol.ReturnGaps Kol.FirstStart Kol.ReturnPads Kol.Dek

def label (x n : ℕ) (z : Word) := Bf (pre x) (List.replicate n false ++ z)

lemma label_step (x n : ℕ) (z : Word) :
    label x (n+1) z = x.bodd :: label (P x) n z := by
  simp [label,List.replicate_succ,length_pre,E_pre]

lemma label_eq (x n : ℕ) (z : Word) :
    label x n z = phs n x ++ Bf (pre (P^[n] x)) z := by
  induction n generalizing x with
  | zero => simp [label,phs]
  | succ n ih => rw [label_step,phs_succ,ih,Function.iterate_succ_apply,List.cons_append]

def encode (n : ℕ) (u : Word) := Binvf (pre (P^[n] 9)) u

lemma root_label (n : ℕ) (u : Word) : label 9 n (encode n u) = phs n 9 ++ u := by
  rw [label_eq,encode,Bf_Binvf]

lemma adjacent (x n : ℕ) (z : Word) :
    label (x+1) n z = g (k x) (label x n z) := by
  unfold label g
  rw [pre_succ,Bf_append]

lemma cr_g (n : ℕ) (c : Bool) (u : Word) (hu : u.length = n) : cr n c u = g c u := by
  induction n generalizing c u with
  | zero => simp [List.length_eq_zero_iff.mp hu,g]
  | succ n ih =>
    cases u with
    | nil => simp at hu
    | cons b u =>
      have h : u.length = n := by simpa using hu
      rw [g_cons]
      cases c
      · rw [cr_cons_false,ih _ _ h]; rfl
      · rw [cr_cons_true,ih _ _ h,ih _ _ ((length_g b u).trans h)]; rfl

inductive Dir where
  | L | S | R
  deriving DecidableEq

def jump (x : ℕ) : Dir → ℕ
  | .L => left x
  | .S => P x
  | .R => right x

def move (d : Dir) : Word → Word
  | [] => []
  | b::u => match d with
    | .L => ginv (!b) u
    | .S => u
    | .R => g b u

lemma moves (b : Bool) (u : Word) :
    children u.length (b::u) = [move .S (b::u),move .L (b::u),move .R (b::u)] := by
  have e := undo u.length (!b) (ginv (!b) u)
  have len : (ginv (!b) u).length = u.length := by
    rw [← length_g (!b) (ginv (!b) u),g_ginv]
  rw [cr_g _ _ _ len,g_ginv] at e
  rw [children,e,cr_g _ _ _ rfl]; rfl

theorem child_label (x n : ℕ) (z : Word) (d : Dir) (hx : 1 ≤ x) :
    move d (label x (n+1) z) = label (jump x d) n z := by
  rw [label_step]
  cases d with
  | S => rfl
  | R => rw [move,jump,right,adjacent,k_P]
  | L =>
    have e := adjacent (P x-1) n z
    rw [Nat.sub_add_cancel (hx.trans (le_P x)),SQ.k_pred_P hx] at e
    rw [move,e,ginv_g]; rfl

/-- Store the last step at the head. -/
abbrev Path := List Dir

def dest : Path → ℕ
  | [] => 9
  | d::p => jump (dest p) d

def follow (w : Word) : Path → Word
  | [] => w
  | d::p => move d (follow w p)

lemma inside (p : Path) :
    left^[p.length] 9 ≤ dest p ∧ dest p ≤ right^[p.length] 9 := by
  induction p with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons d p ih =>
    rw [List.length_cons,Function.iterate_succ_apply',Function.iterate_succ_apply',dest]
    have l := lm ih.1
    have r := rm ih.2
    exact ⟨l.trans (by cases d <;> simp only [jump,left,right] <;> omega),
      le_trans (by cases d <;> simp only [jump,left,right] <;> omega) r⟩

lemma all_cuts (j x : ℕ) (l : left^[j] 9 ≤ x) (r : x ≤ right^[j] 9) :
    ∃ p : Path, p.length = j ∧ dest p = x := by
  induction j generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply] at l r
    exact ⟨[],rfl,le_antisymm l r⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at l r
    have big := grows (by decide : 3 ≤ 9) j
    obtain ⟨y,lo,hi,h⟩ := parent_in (by omega) (iter_order le_rfl j) l r
    obtain ⟨p,e,rfl⟩ := ih y lo hi
    rcases h with h|h|h
    · exact ⟨.S::p,by simp [e],h.symm⟩
    · exact ⟨.L::p,by simp [e],h.symm⟩
    · exact ⟨.R::p,by simp [e],h.symm⟩

theorem common (p : Path) (n : ℕ) (u : Word) (le : p.length ≤ n) :
    follow (phs n 9 ++ u) p = label (dest p) (n-p.length) (encode n u) := by
  induction p with
  | nil => exact (root_label n u).symm
  | cons d p ih =>
    rw [List.length_cons] at le
    have := (grows (by decide : 3 ≤ 9) p.length).trans (inside p).1
    rw [follow,ih (by omega),show n-p.length = (n-(p.length+1))+1 by omega,
        child_label _ _ _ _ (by omega),dest,List.length_cons]

theorem coherent {p q : Path} {n : ℕ} (u : Word) (le : p.length ≤ n) (e : p.length = q.length)
    (a : dest p = dest q) : follow (phs n 9 ++ u) p = follow (phs n 9 ++ u) q := by
  rw [common p n u le,common q n u (by omega),e,a]

theorem neighbours {p q : Path} {n : ℕ} (u : Word) (le : p.length ≤ n) (e : p.length = q.length)
    (a : dest q = dest p + 1) :
    follow (phs n 9 ++ u) q = g (k (dest p)) (follow (phs n 9 ++ u) p) := by
  rw [common p n u le,common q n u (by omega),e,a,adjacent]

#print axioms common
#print axioms neighbours
end Kol.Seeds
