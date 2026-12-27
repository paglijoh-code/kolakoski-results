import AgeExit

/-! Mathematical model of the prefix generation and crossing in bridges.py. -/
namespace Kol.Bridge
open Kol.Dek Kol.Ages Kol.Seeds

def buffer : ℕ → Word
  | 0 => [false,true,true]
  | n+1 =>
    let w := buffer n
    let i := n+2
    w ++ List.replicate (val (w.getD i false)) i.bodd

lemma roomAt (n : ℕ) : n+2 < P (n+2) := by
  have h := expand (show 2 ≤ n+2 by omega)
  rw [show P 2 = 3 by decide] at h
  omega

lemma readAt {i j : ℕ} (h : i < j) : (pre j).getD i false = k i := by
  rw [← pre_append_seg (show i+1 ≤ j by omega),pre_succ]
  simp [List.getD,length_pre]

lemma buffer_eq (n : ℕ) : buffer n = pre (P (n+2)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [buffer,ih]
    change pre (P (n+2)) ++ List.replicate (val ((pre (P (n+2))).getD (n+2) false))
      (n+2).bodd = pre (P (n+2+1))
    rw [readAt (roomAt n),← seg_run,pre_append_seg (P_mono (Nat.le_succ _))]

lemma lookup (n i : ℕ) (h : i ≤ n+2) :
    (((buffer n).take i).map val).sum = P i := by
  rw [buffer_eq,← pre_append_seg (h.trans (le_P _))]
  simp [length_pre,P,valsum]

def stepSites (n : ℕ) (sites : List ℕ) :=
  sites.map fun i => (((buffer n).take i).map val).sum

lemma stepSites_eq (j : ℕ) :
    stepSites (P^[j] 995-2) ((List.range 996).map (P^[j])) =
      (List.range 996).map (P^[j+1]) := by
  rw [stepSites,List.map_map]
  apply List.map_congr_left
  intro i hi
  have h := P_iter_mono j (show i ≤ 995 by have := List.mem_range.mp hi; omega)
  rw [Function.iterate_succ_apply']
  exact lookup _ _ (by omega)

def sites : ℕ → List ℕ
  | 0 => List.range 996
  | j+1 => stepSites (P^[j] 995-2) (sites j)

lemma sites_eq (j : ℕ) : sites j = (List.range 996).map (P^[j]) := by
  induction j with
  | zero => simp [sites]
  | succ j ih => rw [sites,ih,stepSites_eq]

theorem column (n i : ℕ) (hi : i ≤ 995) :
    (List.range n).map (fun j => ((sites j).getD i 0).bodd) = phs n i := by
  unfold phs
  apply List.map_congr_left
  intro j _
  have lt : i < 996 := by omega
  simp [sites_eq,List.getD,lt]

def cross (c : Bool) (v : Word) := cr v.length c v

lemma cross_cons (c b : Bool) (v : Word) :
    cross c (b::v) = (!b)::(cross b)^[val c] v := by
  cases c <;> simp [cross,val,length_cr,Function.iterate_succ_apply]

lemma cross_sites (n i : ℕ) : cross (k i) (phs n i) = phs n (i+1) := by
  rw [cross,length_phs,cr_phs]

lemma walk_fold (n : ℕ) (v w : Word) (h : v.length = n) :
    w.foldl (fun t c => cross c t) v = walk n w v := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    rw [List.foldl_cons,walk,cross,h,ih _ (by rw [length_cr,h])]

#print axioms column
#print axioms stepSites_eq
#print axioms walk_fold
end Kol.Bridge
