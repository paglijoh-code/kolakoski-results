import ColBalanceRun
import KolakoskiCore.DensitySearch
import KolakoskiCore.BlockDiscLemma2

namespace Kol.Columns.Balance
open Kol.DS Kol.DB

def score (s : Bool) (w : List Bool) : ℤ :=
  (if s then 20 else -20) * d w - w.length

lemma stepScore (s b : Bool) (w : List Bool) :
    score s (w ++ [b]) = score s w + gain s b := by
  unfold score
  rw [d_append]
  cases s <;> cases b <;> simp [gain, d] <;> ring

lemma witness {a : Cert} {t : UInt64} {x : ℤ} (h : successor a t x = true) :
    ∃ i, ∃ hi : i < a.1.size, a.1[i].1 = t ∧ x ≤ a.1[i].2 := by
  unfold successor at h
  let i := a.2[t]?.getD 0
  by_cases hi : i < a.1.size
  · refine ⟨i,hi,?_⟩
    rw [Array.getElem?_eq_getElem hi] at h
    simpa using h
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt hi)] at h
    simp at h

lemma reach {s : Bool} {a : Cert} (ok : check s a = true)
    {w : List Bool} (hw : Smooth w) :
    ∃ i, ∃ hi : i < a.1.size, Desc 5 a.1[i].1.toNat w ∧ score s w ≤ a.1[i].2 := by
  rw [check, Bool.and_eq_true, Array.all_eq_true] at ok
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨i,h,e,v⟩ := witness ok.1
    refine ⟨i,h,?_,by simpa [score,d] using v⟩
    rw [e]
    have init : ∀ n, Desc n 0 [] := by
      intro n
      induction n with
      | zero => trivial
      | succ n ih => exact ⟨rfl,ih⟩
    exact init 5
  | append_singleton w b ih =>
    obtain ⟨i,h,desc,v⟩ := ih (smooth_prefix ⟨[b],rfl⟩ hw)
    obtain ⟨ne,nxt⟩ := push_ok 5 (by decide) _ w b desc hw
    have row := ok.2 i h
    rw [checkRow, Bool.and_eq_true,List.all_eq_true] at row
    have pass := row.2 b (by cases b <;> simp)
    simp only [Bool.or_eq_true,beq_iff_eq,ne,false_or] at pass
    obtain ⟨j,hj,e,vj⟩ := witness pass
    refine ⟨j,hj,by rw [e]; exact nxt,?_⟩
    rw [stepScore]
    omega

lemma cap {s : Bool} {a : Cert} (ok : check s a = true)
    {w : List Bool} (hw : Smooth w) : score s w ≤ 77 := by
  obtain ⟨i,h,_,v⟩ := reach ok hw
  rw [check, Bool.and_eq_true, Array.all_eq_true] at ok
  have row := ok.2 i h
  rw [checkRow, Bool.and_eq_true, decide_eq_true_eq] at row
  exact v.trans row.1

theorem imbalance {w : List Bool} (hw : Smooth w) :
    20 * |d w| ≤ (w.length : ℤ) + 77 := by
  have p := cap upChecked hw
  have m := cap downChecked hw
  simp [score] at p m
  rw [abs_eq_max_neg]
  omega

theorem b1a {w : List Bool} (hw : Smooth w) :
    20 * |d w| ≤ (w.length : ℤ) + 360 := by
  have := imbalance hw
  omega

lemma sum_cap {w : List Bool} (hw : Smooth w) :
    40 * valsum w ≤ 61 * w.length + 77 := by
  have h := cap upChecked hw
  simp [score,BD.d_eq] at h
  have := BD.d_add_length w
  omega

#print axioms imbalance
end Kol.Columns.Balance
