import ColPop
import ColStatsRun

namespace Kol.Columns

theorem minimum_ok (d s : ℕ) (h : minimumAt d s = true) :
    (∀ w : Word, w.length = 6+d → s ≤ (reached d w).card) ∧
    ∃ w : Word, w.length = 6+d ∧ (reached d w).card = s := by
  rw [minimumAt,Bool.and_eq_true,Array.all_eq_true,Array.any_eq_true] at h
  simp only [Array.getElem_ofFn,decide_eq_true_eq,beq_iff_eq] at h
  constructor
  · intro w l
    rw [← counted d w l]
    exact h.1 (code w) (by rw [Array.size_ofFn]; simpa [l] using bound w)
  · obtain ⟨i,l,p⟩ := h.2
    rw [Array.size_ofFn] at l
    obtain ⟨w,u,e⟩ := decode (6+d) i l
    exact ⟨w,u,by rw [← counted _ _ u,e]; exact p⟩

theorem exactMinima (i : ℕ) (h : i < 16) :
    (∀ w : Word, w.length = 6+(i+1) → (minima[i]?.getD 0) ≤ (reached (i+1) w).card) ∧
    ∃ w : Word, w.length = 6+(i+1) ∧ (reached (i+1) w).card = (minima[i]?.getD 0) := by
  have m := minChecked
  rw [auditMin,List.all_eq_true] at m
  exact minimum_ok _ _ (m i (List.mem_range.mpr h))

#print axioms exactMinima
end Kol.Columns
