import MaxList

/-! signed-gaps: strong supply, supply from another cut, later supply and m placements are all
supply relations for the maximal interval argument. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N t i j u v : ℕ}

lemma strong_other (ab : a ≤ b) (h : Strong a b) : Other a b := fun r => by
  obtain ⟨c,l,p⟩ := (far_strong ab).mpr h r (a+1)
  exact ⟨c,by omega,p⟩

lemma strong_supply (ab : a ≤ b) (h : Strong a b) : Supply a b :=
  (hit_supply ab).mp fun r => by
    obtain ⟨c,l,p⟩ := (far_strong ab).mpr h r (a+1)
    exact ⟨c,by omega,p⟩

lemma pads_ordered (_ha : 4 ≤ a) (ab : a ≤ b) : left a ≤ right b := by
  have := P_mono ab
  unfold left right
  omega

theorem sup_strong : Sup Strong where
  strong _ _ _ h := h
  sub _ _ _ _ h l m u := h.sub l m u
  pad a b ha ab h := (far_strong (pads_ordered ha ab)).mp fun r =>
    (far_pad (by omega) ab).mpr ((far_strong ab).mpr h (r+1))
  reduce x z u v hx xz d h := by
    have uv := (far_reduce (r := 0) (by omega) xz d).1
    exact (far_strong uv).mp fun r =>
      ((far_reduce (r := r) (by omega) xz d).2.mp ((far_strong (by omega)).mpr h r)).weaken
        (Nat.le_succ r)
  other _ _ ab h := strong_other ab h

theorem sup_supply : Sup Supply where
  strong _ _ ab h := strong_supply ab h
  sub a b x y h l m u := (hit_supply m).mp fun r =>
    ((hit_supply (l.trans (m.trans u))).mpr h r).sub l m u
  pad a b ha ab h := (hit_supply (pads_ordered ha ab)).mp fun r =>
    (hit_pad (by omega) ab).mpr ((hit_supply ab).mpr h (r+1))
  reduce x z u v hx xz d h := by
    have uv := (reduce (r := 0) (by omega) xz d).1
    exact (hit_supply uv).mp fun r =>
      ((reduce (r := r) (by omega) xz d).2.mp ((hit_supply (by omega)).mpr h r)).weaken
        (Nat.le_succ r)
  other a b ab h r := by
    obtain ⟨c,l,p⟩ := (hit_supply ab).mpr h r
    exact ⟨c,by omega,p⟩

/-- At least m placements at every precision, the original included. -/
def Multi (m a b : ℕ) := ∀ r, ∃ T : Finset ℕ, m ≤ T.card ∧ ∀ c ∈ T, At r a b c

lemma multi_map {f : ℕ → ℕ} {T : Finset ℕ} (hm : m ≤ T.card)
    (inj : ∀ c ∈ T, ∀ d ∈ T, f c = f d → c = d) (h : ∀ c ∈ T, At r x y (f c)) :
    ∃ U : Finset ℕ, m ≤ U.card ∧ ∀ c ∈ U, At r x y c := by
  classical
  refine ⟨T.image f,?_,fun c hc => ?_⟩
  · rwa [Finset.card_image_of_injOn fun c hc d hd e =>
      inj c (Finset.mem_coe.mp hc) d (Finset.mem_coe.mp hd) e]
  · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hc
    exact h d hd

variable (A : ¬ Supply 3 3)
include A

theorem sup_multi (hm : 2 ≤ m) : Sup (Multi m) where
  strong a b ab h r := by
    have inf : {c | At r a b c}.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro M
      obtain ⟨c,l,p⟩ := (far_strong ab).mpr h r (M+1)
      exact ⟨c,p,by omega⟩
    obtain ⟨T,sub,card⟩ := inf.exists_subset_card_eq m
    exact ⟨T,card.ge,fun c hc => sub (Finset.mem_coe.mpr hc)⟩
  sub a b x y h l n u r := by
    obtain ⟨T,card,p⟩ := h r
    exact multi_map (f := fun c => c+(x-a)) card (fun c _ d _ e => by omega)
      fun c hc => (p c hc).sub l n u
  pad a b ha ab h r := by
    obtain ⟨R,hR⟩ := early_cut A ha
    obtain ⟨T,card,p⟩ := h (R+r+1)
    have big (c) (hc : c ∈ T) : 1 ≤ c := by
      have := hR c (truncBits (by omega) (p c hc).bits); omega
    exact multi_map (f := left) card (fun c hc d hd e => left_inj (big c hc) (big d hd) e)
      fun c hc => pad_at (by omega) ab (big c hc) ((p c hc).weaken (by omega))
  reduce x z u v hx xz d h r := by
    obtain ⟨R,hR⟩ := early_cut A hx
    obtain ⟨T,card,p⟩ := h (R+r)
    have ex (y : ℕ) : ∃ c, y ∈ T → At (r+1) u v c ∧ P c+x = y+P u := by
      by_cases hy : y ∈ T
      · have := hR y (truncBits (by omega) (p y hy).bits)
        obtain ⟨c,g⟩ := (reduce_at (r := r) (by omega) xz d).2.2 y (by omega)
          ((p y hy).weaken (by omega))
        exact ⟨c,fun _ => g⟩
      · exact ⟨0,fun g => (hy g).elim⟩
    choose f hf using ex
    exact multi_map (f := f) card (fun c hc d hd e => by
      have a := (hf c hc).2
      have b := (hf d hd).2
      rw [e] at a
      omega) fun c hc => (hf c hc).1.weaken (Nat.le_succ r)
  other a b _ h r := by
    obtain ⟨T,card,p⟩ := h r
    obtain ⟨c,hc,ne⟩ := Finset.exists_mem_ne (show 1 < T.card by omega) a
    exact ⟨c,ne,p c hc⟩

theorem sup_other : Sup Other where
  strong _ _ ab h := strong_other ab h
  sub a b x y h l n u r := by
    obtain ⟨c,ne,p⟩ := h r
    exact ⟨c+(x-a),by omega,p.sub l n u⟩
  pad a b ha ab h r := by
    obtain ⟨R,hR⟩ := early_cut A ha
    obtain ⟨c,ne,p⟩ := h (R+r+1)
    have := hR c (truncBits (by omega) p.bits)
    exact ⟨left c,fun e => ne (left_inj (by omega) (by omega) e),
      pad_at (by omega) ab (by omega) (p.weaken (by omega))⟩
  reduce x z u v hx xz d h r := by
    obtain ⟨R,hR⟩ := early_cut A hx
    obtain ⟨y,ne,p⟩ := h (R+r)
    have := hR y (truncBits (by omega) p.bits)
    obtain ⟨c,g,e⟩ := (reduce_at (r := r) (by omega) xz d).2.2 y (by omega) (p.weaken (by omega))
    exact ⟨c,fun f => ne (by rw [f] at e; omega),g.weaken (Nat.le_succ r)⟩
  other _ _ _ h := h

#print axioms sup_strong
#print axioms sup_supply
#print axioms sup_multi
#print axioms sup_other
end Kol.Pairs
