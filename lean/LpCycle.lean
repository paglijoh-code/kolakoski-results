import LpReturns

/-! results/structure/lift-path-returns: exact descendants on a cycle of singleton vertices. -/
namespace Kol.Lp
open Function
open Kol.Stat
variable {n s b R x a c j : ℕ} {V : Set (List Bool)} {W l : List Bool} {δ : List Bool → Bool → ℤ}

/-- The cut before the parent of the site following the cut `s`. -/
noncomputable def up (s : ℕ) : ℕ := (exists_run s).choose
lemma up_le (s) : P (up s) ≤ s := (exists_run s).choose_spec.1
lemma lt_up (s) : s < P (up s+1) := (exists_run s).choose_spec.2

lemma up_mono : Monotone up := fun s t h => by
  by_contra! g
  have := P_mono (show up t+1 ≤ up s by omega)
  have := up_le s
  have := lt_up t
  omega

/-- A monotone map of a finite chain into itself has a fixed point. -/
lemma fixed {f : ℕ → ℕ} (hf : Monotone f) (ab : a < b) (h : ∀ s, a ≤ s → s < b → a ≤ f s ∧ f s < b) :
    ∃ s, a ≤ s ∧ s < b ∧ f s = s := by
  classical
  have ex : ∃ s, a ≤ s ∧ s < b ∧ f s ≤ s := ⟨b-1,by omega,by omega,by
    have := h (b-1) (by omega) (by omega); omega⟩
  obtain ⟨h1,h2,h3⟩ := Nat.find_spec ex
  have h4 := h _ h1 h2
  exact ⟨_,h1,h2,le_antisymm h3 (Nat.find_min' ex ⟨h4.1,h4.2,hf h3⟩)⟩

/-- Parents of the sites of the next window are sites of the present window. -/
lemma up_window {d : ℤ} (hb : b < R/3) (h1 : -(b:ℤ) ≤ d) (h2 : d ≤ b) (h : At R x W)
    (hs : ((P x:ℤ)+d).toNat-R ≤ s) (ht : s < ((P x:ℤ)+d).toNat+R) : x-R ≤ up s ∧ up s < x+R := by
  have hx := h.1
  obtain ⟨g1,g2⟩ := reach (KR_mem x) x.bodd R
  rw [lf_KR,rs_KR x (t := x-R) (by omega)] at g2
  rw [lf_KR,rs_KR x (t := x+R) (by omega)] at g1
  have e := (step_at hb h1 h2 h).2.1
  have u1 := up_le s
  have u2 := lt_up s
  constructor
  · by_contra! g
    have := P_mono (show up s+1 ≤ x-R by omega)
    omega
  · by_contra! g
    have := P_mono g
    omega

lemma Gr.up_path (G : Gr R b V δ) (hW : W ∈ V) (h : Real R δ W l x)
    (hs : fin R δ W l x-R ≤ s) (ht : s < fin R δ W l x+R) :
    x-R ≤ up^[l.length] s ∧ up^[l.length] s < x+R := by
  induction l using List.reverseRecOn generalizing s with
  | nil => exact ⟨hs,ht⟩
  | append_singleton l i ih =>
    obtain ⟨h1,h2,-⟩ := real_snoc.mp h
    have m := G.dest_mem hW h1.valid
    have p : Par R (dest R δ W l) i := ⟨_,h1.fin_at,h2⟩
    rw [fin_snoc] at hs ht
    have w := up_window G.mar (G.lo _ m _ p) (G.hi _ m _ p) h1.fin_at hs ht
    rw [List.length_append,List.length_singleton,Function.iterate_add_apply,Function.iterate_one]
    exact ih h1 w.1 w.2

/-- **Exact descendants on a cycle.** At every occurrence of a vertex `W` on a cycle of `m`
singleton vertices, some site of the window has, `m` generations later, a descendant with the same
letter and the same full history. The sites are given by the cuts `c j` before them; the site after
`c (j+1)` belongs to the run emitted by the site after `c j`. -/
theorem Gr.descendant (G : Gr R b V δ) (hW : W ∈ V) (C : SingCycle R δ W l) (h : At R x W) :
    ∃ c : ℕ → ℕ, x-R ≤ c 0 ∧ c 0 < x+R ∧
      (∀ j < l.length, P (c j) ≤ c (j+1) ∧ c (j+1) < P (c j+1)) ∧ c 0 < c l.length ∧
      k (c l.length) = k (c 0) ∧ ∀ n, phs n (c l.length) = phs n (c 0) := by
  have hx := h.1
  have r3 := G.mar
  obtain ⟨l',hl,g⟩ := G.follow hW h l.length
  obtain rfl : l' = l := cycle_unique C _ _ _ hl rfl g.valid C.2.1
  let y := fin R δ W l' x
  have ay : At R y W := by have := g.fin_at; rwa [C.2.2.1] at this
  have xy : x < y := by
    have := G.fin_ge hW g
    have := List.length_pos_iff.mpr C.1
    change x < fin R δ W l' x
    omega
  have hy := ay.1
  obtain ⟨s,s1,s2,s3⟩ := fixed (f := fun s => up^[l'.length] s+(y-x))
    (fun _ _ q => Nat.add_le_add_right (up_mono.iterate _ q) _) (show y-R < y+R by omega)
    fun s a b => by have := G.up_path hW g a b; change _ ≤ up^[l'.length] s+(y-x) ∧ up^[l'.length] s+(y-x) < _; omega
  have w := G.up_path hW g s1 s2
  change up^[l'.length] s+(y-x) = s at s3
  have ag := at_agr h ay
  refine ⟨fun j => up^[l'.length-j] s,w.1,w.2,fun j hj => ?_,?_,?_,fun n => ?_⟩
  · change P (up^[l'.length-j] s) ≤ up^[l'.length-(j+1)] s ∧ up^[l'.length-(j+1)] s <
      P (up^[l'.length-j] s+1)
    rw [show l'.length-j = l'.length-(j+1)+1 by omega,Function.iterate_succ_apply']
    exact ⟨up_le _,lt_up _⟩
  all_goals
    simp only [Nat.sub_self,Function.iterate_zero_apply,Nat.sub_zero]
    generalize up^[l'.length] s = t at *
  · omega
  · have := ag ((t:ℤ)-x) (by omega) (by omega)
    rw [KR_at (t := t) (by omega),KR_at (t := s) (by omega)] at this
    exact this.symm
  · have := (cross_iff (d := (t:ℤ)-x) ag (by omega) (by omega) (by omega) (by omega) n).mpr
      (G.exact_copies C hW h ay n)
    rw [show ((x:ℤ)+((t:ℤ)-x)).toNat = t by omega,show ((y:ℤ)+((t:ℤ)-x)).toNat = s by omega] at this
    exact this.symm

end Kol.Lp
