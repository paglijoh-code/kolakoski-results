import RayTree

namespace Kol.Rays
open Kol.Strips Kol.Seeds Finset
variable {C : Set Ray} {G b : ℕ}

def Opp (C : Set Ray) (x : Ray) (i : ℕ) :=
  ∃ y ∈ C, x i = y i ∧ x (i+1) ≠ y (i+1)

def Few (C : Set Ray) (G b : ℕ) (x : Ray) :=
  ∀ T : Finset ℕ, (∀ i ∈ T, G ≤ i ∧ Opp C x i) → T.card ≤ b

lemma forget {x : Ray} (h : Few C G b x) : Few C 0 (G+b) x := by
  intro T f
  have u := h (T.filter (G ≤ ·)) (fun i l =>
    ⟨(mem_filter.mp l).2,(f i (mem_filter.mp l).1).2⟩)
  have r : T.filter (¬ G ≤ ·) ⊆ range G := fun i l =>
    mem_range.mpr (lt_of_not_ge (mem_filter.mp l).2)
  have := card_le_card r
  rw [card_range] at this
  have := card_filter_add_card_filter_not (s := T) (G ≤ ·)
  omega

lemma budget (C : Set Ray) (real : ∀ x ∈ C, Realized x) (b : ℕ)
    (few : ∀ x ∈ C, Few C 0 b x) :
    ∃ S : Finset Ray, S.card ≤ 2^b ∧ ∀ x ∈ C, x ∈ S := by
  classical
  induction b using Nat.strong_induction_on generalizing C with
  | ind b ih =>
    by_cases sub : C.Subsingleton
    · exact ⟨sub.finite.toFinset,(card_le_one.mpr (fun _ l _ r =>
        sub (sub.finite.mem_toFinset.mp l) (sub.finite.mem_toFinset.mp r))).trans
        (Nat.one_le_two_pow), fun _ l => sub.finite.mem_toFinset.mpr l⟩
    obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp sub
    have ex : ∃ i, ∃ x ∈ C, ∃ y ∈ C, x (i+1) ≠ y (i+1) := by
      by_contra! e
      apply ne
      funext i
      cases i with
      | zero =>
        obtain ⟨_,l⟩ := real _ hx 0
        obtain ⟨_,r⟩ := real _ hy 0
        rw [← l _ le_rfl,← r _ le_rfl]; rfl
      | succ i => exact e i x hx y hy
    let i := Nat.find ex
    obtain ⟨u,hu,v,hv,d⟩ := Nat.find_spec ex
    have same (z : Ray) (hz : z ∈ C) : z i = u i := by
      by_cases e : i = 0
      · obtain ⟨_,l⟩ := real _ hz 0
        obtain ⟨_,r⟩ := real _ hu 0
        rw [e,← l _ le_rfl,← r _ le_rfl]; rfl
      by_contra p
      exact Nat.find_min ex (show i-1 < i by omega)
        ⟨z,hz,u,hu,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩
    have branch (z : Ray) (hz : z ∈ C) : Opp C z i := by
      by_cases e : z (i+1) = u (i+1)
      · exact ⟨v,hv,(same z hz).trans (same v hv).symm,by rwa [e]⟩
      exact ⟨u,hu,same z hz,e⟩
    have pos : 0 < b := by
      have w := few u hu {i} (by simp [branch u hu])
      change 1 ≤ b
      simpa using w
    let K (c : Bool) : Set Ray := {z ∈ C | z (i+1) = child c (u i)}
    have part (c : Bool) : ∃ S : Finset Ray, S.card ≤ 2^(b-1) ∧ ∀ z ∈ K c, z ∈ S := by
      apply ih (b-1) (by omega) (K c) (fun z h => real z h.1)
      intro z hz T h
      have n : i ∉ T := by
        intro l
        obtain ⟨w,hw,_,e⟩ := (h i l).2
        exact e (hz.2.trans hw.2.symm)
      have g := few z hz.1 (insert i T) (by
        intro j l
        rcases mem_insert.mp l with rfl|p
        · exact ⟨Nat.zero_le _,branch z hz.1⟩
        obtain ⟨w,hw,a,e⟩ := (h j p).2
        exact ⟨Nat.zero_le _,w,hw.1,a,e⟩)
      rw [card_insert_of_notMem n] at g
      omega
    obtain ⟨S,p,r⟩ := part false
    obtain ⟨T,q,t⟩ := part true
    refine ⟨S ∪ T,(card_union_le _ _).trans ?_,?_⟩
    · have e := pow_succ (2 : ℕ) (b-1)
      rw [Nat.sub_add_cancel pos] at e
      omega
    intro z hz
    obtain ⟨c,g⟩ := append (real _ hz) i
    rw [same z hz] at g
    cases c
    · exact mem_union_left _ (r _ ⟨hz,g⟩)
    · exact mem_union_right _ (t _ ⟨hz,g⟩)

#print axioms budget
end Kol.Rays
