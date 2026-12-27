import StripDown

/-! Recurrent mark prefixes and their two children. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

open Finset
open scoped Classical
noncomputable section

def often (k : ℕ) (w : Word) := ∀ B, ∃ x ≥ B, phs k x = w
def menu (k : ℕ) : Finset Word := univ.image (fun w : List.Vector Bool k => w.val)
def V (k : ℕ) := (menu k).filter (often k)
def child (c : Bool) (w : Word) := w ++ [c]
def side (k : ℕ) (c : Bool) := (V k).filter (fun w => child c w ∈ V (k+1))
def branches (k : ℕ) := side k false ∩ side k true
def count (k : ℕ) := (V k).card

lemma allowed (x k : ℕ) : phs k x ∈ menu k :=
  mem_image.mpr ⟨⟨phs k x,length_phs _ _⟩,mem_univ _,rfl⟩

lemma recurring {w : Word} : w ∈ V k ↔ often k w := by
  rw [V,mem_filter,and_iff_right_iff_imp]
  intro h
  obtain ⟨x,_,rfl⟩ := h 0
  exact allowed x k

theorem cutoff (k : ℕ) : ∃ B, ∀ x ≥ B, phs k x ∈ V k := by
  have aux (w : Word) : ∃ B, ∀ x ≥ B, phs k x = w → often k w := by
    by_cases h : often k w
    · exact ⟨0,fun _ _ _ => h⟩
    unfold often at h
    push Not at h
    obtain ⟨N,p⟩ := h
    exact ⟨N,fun x l r => (p x l r).elim⟩
  choose b t using aux
  exact ⟨(menu k).sup b,fun x h =>
    recurring.mpr (t _ x ((le_sup (allowed x k)).trans h) rfl)⟩

lemma snoc (k x : ℕ) : phs (k+1) x = child (P^[k] x).bodd (phs k x) := by
  simp [child,phs,List.range_succ]

lemma predV {w : Word} {c : Bool} (h : child c w ∈ V (k+1)) : w ∈ V k := by
  apply recurring.mpr
  intro B
  obtain ⟨x,l,r⟩ := recurring.mp h B
  rw [snoc,child,child] at r
  exact ⟨x,l,(List.append_inj_left r (by have := congrArg List.length r; simpa using this))⟩

lemma side_iff {w : Word} {c : Bool} : w ∈ side k c ↔ child c w ∈ V (k+1) := by
  rw [side,mem_filter]
  exact ⟨And.right,fun h => ⟨predV h,h⟩⟩

lemma unionSide (k : ℕ) : side k false ∪ side k true = V k := by
  ext w
  rw [mem_union,side_iff,side_iff]
  refine ⟨fun h => h.elim predV predV,?_⟩
  intro h
  obtain ⟨B,t⟩ := cutoff (k+1)
  obtain ⟨x,l,r⟩ := recurring.mp h B
  have p := t x l
  rw [snoc,r] at p
  cases e : (P^[k] x).bodd <;> rw [e] at p <;> simp [p]

theorem count_step (k : ℕ) : count (k+1) - count k = (branches k).card := by
  have eq : V (k+1) = (side k false).image (child false) ∪ (side k true).image (child true) := by
    ext w
    rw [mem_union,mem_image,mem_image]
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := recurring.mp h 0
      rw [snoc] at h ⊢
      cases e : (P^[k] x).bodd
      · exact Or.inl ⟨_,side_iff.mpr (by rwa [e] at h),rfl⟩
      · exact Or.inr ⟨_,side_iff.mpr (by rwa [e] at h),rfl⟩
    · rintro (⟨v,l,rfl⟩|⟨v,l,rfl⟩) <;> exact side_iff.mp l
  have sep : Disjoint ((side k false).image (child false)) ((side k true).image (child true)) := by
    rw [disjoint_left]
    intro w l r
    obtain ⟨v,_,rfl⟩ := mem_image.mp l
    obtain ⟨u,_,e⟩ := mem_image.mp r
    have h := congrArg List.reverse e
    simp [child] at h
  have inj (c) : Function.Injective (child c) := fun _ _ e => List.append_cancel_right e
  unfold count branches
  rw [eq,card_union_of_disjoint sep,card_image_of_injective _ (inj false),
    card_image_of_injective _ (inj true)]
  have := card_union_add_card_inter (side k false) (side k true)
  rw [unionSide] at this
  omega

lemma split_mem (p : Split x y k) (l : phs (k+1) x ∈ V (k+1))
    (r : phs (k+1) y ∈ V (k+1)) : phs k x ∈ branches k := by
  obtain ⟨eq,ne⟩ := p
  rw [snoc] at l r
  rw [snoc,snoc,← eq] at ne
  rw [← eq] at r
  rw [branches,mem_inter,side_iff,side_iff]
  cases e : (P^[k] x).bodd <;> cases f : (P^[k] y).bodd <;>
    rw [e,f] at ne <;> rw [e] at l <;> rw [f] at r <;> first | contradiction | exact ⟨l,r⟩ | exact ⟨r,l⟩

theorem branchStrip (w : WholeStrip) (k B : ℕ) :
    ∃ a ≥ B, ∀ x, a ≤ x → x+10 ≤ P a → phs k x ∈ branches k := by
  obtain ⟨N,t⟩ := cutoff (k+1)
  obtain ⟨a,b,d,h,z,p⟩ := transport w k (B+N)
  exact ⟨a,by omega,fun x l r => split_mem (p.atCut l (by omega))
    (t _ (by omega)) (t _ (by omega))⟩

#print axioms branchStrip
#print axioms count_step
end
end Kol.Strips
