import WidthRow

/-! Prefixes on the closed strip. If uniform width growth fails, a fixed
positive precision controls arbitrarily deep prefixes on selected strips. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

open Finset
def Band (a x : ℕ) := a ≤ x ∧ x ≤ P a
def labels (a h : ℕ) := (Icc a (P a)).image (phs h)
def Stable (a h n : ℕ) := ∀ x y, Band a x → Band a y →
    phs h x = phs h y → phs n x = phs n y

lemma label_iff {w : Word} : w ∈ labels a h ↔ ∃ x, Band a x ∧ phs h x = w := by
  simp [labels,Band]

lemma shorter (hh : h ≤ n) : labels a h = (labels a n).image (List.take h) := by
  ext w
  rw [label_iff,mem_image]
  constructor
  · rintro ⟨x,p,rfl⟩
    exact ⟨_,label_iff.mpr ⟨x,p,rfl⟩,take_phs hh x⟩
  · rintro ⟨u,z,rfl⟩
    obtain ⟨x,p,rfl⟩ := label_iff.mp z
    exact ⟨x,p,(take_phs hh x).symm⟩

lemma larger (hh : h ≤ n) (bad : ¬ Stable a h n) :
    (labels a h).card < (labels a n).card := by
  rw [shorter hh]
  apply lt_of_le_of_ne card_image_le
  intro e
  have inj := card_image_iff.mp e
  apply bad
  intro x y p q t
  exact inj (label_iff.mpr ⟨x,p,rfl⟩) (label_iff.mpr ⟨y,q,rfl⟩)
    (by simp only [take_phs hh,t])

def Width := ∀ M : ℕ, ∃ h B, ∀ a ≥ B, M < (labels a h).card

theorem stableStrips (bad : ¬ Width) :
    ∃ h > 0, ∀ n B : ℕ, ∃ a ≥ B, Stable a h n := by
  by_contra! fail
  apply bad
  have grow (M : ℕ) : ∃ h > 0, ∃ B, ∀ a ≥ B, M < (labels a h).card := by
    induction M with
    | zero =>
      exact ⟨1,by decide,0,fun a _ => card_pos.mpr
        ⟨phs 1 a,label_iff.mpr ⟨a,⟨le_rfl,le_P a⟩,rfl⟩⟩⟩
    | succ M ih =>
      obtain ⟨h,p,B,t⟩ := ih
      obtain ⟨n,N,z⟩ := fail h p
      have hn : h ≤ n := by
        by_contra! l
        exact z N le_rfl (fun _ _ _ _ e => truncBits l.le e)
      refine ⟨n,by omega,max B N,?_⟩
      intro a ha
      exact lt_of_le_of_lt (t a (by omega)) (larger hn (z a (by omega)))
  intro M
  obtain ⟨h,_,r⟩ := grow M
  exact ⟨h,r⟩

abbrev Label (h : ℕ) := List.Vector Bool h
def label (h x : ℕ) : Label h := ⟨phs h x,length_phs _ _⟩
def edges (h a : ℕ) : Set (Label h × Bool) :=
  {p | ∃ x, a ≤ x ∧ x < P a ∧ (label h x,Kol.k x) = p}

lemma compare (pos : 0 < h) (lo : phs h a = phs h b) (hi : phs h (P a) = phs h (P b))
    (same : edges h a = edges h b) (stable : Stable b h n) :
    ∀ i ≤ n, ∀ x y, Band a x → Band b y → phs h x = phs h y → phs i x = phs i y := by
  intro i
  induction i with
  | zero => intros; simp [phs]
  | succ i ih =>
    intro l x y px
    have step : ∀ z, Band a z → ∀ u, Band b u → phs h z = phs h u → phs (i+1) z = phs (i+1) u := by
      intro z pz
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le pz.1
      induction j with
      | zero =>
        intro u pu e
        have eq := truncBits (show 1 ≤ h by omega) lo
        rw [phs_succ 0 a,phs_succ 0 b,List.cons.injEq] at eq
        have tail := ih (by omega) (P a) (P b) ⟨le_P a,le_rfl⟩ ⟨le_P b,le_rfl⟩ hi
        have ab : phs (i+1) a = phs (i+1) b := by rw [phs_succ,phs_succ,eq.1,tail]
        exact ab.trans (truncBits l (stable _ _ ⟨le_rfl,le_P b⟩ pu (lo.symm.trans e)))
      | succ j hj =>
        intro u pu e
        have lt : a+j < P a := pz.2
        have mem : (label h (a+j),Kol.k (a+j)) ∈ edges h b := by
          rw [← same]; exact ⟨a+j,by omega,lt,rfl⟩
        obtain ⟨v,bv,vb,q⟩ := mem
        have eq := (Prod.mk.inj q)
        have pre : phs h (a+j) = phs h v := congrArg Subtype.val eq.1.symm
        have prev := hj ⟨by omega,lt.le⟩ v ⟨bv,vb.le⟩ pre
        have cross := Dek.phs_step_iff (m := h) eq.2.symm
        have endeq := (cross.mpr pre).symm.trans e
        exact ((Dek.phs_step_iff eq.2.symm).mpr prev).trans
          (truncBits l (stable _ _ ⟨by omega,vb⟩ pu endeq))
    exact step x px y

#print axioms compare
end Kol.Strips
