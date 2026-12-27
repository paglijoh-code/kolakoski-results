import WidthStable

/-! Replace limiting labels by finite transition data. A strip with the same
data and enough precision supplies a comparison at any requested depth. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

def proxy (a x : ℕ) := if x < a then P x else x

lemma inProxy (p : Row i a) (q : Row i x) : Band a (proxy a x) := by
  obtain ⟨l,r⟩ := p
  obtain ⟨u,v⟩ := q
  unfold proxy Band
  rw [u_succ] at r v
  have t := P_mono u
  have h := P_mono l
  split
  · rename_i e; have := P_mono e.le; omega
  · omega

def rowKey (h a x : ℕ) := (decide (x < a),Kol.k x,x.bodd,label h (proxy a x))
def info (h a i : ℕ) := rowKey h a '' {x | Row i x}
def profile (h a i : ℕ) := (label h a,label h (P a),edges h a,info h a i)

lemma sameKey (p : Row i a) (q : Row j b) (r : Row i x) (s : Row j y)
    (key : rowKey h a x = rowKey h b y) (pos : 0 < h)
    (eq : profile h a i = profile h b j) (st : Stable b h n) :
    Kol.k x = Kol.k y ∧ phs n x = phs n y := by
  simp only [profile,Prod.mk.injEq] at eq
  simp only [rowKey,Prod.mk.injEq] at key
  have e := compare pos (congrArg Subtype.val eq.1) (congrArg Subtype.val eq.2.1)
    eq.2.2.1 st n le_rfl _ _ (inProxy p r) (inProxy q s)
    (congrArg Subtype.val key.2.2.2)
  refine ⟨key.2.1,?_⟩
  have iff : x < a ↔ y < b := by simpa using key.1
  by_cases l : x < a
  · rw [proxy,proxy,ite_eq_left l,ite_eq_left (iff.mp l)] at e
    apply truncBits (Nat.le_succ n)
    rw [phs_succ,phs_succ,key.2.2.1,e]
  · rw [proxy,proxy,ite_eq_right l,ite_eq_right (mt iff.mpr l)] at e
    exact e

lemma frequent {α : Type} [Finite α] (f : ℕ → α) :
    ∃ z, ∀ B, ∃ n ≥ B, f n = z := by
  classical
  by_contra! fail
  choose b t using fail
  let _ := Fintype.ofFinite α
  let N := Finset.univ.sup b
  exact t (f N) N (Finset.le_sup (Finset.mem_univ _)) rfl

theorem width (inf : InfiniteMarks) : Width := by
  by_contra bad
  obtain ⟨h,pos,p⟩ := stableStrips bad
  have sel (n : ℕ) : ∃ a i, n ≤ i ∧ Row i a ∧ Stable a h n := by
    obtain ⟨a,l,t⟩ := p n (Kol.u n)
    obtain ⟨i,r⟩ := rowAt ((le_P_iter n 2).trans l)
    have mono := strictMono_nat_of_lt_succ u_lt_succ
    have := mono.lt_iff_lt.mp (l.trans_lt r.2)
    exact ⟨a,i,by omega,r,t⟩
  choose A I hI row st using sel
  obtain ⟨z,g⟩ := frequent (fun n => profile h (A n) (I n))
  obtain ⟨j,_,ej⟩ := g 0
  obtain ⟨i,li,ei⟩ := g (I j+1)
  have lt := li.trans (hI i)
  apply finiteFromRows (show I j < I i from lt) _ inf
  intro x hx
  have mem : rowKey h (A i) x ∈ info h (A j) (I j) := by
    have eq := ei.trans ej.symm
    simp only [profile,Prod.mk.injEq] at eq
    rw [← eq.2.2.2]
    exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := mem
  change Row (I j) y at hy
  have c := eq.symm
  simp only [rowKey,Prod.mk.injEq] at c
  refine ⟨y,hy,c.2.1,?_⟩
  intro n
  obtain ⟨u,hu,eu⟩ := g n
  have eq' := ei.trans eu.symm
  have same := eq'
  simp only [profile,Prod.mk.injEq] at same
  have m : rowKey h (A i) x ∈ info h (A u) (I u) := by
    rw [← same.2.2.2]
    exact ⟨x,hx,rfl⟩
  obtain ⟨v,hv,e⟩ := m
  have t := sameKey (row i) (row u) hx hv e.symm pos eq' (st u)
  have r := sameKey (row j) (row u) hy hv (eq.trans e.symm) pos (ej.trans eu.symm) (st u)
  exact truncBits hu (t.2.trans r.2.symm)

#print axioms width
end Kol.Strips
