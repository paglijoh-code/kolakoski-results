import LlRecur
import LlSeven

/-! limit-laws, Theorem 7(c): at density 1/2, a minimal subsystem of positive mass in a limit law
with finitely many ergodic components is X, or it leads to a cycle with free and locked steps each
of whose members has infinitely many ergodic laws. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (cpl cpl_cpl MinSub)
open Kol.FS (Ms der dc_base Freq Per law_MX flip emb emb_iter)
open Kol.DZ.Ray (Law_MX)

variable {μ η : Measure (ℤ → Bool)} {F : Finset (Measure (ℤ → Bool))} {φ : ℝ} {p : ℕ}

lemma sym_flip (A : Ms FC.Yh) : DZ.Sym (emb A).1 ↔ flip A.1 = A.1 := by
  refine ⟨fun s => Subset.antisymm (fun x hx => ?_) fun x hx => s x hx,FS.sym_of_flip⟩
  have := s _ (show cpl x ∈ _ from hx)
  rwa [cpl_cpl] at this

/-- The cycle through a member that returns under D. -/
lemma cyc_of (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A) :
    ∃ c : Hi BX, Cyc c p ∧ ∀ i, c.1 i = emb (D^[(p-1)*i] A) := by
  have hZ : T^[p] (emb A) = emb A := by rw [emb_iter]; exact congrArg emb per
  exact ⟨cyc (emb A) p hp hZ,⟨hp,cyc_add hp hZ,minSub_cyc hp hZ A.2.2⟩,fun i => emb_iter A _⟩

lemma back_iter {α : Type*} {f : α → α} {x : α} (hp : 1 ≤ p) (per : f^[p] x = x) (i : ℕ) :
    f^[(p-1)*(p*i-i)] x = f^[i] x := by
  have z (k : ℕ) : f^[p*k] x = x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed per k
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
  have e : (1+q-1)*((1+q)*i-i)+(1+q)*(2*i) = i+(1+q)*((1+q)*i) := by
    rw [show 1+q-1 = q by omega,show (1+q)*i-i = q*i by rw [add_mul,one_mul]; omega]
    ring
  have a := congrArg (fun n => f^[n] x) e
  change f^[(1+q-1)*((1+q)*i-i)+(1+q)*(2*i)] x = f^[i+(1+q)*((1+q)*i)] x at a
  rwa [Function.iterate_add_apply,z,Function.iterate_add_apply,z] at a

/-- The product over a cycle does not depend on the direction. -/
lemma prod_back {g : ℕ → ℝ} (hp : 1 ≤ p) (per : ∀ i, g (i+p) = g i) :
    ∏ i ∈ Finset.range p, g ((p-1)*i) = ∏ i ∈ Finset.range p, g i := by
  have per' (k i : ℕ) : g (k*p+i) = g i := by
    induction k with
    | zero => rw [zero_mul,zero_add]
    | succ k ih => rw [show (k+1)*p+i = k*p+i+p by ring,per,ih]
  have e (i : ℕ) (hi : i ∈ Finset.range p) : g ((p-1)*i) = g (p-1-i+1) := by
    have := Finset.mem_range.1 hi
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
    rcases Nat.eq_zero_or_pos i with rfl | i1
    · rw [mul_zero,show 1+q-1-0+1 = 0+(1+q) by omega,per]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le i1
      rw [← per' j (1+q-1-(1+j)+1)]
      congr 1
      rw [show 1+q-1-(1+j)+1 = q-j by omega,show 1+q-1 = q by omega,Nat.mul_add,Nat.mul_add,
        Nat.mul_comm q j]
      omega
  rw [Finset.prod_congr rfl e,Finset.prod_range_reflect fun j => g (j+1)]
  have a := Finset.prod_range_succ g p
  rw [Finset.prod_range_succ'] at a
  have b := per 0
  rw [zero_add] at b
  by_cases z : g 0 = 0
  · have m : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.2 hp
    rw [Finset.prod_eq_zero m z]
    refine Finset.prod_eq_zero (i := p-1) (Finset.mem_range.2 (by omega)) ?_
    rw [Nat.sub_add_cancel hp,b,z]
  · rw [b] at a
    exact mul_right_cancel₀ z a

/-- **§5.2**, the arithmetic of a cycle with one law on each member: if η is a law on A ≠ X which
returns with A after p steps, its mean letters do not multiply to (3/2)^p. -/
theorem not_half (A : Ms FC.Yh) (ne : A.1 ≠ Xs) (hp : 1 ≤ p) (per : D^[p] A = A)
    (hη : η ∈ DZ.Law A.1) (pη : Palm^[p] η = η)
    (one : ∀ i, ∃! ν, ν ∈ DZ.Law (D^[i] A).1) :
    ∏ i ∈ Finset.range p, mb (Palm^[i] η) ≠ ((3 : ℝ)/2)^p := by
  classical
  intro e
  obtain ⟨c,C,val⟩ := cyc_of A hp per
  obtain ⟨f,ζ,hζ,⟨R,M,v,v0,ev⟩,-,-⟩ := prop92 (h := c) hp C.per C.min ⟨0,by
    rw [val,mul_zero]; exact ne⟩
  have mη : η ∈ MX := law_MX OM.Yh_sub_Xs ⟨hη.1,hη.2.1,
    measure_mono_null (compl_subset_compl.2 A.2.1) hη.2.2⟩
  have lη (i : ℕ) : Palm^[i] η ∈ DZ.Law (D^[i] A).1 :=
    have m := MX.iterate_palm mη i
    ⟨m.1,m.2.1,palm_carried_iter mη A hη.2.2 i⟩
  have same (i : ℕ) : ζ i = Palm^[(p-1)*i] η := by
    have a := hζ i
    rw [val] at a
    exact (one _).unique a (lη _)
  have int := isIntegral_of_vecMul _ v0 ev
  have t : ∏ i ∈ Finset.range p, bb (ζ i) = ∏ i ∈ Finset.range p, mb (Palm^[(p-1)*i] η) :=
    Finset.prod_congr rfl fun i _ => congrArg mb (same i)
  rw [t,prod_back (g := fun i => mb (Palm^[i] η)) hp fun i => by
      rw [Function.iterate_add_apply,pη],e] at int
  exact Ray.not_isIntegral f int

/-- **Theorem 7(c).** -/
theorem seven_c (hf : Freq [true] (1/2)) (h : μ ∈ PL ∨ μ ∈ RA) (c : Comps μ F) (A : Ms FC.Yh)
    (pos : μ A.1 ≠ 0) : A.1 = Xs ∨ ∃ k p, 1 ≤ p ∧ D^[p] (D^[k] A) = D^[k] A ∧
      (∃ i, flip (D^[k+i] A).1 = (D^[k+i] A).1) ∧ (∃ i, flip (D^[k+i] A).1 ≠ (D^[k+i] A).1) ∧
      ∀ i, {ξ | ξ ∈ DZ.Law (D^[k+i] A).1 ∧ Ergodic (zsh 1) ξ}.Infinite := by
  have L : μ ∈ DZ.Law FC.Yh := h.elim PL_law RA_law
  have M := law_MX OM.Yh_sub_Xs L
  have a : Palm μ ≪ μ := h.elim ac_P fun h => (ac_R h).1
  refine or_iff_not_imp_left.2 fun X => ?_
  obtain ⟨ξ,hξ,on⟩ := component c A pos
  have m : ∀ ξ ∈ F, Palm ξ ∈ F := fun ξ hξ => three_a M a c hξ
  obtain ⟨k,-,p,p1,pη⟩ := repeats m hξ
  have mξ := (c.1 ξ hξ).1
  set η := Palm^[k] ξ
  have hη : η ∈ F := iter_F m hξ k
  have mη := (c.1 η hη).1
  have oη : η (D^[k] A).1ᶜ = 0 := palm_carried_iter mξ A on k
  have per : D^[p] (D^[k] A) = D^[k] A := by
    have := mη.1
    have q := palm_carried_iter mη _ oη p
    rw [pη] at q
    exact carrier_eq _ _ q oη
  have go (i : ℕ) : (D^[k+i] A).1 = (D^[i] (D^[k] A)).1 := by
    rw [add_comm,Function.iterate_add_apply]
  set B := D^[k] A
  have X' : B.1 ≠ Xs := fun e => by
    have mX : MinSub Xs := e ▸ B.2.2
    exact X (mX.min A.1 (A.2.1.trans OM.Yh_sub_Xs) A.2.2.ne A.2.2.closed A.2.2.inv)
  have lη : η ∈ DZ.Law B.1 := ⟨mη.1,mη.2.1,oη⟩
  obtain ⟨c',C,val⟩ := cyc_of B p1 per
  have val' (i : ℕ) : c'.1 (p*i-i) = emb (D^[i] B) := by rw [val,back_iter p1 per]
  have inf : ¬ ((∃ i, DZ.Sym (c'.1 i).1) → ∃ i, (Er (c'.1 i)).Finite) := fun g => by
    refine not_half B X' p1 per lη pη (fun i => ?_) ?_
    · have o := C.one g (p*i-i)
      rwa [val'] at o
    · rw [seven_a hf h c hη pη]; norm_num
  push Not at inf
  obtain ⟨⟨i,s⟩,all⟩ := inf
  refine ⟨k,p,p1,per,⟨(p-1)*i,?_⟩,?_,fun i => ?_⟩
  · rw [val] at s
    rw [go]
    exact (sym_flip _).1 s
  · by_contra! no
    exact X' (free_X B fun i => by rw [← go]; exact no i)
  · have q := all (p*i-i)
    rw [val'] at q
    rw [go]
    exact q

end Kol.Ll
#print axioms Kol.Ll.seven_c
