import FLCob
import KolakoskiCore.DZWitness

/-! free-levels: types of ergodic laws, Lemma 1 and Lemma 2. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {μ ξ η ζ : Measure (ℤ → Bool)}

/-- The character that is -1 at the letter i (`false` is the letter 1). -/
def chi (i : Bool) (y : ℤ → Bool) : Bool := y 0 == i

/-- The constant character -1. -/
def neg (_ : ℤ → Bool) : Bool := true

lemma measurable_chi (i : Bool) : Measurable (chi i) :=
  (measurable_of_countable (· == i)).comp (meas_at 0)
lemma measurable_neg : Measurable neg := measurable_const

/-- The condition (Q). -/
def QQ (η : Measure (ℤ → Bool)) : Prop :=
  ∃ h : (ℤ → Bool) → Bool, Measurable h ∧ ∀ᵐ y ∂η, h (zsh 2 y) = (chi false y ^^ h y)

def Type0 (η : Measure (ℤ → Bool)) : Prop := ¬ Cob η neg ∧ ¬ Cob η (chi false) ∧ ¬ Cob η (chi true)
def TypeA (i : Bool) (η : Measure (ℤ → Bool)) : Prop :=
  ¬ Cob η neg ∧ Cob η (chi i) ∧ ¬ Cob η (chi !i)
def TypeP (η : Measure (ℤ → Bool)) : Prop := Cob η neg ∧ ¬ Cob η (chi false) ∧ ¬ Cob η (chi true)
def TypeT (η : Measure (ℤ → Bool)) : Prop := Cob η neg ∧ Cob η (chi false) ∧ Cob η (chi true)

lemma Cob.add {φ ψ : (ℤ → Bool) → Bool} (a : Cob η φ) (b : Cob η ψ) :
    Cob η fun y => (φ y ^^ ψ y) := by
  obtain ⟨g,hg,g'⟩ := a
  obtain ⟨h,hh,h'⟩ := b
  refine ⟨fun y => (g y ^^ h y),meas_xor hg hh,?_⟩
  filter_upwards [g',h'] with y u v
  rw [u,v]
  generalize φ y = p; generalize ψ y = q; generalize g y = r; generalize h y = s
  revert p q r s; decide

lemma Cob.congr {φ ψ : (ℤ → Bool) → Bool} (a : Cob η φ) (e : ∀ y, φ y = ψ y) : Cob η ψ := by
  rwa [show ψ = φ from funext fun y => (e y).symm]

lemma neg_add (i : Bool) (y : ℤ → Bool) : (neg y ^^ chi i y) = chi (!i) y := by
  unfold neg chi; cases y 0 <;> cases i <;> rfl

lemma add_chi (i : Bool) (y : ℤ → Bool) : (chi i y ^^ chi (!i) y) = neg y := by
  unfold neg chi; cases y 0 <;> cases i <;> rfl

/-- Two of the three characters give the third. -/
lemma flip_chi (h : Cob η neg) (i : Bool) : Cob η (chi !i) ↔ Cob η (chi i) :=
  ⟨fun a => by simpa using (h.add a).congr (neg_add _),fun a => (h.add a).congr (neg_add _)⟩

/-- Every law has exactly one type. -/
theorem types (η : Measure (ℤ → Bool)) :
    Type0 η ∨ TypeA false η ∨ TypeA true η ∨ TypeP η ∨ TypeT η := by
  have a := fun h : Cob η neg => flip_chi h false
  have b := fun (x : Cob η (chi false)) (y : Cob η (chi true)) => (x.add y).congr (add_chi false)
  unfold Type0 TypeA TypeP TypeT
  simp only [Bool.not_false,Bool.not_true] at *
  tauto

lemma locked_iff : Locked η ↔ Cob η neg := by
  constructor
  · rintro ⟨f,hf,v,h⟩
    refine ⟨fun y => decide (f y = 1),?_,?_⟩
    · exact (measurable_of_countable fun n : ℤ => decide (n = 1)).comp hf
    · filter_upwards [h] with y e
      rw [e]
      rcases v y with u | u <;> rw [u] <;> rfl
  · rintro ⟨g,hg,h⟩
    refine ⟨fun y => if g y then 1 else -1,?_,?_,?_⟩
    · exact (measurable_of_countable fun b : Bool => if b then (1 : ℤ) else -1).comp hg
    · intro y; dsimp only; split_ifs <;> simp
    · filter_upwards [h] with y e
      rw [e]
      cases g y <;> rfl

lemma inv_const {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → α} (h : Ergodic f m)
    {g : α → Bool} (hg : Measurable g) (e : ∀ᵐ x ∂m, g (f x) = g x) :
    ∃ c, ∀ᵐ x ∂m, g x = c := by
  obtain ⟨c,hc⟩ := h.ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable e
  exact ⟨c,hc⟩

lemma lf_one {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) :
    zsh 1 (lf c y) 0 = (chi false y ^^ c) := by
  have a := congrFun (Dz_lf h c) 0
  rw [Dz_zero,lf_zero h] at a
  change lf c y 1 = (y 0 == false ^^ c)
  rw [← a]
  generalize lf c y 1 = d
  cases c <;> cases d <;> rfl

lemma col_neg (x : ℤ → Bool) : col neg x = chi false (Dz x) := by
  unfold col neg chi; cases Dz x 0 <;> rfl

lemma col_chi {y : ℤ → Bool} (h : y ∈ Xs) (c i : Bool) :
    col (chi i) (lf c y) = ((c == i) && chi false y) := by
  have a := lf_one h c
  unfold col
  rw [Dz_lf h]
  unfold chi at *
  rw [a,lf_zero h]
  generalize y 0 = d
  cases c <;> cases d <;> cases i <;> rfl

/-- Lemma 1(a), the character -1. -/
theorem one_a_neg (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : ¬ Cob (Palm ξ) neg) :
    Cob ξ neg ↔ Cob (Palm ξ) (chi false) ∨ Cob (Palm ξ) (chi true) := by
  have hX := ae_Xs (MX.palm_mem hξ)
  rw [cob_free hξ he (fun g => h (locked_iff.1 g)) measurable_neg]
  constructor
  · rintro ⟨G,hG,g⟩
    have c : ∀ᵐ y ∂Palm ξ, (G true (zsh 1 y) ^^ G false (zsh 1 y)) = (G true y ^^ G false y) := by
      filter_upwards [g,hX] with y a hy
      have a1 := a true
      have a2 := a false
      rw [col_neg,Dz_lf hy] at a1 a2
      change G false _ = _ at a1
      change G true _ = _ at a2
      rw [a1,a2]
      generalize chi false y = p; generalize G true y = q; generalize G false y = r
      revert p q r; decide
    obtain ⟨e,he'⟩ := inv_const (FG.palm_ergodic hξ he)
      (g := fun y => (G true y ^^ G false y)) (meas_xor (hG _) (hG _)) c
    have k : Cob (Palm ξ) (chi e) := by
      refine ⟨G true,hG _,?_⟩
      filter_upwards [g,hX,he'] with y a hy b
      have a2 := a false
      rw [col_neg,Dz_lf hy] at a2
      change G true _ = _ at a2
      rw [a2]
      unfold chi
      rw [← b]
      generalize y 0 = p; generalize G true y = q; generalize G false y = r
      revert p q r; decide
    cases e
    · exact .inl k
    · exact .inr k
  · have m : ∀ e, Cob (Palm ξ) (chi e) → ∃ G : Bool → (ℤ → Bool) → Bool, (∀ c, Measurable (G c)) ∧
        ∀ᵐ y ∂Palm ξ, ∀ c, G (!c) (zsh 1 y) = (col neg (lf c y) ^^ G c y) := by
      rintro e ⟨g,hg,a⟩
      refine ⟨fun c y => ((e && c) ^^ g y),fun c => meas_xor measurable_const hg,?_⟩
      filter_upwards [a,hX] with y a hy c
      rw [col_neg,Dz_lf hy,a]
      unfold chi
      generalize y 0 = p; generalize g y = q
      cases e <;> cases c <;> cases p <;> cases q <;> rfl
    rintro (a | a)
    · exact m _ a
    · exact m _ a

/-- Lemma 1(a), the characters χ₁ and χ₂. -/
theorem one_a_chi (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : ¬ Cob (Palm ξ) neg) (i : Bool) :
    Cob ξ (chi i) ↔ QQ (Palm ξ) := by
  have hP := MX.palm_mem hξ
  have hX := ae_Xs hP
  rw [cob_free hξ he (fun g => h (locked_iff.1 g)) (measurable_chi i)]
  constructor
  · rintro ⟨G,hG,g⟩
    refine ⟨G i,hG i,?_⟩
    filter_upwards [g,(mp_zsh hP 1).quasiMeasurePreserving.ae g,hX] with y a b hy
    have a1 := a i
    have b1 := b (!i)
    rw [col_chi hy] at a1
    rw [col_chi (zsh_mem_Xs hy 1),one_one,a1,Bool.not_not] at b1
    rw [b1]
    generalize chi false y = p; generalize G i y = q; generalize chi false (zsh 1 y) = r
    cases i <;> cases p <;> cases q <;> cases r <;> rfl
  · rintro ⟨g,hg,a⟩
    refine ⟨fun c y => if c = i then g y else g (zsh 1 y),fun c => ?_,?_⟩
    · by_cases e : c = i
      · simpa only [e,ite_true] using hg
      · simp only [e,ite_false]; exact hg.comp (measurable_zsh 1)
    · filter_upwards [a,hX] with y a hy c
      rw [col_chi hy,one_one,a]
      generalize chi false y = p; generalize g y = q; generalize g (zsh 1 y) = r
      revert i c p q r; decide

/-- (Q) gives that χ₁ is a coboundary. -/
theorem QQ.cob (h : QQ η) : Cob η (chi false) := by
  obtain ⟨g,hg,a⟩ := h
  refine ⟨fun y => (g y ^^ g (zsh 1 y)),meas_xor hg (hg.comp (measurable_zsh 1)),?_⟩
  filter_upwards [a] with y a
  rw [one_one,a]
  generalize chi false y = p; generalize g y = q; generalize g (zsh 1 y) = r
  revert p q r; decide

/-- The character of Lemma 1(b). -/
def psi (q : (ℤ → Bool) → Bool) (i : Bool) (y : ℤ → Bool) : Bool := chi false y && (q y == i)

lemma measurable_psi {q : (ℤ → Bool) → Bool} (hq : Measurable q) (i : Bool) :
    Measurable (psi q i) :=
  meas_and (measurable_chi _) ((measurable_of_countable (· == i)).comp hq)

lemma Cob.ae {φ ψ : (ℤ → Bool) → Bool} (a : Cob η φ) (e : ∀ᵐ y ∂η, φ y = ψ y) : Cob η ψ := by
  obtain ⟨g,hg,h⟩ := a
  refine ⟨g,hg,?_⟩
  filter_upwards [h,e] with y u v
  rw [u,v]

/-- Lemma 1(b). -/
theorem one_b (hξ : ξ ∈ MX) {q : (ℤ → Bool) → Bool} (hq : Measurable q)
    (h : ∀ᵐ x ∂mB ξ, x 0 = q (Dz x)) :
    (Cob ξ neg ↔ Cob (Palm ξ) (chi false)) ∧
      ∀ i, Cob ξ (chi i) ↔ Cob (Palm ξ) (psi q i) := by
  have hX := ae_Xs (MX.palm_mem hξ)
  constructor
  · rw [cob_locked hξ hq h measurable_neg]
    have e : ∀ᵐ y ∂Palm ξ, col neg (lf (q y) y) = chi false y :=
      hX.mono fun y hy => by rw [col_neg,Dz_lf hy]
    exact ⟨fun a => a.ae e,fun a => a.ae (e.mono fun _ => Eq.symm)⟩
  · intro i
    rw [cob_locked hξ hq h (measurable_chi i)]
    have e : ∀ᵐ y ∂Palm ξ, col (chi i) (lf (q y) y) = psi q i y :=
      hX.mono fun y hy => by rw [col_chi hy,psi,Bool.and_comm]
    exact ⟨fun a => a.ae e,fun a => a.ae (e.mono fun _ => Eq.symm)⟩

lemma psi_add (q : (ℤ → Bool) → Bool) (y : ℤ → Bool) :
    (psi q false y ^^ psi q true y) = chi false y := by
  unfold psi; cases chi false y <;> cases q y <;> rfl

/-- The exchange of letters exchanges χ₁ and χ₂. -/
lemma cob_cpl {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ) :
    Cob (η.map cpl) φ ↔ Cob η fun y => φ (cpl y) := by
  have m : Measurable cpl := measurable_cpl'
  have e : ∀ y : ℤ → Bool, cpl (zsh 1 y) = zsh 1 (cpl y) := fun y => rfl
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨fun y => g (cpl y),hg.comp m,?_⟩
    filter_upwards [ae_of_ae_map m.aemeasurable h] with y a
    rw [e,a]
  · rintro ⟨g,hg,h⟩
    refine ⟨fun y => g (cpl y),hg.comp m,(ae_map_iff m.aemeasurable
      (measurableSet_eq_fun ((hg.comp m).comp (measurable_zsh 1)) (meas_xor hφ (hg.comp m)))).2 ?_⟩
    filter_upwards [h] with y a
    dsimp only [Function.comp_apply]
    rw [e,cpl_cpl]
    exact a

lemma chi_cpl (i : Bool) (y : ℤ → Bool) : chi i (cpl y) = chi (!i) y := by
  change ((!y 0) == i) = (y 0 == !i)
  cases y 0 <;> cases i <;> rfl

lemma cpl_neg : Cob (η.map cpl) neg ↔ Cob η neg := cob_cpl measurable_neg
lemma cpl_chi (i : Bool) : Cob (η.map cpl) (chi i) ↔ Cob η (chi !i) := by
  rw [cob_cpl (measurable_chi i)]
  exact ⟨fun a => a.congr (chi_cpl i),fun a => a.congr fun y => (chi_cpl i y).symm⟩

lemma cpl_ergodic (he : Ergodic (zsh 1) η) : Ergodic (zsh 1) (η.map cpl) := by
  have m : Measurable cpl := measurable_cpl'
  refine erg_mk ⟨measurable_zsh 1,?_⟩ fun S hS hfS => ?_
  · rw [Measure.map_map (measurable_zsh 1) m,show zsh 1 ∘ cpl = cpl ∘ zsh 1 from rfl,
      ← Measure.map_map m (measurable_zsh 1),he.toMeasurePreserving.map_eq]
  · rw [Measure.map_apply m hS,Measure.map_apply m hS.compl]
    exact he.toPreErgodic.measure_self_or_compl_eq_zero (m hS).nullMeasurableSet
      (by rw [show zsh 1 ⁻¹' (cpl ⁻¹' S) = cpl ⁻¹' S from congrArg (cpl ⁻¹' ·) hfS])

#print axioms types
#print axioms one_a_neg
#print axioms one_a_chi
#print axioms one_b
end Kol.FL
