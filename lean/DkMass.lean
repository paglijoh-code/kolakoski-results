import CxSmooth
import FLMass

/-! dekking-law, Lemma 2.2: the masses of words under the symmetric invariant law `nu` of the smooth
hull. A word of length at least 2 has a third of the mass of its derivative, so a smooth word has
mass 1/((1+l)3^n), where n derivatives bring it to length l ≤ 1. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory List
open Kol.OM (cpl Fr Fx wd_Fr_iff)
variable {b c z : Bool} {p u v w : List Bool}

/-- The words read at 0. -/
def cyl (w : List Bool) : Set (ℤ → Bool) := {x | wd x 0 w.length = w}

/-- μ[w]. -/
noncomputable def m (w : List Bool) : ℝ := nu.real (cyl w)

lemma meas_cyl (w : List Bool) : MeasurableSet (cyl w) := measurableSet_wd 0 w.length (· = w)

lemma m_at (w : List Bool) (a : ℤ) : nu.real {x | wd x a w.length = w} = m w := by
  have h := (mp_zsh nu_mem a).measureReal_preimage (meas_cyl w).nullMeasurableSet
  rw [m,← h]
  congr 1
  ext x
  simp only [cyl,mem_preimage,Set.mem_ofPred_eq,wd_zsh,zero_add]

lemma m_null (h : ¬ DB.Smooth w) : m w = 0 := by
  refine (measureReal_eq_zero_iff).2 (measure_mono_null (t := Xsᶜ) ?_ nu_mem.2.2)
  intro x hx hX
  have hx : wd x 0 w.length = w := hx
  have := OM.wd_mem_Lg hX 0 w.length
  rw [hx,DZ.mem_Lg_Xs] at this
  exact h this

lemma m_left (w : List Bool) : m w = m (true :: w)+m (false :: w) := by
  have e (z : Bool) : {x : ℤ → Bool | wd x 1 w.length = w} ∩ {x | x 0 = z} = cyl (z :: w) := by
    ext x
    simp only [cyl,Set.mem_inter_iff,Set.mem_ofPred_eq,length_cons]
    rw [Nat.add_comm w.length 1,wd_add,wd_one,singleton_append,cons.injEq]
    simp only [Nat.cast_one,zero_add]
    tauto
  rw [← m_at w 1,← measureReal_inter_add_sdiff (measurableSet_letter true),e,m,m,← e false]
  congr 2
  ext x
  simp [Set.mem_sdiff]

lemma m_right (w : List Bool) : m w = m (w ++ [true])+m (w ++ [false]) := by
  have e (z : Bool) : cyl w ∩ {x | wd x w.length 1 = [z]} = cyl (w ++ [z]) := by
    ext x
    simp only [cyl,Set.mem_inter_iff,Set.mem_ofPred_eq,length_append,length_singleton]
    rw [wd_add,zero_add]
    constructor
    · rintro ⟨h,k⟩; rw [h,k]
    · exact fun h => append_inj h (length_wd _ _ _)
  rw [m,← measureReal_inter_add_sdiff (measurableSet_wd (w.length : ℤ) 1 (· = [true])),e,m,m,
    ← e false]
  congr 2
  ext x
  simp [Set.mem_sdiff,wd_one]

lemma triple_left (z : Bool) (p : List Bool) : ¬ DB.Smooth (z :: z :: z :: p) := by
  intro h
  have := smooth_prefix' h
  revert this
  cases z <;> exact fun h => absurd (h 0 3 (by decide)) (by decide)
where
  smooth_prefix' {z : Bool} {p : List Bool} (h : DB.Smooth (z :: z :: z :: p)) :
      DB.Smooth [z,z,z] := DB.smooth_prefix ⟨p,rfl⟩ h

lemma triple_right (z : Bool) (p : List Bool) : ¬ DB.Smooth (p ++ [z,z] ++ [z]) := by
  intro h
  have := DB.smooth_reverse h
  simp only [append_assoc,reverse_append] at this
  exact triple_left z p.reverse this

lemma left_two (z : Bool) (p : List Bool) : m (z :: z :: p) = m ((!z) :: z :: z :: p) := by
  rw [m_left]
  have := m_null (triple_left z p)
  cases z <;> simp [this]

lemma right_two (p : List Bool) (z : Bool) : m (p ++ [z,z]) = m (p ++ [z,z] ++ [!z]) := by
  rw [m_right]
  have := m_null (triple_right z p)
  cases z <;> simp only [Bool.not_true,Bool.not_false,this,add_zero,zero_add]

/-- The framed word has a third of the mass of the word read on the runs. -/
theorem m_Fr (c : Bool) (v : List Bool) : m (Fr c v) = 1/3*m v := by
  have hS := measurable_Dz (meas_cyl v)
  have hm (c : Bool) : MeasurableSet (Bs ∩ Dz ⁻¹' cyl v ∩ {x | x 0 = c}) :=
    (measurableSet_Bs.inter hS).inter (measurableSet_letter c)
  have a : m (Fr c v) = nu.real (Bs ∩ Dz ⁻¹' cyl v ∩ {x | x 0 = c}) := by
    rw [← m_at _ (-1)]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    rw [wd_Fr_iff (noTri_of_mem_Xs hx)]
    have e : zsh (-1+1) x = x := by rw [neg_add_cancel,zsh_zero]
    rw [e,neg_add_cancel]
    change _ ↔ (x ∈ Bs ∧ wd (Dz x) 0 v.length = v) ∧ x 0 = c
    rw [mem_Bs_iff]
    tauto
  have s : nu.real (Bs ∩ Dz ⁻¹' cyl v ∩ {x | x 0 = !c}) =
      nu.real (Bs ∩ Dz ⁻¹' cyl v ∩ {x | x 0 = c}) := by
    conv_lhs => rw [← nu_cpl]
    rw [map_measureReal_apply measurable_cpl' (hm _)]
    congr 1
    ext x
    have e : cpl x 0 = !x 0 := rfl
    simp only [mem_preimage,Set.mem_inter_iff,mem_Bs_iff,isRS_cpl,OM.Dz_cpl,Set.mem_ofPred_eq,e,
      Bool.not_inj_iff]
  have t : nu.real (Bs ∩ Dz ⁻¹' cyl v) = 2*nu.real (Bs ∩ Dz ⁻¹' cyl v ∩ {x | x 0 = c}) := by
    rw [← measureReal_inter_add_sdiff (measurableSet_letter c),two_mul]
    congr 1
    rw [← s]
    congr 1
    ext x
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_ofPred_eq]
    cases x 0 <;> cases c <;> simp
  have q : nu.real Bs = 2/3 := by rw [Bs_real nu_mem,Palm_nu,mb_nu]; norm_num
  have r := Palm_real nu (meas_cyl v)
  rw [Palm_nu,q,t] at r
  rw [a,m,r]
  ring

/-- A word whose runs have length at most 2 is an expansion. -/
lemma runs : ∀ w : List Bool, (∀ n ∈ DB.rl w, n ≤ 2) → ∀ a t, w = a :: t → ∃ u, w = E a u
  | [],_,_,_,h => by simp at h
  | a :: [],_,_,_,h => by
    obtain ⟨rfl,-⟩ := cons.inj h
    exact ⟨[false],rfl⟩
  | a :: b :: t,hn,_,_,h => by
    obtain ⟨rfl,-⟩ := cons.inj h
    have k := DB.rl_cons a (b :: t)
    simp only [head?_cons,Option.some.injEq] at k
    by_cases e : b = a
    · subst e
      rw [ite_eq_left rfl] at k
      have hb : ∀ n ∈ DB.rl (b :: t), n ≤ 2 := by
        intro n hm
        cases r : DB.rl (b :: t) with
        | nil => simp [r] at hm
        | cons n0 r0 =>
          rw [r] at hm k
          rcases mem_cons.1 hm with rfl | hm
          · have := hn (n+1) (by rw [k]; exact mem_cons_self)
            omega
          · exact hn n (by rw [k]; exact mem_cons_of_mem _ hm)
      obtain ⟨u,hu⟩ := runs (b :: t) hb b t rfl
      cases u with
      | nil => simp [E] at hu
      | cons x u =>
        cases x with
        | false => exact ⟨true :: u,by rw [hu]; rfl⟩
        | true =>
          rw [hu,DB.rl_E] at k
          have := hn 3 (by rw [hu,k]; simp [DB.bump,val])
          omega
    · rw [ite_eq_right e] at k
      obtain ⟨u,hu⟩ := runs (b :: t) (fun n hm => hn n (by rw [k]; exact mem_cons_of_mem _ hm)) b t rfl
      have hb : b = !a := by cases a <;> cases b <;> simp_all
      exact ⟨false :: u,by rw [hu,hb]; rfl⟩

lemma E_snoc_true (b : Bool) (s : List Bool) : ∃ p z, E b (s ++ [true]) = p ++ [z,z] ∧
    (b ^^ s.length.bodd) = z :=
  ⟨E b s,b ^^ s.length.bodd,by rw [E_append]; rfl,rfl⟩

lemma Fr_eq (c : Bool) (v : List Bool) :
    Fr c v = (!c) :: (E c v ++ [c ^^ v.length.bodd]) := rfl

/-- **Lemma 2.2**: μ[w] = μ[w′]/3 for a word of at least two letters, w′ its derivative. -/
theorem m_deriv (hw : DB.Smooth w) (h : 2 ≤ w.length) : m w = 1/3*m (DB.Dw w) := by
  obtain ⟨a,t,rfl⟩ : ∃ a t, w = a :: t := by
    cases w with
    | nil => simp at h
    | cons a t => exact ⟨a,t,rfl⟩
  obtain ⟨s,hs⟩ := runs (a :: t) (hw 0) a t rfl
  rw [hs] at h ⊢
  clear hs hw t
  cases s with
  | nil => simp [E] at h
  | cons x s =>
    rcases s.eq_nil_or_concat' with rfl | ⟨u,y,rfl⟩
    · cases x with
      | false => simp [E,val] at h
      | true =>
        have e : E a [true] = [a,a] := rfl
        have d : DB.Dw [a,a] = [true] := by cases a <;> decide
        have f : Fr a [true] = (!a) :: a :: a :: [!a] := by cases a <;> rfl
        rw [e,d,← m_Fr a,f,left_two]
        exact right_two [!a] a
    · cases x <;> cases y
      · rw [CX.Dw_ff,← m_Fr (!a)]
        congr 1
        rw [Fr_eq,Bool.not_not,E,E_append]
        rfl
      · rw [CX.Dw_ft,← m_Fr (!a)]
        have e : E a (false :: (u ++ [true])) =
            (a :: E (!a) u) ++ [!a ^^ u.length.bodd,!a ^^ u.length.bodd] := by
          rw [E,E_append]; rfl
        rw [e,right_two,Fr_eq,Bool.not_not,E_append]
        congr 1
        simp only [length_append,length_singleton,Nat.bodd_succ,cons_append,append_assoc]
        congr 3
        cases a <;> cases u.length.bodd <;> rfl
      · rw [CX.Dw_tf,← m_Fr a]
        have e : E a (true :: (u ++ [false])) = a :: a :: (E (!a) u ++ [!a ^^ u.length.bodd]) := by
          rw [E,E_append]; rfl
        rw [e,left_two,Fr_eq,E]
        congr 1
        simp only [length_cons,Nat.bodd_succ,append_assoc]
        cases a <;> cases u.length.bodd <;> rfl
      · rw [CX.Dw_tt,← m_Fr a]
        have e : E a (true :: (u ++ [true])) =
            a :: a :: (E (!a) u ++ [!a ^^ u.length.bodd,!a ^^ u.length.bodd]) := by
          rw [E,E_append]; rfl
        have f := right_two ((!a) :: a :: a :: E (!a) u) (!a ^^ u.length.bodd)
        simp only [cons_append] at f
        rw [e,left_two,f,Fr_eq,E,E_append]
        congr 1
        simp only [length_cons,length_append,length_nil,Nat.bodd_succ,append_assoc]
        cases a <;> cases u.length.bodd <;> rfl

lemma m_nil : m [] = 1 := by
  have := MX.prob nu_mem
  have e : cyl [] = univ := by ext x; simp [cyl]
  rw [m,e,probReal_univ]

/-- μ[1] = μ[2] = ½. -/
lemma m_letter (b : Bool) : m [b] = 1/2 := by
  have e (b : Bool) : m [b] = nu.real {x | x 0 = b} := by
    rw [m]; congr 1; ext x; simp [cyl,wd_one]
  have t : nu.real {x : ℤ → Bool | x 0 = true} = 1/2 := by
    have := mb_nu
    rw [mb,freq] at this
    linarith
  cases b
  · have := m_left []
    rw [m_nil,e true,t] at this
    linarith
  · rw [e,t]

/-- The derivative of a word of at least two letters is shorter. -/
lemma Dw_short (hw : DB.Smooth w) (h : 2 ≤ w.length) : (DB.Dw w).length < w.length := by
  obtain ⟨a,t,rfl⟩ : ∃ a t, w = a :: t := by
    cases w with
    | nil => simp at h
    | cons a t => exact ⟨a,t,rfl⟩
  obtain ⟨s,hs⟩ := runs (a :: t) (hw 0) a t rfl
  rw [hs] at h ⊢
  clear hs hw t
  cases s with
  | nil => simp [E] at h
  | cons x s =>
    rcases s.eq_nil_or_concat' with rfl | ⟨u,y,rfl⟩
    · cases x with
      | false => simp [E,val] at h
      | true => cases a <;> decide
    · rw [Kol.length_E,valsum_eq]
      cases x <;> cases y
      · rw [CX.Dw_ff]; simp; omega
      · rw [CX.Dw_ft]; simp; omega
      · rw [CX.Dw_tf]; simp; omega
      · rw [CX.Dw_tt]; simp

lemma smooth_iter (hw : DB.Smooth w) (n : ℕ) : DB.Smooth (DB.Dw^[n] w) := fun k => by
  rw [← Function.iterate_add_apply]; exact hw _

/-- n derivatives multiply the mass by 3ⁿ. -/
theorem m_iter (hw : DB.Smooth w) (n : ℕ) (h : ∀ j < n, 2 ≤ (DB.Dw^[j] w).length) :
    m w = (1/3)^n*m (DB.Dw^[n] w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih fun j hj => h j (by omega),m_deriv (smooth_iter hw n) (h n (by omega)),
      Function.iterate_succ_apply']
    ring

/-- The number of derivatives which bring w to at most one letter. -/
lemma exists_depth : ∀ (k : ℕ) (w : List Bool), w.length ≤ k → DB.Smooth w → ∃ n,
    (∀ j < n, 2 ≤ (DB.Dw^[j] w).length) ∧ (DB.Dw^[n] w).length ≤ 1
  | 0,w,h,_ => ⟨0,by simp,by simp; omega⟩
  | k+1,w,h,hw => by
    by_cases g : w.length ≤ 1
    · exact ⟨0,by simp,g⟩
    · obtain ⟨n,a,b⟩ := exists_depth k (DB.Dw w)
        (by have := Dw_short hw (by omega); omega) (smooth_iter hw 1)
      refine ⟨n+1,fun j hj => ?_,b⟩
      cases j with
      | zero => change 2 ≤ w.length; omega
      | succ j => exact a j (by omega)

/-- **(1.1)**: μ[w] = 1/((1+|w⁽ⁿ⁾|)3ⁿ). -/
theorem mass (hw : DB.Smooth w) {n : ℕ} (h : ∀ j < n, 2 ≤ (DB.Dw^[j] w).length)
    (e : (DB.Dw^[n] w).length ≤ 1) : m w = 1/((1+((DB.Dw^[n] w).length : ℝ))*3^n) := by
  rw [m_iter hw n h]
  generalize DB.Dw^[n] w = v at e ⊢
  match v,e with
  | [],_ => rw [m_nil]; simp
  | [b],_ => rw [m_letter]; simp only [length_singleton,Nat.cast_one,div_pow,one_pow]; field_simp; norm_num
  | _ :: _ :: _,e => simp at e

/-- Every smooth word has positive mass. -/
theorem m_pos (hw : DB.Smooth w) : 0 < m w := by
  obtain ⟨n,h,e⟩ := exists_depth _ w le_rfl hw
  rw [mass hw h e]; positivity

end Kol.Dk
#print axioms Kol.Dk.mass
#print axioms Kol.Dk.m_pos
