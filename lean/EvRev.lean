import EvPair

/-!
# structure/even-spreading, §8.3: the reversal

J exchanges all colours and R(g) = Jg⁻¹J. The reversal fixes A and B, keeps the closed group and the
2-adic length, and changes the order of the sections only.
-/

namespace Kol.Ev
open Fx
open DZ.Ray (R tl Agr cons eq_of_agr)

/-- J: exchange all colours. -/
def Jf : Au := ⟨⟨fun u n => !u n,fun u n => !u n,fun u => by funext n; simp,fun u => by funext n; simp⟩,
  fun n x y => by
    show (∀ k < n, (!x k) = !y k) ↔ ∀ k < n, x k = y k
    simp⟩

lemma Jf_app (c : Bool) (u : R) : Jf.1 (cons c u) = cons (!c) (Jf.1 u) := by
  funext n; cases n <;> rfl

lemma Jf_sc : p Jf = true ∧ ∀ c, sc c Jf = Jf := by
  have a := fun c => of_app (Jf_app c)
  refine ⟨?_,fun c => (a c).2⟩
  have := (a false).1
  revert this; cases p Jf <;> decide

lemma Jf_sq : Jf*Jf = 1 := Subtype.ext (Equiv.ext fun u => by funext n; show (!!u n) = u n; simp)

/-- R(g) = Jg⁻¹J. -/
def rv (g : Au) : Au := Jf*g⁻¹*Jf

lemma rv_mul (g h : Au) : rv (g*h) = rv h*rv g := by
  unfold rv
  calc Jf*(g*h)⁻¹*Jf = Jf*h⁻¹*1*g⁻¹*Jf := by group
    _ = Jf*h⁻¹*(Jf*Jf)*g⁻¹*Jf := by rw [Jf_sq]
    _ = _ := by group

lemma rv_one : rv 1 = 1 := by rw [rv,inv_one,mul_one,Jf_sq]

lemma rv_inv (g : Au) : rv g⁻¹ = (rv g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← rv_mul,mul_inv_cancel,rv_one]

lemma rv_rv (g : Au) : rv (rv g) = g := by
  have e : Jf⁻¹ = Jf := inv_eq_of_mul_eq_one_left Jf_sq
  unfold rv
  rw [mul_inv_rev,mul_inv_rev,inv_inv,e]
  calc Jf*(Jf*(g*Jf))*Jf = (Jf*Jf)*g*(Jf*Jf) := by group
    _ = g := by rw [Jf_sq,one_mul,mul_one]

lemma rv_p (g : Au) : p (rv g) = p g := by
  rw [rv,p_mul,p_mul,p_inv,Jf_sc.1]; cases p g <;> rfl

/-- The sections of R(g). -/
lemma rv_sc (c : Bool) (g : Au) : sc c (rv g) = rv (sc (!(c ^^ p g)) g) := by
  rw [rv,sc_mul,Jf_sc.2,Jf_sc.1,sc_mul,Jf_sc.2,sc_inv,rv]
  congr 4
  cases c <;> cases p g <;> rfl

lemma rv_near {n : ℕ} {e f : Au} (h : Near n e f) : Near n (rv e) (rv f) :=
  ((Near.rf).mul h.inv).mul Near.rf

lemma rv_eA (c : Bool) : rv (eA c) = eA c := by
  have key : ∀ n c, Near n (rv (eA c)) (eA c) := by
    intro n
    induction n with
    | zero => exact fun c _ k hk => absurd hk (by omega)
    | succ n ih =>
      intro c
      refine Near.of_sec (rv_p _) fun a => ?_
      rw [rv_sc,(eA_sec c a).1,show (!(a ^^ true)) = a by cases a <;> rfl,(eA_sec c a).2]
      cases c
      · simpa [val] using ih a
      · simp only [val,ite_true,pow_two]
        rw [rv_mul]; exact (ih a).mul (ih a)
  exact Subtype.ext (Equiv.ext fun u => eq_of_agr fun n => key n c u)

/-- The reversal keeps the closed group and the length. -/
theorem rv_Gb {g : Au} (hg : g ∈ Gb) : rv g ∈ Gb ∧ X (rv g) = X g := by
  have key : ∀ f ∈ GG, ∀ h : f ∈ Au, rv ⟨f,h⟩ ∈ Gb ∧ X (rv ⟨f,h⟩) = X ⟨f,h⟩ := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      obtain ⟨c,rfl⟩ := hf
      intro h
      have := rv_eA c
      rw [show (⟨Ca.eg c,h⟩ : Au) = eA c from rfl,this]; exact ⟨eA_Gb c,rfl⟩
    | one => intro h; rw [show (⟨1,h⟩ : Au) = 1 from rfl,rv_one]; exact ⟨one_mem _,rfl⟩
    | mul a b ha hb ia ib =>
      intro h
      have a' := ia (GG_le ha)
      have b' := ib (GG_le hb)
      have ma : (⟨a,GG_le ha⟩ : Au) ∈ Gb := GG_Gb (e := ⟨a,GG_le ha⟩) ha
      have mb : (⟨b,GG_le hb⟩ : Au) ∈ Gb := GG_Gb (e := ⟨b,GG_le hb⟩) hb
      have e : (⟨a*b,h⟩ : Au) = ⟨a,GG_le ha⟩*⟨b,GG_le hb⟩ := rfl
      rw [e,rv_mul,X_mul b'.1 a'.1,X_mul ma mb,a'.2,b'.2]
      exact ⟨mul_mem b'.1 a'.1,add_comm _ _⟩
    | inv a ha ia =>
      intro h
      have a' := ia (GG_le ha)
      have ma : (⟨a,GG_le ha⟩ : Au) ∈ Gb := GG_Gb (e := ⟨a,GG_le ha⟩) ha
      have e : (⟨a⁻¹,h⟩ : Au) = (⟨a,GG_le ha⟩ : Au)⁻¹ := rfl
      rw [e,rv_inv,X_inv a'.1,X_inv ma,a'.2]
      exact ⟨inv_mem a'.1,rfl⟩
  have gk : ∀ k : GS.G, rv (ga k) ∈ Gb ∧ X (rv (ga k)) = X (ga k) := fun k => key _ (ac_GG k) (ga k).2
  have m : rv g ∈ Gb := fun n => by
    obtain ⟨k,hk⟩ := hg n
    obtain ⟨l,hl⟩ := (gk k).1 n
    have a : Near n g (ga k) := hk
    exact ⟨l,fun u i hi => (rv_near a u i hi).trans (hl u i hi)⟩
  refine ⟨m,eq_of_dvd fun n => ?_⟩
  obtain ⟨k,hk⟩ := hg (2*n+1)
  have a : Near (2*n+1) g (ga k) := hk
  have b := Near.Xd m (gk k).1 (rv_near a)
  have c := Near.Xd hg (ga_mem k) a
  rw [(gk k).2] at b
  have := dvd_sub b c
  rwa [show X (rv g)-X (ga k)-(X g-X (ga k)) = X (rv g)-X g by ring] at this

lemma rv_df {g : Au} (hg : g ∈ Gb) : df (rv g) = if p g then df g else -df g := by
  unfold df
  rw [rv_sc,rv_sc,(rv_Gb (sc_mem hg _)).2,(rv_Gb (sc_mem hg _)).2]
  cases p g <;> simp

/-- An automorphism with first bit b and the sections u, u'. -/
def jp (b : Bool) (u u' : Au) : Au := if b then sgm*jn u u' else jn u u'

lemma jp_p (b : Bool) (u u' : Au) : p (jp b u u') = b := by
  cases b
  · exact (jn_sc u u').1
  · show p (sgm*_) = _
    rw [sgm_p,(jn_sc u u').1]; rfl

lemma jp_sc (b : Bool) (u u' : Au) (c : Bool) : sc c (jp b u u') = if c then u' else u := by
  cases b
  · cases c
    · exact (jn_sc u u').2.1
    · exact (jn_sc u u').2.2
  · show sc c (sgm*_) = _
    rw [sgm_sc]
    cases c
    · exact (jn_sc u u').2.1
    · exact (jn_sc u u').2.2

lemma jp_mem {b : Bool} {u u' : Au} (hu : u ∈ Gb) (hu' : u' ∈ Gb) (h : p u = p u')
    (hd : df u+df u' = if p u then 3 else 0) : jp b u u' ∈ Gb := by
  have := glue hu hu' h hd
  cases b
  · exact this
  · exact mul_mem (ga_mem _) this

/-- The length of the glued element. -/
lemma jp_X {b : Bool} {u u' : Au} {s : Z2} (h : jp b u u' ∈ Gb) (hs : X u+X u' = 3*s) :
    X (jp b u u') = s := by
  have := S_one h
  rw [jp_sc,jp_sc] at this
  exact mul_left_cancel₀ three_ne (this.symm.trans hs)

lemma jp_df (b : Bool) (u u' : Au) : df (jp b u u') = X u'-X u := by
  unfold df; rw [jp_sc,jp_sc]; rfl

/-- Two fixed sections, or two sections exchanged by R, give a fixed element. -/
lemma fix_one {u u' : Au} (h : rv u = u) (h' : rv u' = u') : rv (jp true u u') = jp true u u' := by
  refine ext_app (rv_p _) fun c => ?_
  rw [rv_sc,jp_p,jp_sc,jp_sc]
  cases c
  · exact h
  · exact h'

lemma fix_zero (u : Au) : rv (jp false u (rv u)) = jp false u (rv u) := by
  refine ext_app (rv_p _) fun c => ?_
  rw [rv_sc,jp_p,jp_sc,jp_sc]
  cases c
  · exact rv_rv u
  · rfl

/-- The sections of a fixed element. -/
lemma fix_sec {g : Au} (h : rv g = g) : (p g = true → ∀ c, rv (sc c g) = sc c g) ∧
    (p g = false → sc true g = rv (sc false g)) := by
  constructor
  · intro q c
    have := rv_sc c g
    rw [h,q] at this
    rw [show (!(c ^^ true)) = c by cases c <;> rfl] at this
    exact this.symm
  · intro q
    have := rv_sc true g
    rw [h,q] at this; exact this

end Kol.Ev
#print axioms Kol.Ev.rv_Gb
#print axioms Kol.Ev.fix_sec
