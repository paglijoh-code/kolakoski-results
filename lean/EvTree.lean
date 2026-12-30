import EvBase

/-!
# structure/even-spreading, Theorem 1: length trees

An element of the closed group is one bit together with a tree of 2-adic lengths that satisfies the two
sum rules (S1) and (S2); every such tree occurs, for exactly one element.
-/

namespace Kol.Ev
open Fx Rg
open GS (sc0 sc1 aiG ajG)
open DZ.Ray (R cons tl Agr agr_succ eq_of_agr)

open Classical in
/-- The parity of a 2-adic integer. -/
noncomputable def od (x : Z2) : Bool := !decide ((2:Z2) ∣ x)

lemma od_false {x : Z2} : od x = false ↔ (2:Z2) ∣ x := by simp [od]
lemma od_true {x : Z2} : od x = true ↔ ¬(2:Z2) ∣ x := by simp [od]

lemma two_dvd_int {a : ℤ} : (2:Z2) ∣ (a:Z2) ↔ (2:ℤ) ∣ a := by
  have := PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := a) (n := 1)
  rw [PadicInt.norm_le_pow_iff_mem_span_pow,Ideal.mem_span_singleton] at this
  simpa using this

lemma od_congr {x y : Z2} (h : (2:Z2) ∣ x-y) : od x = od y := by
  have : (2:Z2) ∣ x ↔ (2:Z2) ∣ y := (dvd_iff_dvd_of_dvd_sub h)
  unfold od
  rw [decide_eq_decide.2 this]

lemma od_int (a : ℤ) : od (a:Z2) = !decide ((2:ℤ) ∣ a) := by
  simp only [od,two_dvd_int]

lemma od_near {e : Au} (he : e ∈ Gb) {m : ℕ} {g : GS.G} (h : Nr (2*m+3) e g) :
    od (X e) = od (ch g:ℤ) :=
  od_congr (by simpa using X_near he (m := 1) (h.mono (by omega)))

/-! ### The rules in G -/

lemma ch_sg (g : GS.G) : ch (GS.s*g) = ch g := by rw [ch_mul,ch_s,zero_add]

/-- The lengths of the two sections of an element of H. -/
lemma ch_sc {g : GS.G} (h : g ∈ GS.H) :
    ch (sc0 g) = aiG g+2*ajG g ∧ ch (sc1 g) = 2*aiG g+ajG g := by
  rw [GS.aiG_mk h,GS.ajG_mk h]; exact GS.sec_chi ⟨g,h⟩

lemma se_sums (g : GS.G) : ch (se false g)+ch (se true g) = 3*ch g := by
  have key : ∀ {g : GS.G}, g ∈ GS.H → ch (se false g)+ch (se true g) = 3*ch g := fun {g} h => by
    rw [se_H h,se_H h,ch_H h]
    have := ch_sc h
    simp only [Bool.false_eq_true,ite_false,ite_true,this.1,this.2]; ring
  by_cases h : g ∈ GS.H
  · exact key h
  · rw [se_s h,se_s h,key ((H_or g).resolve_left h),ch_sg]

lemma df_H {g : GS.G} (h : g ∈ GS.H) : df (ga g) = ((aiG g-ajG g:ℤ):Z2) := by
  have := ch_sc h
  rw [df,ga_se,ga_se,X_ga,X_ga,se_H h,se_H h]
  simp only [Bool.false_eq_true,ite_false,ite_true,this.1,this.2]
  push_cast; ring

/-- The sections change their first colour iff the length is odd. -/
lemma p_se (g : GS.G) (c : Bool) : p (ga (se c g)) = od (ch g:ℤ) := by
  have key : ∀ {g : GS.G}, g ∈ GS.H → p (ga (se c g)) = od (ch g:ℤ) := fun {g} h => by
    have r : ∀ z, GS.rho ((GS.secG g).left z) = 1 ↔ (2:ℤ) ∣ ch g := fun z => by
      rw [GS.rho_sec,show Multiplicative.toAdd (GS.chi g) = ch g from rfl,← ofAdd_zero]
      exact Multiplicative.ofAdd.injective.eq_iff.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2)
    have r' : se c g ∈ GS.H ↔ (2:ℤ) ∣ ch g := by
      rw [se_H h]
      cases c
      · exact r 1
      · exact r BinaryTreeAut.fl
    rw [od_int]
    by_cases q : (2:ℤ) ∣ ch g
    · rw [p_ga.2 (r'.2 q)]; simp [q]
    · have : p (ga (se c g)) = true := by
        rw [← Bool.not_eq_false,p_ga,r']; exact q
      rw [this]; simp [q]
  by_cases h : g ∈ GS.H
  · exact key h
  · rw [se_s h,key ((H_or g).resolve_left h),ch_sg]

/-- (S1). -/
theorem S_one {e : Au} (h : e ∈ Gb) : X (sc false e)+X (sc true e) = 3*X e := by
  refine eq_of_dvd fun m => ?_
  obtain ⟨g,hg⟩ := h (2*m+2)
  have a := X_near (sc_mem h false) (nr_sc hg false)
  have b := X_near (sc_mem h true) (nr_sc hg true)
  have c := X_near h (hg.mono (by omega : 2*m+1 ≤ 2*m+2))
  have q : ((ch (se false g):ℤ):Z2)+(ch (se true g):ℤ) = 3*(ch g:ℤ) := by exact_mod_cast se_sums g
  have := dvd_sub (dvd_add a b) (c.mul_left 3)
  convert this using 1
  linear_combination q

/-- Both sections of g change their first colour if the length is odd, and neither if it is even. -/
theorem p_sc {e : Au} (h : e ∈ Gb) (c : Bool) : p (sc c e) = od (X e) := by
  obtain ⟨g,hg⟩ := h 3
  rw [nr_p (nr_sc (hg.mono (by omega : 1+1 ≤ 3)) c),p_se,od_near h (m := 0) hg]

lemma x_ga : p (ga GS.x) = false ∧ sc false (ga GS.x) = ga GS.gA ∧ sc true (ga GS.x) = ga GS.gB :=
  pair_ga GS.secG_x

lemma ch_A : ch GS.gA = 1 := by simp [ch]
lemma ch_B : ch GS.gB = 2 := by simp [ch]
lemma ch_x : ch GS.x = 1 := by simp [ch]

lemma x_sg : ga GS.gA = ga GS.s*ga GS.x := by rw [← map_mul,GS.A_eq]
/-- The sections of A are A and B. -/
lemma A_ga : p (ga GS.gA) = true ∧ sc false (ga GS.gA) = ga GS.gA ∧ sc true (ga GS.gA) = ga GS.gB := by
  have q : GS.gA = GS.s*GS.x := GS.A_eq
  refine ⟨?_,?_,?_⟩
  · rw [q,p_sg,x_ga.1]; rfl
  · conv_lhs => rw [q]
    rw [sc_sg,x_ga.2.1]
  · conv_lhs => rw [q]
    rw [sc_sg,x_ga.2.2]
/-- The sections of B are A² and B². -/
lemma B_ga : p (ga GS.gB) = true ∧ sc false (ga GS.gB) = ga GS.gA^2 ∧
    sc true (ga GS.gB) = ga GS.gB^2 := by
  have q : GS.gB = GS.s*GS.x^2 := GS.B_eq
  have px : p (ga (GS.x^2)) = false := by rw [pow_two,map_mul,p_mul,x_ga.1]; rfl
  refine ⟨?_,?_,?_⟩
  · rw [q,p_sg,px]; rfl
  · conv_lhs => rw [q]
    rw [sc_sg,pow_two,map_mul,sc_mul,x_ga.1,Bool.xor_false,x_ga.2.1,pow_two]
  · conv_lhs => rw [q]
    rw [sc_sg,pow_two,map_mul,sc_mul,x_ga.1,Bool.xor_false,x_ga.2.2,pow_two]

lemma df_A : df (ga GS.gA) = 1 := by
  rw [df,A_ga.2.1,A_ga.2.2,X_ga,X_ga,ch_A,ch_B]; push_cast; norm_num
lemma df_B : df (ga GS.gB) = 2 := by
  have a := ga_mem GS.gA
  have b := ga_mem GS.gB
  rw [df,B_ga.2.1,B_ga.2.2,pow_two,pow_two,X_mul a a,X_mul b b,X_ga,X_ga,ch_A,ch_B]
  push_cast; norm_num

lemma df_inv {g : Au} (hg : g ∈ Gb) : df g⁻¹ = if p g then df g else -df g := by
  have := df_mul (inv_mem hg) hg
  have o : df 1 = 0 := by rw [df,sc_one,sc_one,sub_self]
  rw [inv_mul_cancel,o] at this
  cases h : p g <;> rw [h] at this <;> simp at this ⊢
  · linear_combination -this
  · linear_combination this

/-- (S2) for even lengths, in H. -/
lemma S_two_even {g : GS.G} (h : g ∈ GS.H) (q : (2:ℤ) ∣ ch g) :
    df (ga (sc0 g))+df (ga (sc1 g)) = 0 := by
  have e : od (ch g:ℤ) = false := by rw [od_int]; simpa using q
  have a : sc0 g ∈ GS.H := by have := p_se g false; rwa [e,p_ga,se_H h] at this
  have b : sc1 g ∈ GS.H := by have := p_se g true; rwa [e,p_ga,se_H h] at this
  rw [df_H a,df_H b,(sec_sums h a b).2.2]; push_cast; ring

lemma S_two_H {g : GS.G} (h : g ∈ GS.H) :
    df (ga (sc0 g))+df (ga (sc1 g)) = if od (ch g:ℤ) then 3 else 0 := by
  by_cases q : (2:ℤ) ∣ ch g
  · rw [S_two_even h q,od_int]; simp [q]
  · set k := GS.x⁻¹*g with hk
    have kH : k ∈ GS.H := mul_mem (inv_mem GS.x_mem_H) h
    have gk : g = GS.x*k := by rw [hk,mul_inv_cancel_left]
    have ck : ch k = ch g-1 := by rw [hk,ch_mul,ch_inv,ch_x]; ring
    have e := S_two_even kH (by rw [ck]; omega)
    have s : ∀ c, sc c (ga g) = sc c (ga GS.x)*sc c (ga k) := fun c => by
      rw [gk,map_mul,sc_mul,(H_ga kH).1,Bool.xor_false]
    have s0 := s false
    have s1 := s true
    rw [(H_ga h).2.1,(H_ga kH).2.1,x_ga.2.1] at s0
    rw [(H_ga h).2.2,(H_ga kH).2.2,x_ga.2.2] at s1
    have o : od (ch k:ℤ) = false := by rw [od_int,ck]; simp; omega
    have a : p (ga (sc0 k)) = false := by have := p_se k false; rwa [o,se_H kH] at this
    have b : p (ga (sc1 k)) = false := by have := p_se k true; rwa [o,se_H kH] at this
    rw [s0,s1,df_mul (ga_mem _) (ga_mem _),df_mul (ga_mem _) (ga_mem _),a,b,df_A,df_B,od_int]
    simp only [q,decide_false,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    linear_combination e

lemma S_two_G (g : GS.G) :
    df (ga (se false g))+df (ga (se true g)) = if od (ch g:ℤ) then 3 else 0 := by
  by_cases h : g ∈ GS.H
  · rw [se_H h,se_H h]; exact S_two_H h
  · have q := (H_or g).resolve_left h
    rw [se_s h,se_s h,se_H q,se_H q,← ch_sg g]; exact S_two_H q

lemma df_near {e : Au} (he : e ∈ Gb) {m : ℕ} {g : GS.G} (h : Nr (2*m+2) e g) :
    (2:Z2)^m ∣ df e-df (ga g) := by
  have a := X_near (sc_mem he false) (nr_sc h false)
  have b := X_near (sc_mem he true) (nr_sc h true)
  rw [df,df,ga_se,ga_se,X_ga,X_ga]
  convert dvd_sub b a using 1; ring

/-- (S2). -/
theorem S_two {e : Au} (h : e ∈ Gb) :
    df (sc false e)+df (sc true e) = if od (X e) then 3 else 0 := by
  refine eq_of_dvd fun m => ?_
  obtain ⟨g,hg⟩ := h (2*m+3)
  have a := df_near (sc_mem h false) (nr_sc hg false)
  have b := df_near (sc_mem h true) (nr_sc hg true)
  rw [od_near h hg,← S_two_G]
  convert dvd_add a b using 1; ring

/-! ### Gluing -/

/-- The automorphism (u, u') that fixes the first colour and has the two given sections. -/
def jn (u u' : Au) : Au :=
  ⟨⟨fun w => cons (w 0) ((if w 0 then u' else u).1 (tl w)),
    fun w => cons (w 0) ((if w 0 then u' else u).1⁻¹ (tl w)),
    fun w => by
      show cons (w 0) ((if w 0 then u' else u).1⁻¹ ((if w 0 then u' else u).1 (tl w))) = w
      rw [Equiv.Perm.inv_def,Equiv.symm_apply_apply]; simp,
    fun w => by
      show cons (w 0) ((if w 0 then u' else u).1 ((if w 0 then u' else u).1⁻¹ (tl w))) = w
      rw [ai_self]; simp⟩,
  fun n x y => by
    show Agr n (cons (x 0) _) (cons (y 0) _) ↔ _
    cases n with
    | zero => exact ⟨fun _ k hk => absurd hk (by omega),fun _ k hk => absurd hk (by omega)⟩
    | succ n =>
      rw [agr_succ,agr_succ]
      show x 0 = y 0 ∧ Agr n ((if x 0 then u' else u).1 (tl x)) ((if y 0 then u' else u).1 (tl y)) ↔ _
      refine and_congr_right fun h => ?_
      rw [h]; exact (if y 0 then u' else u).2 n _ _⟩

lemma jn_app (u u' : Au) (c : Bool) (w : R) :
    (jn u u').1 (cons c w) = cons c ((if c then u' else u).1 w) := rfl
lemma jn_sc (u u' : Au) : p (jn u u') = false ∧ sc false (jn u u') = u ∧ sc true (jn u u') = u' := by
  refine ⟨?_,?_,?_⟩
  · have := (of_app (jn_app u u' false)).1; simpa using this.symm
  · simpa using (of_app (jn_app u u' false)).2
  · simpa using (of_app (jn_app u u' true)).2

/-- Gluing for elements that fix the first colour. -/
lemma glue_even {u u' : Au} (hu : u ∈ Gb) (hu' : u' ∈ Gb) (h : p u = false) (h' : p u' = false)
    (hd : df u+df u' = 0) : jn u u' ∈ Gb := by
  have key : ∀ m, ∃ k, Nr (2*m+2) (jn u u') k := fun m => by
    obtain ⟨g,hg⟩ := hu (2*m+2)
    obtain ⟨g',hg'⟩ := hu' (2*m+2)
    have gH : g ∈ GS.H := p_ga.1 (by rw [← nr_p hg]; exact h)
    have gH' : g' ∈ GS.H := p_ga.1 (by rw [← nr_p hg']; exact h')
    have a := dvd_add (df_near hu hg) (df_near hu' hg')
    have d : (2:ℤ)^m ∣ aiG (g*g')-ajG (g*g') := by
      rw [df_H gH,df_H gH'] at a
      have b : (2:Z2)^m ∣ ((aiG (g*g')-ajG (g*g'):ℤ):Z2) := by
        rw [GS.aiG_mul gH gH',GS.ajG_mul gH gH']
        rw [← dvd_neg]
        convert a using 1
        push_cast; linear_combination -hd
      have := PadicInt.norm_int_le_pow_iff_dvd (p := 2)
        (k := aiG (g*g')-ajG (g*g')) (n := m)
      rw [PadicInt.norm_le_pow_iff_mem_span_pow,Ideal.mem_span_singleton] at this
      exact_mod_cast this.1 (by exact_mod_cast b)
    obtain ⟨v,hv,_,b,_,e⟩ := val_stb m
    have q := d_Nk ⟨v,hv,b,e⟩ (mul_mem gH gH') d
    rw [map_mul] at q
    have w : lev (2*m+1) g ∈ Lk (2*m+1) := mem_H_lev.2 gH
    obtain ⟨k,kH,hk⟩ := La_lev ((pair_iff w).2 q)
    have k0 := congrArg Prod.fst hk
    have k1 := congrArg Prod.snd hk
    simp only at k0 k1
    refine ⟨k,fun z => ?_⟩
    rw [← DZ.Ray.cons_tl z,jn_app,← ga_app,app,(H_ga kH).1,Bool.xor_false,agr_cons]
    cases z 0
    · rw [(H_ga kH).2.1]
      exact fun j hj => ((hg.mono (by omega : 2*m+1 ≤ 2*m+2)) _ j hj).trans
        (rs_agr.1 (by
          show rs _ (ac g _) = rs _ (ac (sc0 k) _)
          rw [← lev_rs,← lev_rs,k0]) j hj)
    · rw [(H_ga kH).2.2]
      exact fun j hj => ((hg'.mono (by omega : 2*m+1 ≤ 2*m+2)) _ j hj).trans
        (rs_agr.1 (by
          show rs _ (ac g' _) = rs _ (ac (sc1 k) _)
          rw [← lev_rs,← lev_rs,k1]) j hj)
  exact fun n => let ⟨k,hk⟩ := key n; ⟨k,hk.mono (by omega)⟩

/-- **Gluing**: two elements with equal first bit t and differences that add up to 3t are the two
sections of an element of the closed group. -/
theorem glue {u u' : Au} (hu : u ∈ Gb) (hu' : u' ∈ Gb) (h : p u = p u')
    (hd : df u+df u' = if p u then 3 else 0) : jn u u' ∈ Gb := by
  cases q : p u with
  | false => exact glue_even hu hu' q (h ▸ q) (by rw [hd,q]; rfl)
  | true =>
    have a := ga_mem GS.gA
    have b := ga_mem GS.gB
    have q' : p u' = true := h ▸ q
    have g := glue_even (mul_mem (inv_mem a) hu) (mul_mem (inv_mem b) hu')
      (by rw [p_mul,p_inv,A_ga.1,q]; rfl) (by rw [p_mul,p_inv,B_ga.1,q']; rfl)
      (by
        rw [df_mul (inv_mem a) hu,df_mul (inv_mem b) hu',q,q',df_inv a,df_inv b,A_ga.1,B_ga.1,
          df_A,df_B]
        rw [q] at hd
        simp only [ite_true] at hd ⊢
        linear_combination hd)
    have e : jn u u' = ga GS.x*jn ((ga GS.gA)⁻¹*u) ((ga GS.gB)⁻¹*u') := by
      have k := jn_sc ((ga GS.gA)⁻¹*u) ((ga GS.gB)⁻¹*u')
      have k' := jn_sc u u'
      refine ext_app (by rw [p_mul,x_ga.1,k.1,k'.1]; rfl) fun c => ?_
      rw [sc_mul,k.1,Bool.xor_false]
      cases c
      · rw [k'.2.1,k.2.1,x_ga.2.1,mul_inv_cancel_left]
      · rw [k'.2.2,k.2.2,x_ga.2.2,mul_inv_cancel_left]
    rw [e]; exact mul_mem (ga_mem _) g

end Kol.Ev
#print axioms Kol.Ev.glue
#print axioms Kol.Ev.S_two
