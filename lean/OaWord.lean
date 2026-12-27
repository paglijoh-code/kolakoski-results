import OaStatement
import OaCH

/-! relatives/odd-alphabet-complexity: the results for the published definitions. A word over
{a, b} is the image of a word of Booleans, `true` for b and `false` for a. -/
namespace OddSmoothWords
open Kol Kol.Oa List Filter Topology Asymptotics

variable {a b n : ℕ} {d s : ℝ}

/-! ## Words over {a, b} and words of Booleans -/

/-- The word over {a, b} of a word of Booleans. -/
def em (a b : ℕ) (w : List Bool) : List ℕ := w.map (vl a b)

lemma em_inj (hb : a < b) : Function.Injective (em a b) := (vl_inj hb).list_map

lemma em_length (w : List Bool) : (em a b w).length = w.length := length_map _

lemma vl_mem (q : Bool) : vl a b q = a ∨ vl a b q = b := by cases q <;> simp [vl]

lemma exists_em : ∀ {w : List ℕ}, (∀ x ∈ w, x = a ∨ x = b) → ∃ u, w = em a b u
  | [],_ => ⟨[],rfl⟩
  | x::w,h => by
    obtain ⟨u,rfl⟩ := exists_em fun y hy => h y (mem_cons_of_mem _ hy)
    rcases h x mem_cons_self with e | e
    · exact ⟨false::u,by simp [em,vl,e]⟩
    · exact ⟨true::u,by simp [em,vl,e]⟩

lemma runLengths_const {c : ℕ} (hn : 0 < n) : runLengths (replicate n c) = [n] := by
  unfold runLengths
  rw [splitBy_of_isChain (by simp; omega) (isChain_replicate_of_rel n (by simp))]
  simp

/-- A run in front of a word that begins with another letter. -/
lemma runLengths_cons {c : ℕ} {w : List ℕ} (hn : 0 < n) (h : ∀ d ∈ w.head?, c ≠ d) :
    runLengths (replicate n c ++ w) = n :: runLengths w := by
  have := runLengths_const (c := c) hn
  unfold runLengths at this ⊢
  rw [splitBy_append,map_append,this,singleton_append]
  intro d hd e he
  have : d = c := eq_of_mem_replicate (mem_of_getLast? hd)
  subst this
  exact beq_eq_false_iff_ne.mpr (h e he)

lemma runLengths_wr (hb : a < b) : ∀ (l : List ℕ) (q : Bool), (∀ r ∈ l, 1 ≤ r) →
    runLengths (em a b (wr q l)) = l
  | [],_,_ => rfl
  | r::l,q,h => by
    have hl : ∀ r ∈ l, 1 ≤ r := fun x hx => h x (mem_cons_of_mem _ hx)
    rw [wr,em,map_append,map_replicate,runLengths_cons (h r mem_cons_self) fun d hd e => ?_]
    · exact congrArg _ (runLengths_wr hb l (!q) hl)
    · subst e
      rw [head?_map,Option.mem_def,Option.map_eq_some_iff] at hd
      obtain ⟨y,hy,e⟩ := hd
      have := wr_head (!q) l hl
      rw [hy,vl_inj hb e,Bool.not_not] at this
      exact this rfl

lemma runLengths_em (hb : a < b) (w : List Bool) : runLengths (em a b w) = DB.rl w := by
  rcases w with _ | ⟨q,w⟩
  · rfl
  · conv_lhs => rw [← wr_rl (q::w) q rfl]
    exact runLengths_wr hb _ _ (rl_pos' _)

/-! ## Smooth words -/

lemma cut_em (p : ℕ) : OddSmoothWords.cut a b p = em a b (Kol.Oa.cut a p) := by
  unfold OddSmoothWords.cut Kol.Oa.cut
  split_ifs <;> rfl

lemma cutEnds_two (p q : ℕ) (l : List ℕ) : cutEnds a b (p :: (l ++ [q])) =
    OddSmoothWords.cut a b p ++ l ++ OddSmoothWords.cut a b q := by
  cases l with
  | nil => rfl
  | cons d l =>
    change OddSmoothWords.cut a b p ++ ((d :: l) ++ [q]).dropLast ++
      OddSmoothWords.cut a b (((d :: l) ++ [q]).getLast (by simp)) = _
    rw [dropLast_concat,getLast_concat]

lemma dv_derivative (hb : a < b) {w v : List Bool} (h : Dv a b w v) :
    IsDerivable a b (em a b w) ∧ derivative a b (em a b w) = em a b v := by
  have lt : ∀ x ∈ em a b w, x = a ∨ x = b := by
    intro x hx
    obtain ⟨q,-,rfl⟩ := mem_map.1 hx
    exact vl_mem q
  unfold IsDerivable derivative
  rw [runLengths_em hb]
  cases h with
  | nil => exact ⟨⟨lt,by simp [DB.rl],by simp [DB.rl]⟩,rfl⟩
  | one e hp =>
    rw [e]
    exact ⟨⟨lt,by simpa using hp,by simp⟩,cut_em _⟩
  | more e hp hr =>
    rename_i u p r
    rw [e]
    have in_ : ∀ x ∈ u.map (vl a b), x = a ∨ x = b := by
      intro x hx
      obtain ⟨q,-,rfl⟩ := mem_map.1 hx
      exact vl_mem q
    refine ⟨⟨lt,fun x hx => ?_,fun x hx => ?_⟩,?_⟩
    · rw [mem_cons,mem_append,mem_singleton] at hx
      rcases hx with rfl | hx | rfl
      · exact hp
      · rcases in_ x hx with rfl | rfl <;> omega
      · exact hr
    · rw [tail_cons,dropLast_concat] at hx
      exact in_ x hx
    · rw [cutEnds_two,cut_em,cut_em]; simp [em]

lemma exists_dv (hb : a < b) {w : List Bool} (h : IsDerivable a b (em a b w)) :
    ∃ v, Dv a b w v := by
  obtain ⟨-,h1,h2⟩ := h
  rw [runLengths_em hb] at h1 h2
  rcases e : DB.rl w with _ | ⟨p,t⟩
  · have : w = [] := by_contra fun k => DB.rl_ne_nil k e
    subst this
    exact ⟨[],.nil⟩
  · rw [e] at h1 h2
    rcases t.eq_nil_or_concat with rfl | ⟨m,r,rfl⟩
    · exact ⟨_,.one e (h1 p (by simp))⟩
    · rw [concat_eq_append] at e h1 h2
      rw [tail_cons,dropLast_concat] at h2
      obtain ⟨u,rfl⟩ := exists_em h2
      exact ⟨_,.more e (h1 p (by simp)) (h1 r (by simp))⟩

/-- The derivative of a nonempty word is shorter. -/
lemma dv_length (ha : 1 ≤ a) {w v : List Bool} (h : Dv a b w v) (hw : w ≠ []) :
    v.length < w.length := by
  have c (p : ℕ) (hp : 1 ≤ p) : (Kol.Oa.cut a p).length < p := by
    unfold Kol.Oa.cut; split_ifs <;> simp <;> omega
  have su : (DB.rl w).sum = w.length := by
    obtain ⟨q,-,hq,-⟩ := ends hw
    conv_rhs => rw [← wr_rl w q hq,length_wr]
  have p1 := rl_pos' w
  cases h with
  | nil => exact absurd rfl hw
  | one e hp =>
    rw [e] at su p1
    have := c _ (p1 _ mem_cons_self)
    simp at su; omega
  | more e hp hr =>
    rename_i u p r
    rw [e] at su p1
    have h1 := c p (p1 _ (by simp))
    have h2 := c r (p1 _ (by simp))
    have h3 : u.length ≤ (u.map (vl a b)).sum := by
      have := length_le_sum_of_one_le (u.map (vl a b)) fun x hx => p1 x (by simp [hx])
      rwa [length_map] at this
    simp only [sum_cons,sum_append,sum_nil] at su
    simp only [length_append]; omega

lemma isSmooth_em (ha : 1 ≤ a) (hb : a < b) (w : List Bool) :
    IsSmooth a b (em a b w) ↔ Sm a b w := by
  constructor
  · intro h
    induction w using (measure List.length).wf.induction with
    | _ w ih =>
    by_cases hw : w = []
    · exact hw ▸ .nil
    · obtain ⟨v,hv⟩ := exists_dv hb (h 0)
      refine .step hv (ih v (dv_length ha hv hw) fun n => ?_)
      have := h (n+1)
      rwa [Function.iterate_succ_apply,(dv_derivative hb hv).2] at this
  · intro h
    induction h with
    | nil =>
      intro n
      have : (derivative a b)^[n] (em a b []) = em a b [] := Function.iterate_fixed rfl n
      rw [this]; exact (dv_derivative hb .nil).1
    | step d _ ih =>
      intro n
      rcases n with _ | n
      · exact (dv_derivative hb d).1
      · rw [Function.iterate_succ_apply,(dv_derivative hb d).2]; exact ih n

lemma complexity_eq (ha : 1 ≤ a) (hb : a < b) (n : ℕ) : complexity a b n = pn a b n := by
  have : {w : List ℕ | w.length = n ∧ IsSmooth a b w} =
      em a b '' {w : List Bool | w.length = n ∧ Sm a b w} := by
    ext w
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨u,rfl⟩ := exists_em (h2 0).1
      exact ⟨u,⟨by rwa [em_length] at h1,(isSmooth_em ha hb u).1 h2⟩,rfl⟩
    · rintro ⟨u,⟨h1,h2⟩,rfl⟩
      exact ⟨by rwa [em_length],(isSmooth_em ha hb u).2 h2⟩
  rw [complexity,this,Set.ncard_image_of_injective _ (em_inj hb),pn]

/-! ## The tree -/

lemma spell_em (l : List ℕ) : ∀ q, spell a b (vl a b q) l = em a b (wr q l) := by
  induction l with
  | nil => intro q; rfl
  | cons r l ih =>
    intro q
    have : a+b-vl a b q = vl a b (!q) := by cases q <;> simp [vl]
    rw [spell,this,ih,wr,em,em,map_append,map_replicate]

lemma expand_em (q : Bool) (w : List Bool) :
    expand a b (vl a b q) (em a b w) = em a b (Oa.P a b q w) := by
  rw [expand,spell_em,Oa.P,Q,rr]
  simp only [em,map_reverse]

lemma level_em (k : ℕ) : level a b k = (Tk a b k).image (em a b) := by
  induction k with
  | zero => simp [level,Tk,bt,nd,em]
  | succ k ih =>
    have e (q : Bool) (u : List Bool) : expand a b (vl a b q) (em a b u) = em a b (Oa.P a b q u) :=
      expand_em q u
    have e1 := e true; have e2 := e false
    simp only [vl,ite_true,Bool.false_eq_true,ite_false] at e1 e2
    rw [level,ih]
    unfold Tk
    rw [bt,Finset.image_union,Finset.image_union,Finset.union_comm]
    simp only [Finset.image_image]
    congr 1 <;> refine Finset.image_congr fun s _ => ?_ <;> simp [e1,e2,nd]

lemma tree_em : tree a b = em a b '' Tr a b := by
  ext w
  simp only [tree,level_em,Tk,Set.mem_ofPred_eq,Finset.mem_image,Tr,Set.mem_image,Set.mem_range]
  constructor
  · rintro ⟨k,u,⟨s,-,rfl⟩,rfl⟩; exact ⟨_,⟨s,rfl⟩,rfl⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩; exact ⟨s.length,_,⟨s,(mem_bt _ _).2 rfl,rfl⟩,rfl⟩

lemma treeSum_eq (hb : a < b) (n : ℕ) : treeSum a b n = PI a b n := by
  rw [treeSum,tree_em,finsum_mem_image (em_inj hb).injOn,PI]
  simp only [em_length]

lemma powerSum_eq (hb : a < b) (s : ℝ) (k : ℕ) : powerSum a b s k = SS a b s k := by
  rw [powerSum,level_em,Finset.sum_image (em_inj hb).injOn,SS]
  simp only [em_length]

lemma phi_eq (hb : a < b) (s : ℝ) : phi a b s = Ph a b s := by
  unfold phi Ph
  simp only [powerSum_eq hb]

lemma card_level (ha : 1 ≤ a) (hb : a < b) (k : ℕ) : (level a b k).card = 2 ^ k := by
  rw [level_em,Finset.card_image_of_injective _ (em_inj hb),Tk,
    Finset.card_image_of_injective _ (nd_inj ha hb),card_bt]

/-! ## The theorems -/

lemma odds (ha : Odd a) (hb : Odd b) (hab : a < b) : Odds a b := ⟨ha,hb,hab⟩

lemma complexity_bounds (ha : 1 ≤ a) (hb : a < b) (n : ℕ) :
    {w ∈ tree a b | w.length < n}.Finite ∧ 1 + n + treeSum a b n ≤ complexity a b n ∧
      complexity a b n ≤ 1 + n + 3 * treeSum a b n := by
  rw [complexity_eq ha hb,treeSum_eq hb]
  refine ⟨?_,ch ha hb n⟩
  refine (((Finset.range n).biUnion (level a b)).finite_toSet).subset ?_
  rintro w ⟨h1,h2⟩
  rw [tree_em] at h1
  obtain ⟨_,⟨s,rfl⟩,rfl⟩ := h1
  have := ln_ge ha hb s
  rw [em_length] at h2
  unfold ln at this
  rw [Finset.mem_coe,Finset.mem_biUnion]
  refine ⟨s.length,Finset.mem_range.2 (by omega),?_⟩
  rw [level_em]
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ((mem_bt _ _).2 rfl))

lemma tendsto_phi (ha : Odd a) (hb : Odd b) (hab : a < b) (hs : 0 ≤ s) :
    Tendsto (fun k : ℕ => 1 / (k : ℝ) * Real.log (powerSum a b s k)) atTop (𝓝 (phi a b s)) := by
  rw [phi_eq hab]
  refine ((odds ha hb hab).pressure.1 s hs).congr fun k => ?_
  rw [powerSum_eq hab,one_div_mul_eq_div]

lemma phi_properties (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ContinuousOn (phi a b) (Set.Ici 0) ∧ StrictAntiOn (phi a b) (Set.Ici 0) ∧
      phi a b 0 = Real.log 2 ∧ Tendsto (phi a b) atTop atBot := by
  have : phi a b = Ph a b := funext (phi_eq hab)
  rw [this]
  have := (odds ha hb hab).pressure
  exact ⟨this.2.1,this.2.2.1,this.2.2.2.1,this.2.2.2.2.1⟩

lemma existsUnique_zero (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ∃! d : ℝ, 0 < d ∧ phi a b d = 0 := by
  have : phi a b = Ph a b := funext (phi_eq hab)
  rw [this]
  exact (odds ha hb hab).pressure.2.2.2.2.2

lemma exact_order (ha : Odd a) (hb : Odd b) (hab : a < b) (hd : 0 < d) (h : phi a b d = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (1 + d) ≤ complexity a b n ∧ (complexity a b n : ℝ) ≤ C * (n : ℝ) ^ (1 + d) := by
  have o := odds ha hb hab
  rw [phi_eq hab] at h
  simp only [complexity_eq o.one hab]
  exact theorem_three o hd h

lemma log_mean (h : Odds a b) : 0 < Real.log (((a : ℝ) + b) / 2) := Real.log_pos (by
  have := h.m2; unfold mm at this; linarith)

lemma rho_eq (h : Odds a b) : rho a b = 1 + DD a b := by
  have l := log_mean h
  have p : (0 : ℝ) < (a : ℝ) + b := by
    have : (0 : ℝ) < a := by exact_mod_cast h.one
    positivity
  have e : Real.log ((a : ℝ) + b) = Real.log (((a : ℝ) + b) / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  unfold rho DD mm
  rw [e]; field_simp

lemma rho_lt (ha : Odd a) (hb : Odd b) (hab : a < b) (hd : 0 < d) (h : phi a b d = 0) :
    rho a b < 1 + d := by
  have o := odds ha hb hab
  rw [phi_eq hab] at h
  rw [rho_eq o]
  linarith [o.d_gt hd h]

lemma not_isTheta (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ¬ (fun n : ℕ => (complexity a b n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ rho a b := by
  have o := odds ha hb hab
  rw [rho_eq o]
  simp only [complexity_eq o.one hab]
  exact fun h => theorem_one_not_O o h.1

lemma theta_eq : theta a b = th a b (k0 a b) := by
  unfold theta th kappa k0 mean mm; ring

lemma lowerExponent_eq : lowerExponent a b = tt a b (k0 a b) := by
  rw [lowerExponent,theta_eq,tt]

lemma lowerExponent_gt (ha : Odd a) (hb : Odd b) (hab : a < b) :
    Real.log 2 / Real.log (mean a b) < lowerExponent a b := by
  rw [lowerExponent_eq]; exact (theorem_one (odds ha hb hab)).1

lemma lower_bound (ha : Odd a) (hb : Odd b) (hab : a < b) (hn : 1 ≤ n) :
    lowerConstant a b * (n : ℝ) ^ (1 + lowerExponent a b) ≤ complexity a b n := by
  have o := odds ha hb hab
  have := (theorem_one o).2 n hn
  rw [complexity_eq o.one hab,lowerConstant,lowerExponent_eq,mul_assoc 8]
  exact this

lemma tendsto_ratio (ha : Odd a) (hb : Odd b) (hab : a < b) :
    Tendsto (fun n : ℕ => (complexity a b n : ℝ) / (n : ℝ) ^ rho a b) atTop atTop := by
  have o := odds ha hb hab
  rw [rho_eq o]
  simp only [complexity_eq o.one hab]
  exact theorem_one_ratio o

lemma rho_one_three : rho 1 3 = 2 := by
  unfold rho
  rw [show ((1 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) = 2 ^ 2 by norm_num,Real.log_pow,
    show (2 : ℝ) ^ 2 / 2 = 2 by norm_num]
  have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  push_cast; field_simp

lemma lower_bound_one_three (hn : 1 ≤ n) : (n : ℝ) ^ (2.0025 : ℝ) / 130 ≤ complexity 1 3 n := by
  rw [complexity_eq le_rfl (by norm_num)]; exact theorem_one_three hn

end OddSmoothWords
#print axioms OddSmoothWords.complexity_bounds
#print axioms OddSmoothWords.lower_bound_one_three
#print axioms OddSmoothWords.lower_bound
#print axioms OddSmoothWords.exact_order
