import EvFree

/-!
# structure/even-spreading, §8.4: fixed nodes, and the map K

Elements fixed by the reversal R. Those with first bit 0 are made from one free section and its image
under R; those with first bit 1 and an odd length continue along one path for ever.
-/

namespace Kol.Ev
open Fx

/-- The length of a section is again a natural number that is at least 2. -/
lemma sec_two {e : Au} (h : PL e) {s : ℕ} (hs : X e = s) (h2 : 2 ≤ s) (c : Bool) :
    ∃ z : ℕ, 2 ≤ z ∧ X (sc c e) = z := by
  obtain ⟨s',a,k1,k2,k3,k4⟩ := h.2 []
  have k1 : X e = s' := k1
  obtain rfl : s = s' := by exact_mod_cast hs.symm.trans k1
  obtain ⟨z,z1,z2⟩ := child h hs k2 c
  rw [abs_le] at k4
  exact ⟨z,by split_ifs at z2 <;> omega,z1⟩

/-- Two sections changed below depth n give an element changed below depth n + 1. -/
lemma Same.join {n : ℕ} {e u u' : Au} (he : e ∈ Gb) (hu : u ∈ Gb) (hu' : u' ∈ Gb)
    (a : Same n u (sc false e)) (b : Same n u' (sc true e)) :
    jp (p e) u u' ∈ Gb ∧ Same (n+1) (jp (p e) u u') e := by
  have m : jp (p e) u u' ∈ Gb := by
    refine jp_mem hu hu' (by rw [a.1,b.1,p_sc he,p_sc he]) ?_
    rw [a.2.1,b.2.1,a.1,p_sc he]; exact S_two he
  have x : X u = X (sc false e) := a.2.2 [] (Nat.zero_le _)
  have x' : X u' = X (sc true e) := b.2.2 [] (Nat.zero_le _)
  refine ⟨m,jp_p _ _ _,?_,fun v hv => ?_⟩
  · rw [jp_df,x,x']; rfl
  · cases v with
    | nil => exact jp_X m (by rw [x,x']; exact S_one he)
    | cons c v =>
      have hw : v.length ≤ n := by simpa using hv
      show ln v (sc c (jp _ _ _)) = ln v (sc c e)
      rw [jp_sc]; cases c
      · exact a.2.2 v hw
      · exact b.2.2 v hw

lemma Good.mx {N M : ℕ} {C D : ℝ} {u u' : Au} (a : Good N C u) (b : Good M D u') :
    Good (max N M) (max C D) u ∧ Good (max N M) (max C D) u' :=
  ⟨a.mono (le_max_left _ _) (le_max_left _ _),b.mono (le_max_right _ _) (le_max_right _ _)⟩

lemma Good.join {N M : ℕ} {C D : ℝ} {g u u' : Au} (hg : g ∈ Gb) (l : Loc g) (a : Good N C u)
    (b : Good M D u') (h : sc false g = u) (h' : sc true g = u') : ∃ N C, Good N C g := by
  obtain ⟨a,b⟩ := a.mx b
  refine ⟨_,_,Good.of_sec (N := max N M) (C := max C D) hg (fun c => ?_) l⟩
  cases c
  · rw [h]; exact a
  · rw [h']; exact b

lemma Same.loc {n : ℕ} {e' e : Au} (h : Same n e' e) (l : Loc e) : Loc e' := by
  obtain ⟨s,a,k1,k2,k3⟩ := l
  exact ⟨s,a,(h.2.2 [] (Nat.zero_le _)).trans k1,h.2.1.trans k2,k3⟩

/-- **Free nodes to any depth.** -/
theorem free_top (n : ℕ) : ∀ {e : Au}, PL e → ∀ {s : ℕ}, X e = s → 2 ≤ s →
    ∃ e' N C, Good N C e' ∧ Same n e' e := by
  induction n with
  | zero =>
    intro e h s hs h2
    obtain ⟨s',a,k1,k2,k3,k4⟩ := h.2 []
    have k1 : X e = s' := k1
    have k2 : df e = a := k2
    obtain rfl : s = s' := by exact_mod_cast hs.symm.trans k1
    obtain ⟨z,-,z2⟩ := child h hs k2 true
    rw [ite_eq_left rfl] at z2
    obtain ⟨g,g1,g2,g3,g4⟩ := Occ_free h2 k4 (by omega) (p e)
    refine ⟨g,_,_,g1,g2,g4.trans k2.symm,fun v hv => ?_⟩
    obtain rfl : v = [] := List.length_eq_zero_iff.1 (by omega)
    exact g3.trans hs.symm
  | succ n ih =>
    intro e h s hs h2
    obtain ⟨z,z2,z1⟩ := sec_two h hs h2 false
    obtain ⟨w,w2,w1⟩ := sec_two h hs h2 true
    obtain ⟨u,N,C,gu,su⟩ := ih (h.sc false) z1 z2
    obtain ⟨u',M,D,gu',su'⟩ := ih (h.sc true) w1 w2
    obtain ⟨m,sm⟩ := Same.join h.1 gu.mem gu'.mem su su'
    obtain ⟨N',C',g⟩ := Good.join m (sm.loc (h.2 [])) gu gu' (jp_sc _ _ _ _) (jp_sc _ _ _ _)
    exact ⟨_,N',C',g,sm⟩

lemma Same.rev {n : ℕ} : ∀ {e' e : Au}, e' ∈ Gb → e ∈ Gb → Same n e' e → Same n (rv e') (rv e) := by
  have key : ∀ n, ∀ {e' e : Au}, e' ∈ Gb → e ∈ Gb → p e' = p e →
      (∀ v : List Bool, v.length ≤ n → ln v e' = ln v e) →
      ∀ v : List Bool, v.length ≤ n → ln v (rv e') = ln v (rv e) := by
    intro n
    induction n with
    | zero =>
      intro e' e he' he _ h v hv
      obtain rfl : v = [] := List.length_eq_zero_iff.1 (by omega)
      show X (rv _) = X (rv _)
      rw [(rv_Gb he').2,(rv_Gb he).2]; exact h [] le_rfl
    | succ n ih =>
      intro e' e he' he q h v hv
      cases v with
      | nil =>
        show X (rv _) = X (rv _)
        rw [(rv_Gb he').2,(rv_Gb he).2]; exact h [] (Nat.zero_le _)
      | cons c v =>
        show ln v (sc c _) = ln v (sc c _)
        rw [rv_sc,rv_sc,q]
        refine ih (sc_mem he' _) (sc_mem he _) ?_ (fun v hv => h (_::v) (by simpa using hv)) v
          (by simpa using hv)
        rw [p_sc he',p_sc he]; exact congrArg od (h [] (Nat.zero_le _))
  intro e' e he' he h
  exact ⟨by rw [rv_p,rv_p,h.1],by rw [rv_df he',rv_df he,h.1,h.2.1],key n he' he h.1 h.2.2⟩

lemma Same.mono {n m : ℕ} {e' e : Au} (h : Same n e' e) (k : m ≤ n) : Same m e' e :=
  ⟨h.1,h.2.1,fun v hv => h.2.2 v (hv.trans k)⟩

/-- **Fixed nodes with p = 0**: one free section, and its image under R. -/
theorem fix_top_zero (n : ℕ) {e : Au} (h : PL e) (hr : rv e = e) (hp : p e = false) {s : ℕ} (hs : X e = s)
    (h2 : 2 ≤ s) : ∃ e' N C, Good N C e' ∧ rv e' = e' ∧ Same n e' e := by
  obtain ⟨z,z2,z1⟩ := sec_two h hs h2 false
  obtain ⟨u,N,C,gu,su⟩ := free_top n (h.sc false) z1 z2
  have t := (fix_sec hr).2 hp
  have su' : Same n (rv u) (sc true e) := by rw [t]; exact su.rev gu.mem (sc_mem h.1 _)
  obtain ⟨m,sm⟩ := Same.join h.1 gu.mem gu.rv.mem su su'
  obtain ⟨N',C',g⟩ := Good.join m (sm.loc (h.2 [])) gu gu.rv (jp_sc _ _ _ _) (jp_sc _ _ _ _)
  exact ⟨_,N',C',g,by rw [hp]; exact fix_zero u,sm.mono (by omega)⟩

/-- An even length with p = 0, fixed by R. -/
lemma fix_zero_at {w : ℕ} (h : 2 ∣ w) (h2 : 2 ≤ w) :
    ∃ g, Good 0 516 g ∧ rv g = g ∧ p g = false ∧ X g = w ∧ df g = (0:ℤ) := by
  obtain ⟨G,hG⟩ := rules_good
  obtain ⟨g1,g2,g3,g4⟩ := hG (.M w false) ⟨h,h2⟩ false
  have q : p (G (.M w false) false) = od (w:Z2) := by rw [g2,od_nat]; simp [h]
  have r := rv_Gb g1.mem
  have d := rv_df g1.mem
  rw [g2,g4] at d
  simp only [Bool.false_eq_true,ite_false] at d
  obtain ⟨m,x,y⟩ := glue_data (b := false) (s := w) (a := 0) g1.mem r.1 g3 (r.2.trans g3) g4
    (d' := -dd (.M w false)) (by rw [d]; push_cast; rfl) q ((rv_p _).trans q) (by simp only [le]; omega)
    (by simp) (by simp [h])
  refine ⟨_,?_,fix_zero _,jp_p _ _ _,x,y⟩
  have := Good.of_sec' (C := 258) m (fun c => by
    rw [jp_sc]; cases c
    · exact g1
    · exact g1.rv) ⟨w,0,x,y,h2,by positivity,by simp⟩
  exact this.mono le_rfl (by norm_num)

/-- The difference at a fixed node with p = 1 and an even length. -/
def ae (z : ℕ) : ℤ := if 4 ∣ z then 0 else 2

/-- An even length with p = 1, fixed by R. -/
lemma fix_even_at {z : ℕ} (h : 2 ∣ z) (h2 : 4 ≤ z) :
    ∃ g, Good 0 1032 g ∧ rv g = g ∧ p g = true ∧ X g = z ∧ df g = (ae z:ℤ) := by
  obtain ⟨x,y,hx,hy,ex,ey,s1,s2⟩ : ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 2 ∣ x ∧ 2 ∣ y ∧ x+y = 3*z ∧ (y:ℤ)-x = ae z := by
    unfold ae
    by_cases c : 4 ∣ z
    · exact ⟨3*z/2,3*z/2,by omega,by omega,by omega,by omega,by omega,by simp [c]⟩
    · exact ⟨(3*z-2)/2,(3*z+2)/2,by omega,by omega,by omega,by omega,by omega,by
        rw [ite_eq_right c]; omega⟩
  obtain ⟨u,u1,u2,u3,u4,u5⟩ := fix_zero_at ex hx
  obtain ⟨w,w1,w2,w3,w4,w5⟩ := fix_zero_at ey hy
  have o : od (z:Z2) = false := by rw [od_nat]; simp [h]
  obtain ⟨m,mx,my⟩ := glue_data (b := true) u1.mem w1.mem u4 w4 u5 w5 (u3.trans o.symm) (w3.trans o.symm)
    s1 s2 (by simp [h])
  refine ⟨_,?_,fix_one u2 w2,jp_p _ _ _,mx,my⟩
  have := Good.of_sec' (C := 516) m (fun c => by
    rw [jp_sc]; cases c
    · exact u1
    · exact w1) ⟨z,ae z,mx,my,by omega,by unfold ae; split_ifs <;> norm_num; omega,by
      unfold ae; split_ifs <;> norm_num; omega⟩
  exact this.mono le_rfl (by norm_num)

/-- A side section: in the closed group, with first bit 1, fixed by R. -/
def Sd (g : Au) : Prop := g ∈ Gb ∧ p g = true ∧ rv g = g

/-- **Paths of fixed nodes with odd lengths.** At each state one goes to a new state or leaves to a given
fixed element. -/
theorem chain {S : Type*} (stp : Bool → S → S ⊕ Au) (l : S → Z2) (d : S → Z2) (V : S → Prop)
    (hV : ∀ s, V s → ∀ c, Sum.elim V Sd (stp c s)) (ho : ∀ s, V s → od (l s) = true)
    (h1 : ∀ s, V s → Sum.elim l X (stp false s)+Sum.elim l X (stp true s) = 3*l s)
    (h2 : ∀ s, V s → Sum.elim l X (stp true s)-Sum.elim l X (stp false s) = d s)
    (h3 : ∀ s, V s → Sum.elim d df (stp false s)+Sum.elim d df (stp true s) = 3) :
    ∃ F : S → Au, ∀ s, V s → F s ∈ Gb ∧ p (F s) = true ∧ X (F s) = l s ∧ df (F s) = d s ∧
      rv (F s) = F s ∧ ∀ c, sc c (F s) = Sum.elim F id (stp c s) := by
  let nx : Bool → S ⊕ Au → S ⊕ Au := fun c => Sum.elim (stp c) (fun g => Sum.inr (sc c g))
  have dif : ∀ q : S ⊕ Au, Sum.elim V (· ∈ Gb) q →
      Sum.elim l X (nx true q)-Sum.elim l X (nx false q) = Sum.elim d df q := fun q h => by
    cases q with
    | inl s => exact h2 s h
    | inr g => rfl
  have vn : ∀ q : S ⊕ Au, Sum.elim V (· ∈ Gb) q → ∀ c, Sum.elim V (· ∈ Gb) (nx c q) := fun q h c => by
    cases q with
    | inl s =>
      have := hV s h c
      show Sum.elim V (· ∈ Gb) (stp c s)
      revert this
      cases stp c s with
      | inl t => exact fun h => h
      | inr g => exact fun h => h.1
    | inr g => exact sc_mem (show g ∈ Gb from h) c
  obtain ⟨G,hG⟩ := machine nx (Sum.elim l X) (Sum.elim V (· ∈ Gb)) vn
    (fun q h => by
      cases q with
      | inl s => exact h1 s h
      | inr g => exact S_one (show g ∈ Gb from h))
    (fun q h => by
      rw [dif _ (vn q h _),dif _ (vn q h _)]
      cases q with
      | inl s => rw [show od (Sum.elim l X (Sum.inl s : S ⊕ Au)) = true from ho s h]; exact h3 s h
      | inr g => exact S_two (show g ∈ Gb from h))
  have side : ∀ v : List Bool, ∀ g ∈ Gb, ∀ b, ln v (G (.inr g) b) = ln v g := fun v => by
    induction v with
    | nil => exact fun g hg b => (hG (.inr g) hg b).2.2.1
    | cons c v ih =>
      intro g hg b
      show ln v (sc c _) = ln v (sc c g)
      rw [(hG (.inr g) hg b).2.2.2 c]; exact ih _ (sc_mem hg c) _
  have sec : ∀ s, V s → ∀ c, sc c (G (.inl s) true) = Sum.elim (fun s => G (.inl s) true) id (stp c s) := by
    intro s h c
    have a := (hG (.inl s) h true).2.2.2 c
    rw [show od (Sum.elim l X (Sum.inl s : S ⊕ Au)) = true from ho s h] at a
    rw [a]
    show G (stp c s) true = _
    have v := hV s h c
    revert v
    cases stp c s with
    | inl t => exact fun _ => rfl
    | inr g =>
      intro v
      obtain ⟨m,q,-⟩ := hG (.inr g) v.1 true
      exact uniq m v.1 (q.trans v.2.1.symm) fun w => side w g v.1 true
  refine ⟨fun s => G (.inl s) true,fun s h => ?_⟩
  obtain ⟨a1,a2,a3,-⟩ := hG (.inl s) h true
  refine ⟨a1,a2,a3,?_,?_,sec s h⟩
  · have x : ∀ c, X (sc c (G (.inl s) true)) = Sum.elim l X (stp c s) := fun c => by
      rw [sec s h c]
      have v := hV s h c
      revert v
      cases stp c s with
      | inl t => exact fun v => (hG (.inl t) v true).2.2.1
      | inr g => exact fun _ => rfl
    unfold df; rw [x,x]; exact h2 s h
  · have key : ∀ n, ∀ s, V s → Near n (rv (G (.inl s) true)) (G (.inl s) true) := by
      intro n
      induction n with
      | zero => exact fun s _ _ k hk => absurd hk (by omega)
      | succ n ih =>
        intro s h
        refine Near.of_sec (rv_p _) fun c => ?_
        rw [rv_sc,(hG (.inl s) h true).2.1,show (!(c ^^ true)) = c by cases c <;> rfl,sec s h c]
        have v := hV s h c
        revert v
        cases stp c s with
        | inl t => exact fun v => ih t v
        | inr g => intro v; show Near n (rv g) g; rw [v.2.2]; exact Near.rf
    exact Subtype.ext (Equiv.ext fun u => DZ.Ray.eq_of_agr fun n => key n s h u)

/-- The share of odd lengths along such a path. -/
lemma chain_dec {S : Type*} {F : S → Au} {V : S → Prop} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ s, V s → ∃ c t, V t ∧ sc c (F s) = F t ∧ ∀ n, sh n (sc (!c) (F s)) ≤ C*rh^n) (n : ℕ) :
    ∀ s, V s → sh n (F s) ≤ 2*C*rh^n := by
  induction n with
  | zero => intro s _; refine (sh_le _ _).trans ?_; rw [pow_zero]; linarith
  | succ n ih =>
    intro s hs
    obtain ⟨c,t,vt,e,k⟩ := h s hs
    have a := ih t vt
    have b := k n
    have q : 0 < C*rh^n := mul_pos (by linarith) (pow_pos rh_pos n)
    have r : rh^(n+1) = 99/100*rh^n := by rw [pow_succ,rh]; ring
    rw [← e] at a
    have : sh (n+1) (F s) = (sh n (sc c (F s))+sh n (sc (!c) (F s)))/2 := by
      rw [sh_succ]; cases c
      · rfl
      · exact congrArg (·/2) (add_comm _ _)
    rw [this,r]; linarith

end Kol.Ev
#print axioms Kol.Ev.free_top
#print axioms Kol.Ev.fix_top_zero
#print axioms Kol.Ev.fix_even_at
#print axioms Kol.Ev.chain
#print axioms Kol.Ev.chain_dec
