import OaExp
import OaMul

/-!
# density/passage-complete, §§1, 3: smooth words over {a,b}, Lemma 1

Public note `results/density/passage-complete/NOTE.md`. A letter is a `Bool`: `true` is b and
`false` is a. `Oa.Dv a b w v`: v is the derivative of w; `Oa.Sm a b w`: w is smooth; `Oa.ex a b c x`
is E_c(x); `Oa.sc w` is D(w).

* `sm_infix`, `dv_lt`: **Lemma 1(a)**. `sm_ex`, `sm_Ex`: **Lemma 1(b)**.
* `lemma_one_c`: **Lemma 1(c)**, in the stronger form that the bottom row of the tower is a factor
  of w that misses at most C letters at each end.
* `deep`: a factor of length ≤ k of a row with k levels above it is smooth, whatever the input is.
-/

namespace Kol.Pas
open List Kol.Oa

variable {a b : ℕ}

lemma sum_rl (w : List Bool) : (DB.rl w).sum = w.length := by
  cases w with
  | nil => rfl
  | cons x w =>
    have := congrArg List.length (wr_rl (x::w) x rfl)
    rwa [length_wr] at this

lemma vl_le (hb : a < b) (x : Bool) : vl a b x ≤ b := by cases x <;> simp [vl]; omega

lemma cut_le (hb : a < b) (x : Bool) : cut a (vl a b x) <:+ [x] := by
  cases x
  · simp [cut,vl]
  · rw [vl,ite_eq_left rfl,cut,ite_eq_right (by omega)]

lemma cut_mono {p q : ℕ} (h : p ≤ q) : cut a p <:+ cut a q := by
  unfold cut
  split_ifs with h1 h2
  · exact suffix_refl _
  · exact nil_suffix
  · omega
  · exact suffix_refl _

/-- One letter less at the left. -/
lemma dv_tail (hb : a < b) {c : Bool} {w v : List Bool} (h : Dv a b (c::w) v) :
    ∃ v', Dv a b w v' ∧ v' <:+ v := by
  rcases w with _ | ⟨x,w⟩
  · exact ⟨[],.nil,nil_suffix⟩
  obtain ⟨n,t,e,-⟩ := DB.rl_head x w
  have L := rl_left (w := x::w) rfl e
  by_cases hc : c = x
  · subst hc
    cases h with
    | @one _ p h1 h2 =>
      rw [L.1] at h1
      obtain ⟨rfl,rfl⟩ := cons.inj h1
      exact ⟨_,.one e (by omega),cut_mono (by omega)⟩
    | @more _ u p r h1 h2 h3 =>
      rw [L.1] at h1
      obtain ⟨rfl,rfl⟩ := cons.inj h1
      refine ⟨_,.more e (by omega) h3,?_⟩
      obtain ⟨s,hs⟩ := cut_mono (a := a) (Nat.le_succ n)
      exact ⟨s,by rw [← hs]; simp⟩
  · obtain rfl : c = !x := by cases c <;> cases x <;> simp_all
    cases h with
    | @one _ p h1 h2 => rw [L.2] at h1; simp at h1
    | @more _ u p r h1 h2 h3 =>
      rw [L.2,← e] at h1
      obtain ⟨rfl,h4⟩ := cons.inj h1
      rcases u with _ | ⟨y,u⟩
      · exact ⟨_,.one (p := r) (by simpa using h4) h3,suffix_append _ _⟩
      · refine ⟨_,.more (p := vl a b y) (u := u) (r := r) (by simpa using h4) (vl_le hb y) h3,?_⟩
        obtain ⟨s,hs⟩ := cut_le (a := a) hb y
        refine ⟨cut a 1++s,?_⟩
        have : y::u = [y]++u := rfl
        rw [this,← hs]; simp

lemma dv_suffix (hb : a < b) (p : List Bool) : ∀ {w v : List Bool}, Dv a b (p++w) v →
    ∃ v', Dv a b w v' ∧ v' <:+ v := by
  induction p with
  | nil => exact fun h => ⟨_,h,suffix_refl _⟩
  | cons c p ih =>
    intro w v h
    obtain ⟨v1,h1,h2⟩ := dv_tail hb h
    obtain ⟨v2,h3,h4⟩ := ih h1
    exact ⟨v2,h3,h4.trans h2⟩

lemma cut_rev (p : ℕ) : (cut a p).reverse = cut a p := by unfold cut; split_ifs <;> rfl

lemma dv_rev {w v : List Bool} (h : Dv a b w v) : Dv a b w.reverse v.reverse := by
  cases h with
  | nil => exact .nil
  | one h1 h2 => rw [cut_rev]; exact .one (by rw [DB.rl_reverse,h1]; rfl) h2
  | @more _ u p r h1 h2 h3 =>
    have := Dv.more (a := a) (b := b) (w := w.reverse) (u := u.reverse) (p := r) (r := p)
      (by rw [DB.rl_reverse,h1]; simp) h3 h2
    simpa [cut_rev] using this

/-- The derivative of a factor is a factor of the derivative. -/
lemma dv_infix (hb : a < b) {u w v : List Bool} (h : Dv a b w v) (i : u <:+: w) :
    ∃ v', Dv a b u v' ∧ v' <:+: v := by
  obtain ⟨p,s,rfl⟩ := i
  rw [append_assoc] at h
  obtain ⟨v1,h1,h2⟩ := dv_suffix hb p h
  have h3 := dv_rev h1
  rw [reverse_append] at h3
  obtain ⟨v2,h4,h5⟩ := dv_suffix hb s.reverse h3
  have h6 := dv_rev h4
  rw [reverse_reverse] at h6
  refine ⟨_,h6,IsInfix.trans ?_ h2.isInfix⟩
  have := reverse_prefix.2 h5
  rw [reverse_reverse] at this
  exact this.isInfix

/-- **Lemma 1(a)**: factors of smooth words are smooth. -/
theorem sm_infix (hb : a < b) {w : List Bool} (h : Sm a b w) : ∀ {u}, u <:+: w → Sm a b u := by
  induction h with
  | nil => intro u i; rw [infix_nil.1 i]; exact .nil
  | step d _ ih =>
    intro u i
    obtain ⟨v,h1,h2⟩ := dv_infix hb d i
    exact .step h1 (ih h2)

lemma cut_len (ha : 1 ≤ a) {p : ℕ} (hp : 1 ≤ p) : (cut a p).length < p := by
  unfold cut; split_ifs
  · exact hp
  · simp; omega

lemma len_su (ha : 1 ≤ a) (hb : a < b) (u : List Bool) : u.length ≤ su a b u := by
  have := (su_le hb u).1; nlinarith

/-- **Lemma 1(a)**: the derivative is shorter. -/
theorem dv_lt (ha : 1 ≤ a) (hb : a < b) {w v : List Bool} (h : Dv a b w v) (hw : w ≠ []) :
    v.length < w.length := by
  have s := sum_rl w
  have pos := rl_pos' w
  cases h with
  | nil => exact absurd rfl hw
  | @one _ p h1 h2 =>
    rw [h1] at s pos
    have := cut_len ha (pos p (by simp))
    simp at s; omega
  | @more _ u p r h1 h2 h3 =>
    rw [h1] at s pos
    have p1 := cut_len ha (pos p (by simp))
    have p2 := cut_len ha (pos r (by simp))
    have := len_su ha hb u
    simp only [sum_cons,sum_append,sum_nil] at s
    simp only [length_append]
    unfold su at this
    omega

/-- The derivative of an expansion. -/
lemma dv_ex (ha : 1 ≤ a) (hb : a < b) (q : Bool) (x : List Bool) :
    ∃ v, Dv a b (ex a b q x) v ∧ v <:+: x := by
  have e : DB.rl (ex a b q x) = x.map (vl a b) := rl_wr q _ (by
    intro r hr
    obtain ⟨y,-,rfl⟩ := mem_map.1 hr
    exact vl_pos ha hb y)
  rcases x with _ | ⟨y,x⟩
  · exact ⟨[],.nil,nil_infix⟩
  rcases eq_nil_or_concat x with rfl | ⟨u,z,rfl⟩
  · exact ⟨_,.one e (vl_le hb y),(cut_le hb y).isInfix⟩
  · rw [concat_eq_append] at e ⊢
    refine ⟨_,.more (u := u) (r := vl a b z) (by rw [e]; simp) (vl_le hb y) (vl_le hb z),?_⟩
    obtain ⟨s,hs⟩ := cut_le (a := a) hb y
    obtain ⟨t,ht⟩ := reverse_prefix.2 (cut_le (a := a) hb z)
    rw [cut_rev] at ht
    refine ⟨s,t,?_⟩
    have : y::(u++[z]) = [y]++(u++[z]) := rfl
    have hz : [z].reverse = [z] := rfl
    rw [hz] at ht
    rw [this,← hs,← ht]; simp

/-- **Lemma 1(b)**. -/
theorem sm_ex (ha : 1 ≤ a) (hb : a < b) (q : Bool) {x : List Bool} (h : Sm a b x) :
    Sm a b (ex a b q x) := by
  obtain ⟨v,h1,h2⟩ := dv_ex ha hb q x
  exact .step h1 (sm_infix hb h h2)

/-- **Lemma 1(b)** for a tower with the initial letters s, top level first. -/
theorem sm_Ex (ha : 1 ≤ a) (hb : a < b) (s : List Bool) : ∀ {x : List Bool}, Sm a b x →
    Sm a b (Ex a b x s) := by
  induction s with
  | nil => exact fun h => h
  | cons q s ih => exact fun h => ih (sm_ex ha hb q h)

/-- A short factor of the bottom row of a tower with k levels is smooth, for every input. -/
theorem deep (ha : 1 ≤ a) (hb : a < b) (s : List Bool) : ∀ {x u : List Bool},
    u <:+: Ex a b x s → u.length ≤ s.length → Sm a b u := by
  induction s using reverseRecOn with
  | nil => intro x u _ h; rw [length_eq_zero_iff.1 (Nat.le_zero.1 h)]; exact .nil
  | append_singleton s q ih =>
    intro x u i h
    have e : Ex a b x (s++[q]) = ex a b q (Ex a b x s) := by
      clear ih i h
      induction s generalizing x with
      | nil => rfl
      | cons c s ih => exact ih
    rw [e] at i
    obtain ⟨v,h1,h2⟩ := dv_ex ha hb q (Ex a b x s)
    obtain ⟨v',h3,h4⟩ := dv_infix hb h1 i
    refine .step h3 (ih (h4.trans h2) ?_)
    rcases eq_or_ne u [] with rfl | hu
    · cases h3 with
      | nil => simp
      | one h _ => simp [DB.rl] at h
      | more h _ _ => simp [DB.rl] at h
    · have := dv_lt ha hb h3 hu
      rw [length_append,length_singleton] at h; omega

/-- One level: a smooth word is an expansion of a smooth word, but for its two end runs. -/
lemma peel_one {w : List Bool} (hb : a < b) (h : Sm a b w) : ∃ q x p s, Sm a b x ∧
    w = p++(ex a b q x++s) ∧ p.length ≤ b ∧ s.length ≤ b := by
  cases h with
  | nil => exact ⟨true,[],[],[],.nil,rfl,by simp,by simp⟩
  | step d hv =>
    cases d with
    | nil => exact ⟨true,[],[],[],.nil,rfl,by simp,by simp⟩
    | @one _ p h1 h2 =>
      refine ⟨true,[],w,[],.nil,by simp [ex,wr],?_,by simp⟩
      rw [← sum_rl w,h1]; simpa using h2
    | @more _ u p r h1 h2 h3 =>
      rcases w with _ | ⟨c,w⟩
      · simp [DB.rl] at h1
      have e := wr_rl (c::w) c rfl
      rw [h1,wr,wr_app] at e
      refine ⟨!c,u,replicate p c,_,sm_infix hb hv ⟨cut a p,cut a r,rfl⟩,e.symm,by simpa using h2,?_⟩
      rw [length_wr]; simpa using h3

/-- **Lemma 1(c)**. -/
theorem lemma_one_c (hb : a < b) (k : ℕ) : ∃ C : ℕ, ∀ w, Sm a b w → ∃ x s p t, Sm a b x ∧
    s.length = k ∧ w = p++(Ex a b x s++t) ∧ p.length ≤ C ∧ t.length ≤ C := by
  induction k with
  | zero => exact ⟨0,fun w h => ⟨w,[],[],[],h,rfl,by simp [Ex],le_rfl,le_rfl⟩⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    -- peel one level at the top of the tower
    have grow (s : List Bool) : ∃ B, ∀ p : List Bool, p.length ≤ b →
        ∀ s' : List Bool, s'.length = s.length → (Ex a b p s').length ≤ B := by
      induction s with
      | nil => exact ⟨b,fun p hp s' e => by rw [length_eq_zero_iff.1 e]; exact hp⟩
      | cons c s _ =>
        have g : ∀ (s' p : List Bool), (Ex a b p s').length ≤ b^s'.length*p.length := by
          intro s'
          induction s' with
          | nil => intro p; simp [Ex]
          | cons c s' ih =>
            intro p
            refine (ih _).trans ?_
            rw [length_ex,length_cons,pow_succ,mul_assoc]
            exact Nat.mul_le_mul_left _ (su_le hb p).2
        exact ⟨b^(c::s).length*b,fun p hp s' e => (g s' p).trans (by rw [e]; exact Nat.mul_le_mul_left _ hp)⟩
    obtain ⟨B,hB⟩ := grow (replicate k true)
    have app : ∀ (s x y : List Bool), ∃ s', s'.length = s.length ∧
        Ex a b (x++y) s = Ex a b x s++Ex a b y s' := by
      intro s
      induction s with
      | nil => exact fun x y => ⟨[],rfl,rfl⟩
      | cons q s ih =>
        intro x y
        obtain ⟨s',h1,h2⟩ := ih (ex a b q x) (ex a b (q ^^ x.length.bodd) y)
        exact ⟨(q ^^ x.length.bodd)::s',by simp [h1],by rw [Ex,ex_app,h2]; rfl⟩
    refine ⟨C+B,fun w hw => ?_⟩
    obtain ⟨x,s,p,t,hx,hs,rfl,hp,ht⟩ := hC w hw
    obtain ⟨q,y,p',t',hy,rfl,hp',ht'⟩ := peel_one hb hx
    obtain ⟨s1,l1,e1⟩ := app s p' (ex a b q y++t')
    obtain ⟨s2,l2,e2⟩ := app s1 (ex a b q y) t'
    refine ⟨y,q::s1,p++Ex a b p' s,Ex a b t' s2++t,hy,by simp [l1,hs],?_,?_,?_⟩
    · rw [e1,e2]; simp [Ex]
    · have := hB p' hp' s (by simp [hs]); simp; omega
    · have := hB t' ht' s2 (by simp [l2,l1,hs]); simp; omega

#print axioms lemma_one_c
#print axioms deep
end Kol.Pas
