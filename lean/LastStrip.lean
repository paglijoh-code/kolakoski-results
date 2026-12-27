import RowCounts

/-! last-in-strip, first claim: last occurrences between a late cut a and P(a). -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset Filter
variable {a b c x y z r q n m N t i j k M D lo hi : ℕ} {F : ℕ → ℕ → Prop} {f g : ℕ → ℕ}
  {S : Finset (ℕ × ℕ)}

/-- The numbers of disjoint marked failures per row are unbounded. -/
def Unbounded := ∀ m, ∃ i S, Family NoLater (Kol.u i) (Kol.u (i+1)) S ∧ m ≤ S.card

lemma spread (x D : ℕ) : P x+(D+D/3) ≤ P (x+D) := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    by_cases s : D < 3
    · have := SQ.P_add_ge (show x ≤ x+D by omega); omega
    have := ih (D-3) (by omega)
    have := SQ.P_add3 (x+(D-3))
    rw [show x+(D-3)+3 = x+D by omega] at this
    omega

/-- The guaranteed gap after t expansions of a gap of 24. -/
def W : ℕ → ℕ
  | 0 => 24
  | t+1 => W t+W t/3-2

lemma W_ge (t : ℕ) : 24 ≤ W t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [W]; omega

lemma W_pow (t : ℕ) : 24^4*2^t ≤ (W t)^4 := by
  induction t with
  | zero => simp [W]
  | succ t ih =>
    have g := W_ge t
    have s : 6*W t ≤ 5*W (t+1) := by rw [W]; omega
    have q := Nat.pow_le_pow_left s 4
    rw [mul_pow,mul_pow] at q
    rw [pow_succ 2 t]
    norm_num at q ih ⊢
    omega

lemma wide_gap (h : z+24 ≤ x) (t : ℕ) : right^[t] z+W t ≤ left^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',W]
    have := (spread (right^[t] z) (W t)).trans (P_mono ih)
    have := W_ge t
    show P (right^[t] z)+1+_ ≤ P (left^[t] x)-1
    omega

lemma wide_lo (h : z+24 ≤ x) (t : ℕ) : P^[t] z+W t ≤ left^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',W]
    have := (spread (P^[t] z) (W t)).trans (P_mono ih)
    have := W_ge t
    show _ ≤ P (left^[t] x)-1
    omega

lemma wide_hi (h : z+24 ≤ x) (t : ℕ) : right^[t] z+W t ≤ P^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',W]
    have := (spread (right^[t] z) (W t)).trans (P_mono ih)
    have := W_ge t
    show P (right^[t] z)+1+_ ≤ _
    omega

/-- m members with margins and gaps of at least 24 sites. -/
structure Wide (F : ℕ → ℕ → Prop) (lo hi m : ℕ) (f g : ℕ → ℕ) : Prop where
  lt : ∀ q < m, f q < g q
  lo : ∀ q < m, lo+24 ≤ f q
  hi : ∀ q < m, g q+24 ≤ hi
  bad : ∀ q < m, F (f q) (g q)
  gap : ∀ q < m, ∀ s < m, q < s → g q+24 ≤ f s

lemma Spaced.wide (h : Spaced F lo hi M f g) (le : 4*m+8 ≤ M) :
    Wide F lo hi m (fun q => f (4*q+4)) (fun q => g (4*q+4)) := by
  have far (d : ℕ) : ∀ u, u+d+1 < M → g u+6*(d+1) ≤ f (u+d+1) := by
    induction d with
    | zero => intro u l; exact h.gap u (by omega) _ l (by omega)
    | succ d ih =>
      intro u l
      have a := ih u (by omega)
      have b := h.lt (u+d+1) (by omega)
      have c := h.gap (u+d+1) (by omega) (u+(d+1)+1) l (by omega)
      omega
  constructor
  · intro q l; exact h.lt _ (by omega)
  · intro q l
    have a := far (4*q+3) 0 (by omega)
    have b := h.lt 0 (by omega)
    have c := h.lo 0 (by omega)
    rw [show 0+(4*q+3)+1 = 4*q+4 by omega] at a
    show _ ≤ f (4*q+4)
    omega
  · intro q l
    have a := far 3 (4*q+4) (by omega)
    have b := h.lt (4*q+4+3+1) (by omega)
    have c := h.hi (4*q+4+3+1) (by omega)
    show g (4*q+4)+24 ≤ _
    omega
  · intro q l; exact h.bad _ (by omega)
  · intro q hq s hs l
    have a := far (4*(s-q)-1) (4*q+4) (by omega)
    rw [show 4*q+4+(4*(s-q)-1)+1 = 4*s+4 by omega] at a
    show g (4*q+4)+24 ≤ f (4*s+4)
    omega

lemma row_of (a j : ℕ) (h : Kol.u j ≤ a) : ∃ t ≥ j, Kol.u t ≤ a ∧ a < Kol.u (t+1) := by
  classical
  have ex : ∃ v, a < Kol.u v := ⟨a,by have := u_ge a; omega⟩
  have s := Nat.find_spec ex
  have jl : j < Nat.find ex := by
    by_contra! l
    have := row_mono l
    omega
  have p := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
  exact ⟨Nat.find ex-1,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩

lemma u_succ (i : ℕ) : Kol.u (i+1) = P (Kol.u i) := Function.iterate_succ_apply' _ _ _

/-- Wide intervals whose late pads are Bad give Bad intervals in every late strip from a to P(a). -/
theorem strip_wide {Bad : ℕ → ℕ → Prop} {m : ℕ}
    (w : Wide F (Kol.u i) (Kol.u (i+1)) (m+1) f g)
    (high : ∀ q < m+1, ∃ T, ∀ t ≥ T, Bad (left^[t] (f q)) (right^[t] (g q))) :
    ∃ A, ∀ a ≥ A, ∃ t S, a < Kol.u (i+t+1) ∧
      Family Bad a (P a+1-W t/3) S ∧ m ≤ S.card := by
  classical
  have three (q) (hq : q < m+1) : 3 ≤ f q := by have := w.lo q hq; omega
  choose! T hT using high
  let J := ∑ q ∈ range (m+1), T q
  have no (q) (hq : q < m+1) (t) (ht : J ≤ t) : Bad (left^[t] (f q)) (right^[t] (g q)) :=
    hT q hq t ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hq)).trans ht)
  refine ⟨Kol.u (i+J),fun a ha => ?_⟩
  obtain ⟨v,jv,va,av⟩ := row_of a (i+J) ha
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ v by omega)
  have Jt : J ≤ t := by omega
  have W24 := W_ge t
  have Pa : Kol.u (i+t+1) ≤ P a := by rw [u_succ]; exact P_mono va
  have lt (q) (hq : q < m+1) (s : ℕ) : left^[s] (f q) < right^[s] (g q) := by
    have := width_ge (three q hq) (w.lt q hq) s
    unfold width at this; omega
  have low (q) (hq : q < m+1) := wide_lo (w.lo q hq) (t+1)
  have top (q) (hq : q < m+1) := wide_hi (w.hi q hq) t
  simp only [row_iter] at low top
  have e1 : i+(t+1) = i+t+1 := by omega
  have e2 : i+1+t = i+t+1 := by omega
  rw [e1] at low
  rw [e2] at top
  let Near (q : ℕ) := a < right^[t] (g q)+W t/3 ∧ left^[t] (f q) < a+W t/3
  obtain ⟨o,ho,hn⟩ : ∃ o < m+1, ∀ q < m+1, q ≠ o → ¬ Near q := by
    by_cases h : ∃ o < m+1, Near o
    · obtain ⟨o,ho,no⟩ := h
      refine ⟨o,ho,fun q hq ne nq => ?_⟩
      have a1 := lt q hq t
      have a2 := lt o ho t
      have n1 := no.1
      have n2 := no.2
      have n3 := nq.1
      have n4 := nq.2
      rcases Nat.lt_or_gt_of_ne ne with l | l
      · have := wide_gap (w.gap q hq o ho l) t; omega
      · have := wide_gap (w.gap o ho q hq l) t; omega
    · push Not at h
      exact ⟨0,by omega,fun q hq _ => h q hq⟩
  let d (q : ℕ) := if a+W t/3 ≤ left^[t] (f q) then t else t+1
  let φ (q : ℕ) := (left^[d q] (f q),right^[d q] (g q))
  let I := (range (m+1)).erase o
  have kind (q) (hq : q ∈ I) : q < m+1 ∧
      ((d q = t ∧ a+W t/3 ≤ left^[t] (f q)) ∨ (d q = t+1 ∧ right^[t] (g q)+W t/3 ≤ a)) := by
    obtain ⟨ne,l⟩ := mem_erase.mp hq
    have l := mem_range.mp l
    refine ⟨l,?_⟩
    by_cases h : a+W t/3 ≤ left^[t] (f q)
    · exact Or.inl ⟨ite_eq_left_iff.mpr (fun n => (n h).elim),h⟩
    · refine Or.inr ⟨ite_eq_right_iff.mpr (fun n => (h n).elim),?_⟩
      by_contra! u
      exact hn q l ne ⟨u,by omega⟩
  have ord (q s) (hq : q ∈ I) (hs : s ∈ I) (l : q < s) :
      (φ q).2 ≤ (φ s).1 ∨ (φ s).2 ≤ (φ q).1 := by
    obtain ⟨q1,kq⟩ := kind q hq
    obtain ⟨s1,ks⟩ := kind s hs
    have g0 := wide_gap (w.gap q q1 s s1 l) t
    have g1 := wide_gap (w.gap q q1 s s1 l) (t+1)
    simp only [φ]
    rcases kq with ⟨e,p⟩ | ⟨e,p⟩ <;> rcases ks with ⟨e',p'⟩ | ⟨e',p'⟩ <;> rw [e,e']
    · left; omega
    · have := lt q q1 t
      have := lt s s1 t
      omega
    · right
      have := top s s1
      have := low q q1
      omega
    · left; omega
  have apart (q s) (hq : q ∈ I) (hs : s ∈ I) (ne : q ≠ s) :
      (φ q).2 ≤ (φ s).1 ∨ (φ s).2 ≤ (φ q).1 := by
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · exact ord q s hq hs l
    · exact (ord s q hs hq l).symm
  have pos (q) (hq : q ∈ I) : (φ q).1 < (φ q).2 := lt q (kind q hq).1 _
  refine ⟨t,I.image φ,av,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact pos q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨q1,⟨e,p⟩ | ⟨e,p⟩⟩ := kind q hq
    · simp only [φ,e]; omega
    · have := low q q1
      simp only [φ,e]; omega
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨q1,⟨e,p⟩ | ⟨e,p⟩⟩ := kind q hq
    · have := top q q1
      simp only [φ,e]; omega
    · have := SQ.P_add_ge (show right^[t] (g q) ≤ a by omega)
      simp only [φ,e]
      rw [Function.iterate_succ_apply']
      show P (right^[t] (g q))+1 ≤ _
      omega
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨q1,⟨e,p⟩ | ⟨e,p⟩⟩ := kind q hq
    · simp only [φ,e]; exact no q q1 t Jt
    · simp only [φ,e]; exact no q q1 (t+1) (by omega)
  · intro p hp r hr ne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact apart q s hq hs (fun e => ne (by rw [e]))
  · rw [card_image_of_injOn,card_erase_of_mem (mem_range.mpr ho),card_range]
    · omega
    · intro q hq s hs e
      by_contra ne
      have p := apart q s hq hs ne
      have u := pos q hq
      have v := pos s hs
      rw [e] at p u
      omega

lemma late_pads (x3 : 3 ≤ x) (xz : x ≤ z) (h : NoLater x z) :
    ∃ T, ∀ t ≥ T, ¬ Hit 0 (left^[t] x) (right^[t] z) := by
  obtain ⟨T,p⟩ := no_hit xz h
  exact ⟨T,fun t l => by rw [full_test x3 xz,Nat.zero_add]; exact p t l⟩

theorem strip (u : Unbounded) (m : ℕ) : ∃ i A, ∀ a ≥ A, ∃ t S, a < Kol.u (i+t+1) ∧
    Family (fun x z => ¬ Hit 0 x z) a (P a+1-W t/3) S ∧ m ≤ S.card := by
  obtain ⟨i,S,s,c⟩ := u (7*(4*(m+1)+8)+12)
  obtain ⟨n,f,g,le,p⟩ := s.spaced
  have w := p.wide (m := m+1) (by omega)
  exact ⟨i,strip_wide w fun q hq =>
    late_pads (by have := w.lo q hq; omega) (w.lt q hq).le (w.bad q hq)⟩

/-- Every late strip (a,P(a)] contains m disjoint words at their last occurrence. -/
theorem strip_many (u : Unbounded) (m : ℕ) : ∃ A, ∀ a ≥ A, ∃ S,
    Family (fun x z => ¬ Hit 0 x z) a (P a) S ∧ m ≤ S.card := by
  obtain ⟨i,A,h⟩ := strip u m
  refine ⟨A,fun a ha => ?_⟩
  obtain ⟨t,S,_,s,c⟩ := h a ha
  have := W_ge t
  exact ⟨S,⟨s.lt,s.lo,fun p hp => by have := s.hi p hp; omega,s.bad,s.apart⟩,c⟩

lemma hit_short (s : Family (fun x z => ¬ Hit 0 x z) a b S) (c : 1 ≤ S.card)
    (h : Hit 0 a (a+n)) : a+n < b := by
  obtain ⟨p,hp⟩ := card_pos.mp c
  by_contra! l
  have := s.hi p hp
  exact s.bad p hp (h.sub (s.lo p hp) (s.lt p hp).le (by omega))

lemma u_le (i : ℕ) : Kol.u i ≤ 2^(i+1) := by
  induction i with
  | zero => decide
  | succ i ih => rw [u_succ,pow_succ]; have := double (Kol.u i); omega

/-- A later repeat from a stops short of P(a) by a constant times the fourth root of a. -/
theorem deficit (u : Unbounded) : ∃ c > (0 : ℝ), ∃ A, ∀ a ≥ A, ∀ n, Hit 0 a (a+n) →
    (n : ℝ) ≤ P a-a-c*(a : ℝ)^(1/4 : ℝ) := by
  obtain ⟨i,A,h⟩ := strip u 1
  let C : ℝ := ((2 : ℝ)^(i+2))^(1/4 : ℝ)
  have C0 : 0 < C := by positivity
  refine ⟨1/(6*C),by positivity,A,fun a ha n hit => ?_⟩
  obtain ⟨t,S,l,s,c⟩ := h a ha
  have sh := hit_short s c hit
  have g := W_ge t
  have e1 : a+n+W t/3 ≤ P a := by omega
  have e2 : W t ≤ 6*(W t/3) := by omega
  have e3 : a ≤ 2^(i+2)*(W t)^4 := by
    calc a ≤ 2^(i+t+1+1) := (l.trans_le (u_le _)).le
      _ = 2^(i+2)*(1*2^t) := by ring
      _ ≤ 2^(i+2)*(24^4*2^t) := by gcongr; norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ (W_pow t)
  have e3 : (a : ℝ) ≤ (2 : ℝ)^(i+2)*(W t : ℝ)^4 := by exact_mod_cast e3
  have e4 : (a : ℝ)^(1/4 : ℝ) ≤ C*W t := by
    calc (a : ℝ)^(1/4 : ℝ) ≤ ((2 : ℝ)^(i+2)*(W t : ℝ)^4)^(1/4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) e3 (by norm_num)
      _ = C*((W t : ℝ)^4)^(1/4 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ = C*W t := by
        rw [show (1/4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  have e5 : 1/(6*C)*(a : ℝ)^(1/4 : ℝ) ≤ (W t : ℝ)/6 := by
    calc _ ≤ 1/(6*C)*(C*W t) := mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = _ := by field_simp
  have e1 : (a : ℝ)+n+((W t/3 : ℕ) : ℝ) ≤ P a := by exact_mod_cast e1
  have e2 : (W t : ℝ) ≤ 6*((W t/3 : ℕ) : ℝ) := by exact_mod_cast e2
  linarith

/-- For all large a the word on (a,P(a)] occurs exactly once in K. -/
theorem strip_once (u : Unbounded) : ∃ A, ∀ a ≥ A, Single a (P a) := by
  obtain ⟨i,A,h⟩ := strip u 1
  obtain ⟨A',h'⟩ := strip_many u 1
  obtain ⟨S,s,c⟩ := h' (max A A') (le_max_right _ _)
  obtain ⟨p,hp⟩ := card_pos.mp c
  have p1 := s.lo p hp
  have p2 := s.lt p hp
  refine ⟨A+3*p.2+3,fun a ha c ne v => ?_⟩
  have le := le_P a
  have ex := P_extra a
  have word : seg c (c+(P a-a)) = seg a (a+(P a-a)) := by
    have := v.word
    rwa [Nat.add_sub_cancel' le]
  have short {b : ℕ} (hb : A ≤ b) (hit : Hit 0 b (b+(P a-a))) : b+(P a-a) < P b := by
    obtain ⟨t,S,_,s,c⟩ := h b hb
    have := hit_short s c hit
    have := W_ge t
    omega
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · have hit : Hit 0 c (c+(P a-a)) := hit_word.mpr ⟨a,l,word.symm⟩
    by_cases cA : A ≤ c
    · have := short cA hit
      have := SQ.P_add_ge l.le
      omega
    · have : A ≤ max A A' := le_max_left _ _
      exact s.bad p hp (hit.sub (by omega) p2.le (by omega))
  · have := short (by omega) (hit_word.mpr ⟨c,l,word⟩)
    omega

#print axioms strip_many
#print axioms deficit
#print axioms strip_once
end Kol.Pairs
