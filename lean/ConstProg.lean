import ConstDefs
import KolakoskiCore.DensityBound
import KolakoskiCore.ParityLock
import KolakoskiCore.Squares
import KolakoskiCore.RangeF4

/-! constant-progressions: the search visits exactly the admissible words. -/
namespace Kol.CP
open List Kol.DB
variable {d i m n s : ℕ} {a b c : Bool} {p q u v w : List Bool} {σ τ : S}

lemma smooth_step (w : List Bool) : Smooth w ↔ (∀ n ∈ rl w, n ≤ 2) ∧ Smooth (Dw w) := by
  constructor
  · exact fun h => ⟨h 0,fun k => h (k+1)⟩
  · rintro ⟨h,g⟩ k
    cases k with
    | zero => exact h
    | succ k => exact g k

lemma smooth_nil : Smooth [] := smooth_of_iter 0 rfl (by simp)

/-- The state describes the word. -/
inductive Rep : List Bool → S → Prop
  | nil : Rep [] .nil
  | ini (b : Bool) : Rep [b] (.ini b)
  | sng {b : Bool} {w : List Bool} {r : List ℕ} {s : S} : w.head? = some b → rl w = 1 :: r → r ≠ [] → Rep (Dw w) s → Rep w (.sng b s)
  | dbl {b : Bool} {w : List Bool} {r : List ℕ} {s : S} : w.head? = some b → rl w = 2 :: r → Rep (Dw w) s → Rep w (.dbl b s)

lemma Dw_eq {r : List ℕ} (h : rl w = r) : Dw w = (dl (d1 r)).map (· == 2) := by rw [← h]; rfl

lemma dl_cons {r : List ℕ} (n : ℕ) (h : r ≠ []) : dl (n :: r) = n :: dl r := dl_append (p := [n]) h

lemma dl_two (r : List ℕ) : dl (2 :: r) = 2 :: dl r := by
  by_cases h : r = []
  · subst h; rfl
  · exact dl_cons 2 h

theorem push_spec (R : Rep w σ) (a : Bool) :
    (push σ a = none → ¬ Smooth (a :: w)) ∧
    ∀ τ, push σ a = some τ → Rep (a :: w) τ ∧ (Smooth w → Smooth (a :: w)) := by
  induction R generalizing a with
  | nil =>
    refine ⟨by simp [push],fun τ h => ?_⟩
    obtain rfl : S.ini a = τ := by simpa [push] using h
    exact ⟨.ini a,fun _ => smooth_of_iter 1 (by cases a <;> decide) (by cases a <;> decide)⟩
  | ini b =>
    by_cases e : a = b
    · subst e
      refine ⟨by simp [push],fun τ h => ?_⟩
      obtain rfl : S.dbl a (.ini true) = τ := by simpa [push] using h
      refine ⟨.dbl rfl (r := []) (by cases a <;> decide) ?_,
        fun _ => smooth_of_iter 2 (by cases a <;> decide) (by cases a <;> decide)⟩
      rw [show Dw [a,a] = [true] by cases a <;> decide]; exact .ini true
    · refine ⟨by simp [push,e],fun τ h => ?_⟩
      obtain rfl : S.sng a .nil = τ := by simpa [push,e] using h
      obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      refine ⟨.sng rfl (r := [1]) (by cases a <;> decide) (by simp) ?_,
        fun _ => smooth_of_iter 1 (by cases a <;> decide) (by cases a <;> decide)⟩
      rw [show Dw [a,!a] = [] by cases a <;> decide]; exact .nil
  | @sng b w r s hd hr ne R ih =>
    have D : Dw w = (dl r).map (· == 2) := Dw_eq hr
    by_cases e : a = b
    · subst e
      have hr' : rl (a :: w) = 2 :: r := by rw [rl_cons,hr,hd]; simp [bump]
      have D' : Dw (a :: w) = true :: Dw w := by
        rw [Dw_eq hr',D]; simp [d1,dl_two]
      have step := ih true
      rw [← D'] at step
      constructor
      · intro h
        have h : push s true = none := by simpa [push] using h
        exact fun q => step.1 h ((smooth_step _).1 q).2
      · intro τ h
        obtain ⟨t,ht,rfl⟩ : ∃ t, push s true = some t ∧ S.dbl a t = τ := by simpa [push] using h
        obtain ⟨g1,g2⟩ := step.2 t ht
        refine ⟨.dbl rfl hr' g1,fun q => ?_⟩
        obtain ⟨q1,q2⟩ := (smooth_step _).1 q
        refine (smooth_step _).2 ⟨?_,g2 q2⟩
        rw [hr'] at ⊢; rw [hr] at q1
        simp only [mem_cons,forall_eq_or_imp] at q1 ⊢
        exact ⟨le_rfl,q1.2⟩
    · have hr' : rl (a :: w) = 1 :: 1 :: r := by
        rw [rl_cons,hr,hd]; simp [Ne.symm e]
      have D' : Dw (a :: w) = false :: Dw w := by
        rw [Dw_eq hr',D]; simp [d1,dl_cons 1 ne]
      have step := ih false
      rw [← D'] at step
      constructor
      · intro h
        have h : push s false = none := by simpa [push,e] using h
        exact fun q => step.1 h ((smooth_step _).1 q).2
      · intro τ h
        obtain ⟨t,ht,rfl⟩ : ∃ t, push s false = some t ∧ S.sng a t = τ := by simpa [push,e] using h
        obtain ⟨g1,g2⟩ := step.2 t ht
        refine ⟨.sng rfl hr' (by simp) g1,fun q => ?_⟩
        obtain ⟨q1,q2⟩ := (smooth_step _).1 q
        refine (smooth_step _).2 ⟨?_,g2 q2⟩
        rw [hr'] at ⊢; rw [hr] at q1
        simp only [mem_cons,forall_eq_or_imp] at q1 ⊢
        exact ⟨by omega,by omega,q1.2⟩
  | @dbl b w r s hd hr R _ =>
    have D : Dw w = (dl (2 :: r)).map (· == 2) := Dw_eq hr
    by_cases e : a = b
    · subst e
      have hr' : rl (a :: w) = 3 :: r := by rw [rl_cons,hr,hd]; simp [bump]
      refine ⟨fun _ q => ?_,by simp [push]⟩
      have := ((smooth_step _).1 q).1 3 (by simp [hr'])
      omega
    · have hr' : rl (a :: w) = 1 :: 2 :: r := by
        rw [rl_cons,hr,hd]; simp [Ne.symm e]
      have D' : Dw (a :: w) = Dw w := by rw [Dw_eq hr',D]; simp [d1]
      refine ⟨by simp [push,e],fun τ h => ?_⟩
      obtain rfl : S.sng a s = τ := by simpa [push,e] using h
      refine ⟨.sng rfl hr' (by simp) (by rw [D']; exact R),fun q => ?_⟩
      obtain ⟨q1,q2⟩ := (smooth_step _).1 q
      refine (smooth_step _).2 ⟨?_,by rw [D']; exact q2⟩
      rw [hr'] at ⊢; rw [hr] at q1
      simp only [mem_cons,forall_eq_or_imp] at q1 ⊢
      exact ⟨by omega,by omega,q1.2⟩

/-- The admissible words, read from the right: smooth, with letter 1 at the distances 0, d, 2d, …
from the last site. -/
def Leg (d : ℕ) : List Bool → Prop
  | [] => True
  | a :: w => Leg d w ∧ Smooth (a :: w) ∧ (w.length % d = 0 → a = false)

lemma Leg.smooth (h : Leg d w) : Smooth w := by
  cases w with
  | nil => exact smooth_nil
  | cons a w => exact h.2.1

lemma Leg.suffix (h : Leg d (u ++ w)) : Leg d w := by
  induction u with
  | nil => exact h
  | cons a u ih => exact ih h.1

lemma leg_iff : Leg d w ↔ Smooth w ∧ ∀ i < w.length, (w.length-1-i) % d = 0 → w[i]? = some false := by
  induction w with
  | nil => simp [Leg,smooth_nil]
  | cons a w ih =>
    simp only [Leg,ih,length_cons]
    constructor
    · rintro ⟨⟨-,h⟩,s,l⟩
      refine ⟨s,fun i hi e => ?_⟩
      cases i with
      | zero => simpa using l (by simpa using e)
      | succ i =>
        rw [getElem?_cons_succ]
        exact h i (by omega) (by rwa [show w.length-1-i = w.length+1-1-(i+1) by omega])
    · rintro ⟨s,h⟩
      refine ⟨⟨smooth_suffix (suffix_cons a w) s,fun i hi e => ?_⟩,s,fun e => ?_⟩
      · have := h (i+1) (by omega) (by rwa [show w.length+1-1-(i+1) = w.length-1-i by omega])
        rwa [getElem?_cons_succ] at this
      · simpa using h 0 (by omega) (by simpa using e)

/-- The surviving prefixes of the note. -/
def Pre (d : ℕ) (w : List Bool) : Prop := Smooth w ∧ ∀ i < w.length, i % d = 0 → w[i]? = some false

lemma pre_iff : Pre d w ↔ Leg d w.reverse := by
  rw [leg_iff,length_reverse,Pre]
  refine and_congr ⟨smooth_reverse,fun h => by simpa using smooth_reverse h⟩ ⟨fun h i hi e => ?_,fun h i hi e => ?_⟩
  · rw [getElem?_reverse hi]; exact h _ (by omega) e
  · have := h (w.length-1-i) (by omega) (by rwa [show w.length-1-(w.length-1-i) = i by omega])
    rwa [getElem?_reverse (by omega),show w.length-1-(w.length-1-i) = i by omega] at this

lemma leg_push (R : Rep p σ) (L : Leg d p) (a : Bool) (h : p.length % d = 0 → a = false) :
    (push σ a = none → ¬ Leg d (a :: p)) ∧
    ∀ τ, push σ a = some τ → Rep (a :: p) τ ∧ Leg d (a :: p) :=
  ⟨fun e q => (push_spec R a).1 e q.2.1,fun τ e =>
    ⟨((push_spec R a).2 τ e).1,L,((push_spec R a).2 τ e).2 L.smooth,h⟩⟩

lemma suffix_split (h : p.length < w.length) : p <:+ w ↔ (false :: p) <:+ w ∨ (true :: p) <:+ w := by
  constructor
  · rintro ⟨u,rfl⟩
    rcases eq_nil_or_concat' u with rfl | ⟨u,a,rfl⟩
    · simp at h
    · cases a
      · exact .inl ⟨u,by simp⟩
      · exact .inr ⟨u,by simp⟩
  · rintro (h | h)
    · exact (suffix_cons _ _).trans h
    · exact (suffix_cons _ _).trans h

/-- The search finds exactly the admissible words. -/
theorem mem_lev (n : ℕ) : ∀ p σ, Rep p σ → Leg d p → ∀ w,
    w ∈ lev d n p.length p σ ↔ Leg d w ∧ w.length = p.length+n ∧ p <:+ w := by
  induction n with
  | zero =>
    intro p σ _ L w
    simp only [lev,mem_singleton,add_zero]
    constructor
    · rintro rfl; exact ⟨L,rfl,suffix_rfl⟩
    · rintro ⟨-,l,h⟩; exact (h.eq_of_length l.symm).symm
  | succ n ih =>
    intro p σ R L w
    have one (a : Bool) (h : p.length % d = 0 → a = false) :
        w ∈ (match push σ a with
          | none => []
          | some t => lev d n (p.length+1) (a :: p) t) ↔
        Leg d w ∧ w.length = p.length+(n+1) ∧ (a :: p) <:+ w := by
      obtain ⟨g1,g2⟩ := leg_push R L a h
      cases e : push σ a with
      | none =>
        simp only [not_mem_nil,false_iff]
        rintro ⟨Lw,-,⟨u,rfl⟩⟩
        exact g1 e Lw.suffix
      | some t =>
        obtain ⟨g3,g4⟩ := g2 t e
        have := ih _ _ g3 g4 w
        simp only [length_cons] at this
        rw [this,show p.length+1+n = p.length+(n+1) by omega]
    rw [lev,mem_append]
    refine (or_congr_left (one false fun _ => rfl)).trans ?_
    by_cases h : p.length % d = 0
    · simp only [h,ite_true,not_mem_nil,or_false]
      refine and_congr_right fun Lw => and_congr_right fun l => ?_
      rw [suffix_split (p := p) (w := w) (by omega)]
      refine ⟨.inl,fun q => q.elim id ?_⟩
      rintro ⟨u,rfl⟩
      exact absurd (Lw.suffix.2.2 h) (by simp)
    · rw [ite_eq_right h]
      refine (or_congr_right (one true fun q => absurd q h)).trans ?_
      constructor
      · rintro (⟨a,l,q⟩ | ⟨a,l,q⟩)
        · exact ⟨a,l,(suffix_cons _ _).trans q⟩
        · exact ⟨a,l,(suffix_cons _ _).trans q⟩
      · rintro ⟨a,l,q⟩
        rcases (suffix_split (by omega)).1 q with q | q
        · exact .inl ⟨a,l,q⟩
        · exact .inr ⟨a,l,q⟩

lemma nodup_lev (n : ℕ) : ∀ p σ, Rep p σ → Leg d p → (lev d n p.length p σ).Nodup := by
  induction n with
  | zero => intro p σ _ _; exact nodup_singleton _
  | succ n ih =>
    intro p σ R L
    have one (a : Bool) (h : p.length % d = 0 → a = false) :
        (match push σ a with
          | none => []
          | some t => lev d n (p.length+1) (a :: p) t).Nodup ∧
        ∀ w ∈ (match push σ a with
          | none => []
          | some t => lev d n (p.length+1) (a :: p) t), (a :: p) <:+ w := by
      obtain ⟨-,g2⟩ := leg_push R L a h
      cases e : push σ a with
      | none => simp
      | some t =>
        obtain ⟨g3,g4⟩ := g2 t e
        exact ⟨ih _ _ g3 g4,fun w hw => ((mem_lev n _ _ g3 g4 w).1 hw).2.2⟩
    rw [lev]
    by_cases h : p.length % d = 0
    · rw [ite_eq_left h,append_nil]; exact (one false fun _ => rfl).1
    · rw [ite_eq_right h]
      refine (one false fun _ => rfl).1.append (one true fun q => absurd q h).1 fun w h1 h2 => ?_
      have a := (one false fun _ => rfl).2 w h1
      have b := (one true fun q => absurd q h).2 w h2
      have := (suffix_of_suffix_length_le a b (by simp)).eq_of_length (by simp)
      simp at this

/-- The counter adds the numbers of admissible words of each length. -/
lemma tot_eq (n : ℕ) : ∀ i p σ, tot d n i σ = ∑ m ∈ Finset.range (n+1), (lev d m i p σ).length := by
  induction n with
  | zero => intro i p σ; simp [tot,lev]
  | succ n ih =>
    intro i p σ
    rw [Finset.sum_range_succ',tot]
    simp only [lev,length_append,length_singleton,Finset.sum_add_distrib]
    cases push σ false <;> cases push σ true <;> by_cases h : i % d = 0 <;>
      simp only [h,ite_true,ite_false,length_nil,Finset.sum_const_zero,← ih] <;> omega

/-- The admissible words of length L. -/
lemma mem_top (L : ℕ) (w : List Bool) : w ∈ lev d L 0 [] .nil ↔ Leg d w ∧ w.length = L := by
  have := mem_lev (d := d) L [] .nil .nil trivial w
  simpa using this

lemma lev_le {D : ℕ} (h : lev d (D+1) 0 [] .nil = []) (hw : Leg d w) : w.length ≤ D := by
  by_contra! g
  have e : w = w.take (w.length-(D+1)) ++ w.drop (w.length-(D+1)) := (take_append_drop _ _).symm
  rw [e] at hw
  have := (mem_top (D+1) _).2 ⟨hw.suffix,by rw [length_drop]; omega⟩
  rw [h] at this; simp at this

/-- If no admissible word has length D+1, the counter gives the number of all admissible words. -/
theorem count_all {D : ℕ} (h : lev d (D+1) 0 [] .nil = []) :
    {w | Pre d w}.ncard = tot d D 0 .nil := by
  classical
  let T := (Finset.range (D+1)).biUnion fun m => (lev d m 0 [] .nil).toFinset
  have e : {w | Pre d w} = reverse '' (T : Set (List Bool)) := by
    ext w
    simp only [T,Set.mem_ofPred_eq,pre_iff,Set.mem_image,Finset.coe_biUnion,Set.mem_iUnion,
      Finset.mem_coe,Finset.mem_range,mem_toFinset,mem_top]
    constructor
    · intro q
      exact ⟨w.reverse,⟨_,Nat.lt_succ_of_le (lev_le h q),q,rfl⟩,reverse_reverse w⟩
    · rintro ⟨v,⟨_,_,q,_⟩,rfl⟩
      rwa [reverse_reverse]
  rw [e,Set.ncard_image_of_injective _ reverse_injective,Set.ncard_coe_finset,Finset.card_biUnion,
    tot_eq D 0 []]
  · exact Finset.sum_congr rfl fun m _ => toFinset_card_of_nodup (nodup_lev (d := d) m [] .nil .nil trivial)
  · intro m _ m' _ ne
    refine Finset.disjoint_left.2 fun w h1 h2 => ne ?_
    rw [mem_toFinset,mem_top] at h1 h2
    exact h1.2.symm.trans h2.2

/-! Exchange of the letters. -/
lemma rl_not (w : List Bool) : rl (w.map (!·)) = rl w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [map_cons,rl_cons,rl_cons,ih]
    congr 1
    cases w with
    | nil => simp
    | cons b w => cases a <;> cases b <;> simp

lemma smooth_not (h : Smooth w) : Smooth (w.map (!·)) := by
  rw [smooth_step] at h ⊢
  rwa [rl_not,show Dw (w.map (!·)) = Dw w by rw [Dw,Dw,rl_not]]

/-- m equal letters at the distance d in w, the first of them after s letters. -/
def Prog (w : List Bool) (d m s : ℕ) : Prop := ∃ c, ∀ j < m, w[s+j*d]? = some c

/-- A segment from the first to the last selected letter is admissible, up to exchange. -/
theorem to_leg (h : Smooth w) (l : w.length = m*d+1) (P : Prog w d (m+1) 0) :
    Leg d w ∨ Leg d (w.map (!·)) := by
  obtain ⟨c,hc⟩ := P
  have key (i : ℕ) (hi : i < w.length) (e : (w.length-1-i) % d = 0) : w[i]? = some c := by
    rcases Nat.eq_zero_or_pos d with rfl | d0
    · obtain rfl : i = 0 := by rw [Nat.mul_zero] at l; omega
      simpa using hc 0 (by omega)
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero e
    have : q ≤ m := by
      by_contra! g
      have := Nat.mul_le_mul_left d g
      rw [Nat.mul_succ,Nat.mul_comm d m] at this
      omega
    have := hc (m-q) (by omega)
    rwa [zero_add,Nat.sub_mul,show m*d-q*d = i by rw [Nat.mul_comm q]; omega] at this
  cases c
  · exact .inl (leg_iff.2 ⟨h,key⟩)
  · refine .inr (leg_iff.2 ⟨smooth_not h,fun i hi e => ?_⟩)
    rw [length_map] at hi e
    rw [getElem?_map,key i hi e]; rfl

lemma Prog.cut (h : Prog w d (m+1) s) : ∃ u, u <:+: w ∧ u.length = m*d+1 ∧ Prog u d (m+1) 0 := by
  obtain ⟨c,hc⟩ := h
  have l : s+m*d < w.length := (List.getElem?_eq_some_iff.1 (hc m (by omega))).1
  refine ⟨(w.drop s).take (m*d+1),(take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix,
    by rw [length_take,length_drop]; omega,c,fun j hj => ?_⟩
  have := Nat.mul_le_mul_right d (show j ≤ m by omega)
  rw [getElem?_take_of_lt (by omega),getElem?_drop,zero_add]
  exact hc j hj

/-! The generator of K. -/
lemma runs_spec (n : ℕ) : ∀ i a, 2 ≤ i → a.toList = seg 0 (P i) →
    (runs n i a).toList = seg 0 (P (i+n)) := by
  induction n with
  | zero => intro i a _ h; exact h
  | succ n ih =>
    intro i a hi h
    have lt : i < P i := by
      have := P_growth hi
      have := P_mono hi
      have : P 2 = 3 := by decide
      omega
    have ki : a.getD i false = k i := by
      have q := SQ.seg_eq_map 0 (P i)
      rw [zero_add] at q
      rw [Array.getD_eq_getD_getElem?,← Array.getElem?_toList,h,q]
      simp [lt]
    rw [runs,show i+(n+1) = i+1+n by omega]
    refine ih (i+1) _ (by omega) ?_
    have c : (i % 2 == 1) = i.bodd := by rw [Nat.mod_two_of_bodd]; cases i.bodd <;> rfl
    have e := E_seg (Nat.le_succ i)
    rw [Nat.succ_eq_add_one,seg_single] at e
    rw [← seg_append (Nat.zero_le (P i)) (P_mono (Nat.le_succ i)),Nat.succ_eq_add_one,← e,ki,c,← h]
    cases k i <;> simp [E,val,replicate]

lemma gen_spec (n : ℕ) : (gen n).toList = seg 0 (P (2+n)) :=
  runs_spec n 2 _ le_rfl (by decide)

/-- What the program proves. -/
theorem check_spec {M D T n s : ℕ} {f : Bool} (hD : D = (M+1)*d)
    (h : check d (M*d+1) D T n s f = true) :
    let W := seg s (s+(M*d+1))
    (∀ w s' m, Smooth w → Prog w d m s' → m ≤ M+1) ∧ Prog W d (M+1) 0 ∧
    (∀ w, Smooth w → w.length = M*d+1 → Prog w d (M+1) 0 →
      w = W ∨ w = W.reverse ∨ w = W.map (!·) ∨ w = (W.map (!·)).reverse) ∧ W ≠ W.reverse ∧
    {w | Pre d w ∧ w.length = M*d+1}.ncard = 2 ∧ (∃ w, Pre d w ∧ w.length = D) ∧
    (∀ w, Pre d w → w.length ≤ D) ∧ {w | Pre d w}.ncard = T := by
  intro W
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,
    Bool.not_eq_true',beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  have hW : ((gen n).extract s (s+(M*d+1))).toList = W := by
    have l : s+(M*d+1) ≤ P (2+n) := by
      have := congrArg length (gen_spec n)
      rw [length_seg] at this
      simp only [Array.length_toList] at this; omega
    rw [Array.toList_extract,gen_spec,List.extract_eq_take_drop,PL.seg_drop,zero_add,
      show s+(M*d+1)-s = M*d+1 by omega,PL.seg_take l]
  rw [hW] at h2 h3
  generalize hv : (if f = true then W.map (!·) else W) = v at h2 h3
  have mem (u) : (Leg d u ∧ u.length = M*d+1) ↔ u = v ∨ u = v.reverse := by
    rw [← mem_top]
    rcases h2 with e | e <;> rw [e] <;> simp [or_comm]
  have vW : v = W ∨ v = W.map (!·) := by cases f <;> simp_all
  have inv (u : List Bool) : (u.map (!·)).map (!·) = u := by
    induction u with
    | nil => rfl
    | cons a u ih => rw [map_cons,map_cons,ih,Bool.not_not]
  obtain ⟨Lv,lv⟩ := (mem v).2 (.inl rfl)
  have at' (j : ℕ) (hj : j < M+1) : v[0+j*d]? = some false := by
    have := Nat.mul_le_mul_right d (show j ≤ M by omega)
    refine (leg_iff.1 Lv).2 _ (by omega) ?_
    rw [lv,show M*d+1-1-(0+j*d) = (M-j)*d by rw [Nat.sub_mul]; omega,Nat.mul_mod_left]
  refine ⟨fun w s' m hw P => ?_,?_,fun w hw l P => ?_,fun q => h3 ?_,?_,?_,
    fun w q => ?_,?_⟩
  · by_contra! g
    have P' : Prog w d (M+1+1) s' := by
      obtain ⟨c,hc⟩ := P; exact ⟨c,fun j hj => hc j (by omega)⟩
    obtain ⟨u,hu,lu,Pu⟩ := P'.cut
    rcases to_leg (smooth_infix hu hw) lu Pu with q | q
    · have := lev_le h5 q; omega
    · have := lev_le h5 q; rw [length_map] at this; omega
  · rcases vW with e | e
    · exact ⟨false,fun j hj => e ▸ at' j hj⟩
    · refine ⟨true,fun j hj => ?_⟩
      have := at' j hj
      rw [e,getElem?_map] at this
      cases o : W[0+j*d]? with
      | none => rw [o] at this; simp at this
      | some b => cases b <;> simp_all
  · rcases to_leg hw l P with q | q
    · have := (mem w).1 ⟨q,l⟩
      rcases vW with e | e <;> rw [e] at this <;> tauto
    · have := (mem _).1 ⟨q,by rw [length_map]; exact l⟩
      have a : w = v.map (!·) ∨ w = (v.map (!·)).reverse := by
        rcases this with e | e
        · exact .inl (by rw [← e,inv])
        · exact .inr (by rw [← map_reverse,← e,inv])
      rcases vW with e | e <;> rw [e] at a
      · tauto
      · rw [inv] at a; tauto
  · rcases vW with e | e
    · rw [e]; exact q
    · rw [e,← map_reverse,← q]
  · have : {w | Pre d w ∧ w.length = M*d+1} = {v,v.reverse} := by
      ext w
      have := mem w.reverse
      rw [length_reverse] at this
      simp only [Set.mem_ofPred_eq,pre_iff,this,Set.mem_insert_iff,Set.mem_singleton_iff,
        reverse_eq_iff,reverse_reverse]
      exact or_comm
    rw [this,Set.ncard_pair h3]
  · obtain ⟨u,hu⟩ := exists_mem_of_ne_nil _ h4
    obtain ⟨a,b⟩ := (mem_top D u).1 hu
    exact ⟨u.reverse,pre_iff.2 (by rwa [reverse_reverse]),by rwa [length_reverse]⟩
  · simpa using lev_le h5 (pre_iff.1 q)
  · rw [count_all h5,h6]

#print axioms check_spec
end Kol.CP
