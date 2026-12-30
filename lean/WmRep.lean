import KolakoskiCore.Theorems
import KolakoskiCore.DZBack
import KolakoskiCore.BlockDiscLemma2
import Mathlib.Tactic

/-!
# structure/self-reading-model, Section 2: the repair of one block (Lemma 1)

`gad a b p` is the gadget of nine letters between the letters a and b, with odd sum if and only if p holds.
`repair` (Lemma 1): a word R of even length l ≥ 128 without a triple and without five alternating letters is
turned into words U(β) of the same length, by changes at three places.
-/

namespace Kol.Wm
open List

/-! ### The gadget -/

/-- The nine letters ā ā w b̄ b̄. -/
def gad (a b p : Bool) : List Bool :=
  if p = b then [!a,!a,a,a,!a,a,b,!b,!b] else [!a,!a,a,!a,a,!a,b,!b,!b]

lemma gad_length (a b p : Bool) : (gad a b p).length = 9 := by
  unfold gad; split_ifs <;> rfl

lemma gad_sum (a b p : Bool) : (valsum (gad a b p)).bodd = p := by
  revert a b p; decide

/-- No three equal neighbours. -/
def NoT (w : List Bool) : Prop := ∀ i < w.length, i+2 < w.length →
  ¬ (w.getD i false = w.getD (i+1) false ∧ w.getD (i+1) false = w.getD (i+2) false)

instance (w : List Bool) : Decidable (NoT w) := by unfold NoT; infer_instance

lemma gad_noT (a b p : Bool) : NoT (gad a b p) := by revert a b p; decide

lemma getD_left {u v : List Bool} {i : ℕ} (h : i < u.length) : (u++v).getD i false = u.getD i false :=
  List.getD_append _ _ _ _ h

lemma getD_right {u v : List Bool} {i : ℕ} (h : u.length ≤ i) :
    (u++v).getD i false = v.getD (i-u.length) false := List.getD_append_right _ _ _ _ h

/-- Two words without triples can be joined where the letters differ. -/
lemma NoT.append {u v : List Bool} (hu : NoT u) (hv : NoT v) (u0 : 0 < u.length)
    (h : u.getD (u.length-1) false ≠ v.getD 0 false) : NoT (u++v) := by
  intro i _ hi e
  rw [length_append] at hi
  rcases lt_or_ge (i+2) u.length with a | a
  · rw [getD_left (by omega),getD_left (by omega),getD_left (by omega)] at e
    exact hu i (by omega) a e
  rcases lt_or_ge (i+1) u.length with b | b
  · have : i+2 = u.length := by omega
    have e := e.2
    rw [getD_left b,getD_right a,this,Nat.sub_self,show i+1 = u.length-1 by omega] at e
    exact h e
  rcases lt_or_ge i u.length with c | c
  · have e := e.1
    rw [getD_left c,getD_right b,show i+1-u.length = 0 by omega,show i = u.length-1 by omega] at e
    exact h e
  · rw [getD_right c,getD_right b,getD_right a,show i+1-u.length = i-u.length+1 by omega,
      show i+2-u.length = i-u.length+2 by omega] at e
    exact hv _ (by omega) (by omega) e

lemma NoT.take {w : List Bool} (h : NoT w) (n : ℕ) : NoT (w.take n) := by
  intro i _ hi e
  rw [length_take] at hi
  have g : ∀ j, j < n → (w.take n).getD j false = w.getD j false := fun j hj => by
    simp [List.getD_eq_getElem?_getD,hj]
  rw [g _ (by omega),g _ (by omega),g _ (by omega)] at e
  exact h i (by omega) (by omega) e

lemma getD_drop' (w : List Bool) (n j : ℕ) : (w.drop n).getD j false = w.getD (n+j) false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_drop]

lemma NoT.drop {w : List Bool} (h : NoT w) (n : ℕ) : NoT (w.drop n) := by
  intro i _ hi e
  rw [length_drop] at hi
  rw [getD_drop',getD_drop',getD_drop'] at e
  exact h (n+i) (by omega) (by omega) e

/-! ### The balance two steps lower -/

/-- #2 − #1 two steps below w, with the first letters c and b. -/
def G (c b : Bool) (w : List Bool) : ℤ := d (E c (E b w))

lemma d_app (u v : List Bool) : d (u++v) = d u+d v := by
  rw [BD.d_eq,BD.d_eq,BD.d_eq,count_append,length_append]; push_cast; ring

lemma d_E_not (c : Bool) (w : List Bool) : d (E (!c) w) = -d (E c w) := by
  rw [E_not_map,d_map_not]

lemma G_not (c b : Bool) (w : List Bool) : G (!c) b w = -G c b w := d_E_not _ _

lemma G_xor (c e b : Bool) (w : List Bool) : G (c ^^ e) b w = if e then -G c b w else G c b w := by
  cases e
  · simp
  · simp [G_not]

lemma G_append (c b : Bool) (u v : List Bool) :
    G c b (u++v) = G c b u+G (c ^^ (valsum u).bodd) (b ^^ u.length.bodd) v := by
  unfold G; rw [E_append,E_append,d_app,length_E]

lemma G_one (c b x : Bool) : |G c b [x]| ≤ 2 := by revert c b x; decide

lemma G_le (c b : Bool) (w : List Bool) : |G c b w| ≤ 2*w.length := by
  induction w generalizing c b with
  | nil => simp [G,E,d]
  | cons x w ih =>
    rw [← singleton_append,G_append]
    have := G_one c b x
    have := ih (c ^^ (valsum [x]).bodd) (b ^^ [x].length.bodd)
    have := abs_add_le (G c b [x]) (G (c ^^ (valsum [x]).bodd) (b ^^ [x].length.bodd) w)
    have l : (([x]++w).length : ℤ) = 1+w.length := by rw [length_append,length_singleton]; push_cast; rfl
    rw [l]; linarith

/-- The pivot: a place in the middle where the sum is about one half of the whole. -/
lemma pivot {f : ℕ → ℤ} {l : ℕ} (hl : 43 ≤ l) (f0 : f 0 = 0) (st : ∀ i < l, |f (i+1)-f i| ≤ 2) :
    ∃ s, 22 ≤ s ∧ s+21 ≤ l ∧ |2*f s-f l| ≤ 90 := by
  have lip : ∀ i j, i ≤ j → j ≤ l → |f j-f i| ≤ 2*((j:ℤ)-i) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => intro _; simp
    | succ j h ih =>
      intro hj
      have a := ih (by omega)
      have b := st j (by omega)
      have := abs_add_le (f (j+1)-f j) (f j-f i)
      rw [sub_add_sub_cancel] at this
      push_cast; linarith
  obtain ⟨t,ht,h⟩ : ∃ t ≤ l, |2*f t-f l| ≤ 2 := by
    -- the first place where half of the sum is reached
    rcases le_total 0 (f l) with p | p
    · have ex : ∃ t, f l ≤ 2*f t := ⟨l,by linarith⟩
      classical
      have a := Nat.find_spec ex
      have le : Nat.find ex ≤ l := Nat.find_le (by linarith)
      rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
      · refine ⟨_,le,?_⟩
        rw [z] at a ⊢; rw [f0] at a ⊢; rw [abs_le]; constructor <;> linarith
      · have b := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
        have c := abs_le.1 (st (Nat.find ex-1) (by omega))
        rw [show Nat.find ex-1+1 = Nat.find ex by omega] at c
        push Not at b
        rcases le_or_gt (2*f (Nat.find ex)-f l) 2 with e | e
        · exact ⟨_,le,abs_le.2 ⟨by linarith,e⟩⟩
        · exact ⟨Nat.find ex-1,by omega,abs_le.2 ⟨by linarith [c.2],by linarith⟩⟩
    · have ex : ∃ t, 2*f t ≤ f l := ⟨l,by linarith⟩
      classical
      have a := Nat.find_spec ex
      have le : Nat.find ex ≤ l := Nat.find_le (by linarith)
      rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
      · refine ⟨_,le,?_⟩
        rw [z] at a ⊢; rw [f0] at a ⊢; rw [abs_le]; constructor <;> linarith
      · have b := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
        have c := abs_le.1 (st (Nat.find ex-1) (by omega))
        rw [show Nat.find ex-1+1 = Nat.find ex by omega] at c
        push Not at b
        rcases le_or_gt (-2) (2*f (Nat.find ex)-f l) with e | e
        · exact ⟨_,le,abs_le.2 ⟨e,by linarith⟩⟩
        · exact ⟨Nat.find ex-1,by omega,abs_le.2 ⟨by linarith,by linarith [c.1]⟩⟩
  have fin : ∀ s, |f s-f t| ≤ 44 → |2*f s-f l| ≤ 90 := fun s hs => by
    rw [abs_le] at hs h ⊢; constructor <;> linarith [hs.1,hs.2,h.1,h.2]
  rcases lt_or_ge t 22 with a | a
  · refine ⟨22,le_rfl,by omega,fin _ ((lip t 22 a.le (by omega)).trans ?_)⟩
    push_cast; linarith [Int.natCast_nonneg t]
  rcases le_or_gt t (l-21) with b | b
  · exact ⟨t,a,by omega,fin _ (by simp)⟩
  · refine ⟨l-21,by omega,by omega,fin _ ?_⟩
    rw [abs_sub_comm]
    refine (lip (l-21) t b.le ht).trans ?_
    omega

/-! ### Lemma 1 -/

/-- (12)^6. -/
def twelve : List Bool := [false,true,false,true,false,true,false,true,false,true,false,true]

/-- What Lemma 1 says about the repaired words U(β) of a word R of length l. The changes are at the places
[0,21), [s,s+9) and [l−11,l). -/
structure Rep (R : List Bool) (s : ℕ) (U : Bool → List Bool) : Prop where
  s1 : 22 ≤ s
  s2 : s+21 ≤ R.length
  len : ∀ β, (U β).length = R.length
  same : ∀ β i, 21 ≤ i → i < s ∨ s+9 ≤ i → i+11 < R.length → (U β).getD i false = R.getD i false
  noT : ∀ β, NoT (U β)
  even : ∀ β, (valsum (U β)).bodd = false
  begin : ∀ β i, i < 12 → (U β).getD i false = i.bodd
  begin2 : ∀ β, (U β).getD 12 false = false ∧ (U β).getD 13 false = false
  last : ∀ β, (U β).getD (R.length-1) false = true ∧ (U β).getD (R.length-2) false = true
  coin : ∀ β, (valsum (((U β).drop 12).take 9)).bodd = β
  mid : ∀ β β' i, 21 ≤ i → i+11 < R.length → (U β).getD i false = (U β').getD i false
  bal : ∀ β, |G false false (U β)| ≤ 254
  alt : ∀ β i, 12 ≤ i → i+8 ≤ R.length → ∃ j, i ≤ j ∧ j < i+7 ∧ (U β).getD j false = (U β).getD (j+1) false

theorem repair {R : List Bool} (l1 : 128 ≤ R.length) (hR : NoT R)
    (ha : ∀ i, i+5 ≤ R.length → ∃ j, i ≤ j ∧ j < i+4 ∧ R.getD j false = R.getD (j+1) false) :
    ∃ s U, Rep R s U := by
  obtain ⟨s,s1,s2,hs⟩ := pivot (f := fun i => G false false (R.take i)) (by omega : 43 ≤ R.length)
    (by simp [G,d]) (fun i hi => by
      rw [List.take_add_one,List.getElem?_eq_getElem hi,Option.toList_some,G_append,add_sub_cancel_left]
      exact G_one _ _ _)
  simp only [List.take_length] at hs
  -- the five parts of R
  set R1 := R.take 21 with r1
  set R2 := (R.drop 21).take (s-21) with r2
  set X := (R.drop s).take 9 with rx
  set R3 := (R.drop (s+9)).take (R.length-20-s) with r3
  set R4 := R.drop (R.length-11) with r4
  have L1 : R1.length = 21 := by rw [r1,length_take]; omega
  have L2 : R2.length = s-21 := by rw [r2,length_take,length_drop]; omega
  have LX : X.length = 9 := by rw [rx,length_take,length_drop]; omega
  have L3 : R3.length = R.length-20-s := by rw [r3,length_take,length_drop]; omega
  have L4 : R4.length = 11 := by rw [r4,length_drop]; omega
  have e12 : R.take s = R1++R2 := by
    rw [r1,r2,← List.take_add,show 21+(s-21) = s by omega]
  have e34 : R.drop (s+9) = R3++R4 := by
    rw [r3,r4,show R.drop (R.length-11) = (R.drop (s+9)).drop (R.length-20-s) by
      rw [List.drop_drop]; congr 1; omega,List.take_append_drop]
  have e : R = R1++R2++X++(R3++R4) := by
    rw [← e12,← e34,rx,← List.take_add,List.take_append_drop]
  have g2 : ∀ i < s-21, R2.getD i false = R.getD (21+i) false := fun i hi => by
    rw [r2,← getD_drop']; simp [List.getD_eq_getElem?_getD,hi]
  have g3 : ∀ i < R.length-20-s, R3.getD i false = R.getD (s+9+i) false := fun i hi => by
    rw [r3,← getD_drop']; simp [List.getD_eq_getElem?_getD,hi]
  -- the patches
  set Y := gad (R.getD (s-1) false) (R.getD (s+9) false) (!(valsum X).bodd) with y
  set S1 : Bool → List Bool := fun β => twelve++gad true (R.getD 21 false) β with y1
  set M := R2++Y++R3 with mm
  set S4 : Bool → List Bool := fun β =>
    gad (R.getD (R.length-12) false) true ((valsum (S1 β)).bodd ^^ (valsum M).bodd)++[true,true] with y4
  have K1 : ∀ β, (S1 β).length = 21 := fun β => by rw [y1]; simp only [length_append,gad_length]; rfl
  have KY : Y.length = 9 := gad_length _ _ _
  have KM : M.length = R.length-32 := by rw [mm,length_append,length_append,L2,KY,L3]; omega
  have K4 : ∀ β, (S4 β).length = 11 := fun β => by rw [y4]; simp only [length_append,gad_length]; rfl
  set U : Bool → List Bool := fun β => S1 β++(M++S4 β) with u
  have LU : ∀ β, (U β).length = R.length := fun β => by
    rw [u]; simp only [length_append,K1,KM,K4]; omega
  have U1 : ∀ β i, i < 21 → (U β).getD i false = (S1 β).getD i false := fun β i hi =>
    getD_left (by rw [K1]; exact hi)
  have UM : ∀ β i, 21 ≤ i → i+11 < R.length → (U β).getD i false = M.getD (i-21) false := fun β i a b => by
    rw [u]; simp only []
    rw [getD_right (by rw [K1]; exact a),K1,getD_left (by rw [KM]; omega)]
  have U4 : ∀ β i, R.length ≤ i+11 → (U β).getD i false = (S4 β).getD (i+11-R.length) false := fun β i a => by
    rw [u]; simp only []
    rw [getD_right (by rw [K1]; omega),K1,getD_right (by rw [KM]; omega),KM]
    congr 1; omega
  have M2 : ∀ i, 21 ≤ i → i < s → M.getD (i-21) false = R.getD i false := fun i a b => by
    rw [mm,append_assoc,getD_left (by rw [L2]; omega),g2 _ (by omega)]; congr 1; omega
  have MY : ∀ i, s ≤ i → i < s+9 → M.getD (i-21) false = Y.getD (i-s) false := fun i a b => by
    rw [mm,append_assoc,getD_right (by rw [L2]; omega),getD_left (by rw [KY,L2]; omega),L2]
    congr 1; omega
  have M3 : ∀ i, s+9 ≤ i → i+11 < R.length → M.getD (i-21) false = R.getD i false := fun i a b => by
    rw [mm,getD_right (by rw [length_append,L2,KY]; omega),length_append,L2,KY,g3 _ (by omega)]
    congr 1; omega
  have same : ∀ β i, 21 ≤ i → i < s ∨ s+9 ≤ i → i+11 < R.length → (U β).getD i false = R.getD i false := by
    intro β i a b c
    rw [UM β i a c]
    rcases b with b | b
    · exact M2 i a b
    · exact M3 i b c
  have gd : ∀ a b p, (gad a b p).getD 0 false = !a ∧ (gad a b p).getD 1 false = !a ∧
      (gad a b p).getD 7 false = !b ∧ (gad a b p).getD 8 false = !b := by decide
  have sg : ∀ b β i, i < 9 → (twelve++gad true b β).getD (12+i) false = (gad true b β).getD i false :=
    fun b β i _ => by rw [getD_right (by change 12 ≤ _; omega)]; congr 1; change 12+i-12 = i; omega
  refine ⟨s,U,s1,s2,LU,same,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · -- no triple
    intro β
    have n2 : NoT R2 := (hR.drop 21).take _
    have n3 : NoT R3 := (hR.drop (s+9)).take _
    have a1 : NoT (S1 β) := by
      rw [y1]; exact (by decide : ∀ b β, NoT (twelve++gad true b β)) _ β
    have a4 : NoT (S4 β) := by
      rw [y4]; exact (by decide : ∀ a p, NoT (gad a true p++[true,true])) _ _
    have aM : NoT M := by
      rw [mm]
      refine ((n2.append (gad_noT _ _ _) (by omega) ?_).append n3 (by rw [length_append]; omega) ?_)
      · rw [L2,g2 _ (by omega),(gd _ _ _).1,show 21+(s-21-1) = s-1 by omega]; simp
      · rw [length_append,L2,KY,getD_right (by omega),L2,show s-21+9-1-(s-21) = 8 by omega,
          (gd _ _ _).2.2.2,g3 0 (by omega)]; simp
    refine a1.append (aM.append a4 (by omega) ?_) (by rw [K1]; omega) ?_
    · rw [KM,show R.length-32-1 = R.length-12-21 by omega,M3 _ (by omega) (by omega),y4]
      simp only []
      rw [getD_left (by rw [gad_length]; omega),(gd _ _ _).1]; simp
    · have z : M.getD 0 false = R.getD 21 false := M2 21 le_rfl (by omega)
      have z' : (S1 β).getD (21-1) false = !(R.getD 21 false) := by
        rw [y1]; exact (sg _ β 8 (by omega)).trans (gd _ _ _).2.2.2
      rw [K1,z',getD_left (u := M) (by omega),z]; simp
  · intro β
    change (valsum (S1 β++(M++S4 β))).bodd = false
    rw [valsum_append (S1 β),valsum_append M,Nat.bodd_add,Nat.bodd_add]
    have : (valsum (S4 β)).bodd = ((valsum (S1 β)).bodd ^^ (valsum M).bodd) := by
      rw [y4]; simp only []
      rw [valsum_append,Nat.bodd_add,gad_sum]
      simp [valsum,val]
    rw [this]; cases (valsum (S1 β)).bodd <;> cases (valsum M).bodd <;> rfl
  · intro β i hi
    rw [U1 β i (by omega),y1]; simp only []
    rw [getD_left (show i < twelve.length from hi)]
    interval_cases i <;> rfl
  · intro β
    rw [U1 β 12 (by omega),U1 β 13 (by omega),y1]; simp only []
    exact ⟨(sg _ β 0 (by omega)).trans (gd _ _ _).1,(sg _ β 1 (by omega)).trans (gd _ _ _).2.1⟩
  · intro β
    rw [U4 β _ (by omega),U4 β _ (by omega),show R.length-1+11-R.length = 10 by omega,
      show R.length-2+11-R.length = 9 by omega,y4]; simp only []
    rw [getD_right (by rw [gad_length]; omega),getD_right (by rw [gad_length]),gad_length]
    exact ⟨rfl,rfl⟩
  · intro β
    have : ((U β).drop 12).take 9 = gad true (R.getD 21 false) β := by
      rw [u,y1]; simp only []
      rw [append_assoc,List.drop_left' (i := 12) (rfl : twelve.length = 12),List.take_left' (gad_length _ _ _)]
    rw [this,gad_sum]
  · intro β β' i a b
    rw [UM β i a b,UM β' i a b]
  · -- the balance
    intro β
    have b1 := G_le false false (S1 β)
    have b1' := G_le false false R1
    have bX : ∀ c b, |G c b X| ≤ 18 := fun c b => (G_le c b X).trans (by rw [LX]; norm_num)
    have bY : ∀ c b, |G c b Y| ≤ 18 := fun c b => (G_le c b Y).trans (by rw [KY]; norm_num)
    have b4 : ∀ c b, |G c b (S4 β)| ≤ 22 := fun c b => (G_le c b _).trans (by rw [K4]; norm_num)
    have b4' : ∀ c b, |G c b R4| ≤ 22 := fun c b => (G_le c b _).trans (by rw [L4]; norm_num)
    rw [K1] at b1; rw [L1] at b1'
    -- the word with the new middle
    have n1 : |G false false (R1++(R2++Y++R3++R4))| ≤ 126 := by
      have q1 : G false false R = G false false (R1++R2)+G (false ^^ (valsum (R1++R2)).bodd)
          (false ^^ (R1++R2).length.bodd) X+
          G (false ^^ (valsum (R1++R2++X)).bodd) (false ^^ (R1++R2++X).length.bodd) (R3++R4) := by
        conv_lhs => rw [e]
        rw [G_append,G_append]
      have q2 : G false false (R1++(R2++Y++R3++R4)) = G false false (R1++R2)+
          G (false ^^ (valsum (R1++R2)).bodd) (false ^^ (R1++R2).length.bodd) Y+
          G (false ^^ (valsum (R1++R2++Y)).bodd) (false ^^ (R1++R2++Y).length.bodd) (R3++R4) := by
        rw [show R1++(R2++Y++R3++R4) = R1++R2++Y++(R3++R4) by simp only [append_assoc],G_append,G_append]
      have p : (false ^^ (valsum (R1++R2++Y)).bodd) = !(false ^^ (valsum (R1++R2++X)).bodd) := by
        rw [valsum_append,valsum_append (R1++R2) X,Nat.bodd_add,Nat.bodd_add,y,gad_sum]
        cases (valsum (R1++R2)).bodd <;> cases (valsum X).bodd <;> rfl
      have p' : (R1++R2++Y).length = (R1++R2++X).length := by simp only [length_append,KY,LX]
      rw [p,p',G_not] at q2
      have a := abs_le.1 (bX (false ^^ (valsum (R1++R2)).bodd) (false ^^ (R1++R2).length.bodd))
      have b := abs_le.1 (bY (false ^^ (valsum (R1++R2)).bodd) (false ^^ (R1++R2).length.bodd))
      rw [e12] at hs
      have c := abs_le.1 hs
      rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
    have n2 : |G false false (S1 β++(R2++Y++R3++R4))| ≤ 210 := by
      rw [G_append] at n1 ⊢
      rw [L1] at n1; rw [K1]
      rw [G_xor] at n1 ⊢
      have a := abs_le.1 b1; have b := abs_le.1 b1'; have c := abs_le.1 n1
      push_cast at a b
      rw [abs_le]
      split_ifs at c ⊢ <;> constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
    rw [u,mm]; simp only []
    rw [show S1 β++(R2++Y++R3++S4 β) = S1 β++(R2++Y++R3)++S4 β by simp only [append_assoc],G_append]
    rw [show S1 β++(R2++Y++R3++R4) = S1 β++(R2++Y++R3)++R4 by simp only [append_assoc],G_append] at n2
    have a := abs_le.1 (b4 (false ^^ (valsum (S1 β++(R2++Y++R3))).bodd)
      (false ^^ (S1 β++(R2++Y++R3)).length.bodd))
    have b := abs_le.1 (b4' (false ^^ (valsum (S1 β++(R2++Y++R3))).bodd)
      (false ^^ (S1 β++(R2++Y++R3)).length.bodd))
    have c := abs_le.1 n2
    rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
  · -- pairs
    intro β i i1 i2
    have p12 : (U β).getD 12 false = (U β).getD 13 false := by
      rw [U1 β 12 (by omega),U1 β 13 (by omega),y1]; simp only []
      exact (sg _ β 0 (by omega)).trans ((gd _ _ _).1.trans
        ((gd _ _ _).2.1.symm.trans (sg _ β 1 (by omega)).symm))
    have p19 : (U β).getD 19 false = (U β).getD 20 false := by
      rw [U1 β 19 (by omega),U1 β 20 (by omega),y1]; simp only []
      exact (sg _ β 7 (by omega)).trans ((gd _ _ _).2.2.1.trans
        ((gd _ _ _).2.2.2.symm.trans (sg _ β 8 (by omega)).symm))
    have ps : (U β).getD s false = (U β).getD (s+1) false := by
      rw [UM β _ (by omega) (by omega),UM β _ (by omega) (by omega),MY _ (by omega) (by omega),
        MY _ (by omega) (by omega),show s-s = 0 by omega,show s+1-s = 1 by omega]
      exact (gd _ _ _).1.trans (gd _ _ _).2.1.symm
    have ps7 : (U β).getD (s+7) false = (U β).getD (s+7+1) false := by
      rw [UM β _ (by omega) (by omega),UM β _ (by omega) (by omega),MY _ (by omega) (by omega),
        MY _ (by omega) (by omega),show s+7-s = 7 by omega,show s+7+1-s = 8 by omega]
      exact (gd _ _ _).2.2.1.trans (gd _ _ _).2.2.2.symm
    have t4 : ∀ j, j < 9 → (U β).getD (R.length-11+j) false =
        (gad (R.getD (R.length-12) false) true ((valsum (S1 β)).bodd ^^ (valsum M).bodd)).getD j false :=
      fun j hj => by
        rw [U4 β _ (by omega),show R.length-11+j+11-R.length = j by omega,y4]; simp only []
        rw [getD_left (by rw [gad_length]; exact hj)]
    have pl : (U β).getD (R.length-11) false = (U β).getD (R.length-11+1) false := by
      have := t4 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this,t4 1 (by omega)]; exact (gd _ _ _).1.trans (gd _ _ _).2.1.symm
    have pl7 : (U β).getD (R.length-11+7) false = (U β).getD (R.length-11+7+1) false := by
      rw [t4 7 (by omega),add_assoc,t4 (7+1) (by omega)]
      exact (gd _ _ _).2.2.1.trans (gd _ _ _).2.2.2.symm
    have zone : ∀ j, 21 ≤ j → (j+5 ≤ s ∨ s+9 ≤ j) → j+5+11 ≤ R.length →
        ∃ m, j ≤ m ∧ m < j+4 ∧ (U β).getD m false = (U β).getD (m+1) false := fun j a b c => by
      obtain ⟨m,m1,m2,m3⟩ := ha j (by omega)
      exact ⟨m,m1,m2,by rw [same β m (by omega) (by omega) (by omega),
        same β (m+1) (by omega) (by omega) (by omega),m3]⟩
    rcases Nat.lt_or_ge 12 i with a | a
    swap; · exact ⟨12,by omega,by omega,p12⟩
    rcases Nat.lt_or_ge 19 i with b | b
    swap; · exact ⟨19,by omega,by omega,p19⟩
    rcases Nat.lt_or_ge s i with c | c
    swap
    · by_cases h : s < i+7
      · exact ⟨s,c,h,ps⟩
      · obtain ⟨m,m1,m2,m3⟩ := zone (i+1) (by omega) (by omega) (by omega)
        exact ⟨m,by omega,by omega,m3⟩
    rcases Nat.lt_or_ge (s+7) i with d | d
    swap; · exact ⟨s+7,by omega,by omega,ps7⟩
    rcases Nat.lt_or_ge (R.length-11) i with f | f
    swap
    · by_cases h : R.length-11 < i+7
      · exact ⟨_,f,h,pl⟩
      · obtain ⟨m,m1,m2,m3⟩ := zone (i+1) (by omega) (by omega) (by omega)
        exact ⟨m,by omega,by omega,m3⟩
    exact ⟨R.length-11+7,by omega,by omega,pl7⟩

end Kol.Wm
#print axioms Kol.Wm.repair
