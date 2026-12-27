import RankPair
import PairBase
import Roots
import RowCore

/-! rank-transfer-at-splits: placing finitely many marked occurrences in later rows. -/
namespace Kol.Place
open Kol.OM Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Function
variable {a b c x y z i j k h q r t d L N : ℕ}

/-- A split at height t: agreement with cut 3 through exactly t bits. -/
def Sp (t y : ℕ) := 3 < y ∧ phs t y = phs t 3 ∧ phs (t+1) y ≠ phs (t+1) 3
/-- The finite heights are unbounded. -/
def Unb := ∀ h, ∃ t ≥ h, ∃ y, Sp t y

lemma left_mono (h : x ≤ y) : left x ≤ left y := by
  have := P_mono h; unfold left; omega
lemma right_mono (h : x ≤ y) : right x ≤ right y := by
  have := P_mono h; unfold right; omega
lemma left_right (h : x ≤ y) : left x ≤ right y := by
  have := P_mono h; unfold left right; omega

lemma left3 (h : 3 ≤ x) : ∀ t, 3 ≤ left^[t] x
  | 0 => h
  | t+1 => by
    rw [iterate_succ_apply']
    have a := left3 h t
    have := left_grows a
    omega

lemma ends (h : x ≤ y) (t : ℕ) : left^[t] x ≤ right^[t] y := by
  induction t with
  | zero => exact h
  | succ t ih => rw [iterate_succ_apply',iterate_succ_apply']; exact left_right ih

/-- Copies of a padded interval, with marks, and copies of the interval with t more bits. -/
lemma pads (ha : 3 ≤ a) (ab : a ≤ b) (hx : 3 ≤ x) (t r : ℕ) :
    At r (left^[t] a) (right^[t] b) (left^[t] x) ↔ At (r+t) a b x := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',
      show r+(t+1) = r+1+t by omega,← ih]
    have a3 := left3 ha t
    have x3 := left3 hx t
    constructor
    · intro h
      obtain ⟨c,c1,e,g⟩ := unpad_at (by omega) (ends ab t) h
      rwa [left_inj c1 (by omega) e] at g
    · exact pad_at (by omega) (ends ab t) (by omega)

lemma one (x : ℕ) : phs 1 x = [x.bodd] := rfl

/-- Moving back across equal letters keeps the marks equal. -/
lemma back {n : ℕ} (w : seg c (c+n) = seg a (a+n)) (e : phs r (c+n) = phs r (a+n)) :
    phs r c = phs r a := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,seg_snoc (by omega),seg_snoc (by omega)] at w
    obtain ⟨w1,w2⟩ := List.append_inj' w rfl
    exact ih w1 ((Dek.phs_step_iff (List.cons.inj w2).1).1 (by simpa only [← Nat.add_assoc] using e))

lemma At.back {u v : ℕ} (h : At q a b c) (lo : a ≤ u) (uv : u ≤ v) (hi : v ≤ b)
    (e : phs r (c+(u-a)) = phs r u) : At r a b c := by
  refine ⟨h.word,Place.back (n := u-a) ?_ (by rwa [Nat.add_sub_cancel' lo])⟩
  have := (h.sub le_rfl lo (uv.trans hi)).word
  rwa [Nat.sub_self,Nat.add_zero,show seg a u = seg a (a+(u-a)) by
    rw [Nat.add_sub_cancel' lo]] at this

/-- Every precision is matched beyond every bound. -/
lemma late (S : Unb) (q N : ℕ) : ∃ x ≥ N, 3 < x ∧ phs q x = phs q 3 := by
  have T : ∃ T, ∀ y < N, ∀ t, Sp t y → t ≤ T := by
    induction N with
    | zero => exact ⟨0,fun y h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨T,h⟩ := ih
      by_cases e : ∃ t, Sp t N
      · obtain ⟨t,ht⟩ := e
        refine ⟨max T t,fun y hy s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hy with l|rfl
        · exact (h y l s hs).trans (le_max_left _ _)
        · refine le_trans ?_ (le_max_right _ _)
          by_contra! l
          exact ht.2.2 (truncBits l hs.2.1)
      · refine ⟨T,fun y hy s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hy with l|rfl
        · exact h y l s hs
        · exact (e ⟨s,hs⟩).elim
  obtain ⟨T,h⟩ := T
  obtain ⟨t,ht,y,s⟩ := S (max q (T+1))
  refine ⟨y,?_,s.1,truncBits (by omega) s.2.1⟩
  by_contra! l
  have := h y l t s
  omega

/-- The word of [a,b], with q bits at its start, occurs in the band W_i. -/
def In (q a b i : ℕ) := ∃ c, left^[i] 3 ≤ c ∧ c+(b-a) ≤ right^[i] 3 ∧ At q a b c

lemma band_step (i : ℕ) : left^[i] 3 ≤ left^[i+1] 3 ∧ right^[i] 3 ≤ right^[i+1] 3 := by
  constructor
  · rw [iterate_succ_apply']; have := left_grows (left3 le_rfl i); omega
  · rw [iterate_succ_apply']; have := le_P (right^[i] 3); unfold right at *; omega

/-- One marked copy of W_i, from a cut x that matches 3. -/
lemma copy (hx : 3 < x) (e : phs (q+i) x = phs (q+i) 3) (hq : r ≤ q)
    (m : At r a b c) (l1 : left^[i] 3 ≤ c) (l2 : c+(b-a) ≤ right^[i] 3) :
    left^[i] x ≤ left^[i] x+(c-left^[i] 3) ∧
    left^[i] x+(c-left^[i] 3)+(b-a) ≤ right^[i] x ∧ At r a b (left^[i] x+(c-left^[i] 3)) := by
  have p := (pads le_rfl le_rfl hx.le i q).2 (⟨by simp [seg_self],e⟩ : At (q+i) 3 3 x)
  have len : left^[i] x+(right^[i] 3-left^[i] 3) ≤ right^[i] x := by
    have gen : ∀ j ≤ i, left^[j] x+(right^[j] 3-left^[j] 3) = right^[j] x := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have w := ((pads le_rfl le_rfl hx.le j (q+(i-j))).2 (⟨by simp [seg_self],by
          rwa [show q+(i-j)+j = q+i by omega]⟩ : At (q+(i-j)+j) 3 3 x))
        have ih := ih (by omega)
        have o := ends (le_refl 3) j
        have par : (left^[j] x).bodd = (left^[j] 3).bodd := by
          have := truncBits (show 1 ≤ q+(i-j) by omega) w.bits
          rw [one,one] at this
          exact (List.cons.inj this).1
        have E1 := E_seg o
        have E2 := E_seg (show left^[j] x ≤ right^[j] x by omega)
        have ww := w.word
        rw [ih] at ww
        rw [par,ww,E1] at E2
        have len := congrArg List.length E2
        rw [length_seg,length_seg] at len
        have m1 := P_mono o
        have m2 := P_mono (show left^[j] x ≤ right^[j] x by omega)
        have g1 := le_P (left^[j] 3)
        have g2 := le_P (left^[j] x)
        have g3 := left3 (le_refl 3) j
        have g4 := left3 hx.le j
        have e1 : left^[j+1] x = P (left^[j] x)-1 := iterate_succ_apply' _ _ _
        have e2 : left^[j+1] 3 = P (left^[j] 3)-1 := iterate_succ_apply' _ _ _
        have e3 : right^[j+1] x = P (right^[j] x)+1 := iterate_succ_apply' _ _ _
        have e4 : right^[j+1] 3 = P (right^[j] 3)+1 := iterate_succ_apply' _ _ _
        rw [e1,e2,e3,e4]
        omega
    exact (gen i le_rfl).le
  have s := (p.weaken hq).sub l1 (by omega : c ≤ c+(b-a)) l2
  exact ⟨by omega,by omega,m.trans s⟩

/-- Copies through a late match lie in two consecutive bands. -/
lemma index (h : 5 ≤ x) : ∃ k ≥ 2, left^[k] 3 ≤ x ∧ x < left^[k+1] 3 := by
  have ex : ∃ k, x < left^[k+1] 3 := ⟨x,by have := grows (le_refl 3) (x+1); omega⟩
  classical
  refine ⟨Nat.find ex,?_,?_,Nat.find_spec ex⟩
  · by_contra! l
    have := Nat.find_spec ex
    have : left^[Nat.find ex+1] 3 ≤ 5 := by
      generalize Nat.find ex = m at l
      interval_cases m <;> decide +kernel
    omega
  · by_cases z : Nat.find ex = 0
    · rw [z]; change 3 ≤ x; omega
    · have := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      omega

lemma band_index (hk : 2 ≤ k) (l1 : left^[k] 3 ≤ x) (l2 : x < left^[k+1] 3) (i : ℕ) :
    left^[i+k] 3 ≤ left^[i] x ∧ right^[i] x ≤ right^[i+(k-1)] 3 := by
  have low : ∀ i, left^[i+k] 3 ≤ left^[i] x := by
    intro i
    induction i with
    | zero => rw [zero_add]; exact l1
    | succ i ih =>
      rw [show i+1+k = i+k+1 by omega,iterate_succ_apply',iterate_succ_apply']
      exact left_mono ih
  have top : x ≤ right^[k-1] 3 := by
    refine l2.le.trans ?_
    obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
    rw [show m+2+1 = m+3 by omega,show m+2-1 = m+1 by omega,iterate_add_apply,
      iterate_add_apply (f := right)]
    have : left^[3] 3 = right^[1] 3 := by decide +kernel
    rw [this]
    exact ends le_rfl m
  refine ⟨low i,?_⟩
  induction i with
  | zero => rw [zero_add]; exact top
  | succ i ih =>
    rw [show i+1+(k-1) = i+(k-1)+1 by omega,iterate_succ_apply',iterate_succ_apply']
    exact right_mono ih

/-- One round: every occurrence at a height at most h moves up by k-1 and by k. -/
lemma round (S : Unb) (q h : ℕ) : ∃ k ≥ 2, ∀ r ≤ q, ∀ i ≤ h, ∀ a b, In r a b i →
    In r a b (i+(k-1)) ∧ In r a b (i+k) := by
  obtain ⟨x,x5,x3,e⟩ := late S (q+h) 5
  obtain ⟨k,k2,l1,l2⟩ := index x5
  refine ⟨k,k2,fun r hr i hi a b ⟨c,c1,c2,m⟩ => ?_⟩
  obtain ⟨d1,d2,d3⟩ := copy x3 (truncBits (by omega : q+i ≤ q+h) e) hr m c1 c2
  obtain ⟨f1,f2⟩ := band_index k2 l1 l2 i
  have s := band_step (i+(k-1))
  rw [show i+(k-1)+1 = i+k by omega] at s
  exact ⟨⟨_,by omega,by omega,d3⟩,⟨_,by omega,by omega,d3⟩⟩

lemma rounds (S : Unb) (q h l : ℕ) : ∃ s ≥ l, ∀ r ≤ q, ∀ i ≤ h, ∀ a b, In r a b i →
    ∀ j, i+s ≤ j+l → j ≤ i+s → In r a b j := by
  induction l with
  | zero =>
    refine ⟨0,le_rfl,fun r _ i _ a b g j h1 h2 => ?_⟩
    rwa [show j = i by omega]
  | succ l ih =>
    obtain ⟨s,sl,H⟩ := ih
    obtain ⟨k,k2,R⟩ := round S q (h+s)
    refine ⟨s+k,by omega,fun r hr i hi a b g j h1 h2 => ?_⟩
    by_cases c : j = i+s+k
    · rw [c]; exact (R r hr (i+s) (by omega) a b (H r hr i hi a b g _ (by omega) le_rfl)).2
    · have := (R r hr (j-(k-1)) (by omega) a b
        (H r hr i hi a b g _ (by omega) (by omega))).1
      rwa [Nat.sub_add_cancel (by omega)] at this

/-- Placement in a common band, for a long interval of heights. -/
theorem common (S : Unb) (q h M : ℕ) : ∃ N, ∀ r ≤ q, ∀ i ≤ h, ∀ a b, In r a b i →
    ∀ j, N ≤ j → j ≤ N+M → In r a b j := by
  obtain ⟨s,sl,H⟩ := rounds S q h (h+M)
  exact ⟨s-M,fun r hr i hi a b g j h1 h2 => H r hr i hi a b g j (by omega) (by omega)⟩

/-! ### Avoiding row boundaries -/

/-- Two marks with a large distance in one band. -/
lemma two_marks (S : Unb) (q : ℕ) : ∃ n c d, left^[n] 3 ≤ c ∧ c+7 ≤ d ∧ d ≤ right^[n] 3 ∧
    phs q c = phs q 3 ∧ phs q d = phs q 3 := by
  obtain ⟨z,z5,-,ez⟩ := late S q 5
  obtain ⟨j,j2,l1,l2⟩ := index z5
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  have top : z ≤ right^[i] 3 := by
    have := (band_index j2 l1 l2 0).2
    simpa using this
  have s := band_step i
  obtain ⟨y,y5,y3,ey⟩ := late S (q+(i+1)) (5+3*(left^[i+1] 3+10))
  obtain ⟨k,k2,m1,m2⟩ := index (by omega : 5 ≤ y)
  have m : At q z z z := ⟨by simp [seg_self],rfl⟩
  obtain ⟨-,a2,a3⟩ := copy y3 ey le_rfl m l1 (by omega)
  obtain ⟨-,b2,b3⟩ := copy y3 (truncBits (by omega : q+i ≤ q+(i+1)) ey) le_rfl m
    (by omega) (by omega)
  have f := band_index k2 m1 m2 (i+1)
  have g := band_index k2 m1 m2 i
  have u := band_step (i+(k-1))
  rw [show i+(k-1)+1 = i+k by omega] at u
  rw [show i+1+(k-1) = i+k by omega] at f
  have w := band_step (i+k)
  rw [show i+k+1 = i+1+k by omega] at w
  refine ⟨i+k,_,_,?_,?_,?_,b3.bits.trans ez,a3.bits.trans ez⟩
  · omega
  · have big := P_extra (left^[i] y)
    have low := grows (by omega : 3 ≤ y) i
    have e : left^[i+1] y = P (left^[i] y)-1 := iterate_succ_apply' _ _ _
    have := left3 (le_refl 3) i
    omega
  · omega

lemma clear_up (l : Kol.u d+3 ≤ x) (r : x+3 ≤ Kol.u (d+1)) (i : ℕ) :
    Kol.u (d+i)+3 ≤ left^[i] x ∧ right^[i] x+3 ≤ Kol.u (d+i+1) := by
  induction i with
  | zero => exact ⟨l,r⟩
  | succ i ih =>
    have e1 : Kol.u (d+(i+1)) = P (Kol.u (d+i)) := iterate_succ_apply' _ _ _
    have e2 : Kol.u (d+(i+1)+1) = P (Kol.u (d+i+1)) := iterate_succ_apply' _ _ _
    have p1 := SQ.P_add3 (Kol.u (d+i))
    have p2 := SQ.P_add3 (right^[i] x)
    have q1 := P_mono ih.1
    have q2 := P_mono ih.2
    rw [iterate_succ_apply',iterate_succ_apply',e1,e2]
    unfold left right at *
    omega

/-- The row that holds a cut. -/
lemma row_of (h : 2 ≤ x) : ∃ d, Kol.u d ≤ x ∧ x < Kol.u (d+1) := by
  have ex : ∃ d, x < Kol.u (d+1) := ⟨x,by have := u_ge (x+1); omega⟩
  classical
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  by_cases z : Nat.find ex = 0
  · rw [z]; exact h
  · have := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega

/-- Matches at distance at least three from all row boundaries, in late rows. -/
theorem clearance (S : Unb) (q N : ℕ) : ∃ d ≥ N, ∃ x > 3, phs q x = phs q 3 ∧
    Kol.u d+3 ≤ x ∧ x+3 ≤ Kol.u (d+1) := by
  obtain ⟨n,c,e,h1,h2,h3,p1,p2⟩ := two_marks S q
  obtain ⟨x,xN,x3,ex⟩ := late S (q+n) (Kol.u (N+1)+3*(right^[n] 3+20))
  have mc : At q c c c := ⟨by simp [seg_self],rfl⟩
  have me : At q e e e := ⟨by simp [seg_self],rfl⟩
  obtain ⟨a1,-,a3⟩ := copy x3 ex le_rfl mc h1 (by omega)
  obtain ⟨-,-,b3⟩ := copy x3 ex le_rfl me (by omega) (by omega)
  have a3 := a3.bits.trans p1
  have b3 := b3.bits.trans p2
  have low := grows x3.le n
  have g3 := left3 (le_refl 3) n
  generalize hv : left^[n] x+(c-left^[n] 3) = v at *
  generalize hw : left^[n] x+(e-left^[n] 3) = w at *
  have u2 := u_ge 0
  obtain ⟨d,d1,d2⟩ := row_of (by omega : 2 ≤ v)
  have dN : N < d := by
    by_contra! l
    have := row_mono (show d+1 ≤ N+1 by omega)
    omega
  have s1 := P_extra (Kol.u d)
  have s2 := P_extra (Kol.u (d+1))
  have e1 : Kol.u (d+1) = P (Kol.u d) := iterate_succ_apply' _ _ _
  have e2 : Kol.u (d+1+1) = P (Kol.u (d+1)) := iterate_succ_apply' _ _ _
  have dd : Kol.u d ≤ Kol.u (d+1) := by rw [e1]; exact le_P _
  have big : 3*(right^[n] 3+20) ≤ Kol.u (d+1) := by omega
  by_cases c1 : v < Kol.u d+3
  · exact ⟨d,by omega,w,by omega,b3,by omega,by omega⟩
  · by_cases c2 : v+3 ≤ Kol.u (d+1)
    · exact ⟨d,by omega,v,by omega,a3,by omega,by omega⟩
    · exact ⟨d+1,by omega,w,by omega,b3,by omega,by omega⟩

/-- The word of [a,b], with r bits at its start, occurs in the row I_i. -/
def InRow (r a b i : ℕ) := ∃ c, Kol.u i ≤ c ∧ c+(b-a) ≤ Kol.u (i+1) ∧ At r a b c

/-- Placement of finitely many marked occurrences in each of M+1 consecutive late rows. -/
theorem placement (S : Unb) (q h M N : ℕ) : ∃ D ≥ N, ∀ r ≤ q, ∀ i ≤ h, ∀ a b, In r a b i →
    ∀ j ≤ M, InRow r a b (D+j) := by
  obtain ⟨T,H⟩ := common S q h M
  obtain ⟨d,dN,x,x3,e,l,g⟩ := clearance S (q+(T+M)) N
  refine ⟨d+T,by omega,fun r hr i hi a b m j hj => ?_⟩
  obtain ⟨c,c1,c2,c3⟩ := H r hr i hi a b m (T+j) (by omega) (by omega)
  obtain ⟨d1,d2,d3⟩ := copy x3 (truncBits (by omega : q+(T+j) ≤ q+(T+M)) e) hr c3 c1 c2
  have u := clear_up l g (T+j)
  rw [show d+(T+j) = d+T+j by omega] at u
  exact ⟨_,by omega,by omega,d3⟩

end Kol.Place
#print axioms Kol.Place.placement
