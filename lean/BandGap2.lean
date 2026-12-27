import BandGap

/-! band-gap-scales, the dichotomy. -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.Near
variable {a b c d u v x y z r s t m n h j N M : ℕ}

lemma start_self (s : ℕ) : Start s (La s) := by
  rw [Start,wid,Nat.add_sub_of_le (LaRb s)]

lemma next (Y : ∃ y, 3 < y ∧ EqCol y 3) (hu : Start s u) : ∃ v, Cons s u v := by
  classical
  have ex : ∃ v, u < v ∧ Start s v := by
    obtain ⟨c,hc,F⟩ := band_recurs Y s (u+1)
    exact ⟨c,by omega,(F 0).word⟩
  obtain ⟨a,b⟩ := Nat.find_spec ex
  exact ⟨_,a,hu,b,fun w l r q => Nat.find_min ex r ⟨l,q⟩⟩

/-- A start of W_s comes from a cut that agrees with 3 through s bits. -/
lemma unpad (ha : 3 ≤ a) (ab : a ≤ b) (t : ℕ) : ∀ r y, 1 ≤ y → At r (left^[t] a) (right^[t] b) y →
    ∃ c, 1 ≤ c ∧ left^[t] c = y ∧ At (r+t) a b c := by
  induction t with
  | zero => exact fun r y hy h => ⟨y,hy,rfl,h⟩
  | succ t ih =>
    intro r y _ h
    simp only [Function.iterate_succ_apply'] at h
    obtain ⟨c,c1,e,g⟩ := unpad_at (by have := left_iter_ge ha t; omega) (pads_le ab t) h
    obtain ⟨d,d1,f,k⟩ := ih (r+1) c c1 g
    exact ⟨d,d1,by rw [Function.iterate_succ_apply',f,e],by rwa [show r+(t+1) = r+1+t by omega]⟩

/-- Every later start of W_s has the whole history of the first, if s ≥ h. -/
theorem full_start (S : ∀ x, 3 < x → phs h x = phs h 3 → EqCol x 3) (hs : h ≤ s)
    (hx : La s < x) (H : Start s x) : Full (La s) (Rb s) x := by
  obtain ⟨c,c1,e,A⟩ := unpad le_rfl le_rfl s 0 x (by omega) (start_at.1 H)
  have c3 : 3 < c := by
    by_contra! q
    have := lm.iterate s q
    rw [e] at this
    exact absurd hx (by unfold La; omega)
  have E := S c c3 (A.weaken (by omega)).bits
  rw [← e]
  exact copy_band c3.le E s

/-- Starts at bounded distances. -/
def Syn (s : ℕ) := ∃ M, ∀ x, ∃ u, x ≤ u ∧ u ≤ x+M ∧ Start s u

lemma Syn.bounded (h : Syn s) : Bounded s := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M+1,fun u v C => ?_⟩
  obtain ⟨w,a,b,q⟩ := hM (u+1)
  by_contra! l
  exact C.gap w (by omega) (by omega) q

lemma Bounded.syn (Y : ∃ y, 3 < y ∧ EqCol y 3) (h : Bounded s) : Syn s := by
  classical
  obtain ⟨M,hM⟩ := h
  refine ⟨La s+M,fun x => ?_⟩
  rcases Nat.le_total x (La s) with l | l
  · exact ⟨La s,l,by omega,start_self s⟩
  · have a := Nat.findGreatest_spec (P := Start s) l (start_self s)
    have b := Nat.findGreatest_le (P := Start s) x
    have c : ∀ k, Nat.findGreatest (Start s) x < k → k ≤ x → ¬ Start s k :=
      fun _ => Nat.findGreatest_is_greatest
    generalize Nat.findGreatest (Start s) x = p at a b c
    obtain ⟨v,C⟩ := next Y a
    have := hM p v C
    have := C.lt
    refine ⟨v,?_,by omega,C.two⟩
    by_contra! q
    exact c v C.lt (by omega) C.two

lemma spread (hx : 3 ≤ x) (t d : ℕ) : left^[t] (x+d) ≤ left^[t] x+2^t*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := Pairs.left_step (show 3 ≤ x+d by omega) t
    rw [← Nat.add_assoc,Nat.mul_succ]; omega

lemma Syn.up (S : ∀ x, 3 < x → phs h x = phs h 3 → EqCol x 3) (hs : h ≤ s) (H : Syn s) (r : ℕ) :
    Syn (s+r) := by
  obtain ⟨M,hM⟩ := H
  refine ⟨La r+2^r+2^r*(La s+1+M),fun x => ?_⟩
  have ex : ∃ i, x ≤ left^[r] (3+i) := ⟨x,by have := left_iter_ge (show 3 ≤ 3+x by omega) r; omega⟩
  have a := Nat.find_spec ex
  have b := Nat.find_min ex (m := Nat.find ex-1)
  generalize Nat.find ex = i at a b
  have up : left^[r] (3+i) ≤ x+La r+2^r := by
    rcases Nat.eq_zero_or_pos i with rfl | q
    · have := Nat.two_pow_pos r
      change La r ≤ _; omega
    · have := b (by omega)
      have := spread (show 3 ≤ 3+(i-1) by omega) r 1
      rw [show 3+(i-1)+1 = 3+i by omega] at this
      omega
  obtain ⟨u,l1,l2,q⟩ := hM (3+i+(La s+1))
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 3+i ≤ u by omega)
  have sp := spread (show 3 ≤ 3+i by omega) r e
  have := Nat.mul_le_mul_left (2^r) (show e ≤ La s+1+M by omega)
  refine ⟨left^[r] (3+i+e),a.trans (lm.iterate r (by omega)),by omega,?_⟩
  have F := full_start S hs (by omega) q
  have := full_pad (by have := La_ge s; omega) (LaRb s) (by omega) F r
  rw [La_add,Rb_add,Nat.add_comm r s] at this
  exact (this 0).word

lemma Syn.down (Y : ∃ y, 3 < y ∧ EqCol y 3) (t : ℕ) : ∃ J, ∀ j ≥ J, Syn j → Syn t := by
  obtain ⟨J,hJ⟩ := shared Y t
  refine ⟨J,fun j hj ⟨M,hM⟩ => ?_⟩
  obtain ⟨q,Q,a,b⟩ := hJ j hj
  have := La_lt j
  refine ⟨M+(q-La j),fun x => ?_⟩
  obtain ⟨u,l1,l2,U⟩ := hM x
  have := ((start_at.1 U).sub (x := q) (z := q+wid t) (by omega) (by omega) b).word
  rw [show q+wid t-q = wid t by omega] at this
  exact ⟨u+(q-La j),by omega,by omega,this.trans Q⟩

/-- Case 1. -/
theorem bounded_case (Y : ∃ y, 3 < y ∧ EqCol y 3)
    (S : ∀ x, 3 < x → phs h x = phs h 3 → EqCol x 3) (hs : h ≤ s) (B : Bounded s) :
    (∀ t, Bounded t) ∧ FiniteHistories := by
  have H := B.syn Y
  constructor
  · intro t
    obtain ⟨J,hJ⟩ := Syn.down Y t
    exact (hJ (s+J) (by omega) (H.up S hs J)).bounded
  · obtain ⟨M,hM⟩ := H
    refine (((Set.finite_Iic (La s+M+1)).image fun x : ℕ => fun n => phs n x).union
      ((List.finite_length_le Bool M).image fun w => fun n => Bf w (phs n (La s)))).subset ?_
    rintro _ ⟨y,rfl⟩
    rcases Nat.lt_or_ge (La s+M+1) y with l | l
    · obtain ⟨u,l1,l2,q⟩ := hM (y-M)
      have F := full_start S hs (by omega) q
      refine .inr ⟨seg u y,?_,?_⟩
      · change (seg u y).length ≤ M
        rw [length_seg]; omega
      · funext n
        change Bf (seg u y) (phs n (La s)) = phs n y
        rw [← (F n).bits,Bf_seg n (by omega)]
    · exact .inl ⟨y,l,rfl⟩

lemma early_gap (s K : ℕ) : ∃ N, ∀ u ≤ K, ∀ v, Cons s u v → v-u < N := by
  have one (u : ℕ) : ∃ N, ∀ v, Cons s u v → v-u < N := by
    by_cases q : ∃ v, Cons s u v
    · obtain ⟨v,C⟩ := q
      refine ⟨v-u+1,fun w D => ?_⟩
      by_contra! l
      exact D.gap v C.lt (by omega) C.two
    · exact ⟨0,fun v C => absurd ⟨v,C⟩ q⟩
  choose f hf using one
  refine ⟨(Finset.range (K+1)).sup f,fun u hu v C => (hf u v C).trans_le ?_⟩
  exact Finset.le_sup (f := f) (Finset.mem_range.2 (by omega))

/-- Case 2, with a constant that does not depend on the band. -/
theorem scales (Y : ∃ y, 3 < y ∧ EqCol y 3)
    (S : ∀ x, 3 < x → phs h x = phs h 3 → EqCol x 3) :
    ∃ C, 1 < C ∧ ∀ s, h ≤ s → ¬ Bounded s → ∃ N, ∀ n ≥ N, ∃ d, n ≤ d ∧ d < C*n ∧ G s d := by
  classical
  obtain ⟨m,hm⟩ := some_two Y
  have m1 := hm.pos
  obtain ⟨z,e,z1,z2⟩ := hm
  have hz : 3 ≤ z := by have := La_ge (m+1); omega
  refine ⟨2^m,Nat.one_lt_two_pow (by omega),fun s hs U => ?_⟩
  -- the copy of W_s in W_{s+m}
  have q1 : La (s+m) ≤ left^[s] z := by
    have := lm.iterate s ((La_lt m).le.trans z1); rwa [La_add] at this
  have q2 : left^[s] z+wid s ≤ Rb (s+m) := by
    have := right_mono z2 s; rwa [Rb_add,← copy_end hz e s] at this
  have Q : Start s (left^[s] z) := (copy_band hz e s 0).word
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le q1
  let f := fun x => left^[m] x+g
  have fs (x : ℕ) (hx : La s < x) (X : Start s x) : Start s (f x) := by
    have F := full_pad (by have := La_ge s; omega) (LaRb s)
      (by have := La_ge s; omega) (full_start S hs hx X) m
    rw [La_add,Rb_add,Nat.add_comm m s] at F
    have := ((F 0).sub (x := left^[s] z) (z := left^[s] z+wid s) q1 (by omega) q2).word
    rw [Nat.add_sub_cancel_left,hg,Nat.add_sub_cancel_left,← hg] at this
    exact this.trans Q
  have fgt (x : ℕ) (hx : 3 ≤ x) : x < f x := by
    have := left_iter_ge hx m; change _ < left^[m] x+g; omega
  obtain ⟨u1,C1⟩ := next Y (start_self s)
  have p1 := C1.lt
  obtain ⟨N0,hN0⟩ := late_recur Y s
  obtain ⟨N,hN⟩ := early_gap s (N0+f u1)
  refine ⟨N,fun n hn => ?_⟩
  -- the first distance of at least n
  have ex : ∃ c, ∃ c', Cons s c c' ∧ n ≤ c'-c := by
    by_contra! no
    exact U ⟨n,fun u v C => (no u v C).le⟩
  obtain ⟨c',C,big⟩ := Nat.find_spec ex
  have least := fun k => Nat.find_min ex (m := k)
  generalize Nat.find ex = c at C big least
  have hc : N0+f u1 < c := by
    by_contra! l
    have := hN c l c' C; omega
  -- the pair whose image surrounds c
  have fu : La s < u1 ∧ Start s u1 ∧ f u1 ≤ c := ⟨p1,C1.two,by omega⟩
  have u1c : u1 ≤ c := by
    have := fgt u1 (by have := La_ge s; omega); omega
  have a := Nat.findGreatest_spec (P := fun u => La s < u ∧ Start s u ∧ f u ≤ c) u1c fu
  have b : ∀ k, Nat.findGreatest (fun u => La s < u ∧ Start s u ∧ f u ≤ c) c < k → k ≤ c →
      ¬ (La s < k ∧ Start s k ∧ f k ≤ c) := fun _ => Nat.findGreatest_is_greatest
  generalize Nat.findGreatest (fun u => La s < u ∧ Start s u ∧ f u ≤ c) c = u at a b
  obtain ⟨a1,a2,a3⟩ := a
  have s3 := La_ge s
  have uc : u < c := (fgt u (by omega)).trans_le a3
  obtain ⟨v,V⟩ := next Y a2
  have uv := V.lt
  have small : v-u < n := by
    by_contra! l
    exact least u uc ⟨v,V,l⟩
  have fv : c < f v := by
    by_contra! l
    exact b v uv ((fgt v (by omega)).le.trans l) ⟨by omega,V.two,l⟩
  have c'v : c' ≤ f v := by
    by_contra! l
    exact C.gap (f v) fv l (fs v (by omega) V.two)
  have sp := spread (show 3 ≤ u by omega) m (v-u)
  rw [Nat.add_sub_of_le uv.le] at sp
  have := Nat.mul_lt_mul_of_pos_left small (show 0 < 2^m by positivity)
  refine ⟨c'-c,big,?_,hN0 c c' (by omega) C⟩
  change c' ≤ left^[m] v+g at c'v
  change left^[m] u+g ≤ c at a3
  omega

/-- **Claim** of band-gap-scales. -/
theorem band_gaps (Y : ∃ y, 3 < y ∧ EqCol y 3)
    (S : ∀ x, 3 < x → phs h x = phs h 3 → EqCol x 3) :
    (∀ s N, ∃ c ≥ N, Start s c) ∧
    (((∀ s, Bounded s) ∧ FiniteHistories) ∨
      ((∀ s ≥ h, ¬ Bounded s) ∧ ∃ C, 1 < C ∧ ∀ s ≥ h, ∃ N, ∀ n ≥ N, ∃ d, n ≤ d ∧ d < C*n ∧ G s d)) ∧
    ¬ ((∀ s, Bounded s) ∧ ∀ s ≥ h, ¬ Bounded s) := by
  refine ⟨fun s N => ?_,?_,fun q => q.2 h le_rfl (q.1 h)⟩
  · obtain ⟨c,hc,F⟩ := band_recurs Y s N
    exact ⟨c,hc,(F 0).word⟩
  · by_cases q : ∃ s ≥ h, Bounded s
    · obtain ⟨s,hs,B⟩ := q
      exact .inl (bounded_case Y S hs B)
    · push Not at q
      obtain ⟨C,C1,hC⟩ := scales Y S
      exact .inr ⟨q,C,C1,fun s hs => hC s hs (q s hs)⟩

/-- The second case holds if one band has unbounded distances, or if K has infinitely many
histories. -/
theorem second_case (Y : ∃ y, 3 < y ∧ EqCol y 3)
    (S : ∀ x, 3 < x → phs h x = phs h 3 → EqCol x 3)
    (q : (∃ s, ¬ Bounded s) ∨ ¬ FiniteHistories) :
    (∀ s ≥ h, ¬ Bounded s) ∧
      ∃ C, 1 < C ∧ ∀ s ≥ h, ∃ N, ∀ n ≥ N, ∃ d, n ≤ d ∧ d < C*n ∧ G s d := by
  rcases (band_gaps Y S).2.1 with ⟨a,b⟩ | g
  · rcases q with ⟨s,q⟩ | q
    · exact absurd (a s) q
    · exact absurd b q
  · exact g

#print axioms band_gaps
#print axioms second_case
end Kol.Band
