import BackForce

/-! marked-endpoints: marked copies tested by a word strictly inside the full pad. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c x y z r q n m N t e l u v : ℕ}

/-- A strictly later copy of (a,b] whose starting column agrees through r bits. -/
def Hit (r a b : ℕ) := ∃ c > a, At r a b c

lemma Hit.sub (h : Hit r a b) (lo : a ≤ x) (xz : x ≤ z) (hi : z ≤ b) : Hit r x z := by
  obtain ⟨c,l,p⟩ := h
  exact ⟨c+(x-a),by omega,p.sub lo xz hi⟩

lemma Hit.weaken (h : Hit r a b) (le : q ≤ r) : Hit q a b := by
  obtain ⟨c,l,p⟩ := h
  exact ⟨c,l,p.weaken le⟩

lemma hit_supply (ab : a ≤ b) : (∀ r, Hit r a b) ↔ Supply a b := by
  constructor
  · intro h r
    obtain ⟨c,l,p⟩ := h r
    exact ⟨c-a,p.shift ab l⟩
  · intro h r
    obtain ⟨d,s⟩ := h r
    exact ⟨a+d,Nat.lt_add_of_pos_right s.pos,(shift_at ab d s.pos).mp s⟩

theorem hit_pad (ha : 1 ≤ a) (ab : a ≤ b) : Hit r (left a) (right b) ↔ Hit (r+1) a b := by
  constructor
  · rintro ⟨y,l,p⟩
    obtain ⟨c,hc,e,s⟩ := unpad_at ha ab p
    refine ⟨c,?_,s⟩
    by_contra! g
    have := P_mono g
    unfold left at *
    omega
  · rintro ⟨c,l,p⟩
    refine ⟨left c,?_,pad_at ha ab (by omega) p⟩
    have := P_lt_iff.mpr l
    have := le_P a
    unfold left; omega

lemma triple_end (h : k x = k (x+1)) : k (x+2) = !k x := by
  have u := no_111 x
  have v := no_222 x
  rw [← h] at u v
  revert u v
  cases k x <;> cases k (x+2) <;> simp

/-- The first decoded cut is max {i | P i ≤ x+1}, the last is min {i | z-1 ≤ P i}. -/
structure Decoded (x z u v : ℕ) : Prop where
  first : P u ≤ x+1
  next : x+1 < P (u+1)
  last : z-1 ≤ P v
  prev : ∀ i < v, P i < z-1

lemma P_next (i : ℕ) : P (i+1) ≤ P i+2 := by
  rw [P_succ]; cases k i <;> simp [val]

/-- One reduction for an arbitrary child word of length at least two. -/
theorem reduce_at (hx : 1 ≤ x) (xz : x+2 ≤ z) (d : Decoded x z u v) :
    1 ≤ u ∧ u ≤ v ∧ ∀ y ≥ 1, At r x z y → ∃ c, At (r+1) u v c ∧ P c+x = y+P u := by
  have f := P_next u
  have hu := d.first
  have hn := d.next
  have hv := d.last
  have uv : u ≤ v := by
    by_contra! g
    have := P_lt_iff.mpr g
    have := d.prev v
    have w := P_mono (show v+1 ≤ u by omega)
    have := P_next v
    omega
  have v1 : 1 ≤ v := by
    by_contra! g
    rw [show v = 0 by omega,show P 0 = 0 by decide] at hv
    omega
  have hp := d.prev (v-1) (by omega)
  have g := P_next (v-1)
  rw [Nat.sub_add_cancel v1] at g
  have u1 : 1 ≤ u := by
    by_contra! g
    rw [show u = 0 by omega,show P (0+1) = 1 by decide] at hn
    omega
  have mono := P_mono uv
  have cl := le_P u
  refine ⟨u1,uv,?_⟩
  · intro y l p
    have left : ∃ x' y', x' < P u ∧ x' ≤ x ∧ y+x' = y'+x ∧ At r x' z y' := by
      by_cases e : P u = x+1
      · exact ⟨x,y,by omega,le_rfl,by omega,p⟩
      have eu : P u = x := by omega
      have run : k x = k (x+1) := by
        have : k u = true := by
          have q := P_succ u
          cases h : k u
          · rw [h] at q; simp [val] at q; omega
          · rfl
        have := (SQ.run_len u).mp this
        rw [eu] at this
        exact this.symm
      have i := p.letter (x := x) le_rfl (by omega)
      have j := p.letter (x := x+1) (by omega) (by omega)
      rw [Nat.sub_self,Nat.add_zero] at i
      rw [Nat.add_sub_cancel_left] at j
      have w := p.left hx (by omega) (by omega) (by
        rw [triple_start (i.trans (run.trans j.symm)) (by omega),triple_start run hx,i])
      exact ⟨x-1,y-1,by omega,by omega,by omega,w⟩
    obtain ⟨x',y',lt,xx,same,p'⟩ := left
    have right : ∃ z', P v < z' ∧ At r x' z' y' := by
      by_cases e : P v = z-1
      · exact ⟨z,by omega,p'⟩
      have ev : P v = z := by omega
      have run : k (z-2) = k (z-2+1) := by
        have : k (v-1) = true := by
          have q := P_succ (v-1)
          rw [Nat.sub_add_cancel v1] at q
          cases h : k (v-1)
          · rw [h] at q; simp [val] at q; omega
          · rfl
        have q := P_succ (v-1)
        rw [Nat.sub_add_cancel v1,this] at q
        simp only [val] at q
        have := (SQ.run_len (v-1)).mp this
        rw [show P (v-1) = z-2 by simp at q; omega] at this
        exact this.symm
      have i := p'.letter (x := z-2) (by omega) (by omega)
      have j := p'.letter (x := z-2+1) (by omega) (by omega)
      rw [show y'+(z-2+1-x') = y'+(z-2-x')+1 by omega] at j
      have s := triple_end (i.trans (run.trans j.symm))
      have t := triple_end run
      rw [show z-2+2 = z by omega] at t
      rw [show y'+(z-2-x')+2 = y'+(z-x') by omega,i,← t] at s
      exact ⟨z+1,by omega,p'.right (by omega) s⟩
    obtain ⟨z',gt,q⟩ := right
    obtain ⟨c,s,hc,_⟩ := q.decode uv lt gt
    exact ⟨c,s,by omega⟩

theorem reduce (hx : 1 ≤ x) (xz : x+2 ≤ z) (d : Decoded x z u v) :
    u ≤ v ∧ (Hit r x z ↔ Hit (r+1) u v) := by
  obtain ⟨u1,uv,h⟩ := reduce_at (r := r) hx xz d
  refine ⟨uv,?_,fun g => ?_⟩
  · rintro ⟨y,l,p⟩
    obtain ⟨c,s,e⟩ := h y (by omega) p
    exact ⟨c,P_lt_iff.mp (by omega),s⟩
  · have := d.first
    have := d.last
    have := P_mono uv
    exact ((hit_pad u1 uv).mpr g).sub (by unfold left; omega) (by omega)
      (by unfold right; omega)

/-- Arbitrarily late copies through r bits. -/
def Far (r a b : ℕ) := ∀ M, ∃ c ≥ M, At r a b c

lemma Far.sub (h : Far r a b) (lo : a ≤ x) (xz : x ≤ z) (hi : z ≤ b) : Far r x z := by
  intro M
  obtain ⟨c,l,p⟩ := h M
  exact ⟨c+(x-a),by omega,p.sub lo xz hi⟩

lemma Far.weaken (h : Far r a b) (le : q ≤ r) : Far q a b := by
  intro M
  obtain ⟨c,l,p⟩ := h M
  exact ⟨c,l,p.weaken le⟩

lemma far_late (ab : a ≤ b) : Far r a b ↔ Late r a b := by
  constructor
  · intro h N
    obtain ⟨c,l,p⟩ := h (N+a+1)
    exact ⟨c-a,by omega,p.shift ab (by omega)⟩
  · intro h M
    obtain ⟨d,l,s⟩ := h M
    exact ⟨a+d,by omega,(shift_at ab d s.pos).mp s⟩

lemma far_strong (ab : a ≤ b) : (∀ r, Far r a b) ↔ Strong a b :=
  forall_congr' fun _ => far_late ab

lemma double (x : ℕ) : P x ≤ 2*x := by
  induction x with
  | zero => decide
  | succ x ih => have := P_next x; omega

lemma far_pad (ha : 1 ≤ a) (ab : a ≤ b) : Far r (left a) (right b) ↔ Far (r+1) a b := by
  constructor
  · intro h M
    obtain ⟨y,l,p⟩ := h (2*M)
    obtain ⟨c,hc,e,s⟩ := unpad_at ha ab p
    have := double c
    exact ⟨c,by unfold left at e; omega,s⟩
  · intro h M
    obtain ⟨c,l,p⟩ := h (M+3)
    refine ⟨left c,?_,pad_at ha ab (by omega) p⟩
    have := left_grows (show 3 ≤ c by omega)
    omega

theorem far_reduce (hx : 1 ≤ x) (xz : x+2 ≤ z) (d : Decoded x z u v) :
    u ≤ v ∧ (Far r x z ↔ Far (r+1) u v) := by
  obtain ⟨u1,uv,h⟩ := reduce_at (r := r) hx xz d
  refine ⟨uv,fun g M => ?_,fun g => ?_⟩
  · obtain ⟨y,l,p⟩ := g (2*M+x+1)
    obtain ⟨c,s,e⟩ := h y (by omega) p
    have := double c
    exact ⟨c,by omega,s⟩
  · have := d.first
    have := d.last
    have := P_mono uv
    exact ((far_pad u1 uv).mpr g).sub (by unfold left; omega) (by omega)
      (by unfold right; omega)

lemma decoded_step (hx : 1 ≤ x) (xz : x+1 ≤ z) :
    Decoded (left (x+1)-1) (right (z-1)+1) x z ∧ left (x+1)-1+2 ≤ right (z-1)+1 := by
  have f := P_next x
  have g := P_lt_iff.mpr (show x < x+1 by omega)
  have h := P_mono (show x ≤ z-1 by omega)
  have i := P_lt_iff.mpr (show z-1 < z by omega)
  have j := le_P x
  unfold left right
  refine ⟨⟨by omega,by omega,by omega,?_⟩,by omega⟩
  intro w l
  have := P_mono (show w ≤ z-1 by omega)
  omega

lemma leftX_pos (ha : 3 ≤ a) (t : ℕ) : a ≤ left^[t] (a+1)-1 := by
  have := grows (show 3 ≤ a+1 by omega) t
  omega

/-- The interior endpoints for a nonempty word. -/
def X (a t : ℕ) := left^[t] (a+1)-1
def Z (b t : ℕ) := right^[t] (b-1)+1

lemma X_succ (ha : 3 ≤ a) : X a (t+1) = left (X a t+1)-1 := by
  have := leftX_pos ha t
  unfold X
  rw [Function.iterate_succ_apply',show left^[t] (a+1)-1+1 = left^[t] (a+1) by omega]

lemma Z_succ : Z b (t+1) = right (Z b t-1)+1 := by
  unfold Z
  rw [Function.iterate_succ_apply',Nat.add_sub_cancel]

theorem X_lt_Z (ha : 3 ≤ a) (ab : a < b) (t : ℕ) : X a t+1 ≤ Z b t := by
  induction t with
  | zero => unfold X Z; simp only [Function.iterate_zero_apply]; omega
  | succ t ih =>
    rw [X_succ ha,Z_succ]
    have := (decoded_step (by have := leftX_pos ha t; unfold X; omega) ih).2
    omega

theorem interior_hit (ha : 3 ≤ a) (ab : a < b) (t r : ℕ) :
    Hit r (X a t) (Z b t) ↔ Hit (r+t) a b := by
  induction t generalizing r with
  | zero =>
    unfold X Z
    simp only [Function.iterate_zero_apply,Nat.add_sub_cancel,Nat.add_zero]
    rw [Nat.sub_add_cancel (by omega)]
  | succ t ih =>
    have d := decoded_step (by have := leftX_pos ha t; unfold X; omega) (X_lt_Z ha ab t)
    have pos : 1 ≤ X a (t+1) := by have := leftX_pos ha (t+1); unfold X; omega
    rw [X_succ ha] at pos ⊢
    rw [Z_succ,(reduce pos d.2 d.1).2,ih,show r+1+t = r+(t+1) by omega]

theorem interior_far (ha : 3 ≤ a) (ab : a < b) (t r : ℕ) :
    Far r (X a t) (Z b t) ↔ Far (r+t) a b := by
  induction t generalizing r with
  | zero =>
    unfold X Z
    simp only [Function.iterate_zero_apply,Nat.add_sub_cancel,Nat.add_zero]
    rw [Nat.sub_add_cancel (by omega)]
  | succ t ih =>
    have d := decoded_step (by have := leftX_pos ha t; unfold X; omega) (X_lt_Z ha ab t)
    have pos : 1 ≤ X a (t+1) := by have := leftX_pos ha (t+1); unfold X; omega
    rw [X_succ ha] at pos ⊢
    rw [Z_succ,(far_reduce pos d.2 d.1).2,ih,show r+1+t = r+(t+1) by omega]

/-- The furthest endpoint of an ordinary later match. -/
noncomputable def E (x : ℕ) : ℕ∞ := ⨆ z : {z // x ≤ z ∧ Hit 0 x z}, (z.1 : ℕ∞)

lemma hit_self (x : ℕ) : Hit 0 x x := ⟨x+1,by omega,by simp [seg_self],rfl⟩

lemma le_E (xz : x ≤ z) : (z : ℕ∞) ≤ E x ↔ Hit 0 x z := by
  constructor
  · intro h
    by_contra no
    have up : E x ≤ ((z-1 : ℕ) : ℕ∞) := by
      apply iSup_le
      rintro ⟨w,xw,hw⟩
      apply Nat.cast_le.mpr
      by_contra! g
      change z-1 < w at g
      exact no (hw.sub le_rfl xz (by omega))
    have q := Nat.cast_le.mp (h.trans up)
    have : x < z := by
      by_contra! g
      exact no (by rw [show z = x by omega]; exact hit_self x)
    omega
  · intro h
    exact le_iSup (fun z : {z // x ≤ z ∧ Hit 0 x z} => (z.1 : ℕ∞)) ⟨z,xz,h⟩

lemma self_le_E (x : ℕ) : (x : ℕ∞) ≤ E x := (le_E le_rfl).mpr (hit_self x)

lemma E_mono : Monotone E := by
  intro x y xy
  apply iSup_le
  rintro ⟨w,xw,hw⟩
  by_cases h : y ≤ w
  · exact (le_E h).mpr (hw.sub xy h le_rfl)
  · exact (Nat.cast_le.mpr (by omega : w ≤ y)).trans (self_le_E y)

/-- The interior test. -/
theorem interior (ha : 3 ≤ a) (ab : a < b) (t : ℕ) :
    (Z b t : ℕ∞) ≤ E (X a t) ↔ Hit t a b := by
  rw [le_E (by have := X_lt_Z ha ab t; omega),interior_hit ha ab,Nat.zero_add]

lemma pads_le (ab : a ≤ b) (t : ℕ) : left^[t] a ≤ right^[t] b := by
  induction t with
  | zero => exact ab
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := P_mono ih
    have e : left (left^[t] a) = P (left^[t] a)-1 := rfl
    have f : right (right^[t] b) = P (right^[t] b)+1 := rfl
    omega

theorem full_far (ha : 3 ≤ a) (ab : a ≤ b) (t r : ℕ) :
    Far r (left^[t] a) (right^[t] b) ↔ Far (r+t) a b := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      far_pad (by have := grows ha t; omega) (pads_le ab t),ih,show r+1+t = r+(t+1) by omega]

/-- Decoding of iterated pads on either side. -/
theorem full_at (ha : 3 ≤ a) (ab : a ≤ b) (t r : ℕ) (hy : 1 ≤ y ∨ 1 ≤ t)
    (h : At r (left^[t] a) (right^[t] b) y) : ∃ c, 1 ≤ c ∧ left^[t] c = y ∧ At (r+t) a b c := by
  induction t generalizing r y with
  | zero => exact ⟨y,by omega,rfl,h⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
    obtain ⟨d,hd,e,p⟩ := unpad_at (by have := grows ha t; omega) (pads_le ab t) h
    obtain ⟨c,hc,f,g⟩ := ih (r+1) (Or.inl hd) p
    exact ⟨c,hc,by rw [Function.iterate_succ_apply',f,e],by
      rwa [show r+(t+1) = r+1+t by omega]⟩

/-- Full padding tests the same property. -/
theorem full_test (ha : 3 ≤ a) (ab : a ≤ b) (t r : ℕ) :
    Hit r (left^[t] a) (right^[t] b) ↔ Hit (r+t) a b := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    have lo := pads_le ab t
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      hit_pad (by have := grows ha t; omega) lo,ih,show r+1+t = r+(t+1) by omega]

/-- Formula (1), testing the empty word through t+1 bits. -/
theorem empty (ha : 3 ≤ a) (t : ℕ) :
    ((right^[t] (P a)+1 : ℕ) : ℕ∞) ≤ E (left^[t] (P a)-1) ↔ Hit (t+1) a a := by
  have pa := le_P a
  have h := interior (show 3 ≤ P a-1 by
    have := left_grows ha; unfold left at this; omega) (show P a-1 < P a+1 by omega) t
  unfold X Z at h
  rw [Nat.sub_add_cancel (by omega),Nat.add_sub_cancel] at h
  rw [h]
  exact hit_pad (by omega) le_rfl

#print axioms reduce
#print axioms interior
#print axioms empty
end Kol.Pairs
