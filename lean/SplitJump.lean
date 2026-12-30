import NearConverse
import BandReverse

/-! results/returns/split-return-jumps, "One more bit at cut 3". `Heights false` is the set F of the note
and `Heights true` is R. The bands are [A i, Breaks.B i]. -/
namespace Kol.Jump
open Kol.Breaks Kol.Near Kol.Seeds Kol.ReturnGaps Filter Topology

/-! ### The record argument -/

lemma records {F : ℕ → Prop} {h₀ : ℕ} (inf : ∀ N, ∃ n ≥ N, F n) (miss : ∀ N, ∃ n ≥ N, ¬F n) :
    ∃ a ≥ h₀, ¬F a ∧ ∀ N, ∃ t L, N < t ∧ a < t ∧ 1 ≤ L ∧ ¬F (t-1) ∧ (∀ i < L, F (t+i)) ∧
      ∀ s, a ≤ s → s < t → ¬∀ i < L+1, F (s+i) := by
  classical
  by_cases big : ∀ L N, ∃ x ≥ N, ∀ i < L, F (x+i)
  · obtain ⟨a,ha,na⟩ := miss h₀
    refine ⟨a,ha,na,fun N => ?_⟩
    obtain ⟨p,hp,np⟩ := miss (N+1)
    have ex : ∃ x, a ≤ x ∧ ∀ i < p+1, F (x+i) := by
      obtain ⟨x,h,g⟩ := big (p+1) a; exact ⟨x,h,g⟩
    obtain ⟨hx,run⟩ := Nat.find_spec ex
    have low := fun m => Nat.find_min (H := ex) (m := m)
    generalize Nat.find ex = x at *
    have ne : x ≠ a := fun e => na (by simpa [e] using run 0 (by omega))
    have px : p < x := by
      by_contra! l
      exact np (by simpa [show x+(p-x) = p by omega] using run (p-x) (by omega))
    refine ⟨x,p+1,by omega,by omega,by omega,fun f => ?_,run,fun s hs sx g => ?_⟩
    · refine low (x-1) (by omega) ⟨by omega,fun i hi => ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | l
      · exact f
      · rw [show x-1+i = x+(i-1) by omega]; exact run _ (by omega)
    · exact low s sx ⟨hs,fun i hi => g i (by omega)⟩
  · push Not at big
    have one : ∀ N, ∃ x ≥ N, ∀ i < 1, F (x+i) := by
      intro N
      obtain ⟨n,h,g⟩ := inf N
      exact ⟨n,h,fun i hi => by rwa [show n+i = n by omega]⟩
    have ex : ∃ L, ∃ N, ∀ x ≥ N, ∃ i, i < L ∧ ¬F (x+i) := big
    obtain ⟨N0,fin⟩ := Nat.find_spec ex
    have low := fun m => Nat.find_min (H := ex) (m := m)
    generalize Nat.find ex = L at *
    have L2 : 2 ≤ L := by
      by_contra! l
      obtain ⟨x,h,g⟩ := one N0
      obtain ⟨i,hi,f⟩ := fin x h
      exact f (g i (by omega))
    have often : ∀ N, ∃ x ≥ N, ∀ i < L-1, F (x+i) := by
      intro N
      by_contra! g
      exact low (L-1) (by omega) ⟨N,g⟩
    obtain ⟨a,ha,na⟩ := miss (max h₀ N0)
    refine ⟨a,(le_max_left _ _).trans ha,na,fun N => ?_⟩
    obtain ⟨p,hp,np⟩ := miss (max N a)
    obtain ⟨x,hx,run⟩ := often (p+1)
    have e2 : ∃ t, t ≤ x ∧ ∀ j, t ≤ j → j ≤ x → F j :=
      ⟨x,le_rfl,fun j h1 h2 => by
        have := run 0 (by omega)
        rwa [show x+0 = j by omega] at this⟩
    obtain ⟨tx,back⟩ := Nat.find_spec e2
    have lw := fun m => Nat.find_min (H := e2) (m := m)
    generalize Nat.find e2 = t at *
    have pt : p < t := by
      by_contra! l
      exact np (back p l (by omega))
    have m1 := le_max_left N a
    have m2 := le_max_right N a
    refine ⟨t,L-1,by omega,by omega,by omega,fun f => ?_,fun i hi => ?_,fun s hs _ g => ?_⟩
    · refine lw (t-1) (by omega) ⟨by omega,fun j h1 h2 => ?_⟩
      rcases (show j = t-1 ∨ t ≤ j by omega) with rfl | l
      · exact f
      · exact back j l h2
    · rcases le_or_gt (t+i) x with l | l
      · exact back _ (by omega) l
      · rw [show t+i = x+(t+i-x) by omega]; exact run _ (by omega)
    · obtain ⟨i,hi,f⟩ := fin s (((le_max_right _ _).trans ha).trans hs)
      exact f (g i (by omega))

/-- Two adjacent precisions straddle one threshold. If missing heights move by κ(q)-1 and κ(q), then κ
jumps by almost q infinitely often. -/
theorem crossing {F : ℕ → Prop} {κ : ℕ → ℕ} {h₀ Q : ℕ} (inf : ∀ N, ∃ n ≥ N, F n)
    (miss : ∀ N, ∃ n ≥ N, ¬F n) (grow : ∀ M, ∃ q, M < κ q) (pos : ∀ q ≥ Q, 1 ≤ κ q)
    (shift : ∀ q ≥ Q, ∀ h ≥ h₀, h < q → ¬F h → ¬F (h+κ q-1) ∧ ¬F (h+κ q)) :
    ∃ a ≥ h₀, ∀ N, ∃ q, N < q ∧ κ (q-1) < κ q ∧ κ (q-1)+q ≤ κ q+a := by
  classical
  obtain ⟨a,ha,na,rec⟩ := records (h₀ := h₀) inf miss
  refine ⟨a,ha,fun N => ?_⟩
  let Z := max (max Q N) a + 1
  obtain ⟨t,L,ht,at',hL,nt,run,no⟩ := rec (a + (Finset.range (Z+1)).sup κ)
  have ex := grow (t-a)
  have big := Nat.find_spec ex
  have low := fun m => Nat.find_min (H := ex) (m := m)
  generalize Nat.find ex = q at *
  have Zq : Z < q := by
    by_contra! l
    have := Finset.le_sup (f := κ) (Finset.mem_range.mpr (show q < Z+1 by omega))
    omega
  have z1 : Q < Z := by omega
  have z2 : N < Z := by omega
  have z3 : a < Z := by omega
  have b1 := low (q-1) (by omega)
  have b0 := pos (q-1) (by omega)
  have c1 : t+L ≤ a+κ q-1 := by
    by_contra! l
    apply (shift q (by omega) a ha (by omega) na).1
    rw [show a+κ q-1 = t+(a+κ q-1-t) by omega]; exact run _ (by omega)
  have b2 : q-1 ≤ t+L-κ (q-1) := by
    by_contra! l
    apply no (t-κ (q-1)) (by omega) (by omega)
    intro i hi
    by_contra f
    obtain ⟨g1,g2⟩ := shift (q-1) (by omega) (t-κ (q-1)+i) (by omega) (by omega) f
    rcases (show i < L ∨ i = L by omega) with l | rfl
    · apply g2
      rw [show t-κ (q-1)+i+κ (q-1) = t+i by omega]; exact run i l
    · apply g1
      rw [show t-κ (q-1)+i+κ (q-1)-1 = t+(i-1) by omega]; exact run _ (by omega)
  exact ⟨q,by omega,by omega,by omega⟩

/-! ### Moving a missing height -/
variable {m s t : Bool} {h i j n q u y z : ℕ}

lemma in_band (hu : 3 < u) : ∃ i, 1 ≤ i ∧ A i ≤ u ∧ u ≤ Breaks.B i := by
  obtain ⟨j,l,a,b⟩ := locate (show A 1 ≤ u by rw [show A 1 = 4 by decide]; omega)
  exact ⟨j,l,a,(b.le.trans (inc (show j+1 < j+2 by omega)).le).trans (overlap j l)⟩

/-- Reflection in a complementary copy of a band. -/
lemma reflect (hz : 3 < z) (hit : Hit true (i+n) z) (l : A i ≤ u) (r : u ≤ Breaks.B i) :
    ∃ v, 3 < v ∧ ∀ m ≤ n, phs m v = Seeds.flip (phs m u) := by
  have big := (both_diverge (show 3 ≤ z by omega) i).1
  have uv := (middle_bounds z i).1.trans (middle_bounds z i).2
  refine ⟨left^[i] z+Breaks.B i-u,by omega,fun m hm => ?_⟩
  have p := (lift_iff (n := m) hz).mp (smaller hit (show i+m ≤ i+n by omega) |> fun g => by
    rwa [Nat.add_comm] at g)
  exact (Band.mirror_marks p.word uv l r m).mp p.hist

def DeepComplement := ∀ n, ∃ z, 3 < z ∧ Hit true n z

lemma flip_flip (w : Word) : Seeds.flip (Seeds.flip w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [Seeds.flip] using ih

lemma target_not (s : Bool) (n : ℕ) : Seeds.flip (target s n) = target (!s) n := by
  cases s <;> simp [target,flip_flip]

theorem swap (d : DeepComplement) (p : Heights s h) : Heights (!s) h := by
  obtain ⟨u,hu,h1,h2⟩ := p
  obtain ⟨i,_,a,b⟩ := in_band hu
  obtain ⟨z,hz,g⟩ := d (i+(h+1))
  obtain ⟨v,hv,f⟩ := reflect hz g a b
  refine ⟨v,hv,?_,fun bad => h2 ?_⟩
  · change phs h v = _
    rw [f h (by omega),h1,target_not]
  · change phs (h+1) v = _ at bad
    rw [f (h+1) le_rfl,← target_not] at bad
    have := congrArg Seeds.flip bad
    rwa [flip_flip,flip_flip] at this

/-- Complementary matches at arbitrary precision give F = R. -/
theorem same_heights (d : DeepComplement) : Heights false h ↔ Heights true h :=
  ⟨swap d,swap d⟩

/-- An ordinary split at h+j moves a cut inside band j. -/
lemma transport (p : Heights false (h+j)) (hy : 3 < y) (l : A j ≤ y) (r : y ≤ Breaks.B j)
    (g : Hit t (h+1) y) : Heights t h := by
  obtain ⟨f,gf,rfl⟩ := route le_rfl l r
  obtain ⟨y',a,b,c⟩ := transfer_down gf p (by omega)
  rw [Nat.add_sub_cancel] at b c
  have g0 := smaller g (Nat.le_succ h)
  exact ⟨y',by omega,b.symm.trans g0,fun bad => c (Eq.trans g (Eq.symm bad))⟩

/-! ### The search -/

/-- A match under the chosen rule: ordinary only (m = false) or either orientation (m = true). -/
def Ok (m : Bool) (q y : ℕ) := 3 < y ∧ ∃ t, (t = true → m = true) ∧ Hit t q y

noncomputable def d (m : Bool) (q : ℕ) := sInf {y | Ok m q y}

def Exists' (m : Bool) := ∀ q, ∃ y, Ok m q y
def Diverges (m : Bool) := ∀ N, ∃ Q, ∀ q ≥ Q, N < d m q

lemma d_ok (e : Exists' m) (q : ℕ) : Ok m q (d m q) := Nat.sInf_mem (s := {y | Ok m q y}) (e q)
lemma d_le (h : Ok m q y) : d m q ≤ y := Nat.sInf_le h

lemma exists_of_large (F : Large false) : Exists' m := by
  intro q
  obtain ⟨i,l,y,a,b,_⟩ := F q
  exact ⟨y,a,false,by simp,smaller b l⟩

lemma one_sign (e1 : ∀ n, ∃ t, (t = true → m = true) ∧ Hit t n y) :
    ∃ t, (t = true → m = true) ∧ ∀ n, Hit t n y := by
  by_cases f : ∀ n, Hit false n y
  · exact ⟨false,by simp,f⟩
  push Not at f
  obtain ⟨n,f⟩ := f
  have h (r : ℕ) : (true = true → m = true) ∧ Hit true (n+r) y := by
    obtain ⟨t,a,b⟩ := e1 (n+r)
    cases t
    · exact (f (smaller b (by omega))).elim
    · exact ⟨a,b⟩
  exact ⟨true,(h 0).1,fun r => smaller (h r).2 (by omega)⟩

/-- A missing positive height excludes exact ties of both kinds. -/
theorem no_tie (F : Large false) (miss : ¬Heights false h) (hy : 3 < y) :
    ¬∀ n, Hit t n y := by
  intro tie
  have y5 : 5 ≤ y := by
    by_contra! l
    obtain rfl : y = 4 := by omega
    have := tie 3
    revert this
    unfold Hit target
    cases t <;> decide +kernel
  have back : ∀ h, Heights t h → Heights false h := by
    cases t
    · exact fun _ h => h
    · exact fun _ => (same_heights fun n => ⟨y,hy,tie n⟩).mpr
  obtain ⟨k,k2,a,b⟩ := locate (show A 2 ≤ y by rw [show A 2 = 5 by decide]; exact y5)
  obtain ⟨⟨l1,r1⟩,l2,r2⟩ := twice a b k2
  have step (h : ℕ) (g : ¬Heights false h) : ¬Heights false (h+(k-1)) ∧ ¬Heights false (h+k) :=
    ⟨fun p => g (back _ (transport p hy l1 r1 (tie _))),
      fun p => g (back _ (transport p hy l2 r2 (tie _)))⟩
  have all (n : ℕ) : ∀ r ≤ n, ¬Heights false (h+n*(k-1)+r) := by
    induction n with
    | zero => intro r hr; obtain rfl : r = 0 := by omega
              simpa using miss
    | succ n ih =>
      intro r hr
      rcases (show r ≤ n ∨ r = n+1 by omega) with l | rfl
      · have := (step _ (ih r l)).1
        rwa [show h+n*(k-1)+r+(k-1) = h+(n+1)*(k-1)+r by ring] at this
      · have := (step _ (ih n le_rfl)).2
        rwa [show h+n*(k-1)+n+k = h+(n+1)*(k-1)+(n+1) by
          rw [Nat.add_mul]; omega] at this
  obtain ⟨i,hi,p⟩ := F (h+(k-1)*(k-1))
  have hd := Nat.div_add_mod (i-h) (k-1)
  have hm := Nat.mod_lt (i-h) (show 0 < k-1 by omega)
  have hq : k-1 ≤ (i-h)/(k-1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  apply all ((i-h)/(k-1)) ((i-h)%(k-1)) (by omega)
  rw [Nat.mul_comm] at hd
  rwa [show h+(i-h)/(k-1)*(k-1)+(i-h)%(k-1) = i by omega]

/-- If no later cut is an exact tie, the first positions diverge. -/
theorem diverges_of (e : Exists' m)
    (nt : ∀ y, 3 < y → ∀ t, (t = true → m = true) → ¬∀ n, Hit t n y) : Diverges m := by
  intro N
  induction N with
  | zero => exact ⟨0,fun q _ => by have := (d_ok e q).1; omega⟩
  | succ N ih =>
    obtain ⟨Q,hQ⟩ := ih
    by_cases l : N+1 ≤ 3
    · exact ⟨0,fun q _ => by have := (d_ok e q).1; omega⟩
    have : ¬∀ n, ∃ t, (t = true → m = true) ∧ Hit t n (N+1) := by
      intro g
      obtain ⟨t,a,f⟩ := one_sign g
      exact nt _ (by omega) t a f
    push Not at this
    obtain ⟨n,hn⟩ := this
    refine ⟨max Q n,fun q hq => ?_⟩
    have h1 := hQ q (by omega)
    by_contra! l'
    obtain ⟨_,t,a,b⟩ := d_ok e q
    rw [show d m q = N+1 by omega] at b
    exact hn t a (smaller b (by omega))

theorem diverges (F : Large false) (miss : ¬Heights false h) : Diverges m :=
  diverges_of (exists_of_large F) fun _ hy _ _ => no_tie F miss hy

/-- At high precision the orientation used by the search has the heights of F. -/
lemma used (m : Bool) : ∃ Q, ∀ q ≥ Q, ∀ y, Ok m q y →
    ∃ t, (t = true → m = true) ∧ Hit t q y ∧ ∀ h, Heights t h → Heights false h := by
  by_cases dc : DeepComplement
  · refine ⟨0,fun q _ y ⟨_,t,a,b⟩ => ⟨t,a,b,fun h => ?_⟩⟩
    cases t
    · exact fun p => p
    · exact (same_heights dc).mpr
  · unfold DeepComplement at dc
    push Not at dc
    obtain ⟨n,hn⟩ := dc
    refine ⟨n,fun q hq y ⟨hy,t,a,b⟩ => ⟨t,a,b,fun h => ?_⟩⟩
    cases t
    · exact fun p => p
    · exact (hn y hy (smaller b hq)).elim

/-! ### The jump -/

lemma B_mono : StrictMono Breaks.B := by
  apply strictMono_nat_of_lt_succ
  intro i
  change right^[i] 3 < right^[i+1] 3
  rw [Function.iterate_succ_apply']
  exact Nat.lt_succ_of_le (le_P _)

lemma B_ge (i : ℕ) : 3+i ≤ Breaks.B i := (both_diverge le_rfl i).2

lemma B_ex (y : ℕ) : ∃ j, 1 ≤ j ∧ y ≤ Breaks.B j := ⟨y+1,by omega,by have := B_ge (y+1); omega⟩

open Classical in
/-- k(q) = 1 + the least j ≥ 1 with d(q) ≤ B_j. -/
noncomputable def band (m : Bool) (q : ℕ) := 1+Nat.find (B_ex (d m q))

lemma band_spec (m : Bool) (q : ℕ) : 2 ≤ band m q ∧ d m q ≤ Breaks.B (band m q-1) ∧
    ∀ j, 1 ≤ j → j < band m q-1 → Breaks.B j < d m q := by
  classical
  unfold band
  have s := Nat.find_spec (B_ex (d m q))
  have l := fun j => Nat.find_min (H := B_ex (d m q)) (m := j)
  generalize Nat.find (B_ex (d m q)) = r at *
  refine ⟨by omega,by rw [Nat.add_sub_cancel_left]; exact s.2,fun j h1 h2 => ?_⟩
  by_contra! g
  exact l j (by omega) ⟨h1,g⟩

lemma B_step (i : ℕ) : 4*Breaks.B i < 3*Breaks.B (i+1) := by
  change 4*Breaks.B i < 3*right^[i+1] 3
  rw [Function.iterate_succ_apply']
  change _ < 3*(P (Breaks.B i)+1)
  have := P_growth (Nat.zero_le (Breaks.B i))
  rw [P_zero] at this
  omega

lemma B_far (i r : ℕ) : (4/3:ℝ)^r*Breaks.B i ≤ Breaks.B (i+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (4*Breaks.B (i+r) : ℝ) ≤ 3*Breaks.B (i+r+1) := by exact_mod_cast (B_step (i+r)).le
    rw [pow_succ,← Nat.add_assoc]
    nlinarith

lemma d_mono (e : Exists' m) (q : ℕ) : d m q ≤ d m (q+1) := by
  obtain ⟨a,t,b,c⟩ := d_ok e (q+1)
  exact d_le ⟨a,t,b,smaller c (Nat.le_succ q)⟩

/-- The claim of the note, for either search rule. -/
theorem jump (F : Large false) (miss : ¬Heights false h) (m : Bool) :
    ∃ a ≥ 1, ∀ N, ∃ q > N, Heights false (q-1) ∧ band m (q-1)+q ≤ band m q+a ∧
      band m (q-1) < band m q ∧ (4/3:ℝ)^((q:ℤ)-a-1) < (d m q : ℝ)/d m (q-1) := by
  have e : Exists' m := exists_of_large F
  have dv : Diverges m := diverges F miss
  obtain ⟨Q1,use⟩ := used m
  obtain ⟨Q2,far⟩ := dv (Breaks.B 1)
  have three (q : ℕ) (hq : Q2 ≤ q) : 3 ≤ band m q := by
    have s := band_spec m q
    by_contra! l
    have t := far q hq
    rw [show band m q-1 = 1 by omega] at s
    omega
  have shift (q : ℕ) (hq : max Q1 Q2 ≤ q) (h : ℕ) (hl : h < q)
      (n : ¬Heights false h) : ¬Heights false (h+band m q-1) ∧ ¬Heights false (h+band m q) := by
    have t3 := three q (by omega)
    obtain ⟨_,s1,s2⟩ := band_spec m q
    have o := d_ok e q
    obtain ⟨t,_,g,back⟩ := use q (by omega) _ o
    have lo := s2 (band m q-2) (by omega) (by omega)
    have ov := overlap (band m q-2) (by omega)
    rw [show band m q-2+2 = band m q by omega] at ov
    have am := inc.monotone (show band m q-1 ≤ band m q by omega)
    have bm := B_mono.monotone (show band m q-1 ≤ band m q by omega)
    have g := smaller g (show h+1 ≤ q by omega)
    refine ⟨fun p => n (back h ?_),fun p => n (back h ?_)⟩
    · rw [show h+band m q-1 = h+(band m q-1) by omega] at p
      exact transport p o.1 (by omega) s1 g
    · exact transport p o.1 (by omega) (by omega) g
  have grow (M : ℕ) : ∃ q, M < band m q := by
    obtain ⟨Q,hQ⟩ := dv (Breaks.B M)
    refine ⟨Q,?_⟩
    by_contra! l
    have s := (band_spec m Q).2.1
    have := B_mono.monotone (show band m Q-1 ≤ M by omega)
    have := hQ Q le_rfl
    omega
  have holes (N : ℕ) : ∃ n ≥ N, ¬Heights false n := by
    obtain ⟨Q,hQ⟩ := dv (Breaks.B N)
    let q := max (max Q (h+1)) (max Q1 Q2)
    have s := (band_spec m q).2.1
    have b : N < band m q := by
      by_contra! l
      have := B_mono.monotone (show band m q-1 ≤ N by omega)
      have := hQ q (by omega)
      omega
    exact ⟨h+band m q,by omega,(shift q (by omega) h (by omega) miss).2⟩
  obtain ⟨a,ha,cr⟩ := crossing (h₀ := 1) (Q := max Q1 Q2) F holes grow
    (fun q _ => by have := (band_spec m q).1; omega) (fun q hq h _ => shift q hq h)
  refine ⟨a,ha,fun N => ?_⟩
  obtain ⟨q,hq,lt,le⟩ := cr (max N (max Q1 Q2))
  have b3 := (band_spec m (q-1)).1
  have c3 := three q (by omega)
  have dl : d m (q-1) < d m q := by
    by_contra! l
    have e1 : d m (q-1) = d m q := by
      have := d_mono e (q-1)
      rw [show q-1+1 = q by omega] at this
      omega
    have : band m (q-1) = band m q := by unfold band; simp only [e1]
    omega
  refine ⟨q,by omega,?_,le,lt,?_⟩
  · obtain ⟨hy,t,tm,g⟩ := d_ok e (q-1)
    obtain ⟨t',_,g',back⟩ := use (q-1) (by omega) _ (d_ok e (q-1))
    refine back _ ⟨d m (q-1),hy,g',fun bad => ?_⟩
    rw [show q-1+1 = q by omega] at bad
    have := d_le (m := m) ⟨hy,t',by assumption,bad⟩
    omega
  · have up := (band_spec m (q-1)).2.1
    have lo := (band_spec m q).2.2 (band m q-2) (by omega) (by omega)
    have pos : (0:ℝ) < d m (q-1) := by exact_mod_cast (show 0 < d m (q-1) by have := (d_ok e (q-1)).1; omega)
    rw [lt_div_iff₀ pos]
    have g := B_far (band m (q-1)-1) (band m q-2-(band m (q-1)-1))
    rw [show band m (q-1)-1+(band m q-2-(band m (q-1)-1)) = band m q-2 by omega] at g
    have x : (4/3:ℝ)^((q:ℤ)-a-1) ≤ (4/3:ℝ)^(band m q-2-(band m (q-1)-1)) := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have y1 : (d m (q-1):ℝ) ≤ Breaks.B (band m (q-1)-1) := by exact_mod_cast up
    have y2 : (Breaks.B (band m q-2):ℝ) < d m q := by exact_mod_cast lo
    have pp : (0:ℝ) < (4/3:ℝ)^((q:ℤ)-a-1) := by positivity
    calc _ ≤ (4/3:ℝ)^(band m q-2-(band m (q-1)-1))*Breaks.B (band m (q-1)-1) :=
          mul_le_mul x y1 pos.le (by positivity)
      _ ≤ _ := g
      _ < _ := y2

/-- Jumps of size (4/3)^(q-a-1) exclude a finite exponential rate. -/
lemma rate_absurd {f : ℕ → ℕ} {a : ℕ} (dp : ∀ r, 0 < f r)
    (jp : ∀ N : ℕ, ∃ q : ℕ, q > N ∧ (4/3:ℝ)^((q:ℤ)-a-1) < (f q : ℝ)/f (q-1)) (c : ℝ) :
    ¬Tendsto (fun q : ℕ => Real.log (f q)/q) atTop (𝓝 c) := by
  intro lim
  set l := Real.log (4/3) with hl
  have l0 : 0 < l := Real.log_pos (by norm_num)
  have ev := (Metric.tendsto_atTop.mp lim) (l/8) (by positivity)
  obtain ⟨N,hN⟩ := ev
  obtain ⟨M,hM⟩ := exists_nat_gt (4*(l*(a+1)+|c|+l)/l)
  obtain ⟨q,hq,r⟩ := jp (max (N+1) M)
  have q1 := hN q (by omega)
  have q2 := hN (q-1) (by omega)
  rw [Real.dist_eq,abs_lt] at q1 q2
  have dp (r : ℕ) : (0:ℝ) < f r := by exact_mod_cast dp r
  have lg := Real.log_lt_log (by positivity) r
  rw [Real.log_zpow,Real.log_div (dp _).ne' (dp _).ne',← hl] at lg
  push_cast at lg
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have qm : (0:ℝ) < ((q-1:ℕ):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  have qe : ((q-1:ℕ):ℝ) = q-1 := by rw [Nat.cast_sub (by omega)]; simp
  have u : Real.log (f q) < (c+l/8)*q := by
    rw [← div_lt_iff₀ qp]; linarith
  have v : (c-l/8)*(q-1) < Real.log (f (q-1)) := by
    rw [← qe,← lt_div_iff₀ qm]; linarith
  have g : 4*(l*(a+1)+|c|+l) < q*l := by
    rw [← div_lt_iff₀ l0]
    exact hM.trans (by exact_mod_cast (show M < q by omega))
  have := le_abs_self c
  nlinarith

/-- The search has no finite exponential rate if a height is missing. -/
theorem no_rate (F : Large false) (miss : ¬Heights false h) (m : Bool) (c : ℝ) :
    ¬Tendsto (fun q : ℕ => Real.log (d m q)/q) atTop (𝓝 c) := by
  obtain ⟨a,_,jp⟩ := jump F miss m
  refine rate_absurd (a := a)
    (fun r => by have := (d_ok (m := m) (exists_of_large F) r).1; omega) (fun N => ?_) c
  obtain ⟨q,hq,_,_,_,r⟩ := jp N
  exact ⟨q,hq,r⟩

/-- Divergence of the search gives unbounded ordinary heights. -/
theorem large_of (e : Exists' m) (dv : Diverges m) : Large false := by
  have split (n : ℕ) : ∃ i ≥ n, ∃ t, Heights t i ∧ Hit t n (d m n) := by
    obtain ⟨hy,t,a,b⟩ := d_ok e n
    have ex : ∃ r, ¬Hit t (n+r) (d m n) := by
      by_contra! g
      obtain ⟨Q,hQ⟩ := dv (d m n)
      have := hQ (n+Q) (by omega)
      exact absurd (d_le ⟨hy,t,a,g Q⟩) (by omega)
    classical
    have s := Nat.find_spec ex
    have l := fun j => Nat.find_min (H := ex) (m := j)
    generalize Nat.find ex = r at *
    have r0 : r ≠ 0 := by rintro rfl; exact s b
    refine ⟨n+(r-1),by omega,t,⟨d m n,hy,?_,?_⟩,b⟩
    · by_contra g; exact l (r-1) (by omega) g
    · rwa [show n+(r-1)+1 = n+r by omega]
  by_cases dc : DeepComplement
  · intro n
    obtain ⟨i,l,t,p,_⟩ := split n
    cases t
    · exact ⟨i,l,p⟩
    · exact ⟨i,l,(same_heights dc).mpr p⟩
  · unfold DeepComplement at dc
    push Not at dc
    obtain ⟨n0,hn⟩ := dc
    intro n
    obtain ⟨i,l,t,p,g⟩ := split (max n n0)
    cases t
    · exact ⟨i,by omega,p⟩
    · exact (hn _ (d_ok e _).1 (smaller g (by omega))).elim

/-- If the first returns exist, diverge and have a finite exponential rate, every height occurs, and so
does every smooth word. -/
theorem rate_full (e : Exists' m) (dv : Diverges m) {c : ℝ}
    (lim : Tendsto (fun q : ℕ => Real.log (d m q)/q) atTop (𝓝 c)) :
    (∀ h, Heights false h) ∧ Universal := by
  have F := large_of e dv
  have all : ∀ h, Heights false h := by
    by_contra! g
    obtain ⟨h,g⟩ := g
    exact no_rate F g m c lim
  exact ⟨all,ordinary_full.mpr ⟨0,0,fun a _ => ⟨a,le_rfl,le_rfl,all a⟩⟩⟩

#print axioms rate_full
#print axioms crossing
#print axioms no_tie
#print axioms jump
end Kol.Jump
