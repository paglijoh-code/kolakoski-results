import UqEight
import UqExch

/-!
# structure/unique-or-repeated, Theorem 6: first repeats are recent

* `Lb h w`: h is the birth height of w.
* `Sw N z`: the sites with the N-type of site 0, for 1 ≤ N ≤ ∞.
* `Nr S j`: j is the first site of S on the right of site 0.
* `RS R x S`: S ≤ R in the note. `RD R k x S`: S ≤ R and S − b ≥ 7 + k in the note.
* `theorem_six_a`: the first claim, for the law Q.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open Kol.Fx (gw)
open DZ.Ray (R)

/-! ### Geometric tails -/

noncomputable def thk (k : ℕ) : ℝ := 1/3*(4*(2/3)^k-(1/3)^k)

lemma thk_bounds (k : ℕ) : 0 ≤ thk k ∧ thk k ≤ 1 := by
  have p : (1/3:ℝ)^k ≤ (2/3)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have q : (0:ℝ) < (1/3)^k := by positivity
  unfold thk
  refine ⟨by linarith,?_⟩
  rcases k with _ | k
  · norm_num
  · have : (2/3:ℝ)^(k+1) ≤ 2/3 := by
      rw [pow_succ]; have := pow_le_one₀ (n := k) (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num); linarith
    linarith

theorem tail {f : ℕ → ℝ} (h : Rel f) (k T : ℕ) :
    ∑ t ∈ (Finset.range T).filter (k ≤ ·), f (7+t) ≤ thk k*∑ t ∈ Finset.range T, f (7+t) := by
  have lo := h.lo; have hi := h.hi; have f7 := h.nn 7
  set α := 3*f 8-f 7 with hα
  have form (t : ℕ) : f (7+t) = α*(2/3)^t+(f 7-α)*(1/3)^t ∧ f (7+(t+1)) = α*(2/3)^(t+1)+(f 7-α)*(1/3)^(t+1) := by
    induction t with
    | zero => exact ⟨by norm_num,by norm_num; ring⟩
    | succ t ih =>
      refine ⟨ih.2,?_⟩
      have := h.rc (7+t) (by omega)
      rw [show 7+(t+1+1) = 7+t+2 by ring,this,show 7+t+1 = 7+(t+1) by ring,ih.1,ih.2]
      simp only [pow_succ]; ring
  let I : ℕ → ℝ := fun t => 3*α*(2/3)^t+3/2*(f 7-α)*(1/3)^t
  have st (t : ℕ) : f (7+t) = I t-I (t+1) := by
    rw [(form t).1]; simp only [I,pow_succ]; ring
  have pq (t : ℕ) : (0:ℝ) < (1/3)^t ∧ (1/3:ℝ)^t ≤ (2/3)^t :=
    ⟨by positivity,pow_le_pow_left₀ (by norm_num) (by norm_num) t⟩
  have I0 (t : ℕ) : 0 ≤ I t := by
    have := pq t; simp only [I]
    nlinarith [mul_nonneg (show 0 ≤ α by linarith) (sub_nonneg.2 this.2),mul_nonneg f7 this.1.le,
      mul_nonneg (show 0 ≤ α by linarith) this.1.le]
  have Ik : I k ≤ thk k*I 0 := by
    have := pq k; simp only [I,thk,pow_zero]
    nlinarith [mul_nonneg (sub_nonneg.2 this.2) (show 0 ≤ 2*f 7-α by linarith)]
  have b := thk_bounds k
  have all (n : ℕ) : ∑ t ∈ Finset.range n, f (7+t) = I 0-I n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,st]; ring
  rcases le_total T k with l | l
  · rw [Finset.filter_eq_empty_iff.2 fun t ht => by have := Finset.mem_range.1 ht; omega,Finset.sum_empty]
    exact mul_nonneg b.1 (Finset.sum_nonneg fun t _ => h.nn _)
  · have e : ∑ t ∈ (Finset.range T).filter (k ≤ ·), f (7+t) = I k-I T := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range T) (k ≤ ·) fun t => f (7+t)
      have s : (Finset.range T).filter (fun t => ¬ k ≤ t) = Finset.range k := by
        ext t; simp only [Finset.mem_filter,Finset.mem_range]; omega
      rw [s,all,all] at this; linarith
    rw [e,all]
    nlinarith [mul_nonneg (sub_nonneg.2 b.2) (I0 T)]

/-! ### Sets of words -/

def Lb (h : ℕ) (w : List Bool) : Prop := IsLeast {h | Br h w} h

lemma Ix_th (h : ℕ) {d : ℕ} {y : ℤ → Bool} (hy : y ∈ Xs) {i k : ℕ} (H : Ix h y i k) :
    (i:ℤ) < th (h+d) y ↔ (k:ℤ) < th d (DD^[h] y) := by
  induction h generalizing y i with
  | zero => have H : i = k := H; rw [H,Nat.zero_add]; rfl
  | succ h ih =>
    obtain ⟨K,a,b⟩ := H
    have hD := DD_mem_Xs hy
    have := idx_iff (m := h+d) hy a
    have t := (tl_nonpos_th_pos (h+d+1) hy).1
    have t' := (tl_nonpos_th_pos (h+d) hD).1
    rw [Function.iterate_succ_apply,← ih hD b,Nat.add_right_comm]
    exact ⟨fun p => (this.1 ⟨by omega,p⟩).2,fun p => (this.2 ⟨by omega,p⟩).2⟩

lemma Ix_ex (h : ℕ) {y : ℤ → Bool} (hy : y ∈ Xs) (i : ℕ) : ∃ k, Ix h y i k := by
  induction h generalizing y i with
  | zero => exact ⟨i,rfl⟩
  | succ h ih =>
    have nt := noTri_of_mem_Xs hy
    obtain ⟨K,hK⟩ := exists_inRun nt i
    have := (run_near nt (inRun_zero nt) hK (by omega)).1
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ K by omega)
    obtain ⟨k,hk⟩ := ih (DD_mem_Xs hy) n
    exact ⟨k,n,hK,hk⟩

lemma th_mono {y : ℤ → Bool} (hy : y ∈ Xs) {r s : ℕ} (h : r ≤ s) : th r y ≤ th s y := by
  induction s,h using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact ih.trans (tile_mono s hy).2

def Fs (G : Set (List Bool)) (h r : ℕ) : Set (ℤ → Bool) :=
  {y | ∃ i : ℕ, wd y 0 (i+1) ∈ G ∧ Lb h (wd y 0 (i+1)) ∧ (i:ℤ) < th r y ∧ ∀ s < r, th s y ≤ i}

lemma Fs_ae (G : Set (List Bool)) (h : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Fs G h (h+d) =ᵐ[nu] V h d {w ∈ G | Lb h w} := by
  filter_upwards [ae_Xs nu_mem] with y hy
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  constructor
  · rintro ⟨i,g,l,a,b⟩
    obtain ⟨k,hk⟩ := Ix_ex h hy i
    refine ⟨i,⟨g,l⟩,k,eight hy l.1 hk,hk,(Ix_th h hy hk).1 a,?_⟩
    have := b (h+d) (by omega)
    rw [Nat.add_sub_cancel]
    exact not_lt.1 fun q => not_lt.2 this ((Ix_th h hy hk).2 q)
  · rintro ⟨i,⟨g,l⟩,k,_,hk,a,b⟩
    refine ⟨i,g,l,(Ix_th h hy hk).2 a,fun s hs => (th_mono hy (show s ≤ h+d by omega)).trans ?_⟩
    rw [Nat.add_sub_cancel] at b
    exact not_lt.1 fun q => not_lt.2 b ((Ix_th h hy hk).1 q)

lemma Unq.site {G : Set (List Bool)} (hG : Unq G) {y : ℤ → Bool} {i j : ℕ} (a : wd y 0 (i+1) ∈ G)
    (b : wd y 0 (j+1) ∈ G) : i = j := by
  rcases le_total i j with l | l
  · have := congrArg List.length (hG.2 _ a _ b (wd_pre y 0 (by omega))); simpa using this
  · have := congrArg List.length (hG.2 _ b _ a (wd_pre y 0 (by omega))); simpa using this.symm

lemma Fs_disj {G : Set (List Bool)} (hG : Unq G) {h r h' r' : ℕ} (ne : (h,r) ≠ (h',r')) :
    Disjoint (Fs G h r) (Fs G h' r') := by
  refine Set.disjoint_left.2 ?_
  rintro y ⟨i,g,l,a,b⟩ ⟨j,g',l',a',b'⟩
  obtain rfl := hG.site g g'
  refine ne (Prod.ext (l.unique l') ?_)
  rcases lt_trichotomy r r' with q | q | q
  · have := b' r q; omega
  · exact q
  · have := b r' q; omega

/-- The words of G read from site 0, with a condition on the row and the last site. -/
def EG (G : Set (List Bool)) (Φ : (ℤ → Bool) → ℕ → Prop) : Set (ℤ → Bool) :=
  {y | ∃ i : ℕ, wd y 0 (i+1) ∈ G ∧ Φ y i}
def PhS (R : ℕ) (y : ℤ → Bool) (i : ℕ) : Prop := ∃ r ≤ R, (i:ℤ) < th r y
def PhD (R k : ℕ) (y : ℤ → Bool) (i : ℕ) : Prop :=
  ∃ h, ∃ r ≤ R, Lb h (wd y 0 (i+1)) ∧ (i:ℤ) < th r y ∧ (∀ s < r, th s y ≤ i) ∧ h+7+k ≤ r

lemma meas_Fs (G : Set (List Bool)) (h r : ℕ) : MeasurableSet (Fs G h r) := by
  have : Fs G h r = ⋃ i : ℕ, {y | wd y 0 (i+1) ∈ {w ∈ G | Lb h w}} ∩ ({y | (i:ℤ) < th r y} ∩
      ⋂ s : ℕ, ⋂ _ : s < r, {y | th s y ≤ i}) := by
    ext y; simp only [Fs,mem_iUnion,mem_inter_iff,mem_iInter,Set.mem_ofPred_eq,and_assoc]
  rw [this]
  exact .iUnion fun i => (meas_wd _ _).inter ((measurableSet_lt measurable_const (measurable_th r)).inter
    (.iInter fun s => .iInter fun _ => measurableSet_le (measurable_th s) measurable_const))

/-- The bound for one set of words. -/
theorem word_bound {G : Set (List Bool)} (hG : Unq G) (R k : ℕ) :
    nu.real (EG G (PhD R k)) ≤ thk k*nu.real (EG G (PhS R)) := by
  classical
  let I : Finset (Σ _ : ℕ, ℕ) := (Finset.range (R+1)).sigma fun h => Finset.range (R+1-(h+7))
  let J : Finset (Σ _ : ℕ, ℕ) := (Finset.range (R+1)).sigma fun h => (Finset.range (R+1-(h+7))).filter (k ≤ ·)
  let F : (Σ _ : ℕ, ℕ) → Set (ℤ → Bool) := fun p => Fs G p.1 (p.1+(7+p.2))
  have up : EG G (PhD R k) ⊆ ⋃ p ∈ J, F p := by
    rintro y ⟨i,g,h,r,rR,l,a,b,c⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show h+7 ≤ r by omega)
    refine mem_iUnion₂.2 ⟨⟨h,t⟩,?_,i,g,l,by simpa only [← Nat.add_assoc] using a,
      by simpa only [← Nat.add_assoc] using b⟩
    simp only [J,Finset.mem_sigma,Finset.mem_filter,Finset.mem_range]; omega
  have dn : (⋃ p ∈ I, F p) ⊆ EG G (PhS R) := by
    refine iUnion₂_subset fun p hp => ?_
    rintro y ⟨i,g,-,a,-⟩
    simp only [I,Finset.mem_sigma,Finset.mem_range] at hp
    exact ⟨i,g,_,by omega,a⟩
  have dj : ((I : Set (Σ _ : ℕ, ℕ))).PairwiseDisjoint F := fun p _ q _ ne => Fs_disj hG fun e => ne <| by
    obtain ⟨p1,p2⟩ := p; obtain ⟨q1,q2⟩ := q
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,e⟩ := e
    rw [show p2 = q2 by omega]
  have m (h t : ℕ) : nu.real (F ⟨h,t⟩) = nu.real (V h (7+t) {w ∈ G | Lb h w}) :=
    measureReal_congr (Fs_ae G h (by omega))
  calc nu.real (EG G (PhD R k)) ≤ nu.real (⋃ p ∈ J, F p) := measureReal_mono up (measure_ne_top _ _)
    _ ≤ ∑ p ∈ J, nu.real (F p) := measureReal_biUnion_finset_le _ _
    _ = ∑ h ∈ Finset.range (R+1), ∑ t ∈ (Finset.range (R+1-(h+7))).filter (k ≤ ·), nu.real (F ⟨h,t⟩) :=
      Finset.sum_sigma _ _ _
    _ ≤ ∑ h ∈ Finset.range (R+1), thk k*∑ t ∈ Finset.range (R+1-(h+7)), nu.real (F ⟨h,t⟩) := by
      refine Finset.sum_le_sum fun h _ => ?_
      simp only [m]
      exact tail (rel_V h (hG.sub (Set.sep_subset _ _))) k _
    _ = thk k*∑ p ∈ I, nu.real (F p) := by rw [← Finset.mul_sum]; congr 1; exact (Finset.sum_sigma (Finset.range (R+1)) (fun h => Finset.range (R+1-(h+7))) fun p => nu.real (F p)).symm
    _ = thk k*nu.real (⋃ p ∈ I, F p) := by rw [measureReal_biUnion_finset dj fun p _ => meas_Fs _ _ _]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono dn) (thk_bounds k).1

lemma EG_letter (G : Set (List Bool)) (Φ : (ℤ → Bool) → ℕ → Prop) (b : Bool) :
    EG G Φ ∩ at0 b = EG {u ∈ G | u.head? = some b} Φ := by
  ext y
  constructor
  · rintro ⟨⟨i,hG,r⟩,e⟩
    refine ⟨i,⟨hG,?_⟩,r⟩
    obtain ⟨t,f⟩ := wd_front y i
    rw [f]; exact congrArg some e
  · rintro ⟨i,⟨hG,e⟩,r⟩
    refine ⟨⟨i,hG,r⟩,?_⟩
    obtain ⟨t,f⟩ := wd_front y i
    rw [f] at e; exact Option.some.inj e

/-! ### The next site of the same type -/

/-- The sites with the N-type of site 0. -/
def Sw (N : ℕ∞) (z : Z) : Set ℤ := {j | z.1 j = z.1 0 ∧ ∀ m : ℕ, (m:ℕ∞) < N → cr z.1 j z.2 m = z.2 m}

lemma Sw_nat (n : ℕ) (z : Z) : Sw n z = Sm n z := by
  ext j; simp only [Sw,Sm,Set.mem_ofPred_eq,Nat.cast_lt,DZ.Ray.Agr]

lemma Sw_top (w : Om) (j : ℤ) : j ∈ Sw ⊤ (pt w) ↔ w ∈ Cj j := by
  rw [mem_Cj_iff]
  exact ⟨fun h n => ⟨h.1,fun m _ => h.2 m (ENat.natCast_lt_top m)⟩,
    fun h => ⟨(h 0).1,fun m _ => (h (m+1)).2 m (Nat.lt_succ_self m)⟩⟩

def Nr (S : Set ℤ) (j : ℤ) : Prop := 0 < j ∧ j ∈ S ∧ ∀ i, 0 < i → i < j → i ∉ S

lemma Nr.uniq {S : Set ℤ} {i j : ℤ} (a : Nr S i) (b : Nr S j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd a.2.1 (b.2.2 i a.1 h)
  · exact h
  · exact absurd b.2.1 (a.2.2 j b.1 h)

/-- The words whose last letter has the N-type of the first one, when the column at the first letter is s. -/
def Gs (N : ℕ∞) (s : R) : Set (List Bool) :=
  {w | 2 ≤ w.length ∧ w.head? = w.getLast? ∧ ∀ m : ℕ, (m:ℕ∞) < N → gw w.dropLast s m = s m}
/-- The shortest ones. -/
def Ns (N : ℕ∞) (s : R) : Set (List Bool) := {w ∈ Gs N s | ∀ u ∈ Gs N s, u <+: w → u = w}

lemma Ns_unq (N : ℕ∞) (s : R) : Unq (Ns N s) :=
  ⟨fun h => by have := h.1.1; simp at this,fun _ hu _ hv p => hv.2 _ hu.1 p⟩

lemma mem_Gs (N : ℕ∞) (x : ℤ → Bool) (s : R) (i : ℕ) : wd x 0 (i+1) ∈ Gs N s ↔ 0 < i ∧ (i:ℤ) ∈ Sw N (x,s) := by
  have h1 : (wd x 0 (i+1)).head? = some (x 0) := by obtain ⟨t,e⟩ := wd_front x i; rw [e]; rfl
  have h2 : (wd x 0 (i+1)).getLast? = some (x i) := by rw [wd_succ]; simp
  simp only [Gs,Sw,Set.mem_ofPred_eq,length_wd,h1,h2,wd_dropLast,← cr_nat,Option.some.injEq]
  exact ⟨fun h => ⟨by omega,h.2.1.symm,h.2.2⟩,fun h => ⟨by omega,h.2.1.symm,h.2.2⟩⟩

lemma mem_Ns (N : ℕ∞) (x : ℤ → Bool) (s : R) (i : ℕ) : wd x 0 (i+1) ∈ Ns N s ↔ Nr (Sw N (x,s)) i := by
  constructor
  · rintro ⟨h,g⟩
    have a := (mem_Gs N x s i).1 h
    refine ⟨by exact_mod_cast a.1,a.2,fun j j0 ji hj => ?_⟩
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le j0.le
    have := congrArg List.length (g _ ((mem_Gs N x s n).2 ⟨by exact_mod_cast j0,hj⟩) (wd_pre x 0 (by omega)))
    rw [length_wd,length_wd] at this; omega
  · rintro ⟨a,b,c⟩
    refine ⟨(mem_Gs N x s i).2 ⟨by exact_mod_cast a,b⟩,fun u hu p => ?_⟩
    obtain ⟨e,l⟩ := pre_wd p
    have l2 := hu.1
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ u.length by omega)
    rw [hn] at e l l2
    rw [e] at hu
    have q := (mem_Gs N x s n).1 hu
    have : ¬ n < i := fun h => c n (by exact_mod_cast q.1) (by exact_mod_cast h) q.2
    rw [e,show n = i by omega]

/-! ### The law Q -/

lemma meas_Sw (N : ℕ∞) (j : ℤ) : MeasurableSet {z : Z | j ∈ Sw N z} := by
  have : {z : Z | j ∈ Sw N z} = {z | j ∈ Sm 0 z} ∩ ⋂ m : ℕ, ⋂ _ : (m:ℕ∞) < N, {z | j ∈ Sm (m+1) z} ∪ (∅ : Set Z) := by
    ext z
    simp only [mem_inter_iff,mem_iInter,Set.union_empty,Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨⟨h.1,fun _ g => absurd g (Nat.not_lt_zero _)⟩,fun m hm => ⟨h.1,fun q hq =>
        h.2 q (lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.1 hq) hm)⟩⟩
    · exact fun h => ⟨h.1.1,fun m hm => (h.2 m hm).2 m (Nat.lt_succ_self m)⟩
  rw [this]
  exact (meas_Sm 0 j).inter (.iInter fun m => .iInter fun _ => (meas_Sm (m+1) j).union .empty)

lemma meas_Nr (N : ℕ∞) (j : ℤ) : MeasurableSet {z : Z | Nr (Sw N z) j} := by
  have : {z : Z | Nr (Sw N z) j} = {z | 0 < j} ∩ ({z | j ∈ Sw N z} ∩ ⋂ i : ℤ, ⋂ _ : 0 < i, ⋂ _ : i < j,
      {z | i ∈ Sw N z}ᶜ) := by
    ext z; simp only [Nr,mem_inter_iff,mem_iInter,Set.mem_ofPred_eq,mem_compl_iff]
  rw [this]
  exact (MeasurableSet.const _).inter ((meas_Sw N j).inter (.iInter fun i => .iInter fun _ => .iInter fun _ =>
    (meas_Sw N i).compl))

lemma meas_PhS (R i : ℕ) : MeasurableSet {y | PhS R y i} := by
  have : {y | PhS R y i} = ⋃ r : ℕ, ⋃ _ : r ≤ R, {y | (i:ℤ) < th r y} := by
    ext y; simp only [PhS,mem_iUnion,Set.mem_ofPred_eq,exists_prop]
  rw [this]
  exact .iUnion fun r => .iUnion fun _ => measurableSet_lt measurable_const (measurable_th r)

lemma meas_PhD (R k i : ℕ) : MeasurableSet {y | PhD R k y i} := by
  have : {y | PhD R k y i} = ⋃ h : ℕ, ⋃ r : ℕ, ⋃ _ : r ≤ R, ({y | wd y 0 (i+1) ∈ {w | Lb h w}} ∩
      ({y | (i:ℤ) < th r y} ∩ ((⋂ s : ℕ, ⋂ _ : s < r, {y | th s y ≤ i}) ∩ {_y | h+7+k ≤ r}))) := by
    ext y; simp only [PhD,mem_iUnion,mem_inter_iff,mem_iInter,Set.mem_ofPred_eq,exists_prop]
  rw [this]
  exact .iUnion fun h => .iUnion fun r => .iUnion fun _ => (meas_wd _ _).inter
    ((measurableSet_lt measurable_const (measurable_th r)).inter
      ((MeasurableSet.iInter fun s => .iInter fun _ => measurableSet_le (measurable_th s) measurable_const).inter
        (MeasurableSet.const _)))

def EZ (N : ℕ∞) (Φ : (ℤ → Bool) → ℕ → Prop) : Set Z := {z | z.1 ∈ EG (Ns N z.2) Φ}

lemma meas_EZ (N : ℕ∞) {Φ : (ℤ → Bool) → ℕ → Prop} (h : ∀ i, MeasurableSet {y | Φ y i}) : MeasurableSet (EZ N Φ) := by
  have : EZ N Φ = ⋃ i : ℕ, {z | Nr (Sw N z) i} ∩ Prod.fst ⁻¹' {y | Φ y i} := by
    ext z
    simp only [EZ,EG,mem_iUnion,mem_inter_iff,mem_preimage,Set.mem_ofPred_eq,mem_Ns]
  rw [this]; exact .iUnion fun i => (meas_Nr N i).inter (measurable_fst (h i))

lemma Q_fibre {A : Set Z} (hA : MeasurableSet A) :
    Q (pt ⁻¹' A) = 2*∫⁻ e, nu ({x | (x,co e) ∈ A} ∩ at0 (lt (e 0))) ∂du := by
  have m := measurable_pt hA
  rw [Q,smul_apply,Measure.restrict_apply m,Measure.prod_apply_symm (m.inter meas_Gd)]
  congr 1
  refine lintegral_congr fun e => ?_
  congr 1
  ext x
  exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩

theorem ez_bound (N : ℕ∞) (R k : ℕ) :
    Q.real (pt ⁻¹' EZ N (PhD R k)) ≤ thk k*Q.real (pt ⁻¹' EZ N (PhS R)) := by
  have t := (thk_bounds k).1
  have : Q (pt ⁻¹' EZ N (PhD R k)) ≤ ENNReal.ofReal (thk k)*Q (pt ⁻¹' EZ N (PhS R)) := by
    rw [Q_fibre (meas_EZ N (meas_PhD R k)),Q_fibre (meas_EZ N (meas_PhS R)),mul_left_comm]
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun e => ?_
    have h := word_bound ((Ns_unq N (co e)).sub (Set.sep_subset _ fun u => u.head? = some (lt (e 0)))) R k
    rw [← EG_letter,← EG_letter] at h
    show nu (EG (Ns N (co e)) (PhD R k) ∩ at0 (lt (e 0))) ≤ _*nu (EG (Ns N (co e)) (PhS R) ∩ at0 (lt (e 0)))
    rw [← ofReal_measureReal,← ofReal_measureReal,← ENNReal.ofReal_mul t]
    exact ENNReal.ofReal_le_ofReal h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) this
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal t] at this

/-! ### The statement of the note -/

/-- The r-cell of site 0 contains the next site of S on the right. -/
def Rr (x : ℤ → Bool) (S : Set ℤ) (r : ℕ) : Prop := ∃ j, Nr S j ∧ tl r x ≤ j ∧ j < th r x
/-- S ≤ R. -/
def RS (R : ℕ) (x : ℤ → Bool) (S : Set ℤ) : Prop := ∃ r ≤ R, Rr x S r
/-- S ≤ R and S − b ≥ 7 + k, where b is the birth height of the word from site 0 to the next site of S. -/
def RD (R k : ℕ) (x : ℤ → Bool) (S : Set ℤ) : Prop :=
  ∃ r ≤ R, IsLeast {r | Rr x S r} r ∧ ∃ j : ℕ, Nr S j ∧ ∃ b, Lb b (wd x 0 (j+1)) ∧ b+7+k ≤ r

lemma RS_iff {N : ℕ∞} {R : ℕ} {z : Z} (hz : z.1 ∈ Xs) : RS R z.1 (Sw N z) ↔ z ∈ EZ N (PhS R) := by
  constructor
  · rintro ⟨r,hr,j,a,-,b⟩
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le a.1.le
    exact ⟨n,(mem_Ns N z.1 z.2 n).2 a,r,hr,b⟩
  · rintro ⟨n,a,r,hr,b⟩
    have := (tl_nonpos_th_pos r hz).1
    exact ⟨r,hr,n,(mem_Ns N z.1 z.2 n).1 a,by omega,b⟩

lemma RD_iff {N : ℕ∞} {R k : ℕ} {z : Z} (hz : z.1 ∈ Xs) : RD R k z.1 (Sw N z) ↔ z ∈ EZ N (PhD R k) := by
  constructor
  · rintro ⟨r,hr,⟨⟨j,a,-,b⟩,l⟩,n,c,h,lb,e⟩
    obtain rfl := a.uniq c
    refine ⟨n,(mem_Ns N z.1 z.2 n).2 c,h,r,hr,lb,b,fun s hs => not_lt.1 fun q => ?_,e⟩
    have := (tl_nonpos_th_pos s hz).1
    exact absurd (l ⟨n,c,by omega,q⟩) (not_le.2 hs)
  · rintro ⟨n,a,h,r,hr,lb,b,c,e⟩
    have a' := (mem_Ns N z.1 z.2 n).1 a
    have := (tl_nonpos_th_pos r hz).1
    refine ⟨r,hr,⟨⟨n,a',by omega,b⟩,?_⟩,n,a',h,lb,e⟩
    rintro s ⟨j,p,-,q⟩
    obtain rfl := a'.uniq p
    by_contra co
    have := c s (not_le.1 co); omega

lemma Q_Xs : ∀ᵐ w ∂Q, w.1 ∈ Xs := by
  filter_upwards [ok_ae] with w hw; exact hw.1

/-- **Theorem 6**, first claim, for the law Q and 1 ≤ N ≤ ∞. -/
theorem theorem_six_a (N : ℕ∞) (R k : ℕ) :
    Q.real {w | RD R k w.1 (Sw N (pt w))} ≤ thk k*Q.real {w | RS R w.1 (Sw N (pt w))} := by
  have a : {w | RD R k w.1 (Sw N (pt w))} =ᵐ[Q] pt ⁻¹' EZ N (PhD R k) := by
    filter_upwards [Q_Xs] with w hw; exact RD_iff (z := pt w) hw
  have b : {w | RS R w.1 (Sw N (pt w))} =ᵐ[Q] pt ⁻¹' EZ N (PhS R) := by
    filter_upwards [Q_Xs] with w hw; exact RS_iff (z := pt w) hw
  rw [measureReal_congr a,measureReal_congr b]
  exact ez_bound N R k

end Kol.Uq
