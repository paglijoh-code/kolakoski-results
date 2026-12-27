import FinStay
import FinRate
import KolakoskiCore.OMThm
import KolakoskiCore.TileEmbed
import KolakoskiCore.PrefixReturns

/-! finitely-many-subsystems, Theorem 2: a frequency law for the letter 2 and the frequencies of
words leave room for one minimal subsystem only. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function Filter Topology
variable {A B Y Z : Set (ℤ → Bool)} {s e : ℕ} {α β φ θ C ψ : ℝ} {v : List Bool}

/-- The sum of a factor lies between α and β times its length, up to C. -/
def Band (α β C : ℝ) : Prop := ∀ u v : ℕ, u ≤ v →
  α*((v : ℝ)-u)-C ≤ (P v : ℝ)-P u ∧ (P v : ℝ)-P u ≤ β*((v : ℝ)-u)+C

/-- Hypothesis (ii): #{i ≤ M : K_i = 2} = φM + O(M^θ). -/
def Law (φ θ : ℝ) : Prop := ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
  |((seg 0 M).count true : ℝ)-φ*M| ≤ C*(M : ℝ)^θ

open Classical in
/-- The number of cuts in [a,b) with the property p. -/
noncomputable def cnt (p : ℕ → Prop) (a b : ℕ) : ℕ := ((Finset.Ico a b).filter p).card

lemma cnt_le_card {p : ℕ → Prop} {a b : ℕ} (S : Finset ℕ)
    (h : ∀ i, a ≤ i → i < b → p i → i ∈ S) : cnt p a b ≤ S.card := by
  classical
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨x,y⟩ := Finset.mem_filter.1 hi
  exact h i (Finset.mem_Ico.1 x).1 (Finset.mem_Ico.1 x).2 y

lemma card_le_cnt {p : ℕ → Prop} {a b : ℕ} (S : Finset ℕ)
    (h : ∀ i ∈ S, a ≤ i ∧ i < b ∧ p i) : S.card ≤ cnt p a b := by
  classical
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨x,y,z⟩ := h i hi
  exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨x,y⟩,z⟩

/-- The number of cuts i in [a,b) of K at which v occurs. -/
noncomputable def hits (v : List Bool) (a b : ℕ) : ℕ := cnt (fun i => seg i (i+v.length) = v) a b

/-- The word v has the frequency ψ in K. -/
def Freq (v : List Bool) (ψ : ℝ) : Prop :=
  Tendsto (fun M : ℕ => (hits v 0 M : ℝ)/M) atTop (𝓝 ψ)

lemma P_count (M : ℕ) : P M = M+(seg 0 M).count true := by
  induction M with
  | zero => simp [seg_self,P_zero]
  | succ M ih =>
    rw [P_succ,ih,seg_snoc (Nat.zero_le M),count_append]
    cases k M <;> simp <;> omega

lemma cnt_split (p : ℕ → Prop) {a b : ℕ} (h : a ≤ b) : cnt p 0 b = cnt p 0 a+cnt p a b := by
  simp only [cnt,Finset.card_filter]
  exact (Finset.sum_Ico_consecutive _ (Nat.zero_le a) h).symm

lemma seg_infix {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : seg b c <:+: seg a d :=
  ⟨seg a b,seg c d,by rw [seg_append h1 h2,seg_append (h1.trans h2) h3]⟩

lemma occ_of_infix {a b : ℕ} (h : a ≤ b) (i : v <:+: seg a b) :
    ∃ i, a ≤ i ∧ i+v.length ≤ b ∧ seg i (i+v.length) = v := by
  obtain ⟨p,q,r⟩ := i
  have len := congrArg List.length r
  simp only [length_append,length_seg] at len
  have e := (FC.seg_split (p := a) (A := p) (u := v) (B := q)
    (by rw [r,length_seg,Nat.add_sub_cancel' h])).1
  exact ⟨a+p.length,by omega,by omega,e⟩

/-- By minimality a word of A occurs in every word of A of some length g. -/
lemma syndetic (hA : MinSub A) (hv : v ∈ Lg A) :
    ∃ g, ∀ w ∈ Lg A, g ≤ w.length → v <:+: w := by
  by_contra! H
  obtain ⟨B,hB,hw⟩ := limit_min (fun w => w ∈ Lg A ∧ ¬ v <:+: w)
    (fun u w i hw => ⟨Lg_infix i hw.1,fun q => hw.2 (q.trans i)⟩) fun n => by
      obtain ⟨w,a,b,c⟩ := H n
      exact ⟨w,⟨a,c⟩,b⟩
  obtain rfl := eq_of_sub hA hB (sub_of_words hA.closed hA.inv fun w q => (hw w q).1)
  exact (hw v hv).2 (infix_refl v)

lemma hits_low {g : ℕ} (v0 : v ≠ []) (hg : ∀ w ∈ Lg A, g ≤ w.length → v <:+: w)
    {a b : ℕ} (h : a ≤ b) (w : seg a b ∈ Lg A) : (b-a)/g ≤ hits v a b := by
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · rw [Nat.div_zero]; exact Nat.zero_le _
  have pos := length_pos_iff.2 v0
  have one (j : ℕ) : ∃ i, j < (b-a)/g → a+j*g ≤ i ∧ i+v.length ≤ a+(j+1)*g ∧ a+(j+1)*g ≤ b ∧
      seg i (i+v.length) = v := by
    by_cases q : j < (b-a)/g
    · have t : (j+1)*g ≤ b-a := (Nat.mul_le_mul_right g q).trans (Nat.div_mul_le_self _ _)
      have r : (j+1)*g = j*g+g := by ring
      obtain ⟨i,x,y,z⟩ := occ_of_infix (by omega) (hg (seg (a+j*g) (a+(j+1)*g))
        (Lg_infix (seg_infix (by omega) (by omega) (by omega)) w) (by rw [length_seg]; omega))
      exact ⟨i,fun _ => ⟨x,y,by omega,z⟩⟩
    · exact ⟨0,fun r => absurd r q⟩
  choose f hf using one
  suffices inj : Set.InjOn f (Finset.range ((b-a)/g)) by
    rw [← Finset.card_range ((b-a)/g),← Finset.card_image_of_injOn inj]
    refine card_le_cnt _ fun i hi => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨x,y,z,t⟩ := hf j (Finset.mem_range.1 hj)
    exact ⟨by omega,by omega,t⟩
  intro i hi j hj q
  obtain ⟨x,y,-,-⟩ := hf i (Finset.mem_range.1 (Finset.mem_coe.1 hi))
  obtain ⟨x',y',-,-⟩ := hf j (Finset.mem_range.1 (Finset.mem_coe.1 hj))
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · have := Nat.mul_le_mul_right g (show i+1 ≤ j from l); omega
  · have := Nat.mul_le_mul_right g (show j+1 ≤ i from l); omega

lemma hits_high (hv : v ∉ Lg B) {a b : ℕ} (w : seg a b ∈ Lg B) : hits v a b ≤ v.length := by
  refine (cnt_le_card (Finset.Ico (b-v.length) b) fun i h1 h2 q => ?_).trans ?_
  · refine Finset.mem_Ico.2 ⟨?_,h2⟩
    by_contra! t
    refine hv (Lg_infix ?_ w)
    have := seg_infix h1 (Nat.le_add_right i v.length) (show i+v.length ≤ b by omega)
    rwa [q] at this
  · rw [Nat.card_Ico]; omega

lemma iter_mono (h : s ≤ e) (n : ℕ) : P^[n] s ≤ P^[n] e := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [iterate_succ_apply']; exact P_mono ih

lemma iter_grow (h : 2 ≤ e) (n : ℕ) : n+2 ≤ P^[n] e := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iterate_succ_apply']; have := Kol.PR.P_gt (show 2 ≤ P^[n] e by omega); omega

/-- A long stay in the member A keeps a positive share of the prefix. -/
def Share (fin : Finite (Ms FC.Yh)) (A : Ms FC.Yh) : Prop :=
  ∃ s e, 2 ≤ e ∧ s ≤ e ∧ (∀ n, seg (P^[n] s) (P^[n] e) ∈ Lg ((plus fin)^[n] A).1) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n ≥ N, c*(P^[n] e : ℝ) ≤ (P^[n] e : ℝ)-P^[n] s

/-- Under (ii) each member has a stay with a positive share. -/
theorem stay_share (fin : Finite (Ms FC.Yh)) (a1 : 1 < α) (b1 : 1 < β) (t0 : 0 ≤ θ)
    (rate : β^θ < α) (band : Band α β C) (law : Law φ θ) (A : Ms FC.Yh) :
    Share fin A := by
  obtain ⟨L,hL⟩ := stays fin
  obtain ⟨D,hD⟩ := law
  set E := max C 0+2*max D 0
  have E0 : 0 ≤ E := by positivity
  have EC : C ≤ E := by
    have := le_max_left C 0; have := le_max_right D 0; change C ≤ max C 0+2*max D 0; linarith
  have ED : 2*max D 0 ≤ E := by
    have := le_max_right C 0; change _ ≤ max C 0+2*max D 0; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (E/(α-1))
  obtain ⟨w,hw,l⟩ := some_word A.2.2.ne (L+m+2)
  obtain ⟨s,hs⟩ := Lg_Yh (Lg_mono A.2.1 hw)
  rw [l] at hs
  have H := (hL A s (s+(L+m+2)) (by omega) (hs ▸ hw)).1
  set e := s+(L+m+2)
  have mono (n) := iter_mono (show s ≤ e by omega) n
  have big (n) : 1 ≤ P^[n] e := by have := iter_grow (show 2 ≤ e by omega) n; omega
  have lawP (M : ℕ) (h : 1 ≤ M) : |(P M : ℝ)-(1+φ)*M| ≤ max D 0*(M : ℝ)^θ := by
    have := hD M h
    rw [P_count M]; push_cast
    rw [show (M : ℝ)+(count true (seg 0 M) : ℝ)-(1+φ)*M = (count true (seg 0 M) : ℝ)-φ*M by ring]
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left D 0) (by positivity))
  -- the start of the interval may be the cut 0
  have lawQ (M N : ℕ) (h : M ≤ N) (h1 : 1 ≤ N) :
      |(P M : ℝ)-(1+φ)*M| ≤ max D 0*(N : ℝ)^θ := by
    rcases Nat.eq_zero_or_pos M with rfl | p
    · rw [P_zero]; simp only [Nat.cast_zero,mul_zero,sub_zero,abs_zero]; positivity
    · refine (lawP M p).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right D 0))
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) t0
  refine ⟨s,e,by omega,by omega,H,?_⟩
  refine share (x := fun n => (P^[n] e : ℝ)-P^[n] s) (y := fun n => (P^[n] e : ℝ)) (b := 1+φ)
    (C := E) a1 b1 t0 rate E0 (fun n => ?_) (fun n => ?_) ?_ (fun n => ?_) (fun n => ?_)
    (fun n => ?_) (fun n => ?_)
  · simp only [iterate_succ_apply']
    linarith [(band _ _ (mono n)).1]
  · rw [iterate_succ_apply']
    have := (band 0 (P^[n] e) (Nat.zero_le _)).2
    rw [P_zero] at this; push_cast at this
    linarith
  · refine hm.trans_le ?_
    change (m : ℝ) ≤ ((s+(L+m+2) : ℕ) : ℝ)-(s : ℝ)
    push_cast
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  · have : (0 : ℝ) ≤ P^[n] s := Nat.cast_nonneg _
    linarith
  · simp only [iterate_succ_apply']
    have := P_step_ge (mono n)
    have m := mono n
    have : P (P^[n] s)+P^[n] e ≤ P (P^[n] e)+P^[n] s := by omega
    have : (P (P^[n] s) : ℝ)+P^[n] e ≤ P (P^[n] e)+P^[n] s := by exact_mod_cast this
    linarith
  · simp only [iterate_succ_apply']
    have a := abs_le.1 (lawP _ (big n))
    have b := abs_le.1 (lawQ _ _ (mono n) (big n))
    have r : 0 ≤ ((P^[n] e : ℕ) : ℝ)^θ := by positivity
    have := mul_le_mul_of_nonneg_right ED r
    rw [abs_le]
    constructor <;> linarith [a.1,a.2,b.1,b.2]
  · rw [iterate_succ_apply']
    have a := lawP _ (big n)
    have r : 0 ≤ ((P^[n] e : ℕ) : ℝ)^θ := by positivity
    have := mul_le_mul_of_nonneg_right ED r
    have := mul_nonneg (le_max_right D 0) r
    linarith

/-- On a stay with a positive share a property has its density, up to small errors. -/
lemma stay_hits {p : ℕ → Prop} (h : Tendsto (fun M : ℕ => (cnt p 0 M : ℝ)/M) atTop (𝓝 ψ))
    {c : ℝ} (c0 : 0 < c) {N : ℕ} (se : s ≤ e)
    (hc : ∀ n ≥ N, c*(P^[n] e : ℝ) ≤ (P^[n] e : ℝ)-P^[n] s) {r : ℝ} (r0 : 0 < r) :
    ∃ K, ∀ n ≥ N, |(cnt p (P^[n] s) (P^[n] e) : ℝ)-ψ*((P^[n] e : ℝ)-P^[n] s)| ≤
      r*((P^[n] e : ℝ)-P^[n] s)+K := by
  obtain ⟨K,hK⟩ := small_error (F := fun M => (cnt p 0 M : ℝ)) h (show 0 < r*c/2 by positivity)
  refine ⟨2*K,fun n hn => ?_⟩
  have m := iter_mono se n
  have t : (cnt p 0 (P^[n] e) : ℝ) = cnt p 0 (P^[n] s)+cnt p (P^[n] s) (P^[n] e) := by
    exact_mod_cast cnt_split p m
  have a := abs_le.1 (hK (P^[n] e))
  have b := abs_le.1 (hK (P^[n] s))
  have m' : (P^[n] s : ℝ) ≤ P^[n] e := by exact_mod_cast m
  have q := mul_le_mul_of_nonneg_left (hc n hn) r0.le
  have q' := mul_le_mul_of_nonneg_left m' (show 0 ≤ r*c/2 by positivity)
  rw [abs_le]
  constructor <;> nlinarith [a.1,a.2,b.1,b.2]

/-- Compare the density of a property with its share in the long stays of one member. -/
theorem compare (fin : Finite (Ms FC.Yh)) {A : Ms FC.Yh} (sh : Share fin A) {p : ℕ → Prop}
    (h : Tendsto (fun M : ℕ => (cnt p 0 M : ℝ)/M) atTop (𝓝 ψ)) (q K : ℝ) :
    ((∀ a b, a ≤ b → seg a b ∈ Lg A.1 → q*((b : ℝ)-a)-K ≤ cnt p a b) → q ≤ ψ) ∧
    ((∀ a b, a ≤ b → seg a b ∈ Lg A.1 → (cnt p a b : ℝ) ≤ q*((b : ℝ)-a)+K) → ψ ≤ q) := by
  obtain ⟨s,e,e2,se,H,c,c0,N,hc⟩ := sh
  obtain ⟨l,hl,per⟩ : ∃ l > 0, ∀ j, (plus fin)^[l*j] A = A := by
    have := fin
    obtain ⟨l,hl,q⟩ := (step fin).symm.injective.mem_periodicPts A
    exact ⟨l,hl,fun j => q.mul_const j⟩
  have big (j) : N+j ≤ l*(N+j) := Nat.le_mul_of_pos_left _ hl
  have unb (b : ℝ) : ∃ j, b ≤ (P^[l*(N+j)] e : ℝ)-P^[l*(N+j)] s := by
    obtain ⟨j,hj⟩ := exists_nat_ge (b/c)
    have g := iter_grow e2 (l*(N+j))
    have t := big j
    refine ⟨j,le_trans ?_ (hc _ (by omega))⟩
    have : (j : ℝ) ≤ P^[l*(N+j)] e := by exact_mod_cast (by omega : j ≤ P^[l*(N+j)] e)
    rw [div_le_iff₀ c0] at hj
    nlinarith
  have w (j) : seg (P^[l*(N+j)] s) (P^[l*(N+j)] e) ∈ Lg A.1 := by
    have := H (l*(N+j)); rwa [per] at this
  constructor
  · intro low
    refine le_of_forall_pos_le_add fun r r0 => ?_
    obtain ⟨T,hT⟩ := stay_hits h c0 se hc r0
    have := slope (r := q-(ψ+r)) (K := T+K) unb fun j => by
      have a := (abs_le.1 (hT (l*(N+j)) (by have := big j; omega))).2
      have b := low _ _ (iter_mono se _) (w j)
      linarith
    linarith
  · intro high
    refine le_of_forall_pos_le_add fun r r0 => ?_
    obtain ⟨T,hT⟩ := stay_hits h c0 se hc r0
    have := slope (r := ψ-(q+r)) (K := T+K) unb fun j => by
      have a := (abs_le.1 (hT (l*(N+j)) (by have := big j; omega))).1
      have b := high _ _ (iter_mono se _) (w j)
      linarith
    linarith

/-- A word of one member that is not in another has no frequency in K, once both members have
stays with a positive share. -/
theorem no_frequency_share (fin : Finite (Ms FC.Yh)) {A B : Ms FC.Yh} (sA : Share fin A)
    (sB : Share fin B) (hA : v ∈ Lg A.1) (hB : v ∉ Lg B.1) : ¬ ∃ ψ, Freq v ψ := by
  rintro ⟨ψ,h⟩
  have v0 : v ≠ [] := by
    rintro rfl
    obtain ⟨w,hw,l⟩ := some_word B.2.2.ne 0
    rw [length_eq_zero_iff] at l
    exact hB (l ▸ hw)
  obtain ⟨g,hg⟩ := syndetic A.2.2 hA
  have low := (compare fin sA h (1/((g : ℝ)+1)) 1).1 fun a b ab w => by
    have t := hits_low (g := g+1) v0 (fun w hw l => hg w hw (by omega)) ab w
    have d := Nat.lt_div_mul_add (a := b-a) (Nat.succ_pos g)
    have t' : b-a ≤ (hits v a b+1)*(g+1) := by
      have := Nat.mul_le_mul_right (g+1) t
      rw [add_mul,one_mul]
      exact d.le.trans (Nat.add_le_add_right this _)
    have t'' : (b : ℝ)-a ≤ ((hits v a b : ℝ)+1)*((g : ℝ)+1) := by
      rw [← Nat.cast_sub ab]; exact_mod_cast t'
    have t3 := (div_le_iff₀ (by positivity : (0 : ℝ) < (g : ℝ)+1)).2 t''
    rw [one_div,← div_eq_inv_mul]
    change _ ≤ (hits v a b : ℝ)
    linarith
  have high := (compare fin sB h 0 v.length).2 fun a b _ w => by
    rw [zero_mul,zero_add]; exact_mod_cast hits_high hB w
  have : (0 : ℝ) < 1/((g : ℝ)+1) := by positivity
  linarith

/-- Theorem 2, second statement: under (i) and (ii) a word of one member that is not in another has
no frequency in K. -/
theorem no_frequency (fin : Finite (Ms FC.Yh)) (a1 : 1 < α) (b1 : 1 < β) (t0 : 0 ≤ θ)
    (rate : β^θ < α) (band : Band α β C) (law : Law φ θ) (A B : Ms FC.Yh)
    (hA : v ∈ Lg A.1) (hB : v ∉ Lg B.1) : ¬ ∃ ψ, Freq v ψ :=
  no_frequency_share fin (stay_share fin a1 b1 t0 rate band law A)
    (stay_share fin a1 b1 t0 rate band law B) hA hB

/-- Two members have different languages. -/
lemma differ {A B : Ms FC.Yh} (h : A ≠ B) : ∃ v ∈ Lg A.1, v ∉ Lg B.1 := by
  by_contra! H
  exact h (Subtype.ext (eq_of_sub B.2.2 A.2.2 (sub_of_words B.2.2.closed B.2.2.inv H)))

/-- One member only: K has a parity lock, and so is morphic, or contains every smooth word. -/
theorem single (one : ∀ A B : Ms FC.Yh, A = B) :
    PL.Morphic PL.kap ∨ ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w := by
  by_cases d : ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w
  · exact Or.inr d
  · left
    obtain ⟨A,sub,hA⟩ := exists_minSub BY.ne BY.closed BY.inv
    push Not at d
    obtain ⟨w,hw,o⟩ := d
    obtain ⟨h,y,hy⟩ := misses_of_omitted hw (by push Not; exact o)
    obtain ⟨n,hn⟩ := cor41 hy sub hA fun A' s' h' =>
      congrArg Subtype.val (one ⟨A',s',h'⟩ ⟨A,sub,hA⟩)
    exact PL.lock_morphic hn

/-- Theorem 2, first statement. "Morphic" comes from the parity lock. -/
theorem one_member (fin : Finite (Ms FC.Yh)) (a1 : 1 < α) (b1 : 1 < β) (t0 : 0 ≤ θ)
    (rate : β^θ < α) (band : Band α β C) (law : Law φ θ) (all : ∀ v, ∃ ψ, Freq v ψ) :
    (∃! _A : Ms FC.Yh, True) ∧
      (PL.Morphic PL.kap ∨ ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w) := by
  have one (A B : Ms FC.Yh) : A = B := by
    by_contra q
    obtain ⟨v,a,b⟩ := differ q
    exact no_frequency fin a1 b1 t0 rate band law A B a b (all v)
  obtain ⟨A,sub,hA⟩ := exists_minSub BY.ne BY.closed BY.inv
  exact ⟨⟨⟨A,sub,hA⟩,trivial,fun B _ => one B _⟩,single one⟩

/-- The band without computation: K has no factor 111 or 222. -/
lemma band_hand : Band (4/3) (5/3) (2/3) := by
  have key (n : ℕ) : ∀ u, 4*n+3*P u ≤ 3*P (u+n)+2 ∧ 3*P (u+n) ≤ 3*P u+5*n+2 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u
      have p1 := P_succ u
      have p2 := P_succ (u+1)
      have v1 := val_pos (k u)
      have v2 := val_pos (k (u+1))
      have w1 : val (k u) ≤ 2 := by cases k u <;> decide
      have w2 : val (k (u+1)) ≤ 2 := by cases k (u+1) <;> decide
      match n,ih with
      | 0,_ => simp only [Nat.add_zero]; omega
      | 1,_ => omega
      | 2,_ => rw [show u+2 = u+1+1 from rfl]; omega
      | n+3,ih =>
        have a := ih n (by omega) (u+3)
        rw [show u+3+n = u+(n+3) by omega] at a
        have b := Kol.PR.P_add3 u
        have p3 := P_succ (u+1+1)
        have c : P (u+3) ≤ P u+5 := by
          rw [show u+3 = u+1+1+1 from rfl]
          have w3 : val (k (u+1+1)) ≤ 2 := by cases k (u+1+1) <;> decide
          rcases FC.no_222 u with q | q | q
          · rw [q] at p1; change _ = _+1 at p1; omega
          · rw [q] at p2; change _ = _+1 at p2; omega
          · rw [show u+2 = u+1+1 from rfl] at q
            rw [q] at p3; change _ = _+1 at p3; omega
        omega
  intro u v h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a,b⟩ := key n u
  have a : (4*n+3*P u : ℝ) ≤ 3*P (u+n)+2 := by exact_mod_cast a
  have b : (3*P (u+n) : ℝ) ≤ 3*P u+5*n+2 := by exact_mod_cast b
  push_cast
  constructor <;> linarith

lemma rate_hand : (5/3 : ℝ)^(0.563 : ℝ) < 4/3 := by
  refine lt_of_pow_lt_pow_left₀ 1000 (by norm_num) ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
    show (0.563 : ℝ)*((1000 : ℕ) : ℝ) = ((563 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,
    div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 5^563*3^1000 < 4^1000*3^563 := by decide +kernel
  exact_mod_cast this

/-- Theorem 2 with the exponent 0.563, without computation. -/
theorem theorem_two_hand (fin : Finite (Ms FC.Yh)) (law : Law φ 0.563) :
    (∀ (A B : Ms FC.Yh) (v : List Bool), v ∈ Lg A.1 → v ∉ Lg B.1 → ¬ ∃ ψ, Freq v ψ) ∧
    ((∀ v, ∃ ψ, Freq v ψ) → (∃! _A : Ms FC.Yh, True) ∧
      (PL.Morphic PL.kap ∨ ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w)) :=
  ⟨fun A B _ => no_frequency fin (by norm_num) (by norm_num) (by norm_num) rate_hand band_hand law
    A B,one_member fin (by norm_num) (by norm_num) (by norm_num) rate_hand band_hand law⟩

end Kol.FS
#print axioms Kol.FS.no_frequency
#print axioms Kol.FS.theorem_two_hand
