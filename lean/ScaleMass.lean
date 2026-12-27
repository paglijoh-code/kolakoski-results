import GapSigned

/-! # Many later copies at the expansion scale (results/returns/repeats-at-expansion-scale):
the total length of the expansion types that avoid one block of parities, and the count of
prefix cuts without many later copies. -/
namespace Kol.Scale
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.EndsTest

variable {h a d n m R X x s : ℕ} {τ : List Bool}

/-- All bit strings of one length. -/
def all : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (all n).image (false :: ·) ∪ (all n).image (true :: ·)

lemma mem_all : ∀ (l : List Bool), l ∈ all l.length := by
  intro l
  induction l with
  | nil => exact Finset.mem_singleton_self _
  | cons b l ih =>
    rw [length_cons,all]
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ih)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ih)

lemma len_all : ∀ n, ∀ l ∈ all n, l.length = n := by
  intro n
  induction n with
  | zero => intro l h; rw [Finset.mem_singleton.mp h]; rfl
  | succ n ih =>
    intro l h
    rcases Finset.mem_union.mp h with h | h
    all_goals
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      rw [length_cons,ih u hu]

lemma two_readings (w : List Bool) : valsum (E false w)+valsum (E true w) = 3*valsum w := by
  have e := valsum_comp (E false w)
  have l := length_E false w
  rw [← E_not,Bool.not_false] at e
  omega

/-- The letter sums after n expansions, over all choices of the starting colours. -/
lemma sum_all (n : ℕ) : ∀ w, ∑ v ∈ all n, valsum (Wf w v) = 3^n*valsum w := by
  induction n with
  | zero => intro w; simp [all,Wf]
  | succ n ih =>
    intro w
    rw [all,Finset.sum_union,Finset.sum_image (fun _ _ _ _ e => (cons.inj e).2),
      Finset.sum_image (fun _ _ _ _ e => (cons.inj e).2)]
    · simp only [Wf]
      rw [ih,ih,← Nat.mul_add,two_readings]
      ring
    · rw [Finset.disjoint_left]
      intro l h g
      obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨v,-,e⟩ := Finset.mem_image.mp g
      exact absurd (cons.inj e).1 (by decide)

lemma grow (v : List Bool) : ∀ w, valsum w ≤ valsum (Wf w v) := by
  induction v with
  | nil => intro w; exact le_rfl
  | cons b v ih =>
    intro w
    have := length_le_valsum (E b w)
    rw [length_E] at this
    exact this.trans (ih _)

/-- Forbidding one string of h colours removes at least the old letter sum. -/
lemma sum_erase (ht : τ.length = h) (w : List Bool) :
    ∑ v ∈ (all h).erase τ, valsum (Wf w v) ≤ (3^h-1)*valsum w := by
  have e := Finset.add_sum_erase (all h) (fun v => valsum (Wf w v)) (ht ▸ mem_all τ)
  have g := grow τ w
  rw [sum_all] at e
  rw [Nat.sub_mul,one_mul]
  omega

/-- Strings of a blocks of length h, none of them equal to τ. -/
def blocks (h : ℕ) (τ : List Bool) : ℕ → Finset (List Bool)
  | 0 => {[]}
  | a+1 => ((all h).erase τ ×ˢ blocks h τ a).image fun p => p.1++p.2

lemma split_exp (s t : List Bool) : ∀ w, Wf w (s ++ t) = Wf (Wf w s) t := by
  induction s with
  | nil => intro w; rfl
  | cons a s ih => intro w; exact ih _

lemma mass (ht : τ.length = h) (a : ℕ) : ∀ w,
    ∑ v ∈ blocks h τ a, valsum (Wf w v) ≤ (3^h-1)^a*valsum w := by
  induction a with
  | zero => intro w; simp [blocks,Wf]
  | succ a ih =>
    intro w
    rw [blocks,Finset.sum_image]
    · rw [Finset.sum_product]
      calc _ ≤ ∑ u ∈ (all h).erase τ, (3^h-1)^a*valsum (Wf w u) :=
            Finset.sum_le_sum fun u _ => by
              simp only [split_exp]
              exact ih (Wf w u)
        _ ≤ _ := by
          rw [← Finset.mul_sum,pow_succ,Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (sum_erase ht w)
    · rintro ⟨u,v⟩ hu ⟨u',v'⟩ hu' e
      have l := len_all h u (Finset.mem_of_mem_erase (Finset.mem_product.mp hu).1)
      have l' := len_all h u' (Finset.mem_of_mem_erase (Finset.mem_product.mp hu').1)
      obtain ⟨p,q⟩ := append_inj e (l.trans l'.symm)
      exact Prod.ext p q

lemma phs_split (m n : ℕ) : ∀ x, phs (m+n) x = phs m x ++ phs n (P^[m] x) := by
  induction m with
  | zero => intro x; rw [Nat.zero_add]; rfl
  | succ m ih =>
    intro x
    rw [show m+1+n = m+n+1 by omega,phs_succ,phs_succ,ih,iterate_succ_apply]
    rfl

lemma mem_blocks (A : ∀ c > 3, phs h c ≠ phs h 3) (a : ℕ) : ∀ s ≥ 4,
    phs (h*a) s ∈ blocks h (phs h 3) a := by
  induction a with
  | zero => intro s _; exact Finset.mem_singleton_self _
  | succ a ih =>
    intro s hs
    rw [show h*(a+1) = h+h*a by ring,phs_split,blocks]
    refine Finset.mem_image.mpr ⟨(phs h s,phs (h*a) (P^[h] s)),Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · refine Finset.mem_erase.mpr ⟨A s hs,?_⟩
      have := mem_all (phs h s)
      rwa [length_phs] at this
    · exact ih _ (hs.trans (le_P_iter h s))

/-- The n-word at cut x has m pairwise disjoint copies, all strictly later and disjoint from
the original one. -/
def Rep (n m x : ℕ) : Prop := ∃ C : Finset ℕ, C.card = m ∧
  (∀ c ∈ C, x+n ≤ c ∧ x < c ∧ seg c (c+n) = seg x (x+n)) ∧ ∀ c ∈ C, ∀ c' ∈ C, c < c' → c+n ≤ c'

/-- The same with the original and all copies ending by X. -/
def RepIn (n m X x : ℕ) : Prop := x+n ≤ X ∧ ∃ C : Finset ℕ, C.card = m ∧
  (∀ c ∈ C, x+n ≤ c ∧ x < c ∧ seg c (c+n) = seg x (x+n) ∧ c+n ≤ X) ∧
  ∀ c ∈ C, ∀ c' ∈ C, c < c' → c+n ≤ c'

lemma RepIn.rep (h : RepIn n m X x) : Rep n m x := by
  obtain ⟨-,C,c,f,g⟩ := h
  exact ⟨C,c,fun y hy => ⟨(f y hy).1,(f y hy).2.1,(f y hy).2.2.1⟩,g⟩

/-- The expansion type of the site after cut s. -/
def rc (d s : ℕ) : Bool × List Bool := (k s,phs d s)

lemma tile_word (d s : ℕ) : seg (P^[d] s) (P^[d] (s+1)) = Wf [k s] (phs d s) := by
  rw [← Wf_seg d (Nat.le_succ s),seg_single]

lemma tile_len (d s : ℕ) : P^[d] (s+1)-P^[d] s = (Wf [(rc d s).1] (rc d s).2).length := by
  have e := congrArg length (tile_word d s)
  rwa [length_seg] at e

/-- Sites whose type has at least m later sites in the prefix. -/
noncomputable def later (d R s : ℕ) : Finset ℕ := (Finset.Ico (s+1) R).filter fun t => rc d t = rc d s

lemma good (hx : P^[d] s ≤ x) (fit : x+n ≤ P^[d] (s+1)) (n0 : 0 < P^[d] (s+1)-x) (hs : s < R)
    (l : m ≤ (later d R s).card) : RepIn n m (P^[d] R) x := by
  obtain ⟨U,hU,card⟩ := Finset.exists_subset_card_eq l
  have mono := P_iter_mono d
  let f := fun t => P^[d] t+(x-P^[d] s)
  have room (t) (ht : t ∈ U) : s < t ∧ t < R ∧ P^[d] (s+1) ≤ P^[d] t ∧
      P^[d] (t+1)-P^[d] t = P^[d] (s+1)-P^[d] s ∧ rc d t = rc d s := by
    have q := Finset.mem_filter.mp (hU ht)
    have q1 := Finset.mem_Ico.mp q.1
    exact ⟨by omega,q1.2,mono (by omega),by rw [tile_len,tile_len,q.2],q.2⟩
  refine ⟨fit.trans (mono hs),U.image f,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn,card]
    intro t ht t' ht' e
    have e : P^[d] t = P^[d] t' := by simp only [f] at e; omega
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with g | g
    · have := (room t ht).2.2.2.1
      have := mono (show t+1 ≤ t' by omega)
      omega
    · have := (room t' ht').2.2.2.1
      have := mono (show t'+1 ≤ t by omega)
      omega
  · intro c hc
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨-,r2,r3,r4,r5⟩ := room t ht
    have up := mono (show t+1 ≤ R by omega)
    refine ⟨by simp only [f]; omega,by simp only [f]; omega,?_,by simp only [f]; omega⟩
    have w : seg (P^[d] s) (P^[d] s+(P^[d] (s+1)-P^[d] s)) =
        seg (P^[d] t) (P^[d] t+(P^[d] (s+1)-P^[d] s)) := by
      rw [show P^[d] s+(P^[d] (s+1)-P^[d] s) = P^[d] (s+1) by omega,
        show P^[d] t+(P^[d] (s+1)-P^[d] s) = P^[d] (t+1) by omega,tile_word,tile_word]
      change _ = Wf [(rc d t).1] (rc d t).2
      rw [r5]; rfl
    have g := MR.seg_sub w hx (show x+n ≤ P^[d] s+(P^[d] (s+1)-P^[d] s) by omega)
    rw [show x-P^[d] s+P^[d] t = f t by simp only [f]; omega] at g
    exact g.symm
  · intro c hc c' hc' l
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp hc'
    simp only [f] at l ⊢
    have lt : t < t' := by
      by_contra! w
      have := mono w
      omega
    have := (room t ht).2.2.2.1
    have := mono (show t+1 ≤ t' by omega)
    omega

/-- The late sites of each type carry little length. -/
lemma late_mass (A : ∀ c > 3, phs h c ≠ phs h 3) (a R m : ℕ) :
    ∑ s ∈ (Finset.Ico 4 R).filter (fun s => (later (h*a) R s).card < m),
      (P^[h*a] (s+1)-P^[h*a] s) ≤ m*(3*(3^h-1)^a) := by
  classical
  let T := (Finset.Ico 4 R).filter (fun s => (later (h*a) R s).card < m)
  let G := (Finset.univ : Finset Bool) ×ˢ blocks h (phs h 3) a
  have into : ∀ s ∈ T, rc (h*a) s ∈ G := by
    intro s hs
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_blocks A a s this⟩
  have few (r) : (T.filter fun s => rc (h*a) s = r).card ≤ m := by
    rcases (T.filter fun s => rc (h*a) s = r).eq_empty_or_nonempty with e | ne
    · rw [e]; exact Nat.zero_le _
    let s := (T.filter fun s => rc (h*a) s = r).min' ne
    have hs := Finset.mem_filter.mp (Finset.min'_mem _ ne)
    have sub : (T.filter fun s => rc (h*a) s = r) ⊆ insert s (later (h*a) R s) := by
      intro t ht
      have le : s ≤ t := Finset.min'_le _ _ ht
      have q := Finset.mem_filter.mp ht
      have q1 := Finset.mem_Ico.mp (Finset.mem_filter.mp q.1).1
      rcases le.eq_or_lt with e | l
      · rw [← e]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨l,q1.2⟩,q.2.trans hs.2.symm⟩)
    have c := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have := (Finset.mem_filter.mp hs.1).2
    exact c.trans this
  calc _ = ∑ r ∈ G, ∑ s ∈ T with rc (h*a) s = r, (P^[h*a] (s+1)-P^[h*a] s) :=
        (Finset.sum_fiberwise_of_maps_to into _).symm
    _ ≤ ∑ r ∈ G, m*valsum (Wf [r.1] r.2) := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine (Finset.sum_le_card_nsmul _ _ (valsum (Wf [r.1] r.2)) fun s hs => ?_).trans ?_
        · rw [tile_len,(Finset.mem_filter.mp hs).2]
          exact length_le_valsum _
        · rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ (few r)
    _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_product]
        refine Nat.mul_le_mul_left _ ?_
        have f := mass (length_phs h 3) a [false]
        have t := mass (length_phs h 3) a [true]
        have vf : valsum [false] = 1 := by decide
        have vt : valsum [true] = 2 := by decide
        rw [vf] at f; rw [vt] at t
        rw [Fintype.sum_bool]
        simp only
        omega

open Classical in
/-- The number of prefix cuts without m later copies inside the prefix. -/
theorem count (A : ∀ c > 3, phs h c ≠ phs h 3) (a R n m : ℕ) :
    ((Finset.range (P^[h*a] R)).filter fun x => ¬ RepIn n m (P^[h*a] R) x).card ≤
      P^[h*a] 4+n*R+m*(3*(3^h-1)^a) := by
  set d := h*a with hd
  let T := (Finset.Ico 4 R).filter (fun s => (later d R s).card < m)
  have mono := P_iter_mono d
  have sub : ((Finset.range (P^[d] R)).filter fun x => ¬ RepIn n m (P^[d] R) x) ⊆
      (Finset.range (P^[d] 4) ∪ (Finset.range R).biUnion fun s =>
        Finset.Ico (P^[d] (s+1)-n) (P^[d] (s+1))) ∪
      T.biUnion fun s => Finset.Ico (P^[d] s) (P^[d] (s+1)) := by
    intro x hx
    obtain ⟨hx,bad⟩ := Finset.mem_filter.mp hx
    have hx := Finset.mem_range.mp hx
    by_contra out
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_range,Finset.mem_Ico,not_or,
      not_exists,not_and,not_lt] at out
    obtain ⟨⟨o1,o2⟩,o3⟩ := out
    have ex : ∃ s, x < P^[d] (s+1) := ⟨x,(Nat.lt_succ_self x).trans_le (le_P_iter d _)⟩
    let s := Nat.find ex
    have s1 : x < P^[d] (s+1) := Nat.find_spec ex
    have s4 : 4 ≤ s := by
      by_contra! w
      have := mono (show s+1 ≤ 4 by omega)
      omega
    have s0 : P^[d] s ≤ x := by
      have := Nat.find_min ex (show s-1 < s by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact not_lt.mp this
    have sR : s < R := by
      by_contra! w
      have := mono w
      omega
    refine bad (good s0 ?_ (by omega) sR ?_)
    · by_contra! w
      have := o2 s sR (by omega)
      omega
    · by_contra! w
      have := o3 s (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨s4,sR⟩,w⟩) s0
      omega
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_))
  · rw [Finset.card_range]
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ n fun s _ => ?_).trans ?_)
    · rw [Nat.card_Ico]; omega
    · rw [Finset.card_range,smul_eq_mul,Nat.mul_comm]
  · refine Finset.card_biUnion_le.trans (le_trans (le_of_eq ?_) (late_mass A a R m))
    exact Finset.sum_congr rfl fun s _ => Nat.card_Ico _ _

/-! ## When cut 3 returns at every precision -/

lemma sep_iff : ¬ Supply 3 3 ↔ ∃ h, ∀ c > 3, phs h c ≠ phs h 3 := by
  constructor
  · intro n
    unfold Supply at n
    push Not at n
    obtain ⟨h,hh⟩ := n
    refine ⟨h,fun c hc e => hh ⟨c-3,by omega,by simp [seg_self],?_⟩⟩
    rw [Nat.add_sub_of_le hc.le,e]
  · rintro ⟨h,hh⟩ s
    obtain ⟨d,p,-,b⟩ := s h
    exact hh (3+d) (by omega) b.symm

lemma right_far {i : ℕ} (h : 1 ≤ i) : left^[i+2] 3 ≤ right^[i] 3 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [show i+1+2 = i+3 by omega,iterate_add_apply left i 3,iterate_succ_apply right]
    exact pads_le (by decide) i

/-- Then every interval [x,x+x/5] from cut 10 on is strongly supplied. -/
theorem strong_fifth (h : Supply 3 3) (hx : 10 ≤ x) (hn : n ≤ x/5) : Strong x (x+n) := by
  have h : Strong 3 3 := forwardThree.mp h
  have ex : ∃ i, x < left^[i+1] 3 := ⟨x,by have := left_iter_ge (le_refl 3) (x+1); omega⟩
  let i := Nat.find ex
  have up : x < left^[i+1] 3 := Nat.find_spec ex
  have pos : 1 ≤ i := by
    by_contra! w
    rw [show i = 0 by omega] at up
    have : left^[0+1] 3 = 4 := by decide
    omega
  have lo : left^[i] 3 ≤ x := by
    have := Nat.find_min ex (show i-1 < i by omega)
    rw [Nat.sub_add_cancel pos] at this
    exact not_lt.mp this
  have hi := right_far pos
  rw [show i+2 = i+1+1 by omega,iterate_succ_apply' left] at hi
  have g := left_gain (left^[i+1] 3)
  obtain ⟨s,-,-⟩ := bands h (i-1)
  rw [Nat.sub_add_cancel pos] at s
  exact s.sub lo (by omega) (by omega)

/-- A strongly supplied word has any number of disjoint later copies. -/
theorem many (h : Strong x (x+n)) (m : ℕ) : Rep n m x := by
  suffices H : ∀ m, ∃ C : Finset ℕ, ∃ B, C.card = m ∧ (∀ c ∈ C, c+n ≤ B) ∧
      (∀ c ∈ C, x+n ≤ c ∧ x < c ∧ seg c (c+n) = seg x (x+n)) ∧
      ∀ c ∈ C, ∀ c' ∈ C, c < c' → c+n ≤ c' by
    obtain ⟨C,-,a,-,b,c⟩ := H m
    exact ⟨C,a,b,c⟩
  intro m
  induction m with
  | zero => exact ⟨∅,0,rfl,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨C,B,c,b,f,g⟩ := ih
    obtain ⟨d,l,s⟩ := h 0 (B+n+1)
    have new : ∀ y ∈ C, y < x+d := fun y hy => by have := b y hy; omega
    refine ⟨insert (x+d) C,x+d+n,?_,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun q => (new _ q).ne rfl),c]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · have := b y hy; omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · refine ⟨by omega,by omega,?_⟩
        rw [s.eq,show x+n+d = x+d+n by omega]
      · exact f y hy
    · intro y hy z hz l'
      rcases Finset.mem_insert.mp hy with rfl | hy <;> rcases Finset.mem_insert.mp hz with rfl | hz
      · omega
      · have := new z hz; omega
      · have := b y hy; omega
      · exact g y hy z hz l'

#print axioms count
#print axioms strong_fifth
#print axioms many
#print axioms sep_iff
end Kol.Scale
