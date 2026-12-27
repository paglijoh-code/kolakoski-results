import ParityTrim
import KolakoskiCore.PrefixReturns

/-! parity-trimming, the common cutoff and the four equivalent statements. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Filter
variable {i j m n p q r x y z w u v : ℕ}

/-- The parent of an interval with at least two sites. Its depth is one larger. -/
theorem parent_loss (hx : 2 ≤ x) (xz : x+2 ≤ z) : ∃ u v, 2 ≤ u ∧ u ≤ v ∧ v-u < z-x ∧
    (x = left u ∨ x = P u) ∧ (z = P v ∨ z = right v) ∧
    ∀ r, Far r x z ↔ Far (r+1) u v := by
  classical
  have ex : ∃ u, x+1 < P (u+1) := ⟨x+1,by have := PR.P_gt (show 2 ≤ x+1+1 by omega); omega⟩
  have ez : ∃ v, z-1 ≤ P v := ⟨z,by have := le_P z; omega⟩
  let u := Nat.find ex
  let v := Nat.find ez
  have u2 : x+1 < P (u+1) := Nat.find_spec ex
  have u1 : P u ≤ x+1 := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h]; exact Nat.zero_le _
    · have := Nat.find_min ex (show u-1 < u by omega)
      rwa [Nat.sub_add_cancel h,not_lt] at this
  have v1 : z-1 ≤ P v := Nat.find_spec ez
  have v2 : ∀ i < v, P i < z-1 := fun i hi => not_le.mp (Nat.find_min ez hi)
  have d : Decoded x z u v := ⟨u1,u2,v1,v2⟩
  have uv := (far_reduce (r := 0) (by omega) xz d).1
  have hu : 2 ≤ u := by
    by_contra! w
    have := P_mono (show u+1 ≤ 2 by omega)
    rw [show P 2 = 3 by decide] at this
    omega
  have nu := P_next u
  have nv := P_next (v-1)
  have pv := v2 (v-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at nv
  have gr := SQ.P_add_ge uv
  have l : left u = P u-1 := rfl
  have pu := le_P u
  refine ⟨u,v,hu,uv,?_,by omega,by unfold ReturnGaps.right; omega,
    fun r => (far_reduce (by omega) xz d).2⟩
  rcases uv.eq_or_lt with e | e
  · omega
  · have := SQ.P_add_ge (show u+1 ≤ v from e)
    omega

/-- Bad intervals of width at most one. -/
def BadSeed (p : ℕ × ℕ) := 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+1 ∧ ¬ Strong p.1 p.2

/-- Pads of the bad seeds with at most one letter omitted at either side. -/
def Tier : ℕ → Set (ℕ × ℕ)
  | 0 => {p | BadSeed p}
  | j+1 => {p | ∃ q ∈ Tier j, (p.1 = left q.1 ∨ p.1 = P q.1) ∧ (p.2 = P q.2 ∨ p.2 = right q.2)}

lemma tier_finite (h : {p | BadSeed p}.Finite) (j : ℕ) : (Tier j).Finite := by
  induction j with
  | zero => exact h
  | succ j ih =>
    apply ((((ih.image fun q => (left q.1,P q.2)).union (ih.image fun q => (left q.1,right q.2))).union
      (ih.image fun q => (P q.1,P q.2))).union (ih.image fun q => (P q.1,right q.2))).subset
    rintro ⟨x,y⟩ ⟨q,hq,h1,h2⟩
    simp only at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨q,hq,rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨q,hq,rfl⟩))
    · exact Or.inl (Or.inr ⟨q,hq,rfl⟩)
    · exact Or.inr ⟨q,hq,rfl⟩

lemma not_strong (xy : x ≤ y) : ¬ Strong x y ↔ ∃ r, ¬ Far r x y := by
  rw [← far_strong xy,not_forall]

/-- Every bad interval descends to a bad seed whose depth grows by the number of steps. -/
theorem descend (n : ℕ) : ∀ x y, y-x ≤ n → 2 ≤ x → x ≤ y → ¬ Strong x y →
    ∃ j, (x,y) ∈ Tier j ∧ ∃ q, BadSeed q ∧ ∀ r, Far r x y → Far (r+j) q.1 q.2 := by
  induction n with
  | zero =>
    intro x y w hx xy no
    have b : BadSeed (x,y) := ⟨hx,xy,by simp only; omega,no⟩
    exact ⟨0,b,(x,y),b,fun r h => h⟩
  | succ n ih =>
    intro x y w hx xy no
    by_cases s : y ≤ x+1
    · have b : BadSeed (x,y) := ⟨hx,xy,s,no⟩
      exact ⟨0,b,(x,y),b,fun r h => h⟩
    obtain ⟨u,v,hu,uv,l,e1,e2,f⟩ := parent_loss hx (show x+2 ≤ y by omega)
    have no' : ¬ Strong u v := by
      obtain ⟨r,hr⟩ := (not_strong xy).mp no
      exact (not_strong uv).mpr ⟨r+1,fun h => hr ((f r).mpr h)⟩
    obtain ⟨j,hj,q,hq,g⟩ := ih u v (by omega) hu uv no'
    refine ⟨j+1,⟨(u,v),hj,e1,e2⟩,q,hq,fun r h => ?_⟩
    have := g (r+1) ((f r).mp h)
    rwa [show r+1+j = r+(j+1) by omega] at this

/-- Recurrent intervals without strong supply. -/
def BadPairs : Set (ℕ × ℕ) := {p | 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Far 0 p.1 p.2 ∧ ¬ Strong p.1 p.2}

theorem bad_finite (h : ∃ Y, ∀ x ≥ Y, Strong x (x+1)) : BadPairs.Finite := by
  obtain ⟨Y,hY⟩ := h
  have fin : {p | BadSeed p}.Finite := by
    apply ((Set.finite_Iio Y).prod (Set.finite_Iio (Y+1))).subset
    rintro ⟨x,y⟩ ⟨_,xy,l,no⟩
    simp only at xy l no
    have : x < Y := by
      by_contra! g
      exact no ((hY x g).sub le_rfl xy l)
    exact ⟨this,by simp only [Set.mem_Iio]; omega⟩
  have ex : ∀ p, BadSeed p → ∃ r, ¬ Far r p.1 p.2 := fun p hp => (not_strong hp.2.1).mp hp.2.2.2
  choose! f hf using ex
  obtain ⟨R,hR⟩ := (fin.image f).bddAbove
  apply ((Set.finite_Iio R).biUnion fun j _ => tier_finite fin j).subset
  rintro ⟨x,y⟩ ⟨hx,xy,far,no⟩
  obtain ⟨j,hj,q,hq,g⟩ := descend (y-x) x y le_rfl hx xy no
  have jR : j < R := by
    by_contra! l
    have := hR (Set.mem_image_of_mem f hq)
    exact hf q hq ((g 0 far).weaken (by omega))
  exact Set.mem_biUnion jR hj

/-- One cutoff works for all widths of recurrent intervals. -/
theorem common_cutoff (h : BadPairs.Finite) :
    ∃ N, ∀ x ≥ N, ∀ y ≥ x, Far 0 x y → Strong x y := by
  obtain ⟨B,hB⟩ := (h.image Prod.fst).bddAbove
  refine ⟨B+3,fun x hx y xy f => ?_⟩
  by_contra no
  have := hB (Set.mem_image_of_mem Prod.fst (show (x,y) ∈ BadPairs from ⟨by simp only; omega,xy,f,no⟩))
  simp only at this
  omega

/-- If K recurs then each prefix recurs at even cuts. -/
lemma even_prefix (h : ∀ m, Far 0 0 m) (m : ℕ) : Far 1 0 m := by
  intro M
  let N := P m+6
  obtain ⟨a,l,p⟩ := h N (2*M+2)
  have s : a ∈ PR.S N := ⟨by omega,fun i hi => by
    have := p.letter (Nat.zero_le i) hi
    simpa using this⟩
  obtain ⟨b,hb,e,ab⟩ := (PR.thm1 (by omega) a).mp s
  have g : m ≤ PR.G N := by
    unfold PR.G
    rw [Nat.le_find_iff]
    intro j hj
    have := P_mono hj.le
    simp only [PR.F,N]; omega
  refine ⟨b,by have := double b; omega,?_,?_⟩
  · have := SQ.seg_eq_map b m
    have t := SQ.seg_eq_map 0 m
    simp only [Nat.zero_add] at t
    rw [Nat.sub_zero,this,t]
    apply List.map_congr_left
    intro i hi
    exact hb.2 i (by have := List.mem_range.mp hi; omega)
  · exact phs_one.mpr (by rw [e]; rfl)

lemma exceptional_far (h : {c | seg c (c+n) = seg x (x+n) ∧ c.bodd = x.bodd}.Finite) :
    ¬ Far 1 x (x+n) := by
  intro f
  obtain ⟨B,hB⟩ := h.bddAbove
  obtain ⟨c,l,p⟩ := f (B+1)
  have := hB (show c ∈ _ from ⟨by simpa only [Nat.add_sub_cancel_left] using p.word,phs_one.mp p.bits⟩)
  omega

theorem bad_vanish (h : BadPairs.Finite) : ∃ n₀, ∀ n ≥ n₀, EP n = 0 := by
  obtain ⟨W,hW⟩ := (h.image fun p : ℕ × ℕ => p.2-p.1).bddAbove
  have start : ∃ m₀, ∀ n ≥ m₀, ∀ c ≤ 1, Far 0 c (c+n) → Far 1 c (c+n) := by
    by_cases rec : ∀ m, Far 0 0 m
    · refine ⟨0,fun n _ c hc _ => ?_⟩
      exact (even_prefix rec (c+n)).sub (Nat.zero_le c) (Nat.le_add_right c n) le_rfl
    · push Not at rec
      obtain ⟨m,hm⟩ := rec
      refine ⟨m+2,fun n hn c hc f => (hm ?_).elim⟩
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact f.sub le_rfl (Nat.zero_le m) (by omega)
      · intro M
        obtain ⟨y,l,p⟩ := f (M+1)
        have a := p.letter (x := 1) le_rfl (by omega)
        have b := p.letter (x := 2) (by omega) (by omega)
        rw [Nat.sub_self,Nat.add_zero,show k 1 = true by decide] at a
        rw [show y+(2-1) = y+1 by omega,show k 2 = true by decide] at b
        have c : k (y-1) = false := by
          have := no_222 (y-1)
          rw [show y-1+1 = y by omega,show y-1+2 = y+1 by omega,a,b] at this
          simpa using this
        have g := p.left le_rfl (by omega) (by omega) (show k (y-1) = k (1-1) by rw [c]; decide)
        exact ⟨y-1,by omega,g.sub le_rfl (Nat.zero_le m) (by omega) |>.weaken le_rfl⟩
  obtain ⟨m₀,hm⟩ := start
  refine ⟨max (W+1) m₀,fun n hn => ?_⟩
  unfold EP
  rw [Set.ncard_eq_zero (exceptional_finite n)]
  by_contra ne
  obtain ⟨w,rec,p,⟨c,hc,rfl⟩,fin⟩ := Set.nonempty_iff_ne_empty.mpr ne
  subst hc
  have no := exceptional_far fin
  have f : Far 0 c (c+n) := fun M => by
    obtain ⟨y,l,e⟩ := rec M
    exact ⟨y,l,by rw [Nat.add_sub_cancel_left]; exact e,rfl⟩
  rcases Nat.lt_or_ge 1 c with g | g
  · have := hW (Set.mem_image_of_mem _ (show (c,c+n) ∈ BadPairs from
      ⟨g,Nat.le_add_right c n,f,fun s => no ((far_strong (Nat.le_add_right c n)).mpr s 1)⟩))
    simp only [Nat.add_sub_cancel_left] at this
    omega
  · exact no (hm n (by omega) c g f)

lemma three_upper (x j : ℕ) : P (x+3*j) ≤ P x+5*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := P_succ (x+3*j)
    have h2 := P_succ (x+3*j+1)
    have h3 := P_succ (x+3*j+2)
    rw [show x+3*(j+1) = x+3*j+2+1 by omega]
    have no := no_222 (x+3*j)
    cases a : k (x+3*j) <;> cases b : k (x+3*j+1) <;> cases c : k (x+3*j+2) <;>
      simp_all [val] <;> omega

/-- The band in the public example. -/
theorem elementary_band : Sums (5/4) (7/4) := by
  refine ⟨9,fun x n hn => ?_⟩
  have lo := run_grow x n
  have hi := three_upper x (n/3)
  have m1 := P_next (x+3*(n/3))
  have m2 := P_next (x+3*(n/3)+1)
  have mono := P_mono (Nat.le_add_right x n)
  have r := Nat.div_add_mod n 3
  have hr := Nat.mod_lt n (show 0 < 3 by omega)
  have up : 4*(P (x+n)-P x) ≤ 7*n := by
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with e | e | e
    · rw [show x+3*(n/3) = x+n by omega] at hi; omega
    · rw [show x+3*(n/3)+1 = x+n by omega] at m1; omega
    · rw [show x+3*(n/3)+1+1 = x+n by omega] at m2; omega
  have dn : 5*n ≤ 4*(P (x+n)-P x) := by omega
  have up : (4 : ℝ)*((P (x+n)-P x : ℕ) : ℝ) ≤ 7*n := by exact_mod_cast up
  have dn : (5 : ℝ)*n ≤ 4*((P (x+n)-P x : ℕ) : ℝ) := by exact_mod_cast dn
  rw [Nat.cast_sub mono] at up dn
  constructor <;> linarith

/-- The hypothesis of the trimming theorem for some admissible constants. -/
def PowerLaw := ∃ a b α : ℝ, 1 < a ∧ a ≤ b ∧ Sums a b ∧ 0 ≤ α ∧ α < Real.log a/Real.log b ∧
  (fun n : ℕ => (EP n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)^α

lemma vanish_power (h : ∃ n₀, ∀ n ≥ n₀, EP n = 0) : PowerLaw := by
  obtain ⟨n₀,h⟩ := h
  refine ⟨5/4,7/4,0,by norm_num,by norm_num,elementary_band,le_rfl,
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)),?_⟩
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop n₀] with n hn
  rw [h n hn]; simp

/-- The four equivalent statements of parity-trimming. -/
theorem parity_equivalence : List.TFAE [PowerLaw, ∃ Y, ∀ x ≥ Y, Strong x (x+1),
    BadPairs.Finite, ∃ n₀, ∀ n ≥ n₀, EP n = 0] := by
  tfae_have 1 → 2 := fun ⟨_,_,_,ha,ab,hs,h0,hl,hE⟩ => trimming ha ab hs h0 hl hE 1
  tfae_have 2 → 3 := bad_finite
  tfae_have 3 → 4 := bad_vanish
  tfae_have 4 → 1 := vanish_power
  tfae_finish

#print axioms parity_equivalence
#print axioms common_cutoff
#print axioms parent_loss
end Kol.Pairs
