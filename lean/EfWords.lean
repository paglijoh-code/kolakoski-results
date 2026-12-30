import EfBias
import TrRem

/-! early-forks, Section 7, Theorem 9: words with both next letters before the first conflict. -/
namespace Kol.Fr
open List Function Filter Topology Kol.Hist
variable {n N l : ℕ}

/-- p(m): the number of words of m letters in K. -/
noncomputable def pT (m : ℕ) : ℕ := (Set.range fun x => seg x (x+m)).ncard

/-- s(n, N): the number of words of n letters seen with both next letters in K₁…K_N. -/
noncomputable def sn (n N : ℕ) : ℕ := (Both n N).ncard

lemma range_finite (m : ℕ) : (Set.range fun x => seg x (x+m)).Finite :=
  (words_finite m).subset (by rintro _ ⟨x,rfl⟩; exact len_win x _)

lemma pn_le_pT (m N : ℕ) : pn m N ≤ pT m :=
  Set.ncard_le_ncard (Set.image_subset_range _ _) (range_finite m)

lemma pn_mono {m N N' : ℕ} (h : N ≤ N') : pn m N ≤ pn m N' :=
  Set.ncard_le_ncard (Set.image_mono fun x hx => le_trans (show x+m ≤ N from hx) h)
    ((range_finite m).subset (Set.image_subset_range _ _))

lemma pT_pos (m : ℕ) : 1 ≤ pT m := (Set.ncard_pos (range_finite m)).2 ⟨_,0,rfl⟩

/-- p(n) ≤ 64n⁵. -/
theorem pT_five (hn : 1 ≤ n) : pT n ≤ 64*n^5 := by
  classical
  have f := range_finite n
  choose g hg using fun w : (Set.range fun x => seg x (x+n)) => w.2
  have := f.to_subtype
  obtain ⟨M,hM⟩ := (Set.finite_range g).bddAbove
  refine le_trans ?_ (F4 n (M+1) hn)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun w hw => ?_) (Finset.finite_toSet _)
  rw [Finset.coe_image]
  exact ⟨g ⟨w,hw⟩,Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hM ⟨_,rfl⟩))),hg ⟨w,hw⟩⟩

/-- Theorem 9, (8). -/
theorem theorem_nine (hn : 3 ≤ n) (hN : n+2 ≤ N) (con : Conf n) (free : Free n N) :
    N-n < P^[sn n N+1] (pn (n+1) N) ∧ P^[sn n N+1] (pn (n+1) N) ≤ 2^(sn n N+1)*pn (n+1) N := by
  refine ⟨?_,iter_two _ _⟩
  have w := words_count n N
  rcases le_total (R n) N with h | h
  · rw [min_eq_right h] at w
    exact (four_prefix (by omega) h free con).trans_le (P_iter_mono _ w)
  · rw [min_eq_left h] at w
    have : 2 ≤ pn (n+1) N := by omega
    have a := iter_big this (sn n N+1)
    omega

/-- Theorem 9, the bound for L(n). -/
theorem theorem_nine_L (hn : 3 ≤ n) (hl : L n = l) : l ≤ n+1+2^(bn n+1)*pT (n+1) := by
  have c : Conf n := conf_iff.2 (by rw [hl]; exact ENat.natCast_ne_top _)
  have p := pT_pos (n+1)
  have q : 1 ≤ 2^(bn n+1) := Nat.one_le_two_pow
  have pq : 1 ≤ 2^(bn n+1)*pT (n+1) := Nat.mul_pos q p
  by_cases h : l ≤ n+2
  · omega
  obtain ⟨N,rfl⟩ : ∃ N, l = N+1 := ⟨l-1,by omega⟩
  have f : Free n N := free_of_lt (by rw [hl]; exact Nat.cast_lt.2 (Nat.lt_succ_self N))
  obtain ⟨a,b⟩ := theorem_nine hn (by omega) c f
  have e : sn n N = bn n := by rw [sn,bn,Bw_eq hl]
  rw [e] at a b
  have := Nat.mul_le_mul_left (2^(bn n+1)) (pn_le_pT (n+1) N)
  omega

/-- L(n) ≤ n+1+2^(b(n)+1)·64(n+1)⁵; so L(n) is at most a power of n if b(n) = O(log n). -/
theorem nine_five (hn : 3 ≤ n) (hl : L n = l) : l ≤ n+1+2^(bn n+1)*(64*(n+1)^5) := by
  have := theorem_nine_L hn hl
  have := Nat.mul_le_mul_left (2^(bn n+1)) (pT_five (n := n+1) (by omega))
  omega

/-- p(n+1, N) ≥ p(n, N)+s(n, N)-1. -/
theorem pn_step (n N : ℕ) : pn n N+sn n N ≤ pn (n+1) N+1 := by
  classical
  let Ec : Bool → Set (List Bool) := fun c => {u | ∃ x, x+n+1 ≤ N ∧ seg x (x+n) = u ∧ k (x+n) = c}
  have fin : ∀ c, (Ec c).Finite := fun c => (range_finite n).subset (by rintro _ ⟨x,-,rfl,-⟩; exact ⟨x,rfl⟩)
  have inter : Ec false ∩ Ec true = Both n N := by
    ext u; constructor
    · rintro ⟨⟨x,hx,ex,kx⟩,⟨y,hy,ey,ky⟩⟩
      exact ⟨x,y,hx,hy,ex,ey,by rw [kx,ky]; decide⟩
    · rintro ⟨x,y,hx,hy,ex,ey,ne⟩
      cases kx : k (x+n) with
      | false => exact ⟨⟨x,hx,ex,kx⟩,⟨y,hy,ey,by rw [kx] at ne; exact Bool.eq_true_of_not_eq_false (Ne.symm ne)⟩⟩
      | true => exact ⟨⟨y,hy,ey,by rw [kx] at ne; exact Bool.eq_false_of_not_eq_true (Ne.symm ne)⟩,⟨x,hx,ex,kx⟩⟩
  have split : (fun x => seg x (x+(n+1))) '' {x | x+(n+1) ≤ N} =
      (fun u => u++[false]) '' Ec false ∪ (fun u => u++[true]) '' Ec true := by
    ext w; constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' : x+n+1 ≤ N := hx
      have e : seg x (x+(n+1)) = seg x (x+n)++[k (x+n)] := seg_snoc (Nat.le_add_right x n)
      change seg x (x+(n+1)) ∈ _
      rw [e]
      cases kx : k (x+n) with
      | false => exact Or.inl ⟨_,⟨x,hx',rfl,kx⟩,rfl⟩
      | true => exact Or.inr ⟨_,⟨x,hx',rfl,kx⟩,rfl⟩
    · rintro (⟨_,⟨x,hx,rfl,kx⟩,rfl⟩ | ⟨_,⟨x,hx,rfl,kx⟩,rfl⟩)
      all_goals
        refine ⟨x,hx,?_⟩
        have e : seg x (x+(n+1)) = seg x (x+n)++[k (x+n)] := seg_snoc (Nat.le_add_right x n)
        change seg x (x+(n+1)) = _
        rw [e,kx]
  have dis : Disjoint ((fun u => u++[false]) '' Ec false) ((fun u => u++[true]) '' Ec true) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,-,rfl⟩ ⟨v,-,e⟩
    have := (List.append_inj' e rfl).2
    simp at this
  have E : pn (n+1) N = (Ec false).ncard+(Ec true).ncard := by
    rw [pn,split,Set.ncard_union_eq dis ((fin _).image _) ((fin _).image _),
      Set.ncard_image_of_injective _ (List.append_left_injective _),
      Set.ncard_image_of_injective _ (List.append_left_injective _)]
  have U := Set.ncard_union_add_ncard_inter (Ec false) (Ec true) (fin _) (fin _)
  rw [inter] at U
  have all : (fun x => seg x (x+n)) '' {x | x+n ≤ N} ⊆ insert (seg (N-n) (N-n+n)) (Ec false ∪ Ec true) := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x+n ≤ N := hx
    by_cases h : x+n+1 ≤ N
    · refine Or.inr ?_
      cases kx : k (x+n) with
      | false => exact Or.inl ⟨x,h,rfl,kx⟩
      | true => exact Or.inr ⟨x,h,rfl,kx⟩
    · obtain rfl : x = N-n := by omega
      exact Or.inl rfl
  have c := Set.ncard_le_ncard all (((fin _).union (fin _)).insert _)
  have c' := Set.ncard_insert_le (seg (N-n) (N-n+n)) (Ec false ∪ Ec true)
  change pn n N ≤ _ at c
  unfold sn; omega
end Kol.Fr
