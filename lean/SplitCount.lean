import SplitWords
import LlRow

/-! split-measures, section 2: counting windows of K in an interval of sites. -/
namespace Kol.Split
open List Set MeasureTheory TT TZ OM FG DZ Kol.FS
open scoped Classical
variable {S : Set (ℤ → Bool)} {a b s e n : ℕ}

/-- The number of sites of [s,e) at which K, padded to the left, lies in S. -/
noncomputable def cnt (s e : ℕ) (S : Set (ℤ → Bool)) : ℕ :=
  ((Finset.Ico s e).filter fun i : ℕ => zsh i Kz ∈ S).card

lemma cnt_univ : cnt s e univ = e-s := by simp [cnt]

lemma cnt_le : cnt s e S ≤ e-s :=
  (Finset.card_filter_le _ _).trans (Nat.card_Ico _ _).le

/-- The run starts over [a,b) whose derivative lies in S. -/
lemma cnt_Bs (a b : ℕ) (S : Set (ℤ → Bool)) :
    cnt (P a) (P b) (Bs ∩ Dz ⁻¹' S) = cnt a b S := by
  have key : ∀ a : ℕ, zsh ((P a : ℕ) : ℤ) Kz ∈ Bs ∧ Dz (zsh ((P a : ℕ) : ℤ) Kz) = zsh a Kz :=
    fun a => by
      rw [← (rs_Dz_nat a).1,mem_Bs_iff,isRS_zsh,zero_add,Dz_shift noTri_Kz isRS_Kz,Dz_Kz]
      exact ⟨isRS_rs noTri_Kz isRS_Kz a,rfl⟩
  unfold cnt
  rw [← Finset.card_image_of_injective ((Finset.Ico a b).filter fun i : ℕ => zsh i Kz ∈ S)
    FG.P_strictMono.injective]
  congr 1
  ext s
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_Ico,mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    obtain ⟨a,ha1,ha2⟩ := exists_anc 1 s
    simp only [Function.iterate_one] at ha1 ha2
    have hs : s = P a := by
      by_contra hne
      rw [mem_Bs_iff,isRS_zsh,zero_add] at h3
      have hv : P (a+1) = P a+val (k a) := P_succ a
      have h5 : k a = true := by
        cases h : k a
        · rw [h] at hv; simp at hv; omega
        · rfl
      rw [h5] at hv; simp at hv
      obtain rfl : s = P a+1 := by omega
      refine h3 ?_
      rw [show ((P a+1 : ℕ) : ℤ)-1 = (P a : ℕ) by push_cast; ring,Kz_nat,Kz_nat]
      exact (k_eq_iff a).mpr h5
    subst hs
    rw [(key a).2] at h4
    exact ⟨a,⟨⟨FG.P_strictMono.le_iff_le.mp h1,FG.P_strictMono.lt_iff_lt.mp h2⟩,h4⟩,rfl⟩
  · rintro ⟨a,⟨⟨h1,h2⟩,h3⟩,rfl⟩
    rw [(key a).2]
    exact ⟨⟨P_mono h1,FG.P_strictMono h2⟩,(key a).1,h3⟩

/-- The law of the sites of an interval. -/
lemma em_cnt (s n : ℕ) (hS : MeasurableSet S) :
    (BD.em (zsh s Kz) n : Measure (ℤ → Bool)).real S = (cnt s (s+(n+1)) S : ℝ)/(n+1 : ℕ) := by
  rw [BD.em_real _ _ hS]
  congr 2
  unfold cnt
  refine Finset.card_bij (fun i _ => s+i) (fun i hi => ?_) (fun i _ j _ h => by omega)
    fun j hj => ?_
  · rw [Finset.mem_filter,Finset.mem_range,zsh_zsh] at hi
    rw [Finset.mem_filter,Finset.mem_Ico]
    refine ⟨by omega,?_⟩
    convert hi.2 using 2; push_cast; ring
  · rw [Finset.mem_filter,Finset.mem_Ico] at hj
    refine ⟨j-s,?_,by omega⟩
    rw [Finset.mem_filter,Finset.mem_range,zsh_zsh]
    refine ⟨by omega,?_⟩
    convert hj.2 using 2; omega

lemma wd_Kz (z n : ℕ) : wd Kz z n = seg z (z+n) := by
  rw [← ofFn_seg,wd]
  congr 1

/-- The points whose window at a of length n has an exchange that does not occur. -/
def Cx (a : ℤ) (n : ℕ) : Set (ℤ → Bool) := {x | ¬ F (cw (wd x a n))}

lemma clopen_Cx (a : ℤ) (n : ℕ) : IsClopen (Cx a n) := by
  have hf : Continuous fun x : ℤ → Bool => (fun i : Fin n => x (a+i)) :=
    continuous_pi fun i => continuous_apply _
  exact (isClopen_discrete {v : Fin n → Bool | ¬ F (cw (List.ofFn v))}).preimage hf

/-- Inside an interval whose exchange occurs only the margins count. -/
lemma cnt_Cx (h : F (cw (seg s e))) (a : ℤ) (n : ℕ) : cnt s e (Cx a n) ≤ 2*(a.natAbs+n) := by
  have sub : ((Finset.Ico s e).filter fun i : ℕ => zsh i Kz ∈ Cx a n) ⊆
      Finset.Ico s (s+a.natAbs) ∪ Finset.Ico (e-(a.natAbs+n)) e := by
    intro i hi
    rw [Finset.mem_filter,Finset.mem_Ico] at hi
    rw [Finset.mem_union,Finset.mem_Ico,Finset.mem_Ico]
    by_contra q
    obtain ⟨z,hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (i : ℤ)+a by omega)
    refine hi.2 ?_
    rw [wd_zsh,show a+(i : ℤ) = (z : ℤ) by omega,wd_Kz]
    exact isFactor_infix (cw_infix (FS.seg_infix (by omega) (by omega) (by omega))) h
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico,Nat.card_Ico]; omega

/-- Two disjoint intervals inside a prefix. -/
lemma cnt_two {s e s' e' N : ℕ} (h : e ≤ s') (h' : e' ≤ N) (l : s' ≤ e') :
    cnt s e S+cnt s' e' S ≤ cnt 0 N S := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_Ico] at hi ⊢
    rcases hi with hi | hi
    · exact ⟨by omega,hi.2⟩
    · exact ⟨by omega,hi.2⟩
  · refine Finset.disjoint_left.2 fun i hi hj => ?_
    simp only [Finset.mem_filter,Finset.mem_Ico] at hi hj
    omega

#print axioms cnt_Bs
#print axioms cnt_Cx
end Kol.Split
