import ColFork
import ColSeeds
namespace Kol.Columns
open Kol.Strips Finset
open scoped Classical
noncomputable section

def allAt (k : ℕ) := (menu k).filter (fun w => ∃ x, phs k x = w)
def extra (k : ℕ) := allAt k \ V k

lemma all_iff {k : ℕ} {w : Word} : w ∈ allAt k ↔ ∃ x, phs k x = w := by
  rw [allAt,mem_filter]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  obtain ⟨x,rfl⟩ := p
  exact allowed _ _

lemma all_count (k : ℕ) : (allAt k).card = count k + (extra k).card := by
  have m : V k ⊆ allAt k := by
    intro w h
    obtain ⟨x,_,e⟩ := recurring.mp h 0
    exact all_iff.mpr ⟨x,e⟩
  rw [extra,card_sdiff_of_subset m,count,Nat.add_sub_of_le (card_le_card m)]

lemma extraMono (k : ℕ) : (extra k).card ≤ (extra (k+1)).card := by
  suffices extra k ⊆ (extra (k+1)).image (List.take k) from
    (card_le_card this).trans card_image_le
  intro w h
  obtain ⟨l,r⟩ := mem_sdiff.mp h
  obtain ⟨x,rfl⟩ := all_iff.mp l
  refine mem_image.mpr ⟨phs (k+1) x,mem_sdiff.mpr ⟨all_iff.mpr ⟨x,rfl⟩,?_⟩,
    take_phs (Nat.le_succ _) _⟩
  rw [snoc]
  exact fun t => r (predV t)

theorem ordinary {d n k : ℕ} (inf : InfiniteMarks) (l : d ≤ k) (h : Universal d n) :
    2^d ≤ (allAt (k+1)).card - (allAt k).card := by
  rw [all_count,all_count]
  have := growth inf l h
  have := extraMono k
  omega

def FinalTwelve := ∀ t : Word, t.length = 12 → Transfer (ones 12) 28 28 t

theorem universal12 (h : FinalTwelve) : Universal 12 101 :=
  fun t e => chain lemma5 (h t e) (by decide)

theorem theoremOne (inf : InfiniteMarks) (k : ℕ) :
    (6 ≤ k → 64 ≤ (allAt (k+1)).card - (allAt k).card ∧ 64 ≤ count (k+1) - count k) ∧
    (FinalTwelve → 12 ≤ k → 4096 ≤ (allAt (k+1)).card - (allAt k).card ∧
      4096 ≤ count (k+1) - count k) :=
  ⟨fun l => ⟨ordinary (n := 16) inf l six,growthSix inf l⟩,
   fun h l => ⟨ordinary inf l (universal12 h),growth inf l (universal12 h)⟩⟩

#print axioms theoremOne
end
end Kol.Columns
