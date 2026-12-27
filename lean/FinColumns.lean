import CxBan

/-! finitely-many-subsystems, Lemma 5.1: parity columns and records. -/
namespace Kol.CH
open List Set Function
open Kol.ReturnGaps Kol.CX
variable {g g' k j : ℕ} {z : List Bool}

/-- The parity column at the cut g, last letter first. -/
def cl : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, g => (P^[k] g).bodd :: cl k g

/-- The record at g: the parities of the right ends. -/
def rc : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, g => (right^[k] g).bodd :: rc k g

lemma rc_length : ∀ k g, (rc k g).length = k
  | 0, _ => rfl
  | k+1, g => by rw [rc,length_cons,rc_length k g]

/-- The number of parity columns of depth k at the cuts of K. -/
noncomputable def kap (k : ℕ) : ℕ := (range fun g : ℕ => fun t : Fin k => (P^[t] g).bodd).ncard

lemma cl_eq : ∀ k g, (ofFn fun t : Fin k => (P^[t] g).bodd).reverse = cl k g
  | 0, _ => by simp [cl]
  | k+1, g => by
    rw [ofFn_succ',concat_eq_append,reverse_append,cl,← cl_eq k g]; rfl

lemma kap_eq (k : ℕ) : kap k = (range fun g => cl k g).ncard := by
  have i : Injective fun c : Fin k → Bool => (ofFn c).reverse := fun a b h =>
    ofFn_injective (reverse_injective h)
  unfold kap
  rw [← ncard_image_of_injective _ i,← range_comp]
  congr 2; funext g; exact cl_eq k g

lemma P_right (k g : ℕ) : P^[k] g ≤ right^[k] g := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (P_mono ih).trans (Nat.le_succ _)

/-- The word V. -/
def Vw (k g : ℕ) : List Bool := seg (P^[k] g) (right^[k] g)

lemma right_bodd (k g : ℕ) : (right^[k] g).bodd = ((P^[k] g).bodd ^^ (Vw k g).length.bodd) := by
  have h := P_right k g
  unfold Vw
  rw [length_seg,← Nat.bodd_add,Nat.add_sub_of_le h]

lemma Vw_succ (k g : ℕ) : Vw (k+1) g = E (P^[k] g).bodd (Vw k g) ++ [(right^[k] g).bodd] := by
  have h := P_right k g
  unfold Vw
  rw [iterate_succ_apply',iterate_succ_apply',E_seg h]
  change seg _ (P (right^[k] g)+1) = _
  rw [seg_snoc (P_mono h),k_P]

/-- The record and the column determine each other. -/
lemma same (g g' : ℕ) : ∀ k, (cl k g = cl k g' ↔ rc k g = rc k g') ∧
    (cl k g = cl k g' → Vw k g = Vw k g')
  | 0 => ⟨by simp [cl,rc],fun _ => by simp [Vw,seg_self]⟩
  | k+1 => by
    obtain ⟨h1,h2⟩ := same g g' k
    have key (q : cl k g = cl k g') : (P^[k] g).bodd = (P^[k] g').bodd ↔
        (right^[k] g).bodd = (right^[k] g').bodd := by
      rw [right_bodd,right_bodd,h2 q]
      cases (P^[k] g).bodd <;> cases (P^[k] g').bodd <;> cases (Vw k g').length.bodd <;> decide
    refine ⟨?_,fun q => ?_⟩
    · rw [cl,cl,rc,rc,cons.injEq,cons.injEq]
      exact ⟨fun h => ⟨(key h.2).1 h.1,h1.1 h.2⟩,fun h => ⟨(key (h1.2 h.2)).2 h.1,h1.2 h.2⟩⟩
    · rw [cl,cl,cons.injEq] at q
      rw [Vw_succ,Vw_succ,q.1,h2 q.2,(key q.2).1 q.1]

lemma gap_rc : ∀ k, (∀ i < k, 1 ≤ left^[i] g) → seg (left^[k] g) (right^[k] g) = Mk (rc k g)
  | 0, _ => by simp [rc,Mk,seg_self]
  | k+1, h => by
    have ih := gap_rc k fun i hi => h i (by omega)
    rw [iterate_succ_apply',iterate_succ_apply',pad_seg (h k (by omega)) (iter_le g k),ih,k_P]
    rfl

lemma rc_mem (h : 2 ≤ g) : rc k g ∈ layer RK k :=
  mem_layer.2 ⟨rc_length k g,_,by
    rw [← gap_rc k fun i _ => one_le_two.trans (h.trans (iter_ge h i))]; exact occ_seg (iter_le g k)⟩

lemma rc_of_mem (h : z ∈ layer RK k) : ∃ g, z = rc k g := by
  obtain ⟨l,c,o⟩ := mem_layer.1 h
  by_cases e : z = []
  · subst e; subst l; exact ⟨0,rfl⟩
  obtain ⟨g,-,h1,h2,h3⟩ := occ_gap z c e o
  refine ⟨g,Mk_inj _ _ ?_⟩
  subst l
  rw [← gap_rc _ h1,← h3,← h2]
  exact o.symm

/-- Lemma 5.1. -/
theorem lemma_five_one (k : ℕ) : (layer RK k).card ≤ kap k ∧ kap k ≤ (layer RK k).card+2 := by
  classical
  choose f hf using fun z : layer RK k => rc_of_mem z.2
  have fin : (range fun g => cl k g).Finite := by
    refine ((finite_length_eq Bool k).subset ?_)
    rintro _ ⟨g,rfl⟩
    change (cl k g).length = k
    rw [← cl_eq]; simp
  rw [kap_eq,ncard_eq_toFinset_card _ fin]
  constructor
  · rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn (fun z => cl k (f z)) (fun z _ => ?_) fun a _ b _ h => ?_
    · exact fin.mem_toFinset.2 ⟨_,rfl⟩
    · exact Subtype.ext ((hf a).trans (((same _ _ k).1.1 h).trans (hf b).symm))
  · have sub : fin.toFinset ⊆ (layer RK k).attach.image (fun z => cl k (f z)) ∪ {cl k 0,cl k 1} := by
      intro c hc
      obtain ⟨g,rfl⟩ := fin.mem_toFinset.1 hc
      by_cases h : 2 ≤ g
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨rc k g,rc_mem h⟩,Finset.mem_attach _ _,?_⟩)
        exact (same _ _ k).1.2 (hf ⟨rc k g,rc_mem h⟩).symm
      · refine Finset.mem_union_right _ ?_
        obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
        · simp
        · simp
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ?_ Finset.card_le_two))
    exact Finset.card_image_le.trans (Finset.card_attach).le

end Kol.CH
#print axioms Kol.CH.lemma_five_one
