import StripWords

/-! singleton-doubling: the endpoint representation (results/returns/singleton-doubling). -/
namespace Kol.Sg
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest Kol.StripTest
open Kol.Pairs
variable {a b c x y z r t n m N L i j : ℕ}

/-- Endpoint lists. For late i the longest word from any cut x with α i ≤ x < α(i+1) that has a
later copy ends at β i, and it recurs arbitrarily late. -/
structure Ends (α β : ℕ → ℕ) (R : ℕ) : Prop where
  rpos : 1 ≤ R
  rle : R ≤ 5
  mono : StrictMono α
  mono' : StrictMono β
  per : ∃ i₀, ∀ i ≥ i₀, α (i+R) = left (α i) ∧ β (i+R) = right (β i)
  gap : ∀ M, ∃ i₀, ∀ i ≥ i₀, α (i+1)+M ≤ β i
  starts : Starts α β
  late : ∃ i₀, ∀ i ≥ i₀, Strong (α i) (β i)
  agree : ∃ n₀, ∀ n ≥ n₀, Pairs.F n = U n

lemma right_iter_width (ab : a ≤ b) (t : ℕ) : right^[t] a+(b-a) ≤ right^[t] b := by
  induction t with
  | zero => exact (Nat.add_sub_cancel' ab).le
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',right_eq,right_eq]
    have := SQ.P_add_ge (show right^[t] a ≤ right^[t] b by omega)
    omega

/-- Every start from 5 on lies in one of the cells of cut 5, and within the image of cut 5. -/
lemma cell_five (h : 5 ≤ y) : ∃ i, left^[i] 5 ≤ y ∧ y < left^[i+1] 5 ∧ y ≤ right^[i] 5 := by
  obtain ⟨i,_,l,u⟩ := layer (a := 5) (by omega) h
  refine ⟨i,l,?_,?_⟩
  · rwa [Function.iterate_succ_apply]
  · have := cell 5 i
    rw [show left 5 = 6 by decide +kernel] at u
    change left^[i] 6 ≤ right^[i] 5+1 at this
    omega

/-- A supplied interval from cut 5 recurs arbitrarily late. -/
theorem strong_five (h5 : 5 ≤ m) (h : Supply 5 m) : Strong 5 m := by
  by_contra no
  obtain ⟨R,M,hf⟩ := finite_full h5 no
  have ex : ∃ c, c > 5 ∧ At R 5 m c := (hit_supply h5).mpr h R
  have big : ∀ d, ∃ c > 5+d, At R 5 m c := by
    intro d
    induction d with
    | zero => exact ex
    | succ d ih =>
      obtain ⟨y,hy,g⟩ := ih
      obtain ⟨i,l,_,u⟩ := cell_five (y := y) (by omega)
      have w := right_iter_width h5 i
      have s : Hit R (left^[i] 5) (right^[i] m) :=
        (full_test (by omega) h5 i R).mpr ((hit_supply h5).mpr h _)
      obtain ⟨c,hc,q⟩ := s.sub (x := y) (z := y+(m-5)) l (by omega) (by omega)
      exact ⟨c,by omega,g.trans q⟩
  obtain ⟨c,hc,g⟩ := big M
  have := (hf c g).1
  omega

/-- The endpoint representation when cut 3 has supply. The furthest end m from cut 5 is finite
and is 10 or 11. -/
theorem ends_five (s : Supply 3 3) (nr : ¬ TailRec) :
    ∃ m, 10 ≤ m ∧ m ≤ 11 ∧ Supply 5 m ∧
      Ends (fun i => left^[i] 5) (fun i => right^[i] m) 1 := by
  have s1 : Supply 5 10 := by
    have : Hit 0 (left^[2] 3) (right^[2] 3) → True := fun _ => trivial
    refine (hit_supply (by omega)).mp fun r => ?_
    have := (full_test (a := 3) (b := 3) le_rfl le_rfl 2 r).mpr ((hit_supply le_rfl).mpr s _)
    rwa [show left^[2] 3 = 5 by decide +kernel,show right^[2] 3 = 10 by decide +kernel] at this
  have step : left 5 = 6 := by decide +kernel
  have fin : ∃ b ≥ 10, ¬ Supply 5 b := by
    by_contra! all
    refine nr ((four 0).2.mp fun N => ⟨left^[N] 5,?_,?_⟩)
    · have := left_iter_ge (show 3 ≤ 5 by omega) N; omega
    · have b0 := pads_le (show 5 ≤ 10+left^[4] (left^[N] 5) by omega) N
      have r0 := right_ge (10+left^[4] (left^[N] 5)) N
      have := (full_test (a := 5) (b := 10+left^[4] (left^[N] 5)) (by omega) (by omega) N 0).mpr
        ((hit_supply (by omega)).mpr (all _ (by omega)) _)
      have g := left_iter_ge (show 3 ≤ left^[N] 5 by
        have := left_iter_ge (show 3 ≤ 5 by omega) N; omega) 4
      exact this.sub le_rfl (by omega) (by omega)
  classical
  have sp := Nat.find_spec fin
  have mi := fun b => Nat.find_min fin (m := b)
  generalize Nat.find fin = B at sp mi
  have B11 : 11 ≤ B := by
    by_contra! l
    exact sp.2 (by rwa [show B = 10 by omega])
  have sm : Supply 5 (B-1) := by
    by_contra o
    exact mi (B-1) (by omega) ⟨by omega,o⟩
  have B12 : B-1 ≤ 11 := by
    by_contra! l
    have c : left^[4] (left^[4] 5) ≤ right^[4] (B-1) :=
      (show left^[4] (left^[4] 5) ≤ right^[4] 12 by decide +kernel).trans (right_mono (by omega) 4)
    exact nr ((four 0).1.mp (of_contact sm (by omega) (by omega) c 0))
  refine ⟨B-1,by omega,B12,sm,?_⟩
  have st := strong_five (by omega) sm
  have mo : StrictMono fun i => left^[i] 5 := strictMono_nat_of_lt_succ fun i => by
    have := left_iter_ge (show 3 ≤ 5 by omega) i
    have := left_grows (show 3 ≤ left^[i] 5 by omega)
    change left^[i] 5 < left^[i+1] 5
    rw [Function.iterate_succ_apply']
    omega
  have mo' : StrictMono fun i => right^[i] (B-1) := strictMono_nat_of_lt_succ fun i => by
    change right^[i] (B-1) < right^[i+1] (B-1)
    rw [Function.iterate_succ_apply',right_eq]
    have := le_P (right^[i] (B-1))
    omega
  have late (i : ℕ) : Strong (left^[i] 5) (right^[i] (B-1)) :=
    strong_pads (by omega) (by omega) st i
  obtain ⟨T,hT⟩ := cells (a := 5) (b := B-1) (by omega) (by omega) sm
    (by rw [Nat.sub_add_cancel (by omega)]; exact sp.2)
  have cellE (i : ℕ) (hi : T ≤ i) (x : ℕ) (l : left^[i] 5 ≤ x) (u : x < left^[i+1] 5) :
      Pairs.E x = ((right^[i] (B-1) : ℕ) : ℕ∞) := by
    refine hT i hi x l ?_
    rwa [Function.iterate_succ_apply,step] at u
  have starts : Starts (fun i => left^[i] 5) (fun i => right^[i] (B-1)) := by
    refine ⟨T,fun j hj => ⟨right^[j] (B-1)+1,fun n hn => ⟨fun x hx hh => ?_,fun i hi x l u =>
      contribution (cellE i (by omega) x l u)⟩⟩⟩
    have e := cellE j hj _ le_rfl (mo (Nat.lt_succ_self j))
    have no : LastStart (n-left^[j] 5) (left^[j] 5) := by
      have := pads_le (show 5 ≤ B-1 by omega) j
      exact (contribution e).mpr (by omega)
    have w := pads_le (show 5 ≤ B-1 by omega) j
    change x < left^[j] 5 at hx
    refine no (hh.sub (x := left^[j] 5) (z := left^[j] 5+(n-left^[j] 5)) hx.le (by omega) (by omega))
  refine ⟨le_rfl,by omega,mo,mo',⟨0,fun i _ => ⟨?_,?_⟩⟩,fun M => ⟨4+M,fun i hi => ?_⟩,starts,
    ⟨0,fun i _ => late i⟩,?_⟩
  · exact Function.iterate_succ_apply' _ _ _
  · exact Function.iterate_succ_apply' _ _ _
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    have c4 : left^[4] (left 5) ≤ right^[4] (B-1) :=
      (show left^[4] (left 5) ≤ right^[4] 10 by decide +kernel).trans (right_mono (by omega) 4)
    have g := surplus c4 d
    have := left_iter_ge (show 3 ≤ left 5 by decide +kernel) (4+d)
    change left^[4+d+1] 5+M ≤ right^[4+d] (B-1)
    rw [Function.iterate_succ_apply]
    omega
  · refine agree_of ?_
    obtain ⟨i₀,hs⟩ := starts
    obtain ⟨n₀,hs⟩ := hs i₀ le_rfl
    refine ⟨n₀,fun n hn x => ?_⟩
    obtain ⟨h1,h2⟩ := hs n hn
    by_cases l : left^[i₀] 5 ≤ x
    · have g5 := left_iter_ge (show 3 ≤ 5 by omega) i₀
      obtain ⟨i,l1,u,_⟩ := cell_five (y := x) (by omega)
      have ii : i₀ ≤ i := by
        by_contra! o
        have := mo.monotone (show i+1 ≤ i₀ by omega)
        change left^[i+1] 5 ≤ left^[i₀] 5 at this
        omega
      by_cases o : right^[i] (B-1) < x+n
      · exact Or.inr ((h2 i ii x l1 u).mpr o)
      · exact Or.inl ((late i).sub l1 (by omega) (by omega))
    · exact Or.inr (h1 x (Nat.lt_of_not_le l))

section
variable (A : ¬ Supply 3 3)
include A

/-- The full list of maximal intervals gives the endpoint representation. The period R is at most
the number of roots. -/
theorem ends_listed (h : Listed) : ∃ α β R, Enum α β ∧ Ends α β R ∧
    R ≤ {r | Root Supply r}.ncard ∧
    ∃ i₀, ∀ i ≥ i₀, α (i+1) ≤ β i ∧ ¬ Hit 0 (α (i+1)-1) (β i+1) := by
  classical
  obtain ⟨α,β,E⟩ := enum_exists A h
  obtain ⟨N,hN⟩ := late_block A h
  obtain ⟨fin,five,_⟩ := five_roots A h
  have ge (i : ℕ) : i ≤ α i := E.mono.le_apply
  have mo' : StrictMono β := strictMono_nat_of_lt_succ fun i =>
    (E.mem i).lt (E.mem (i+1)) (E.mono (Nat.lt_succ_self i))
  have pad (i : ℕ) : ∃ j, α j = left (α i) ∧ β j = right (β i) :=
    E.all _ _ ((E.mem i).pad A sup_supply)
  have four (i : ℕ) : 4 ≤ α i := (E.mem i).1
  obtain ⟨j₀,e1,e2⟩ := pad N
  have jN : N < j₀ := by
    by_contra! o
    have := E.mono.monotone o
    have := left_grows (show 3 ≤ α N by have := four N; omega)
    omega
  have per : ∀ d, α (N+d+(j₀-N)) = left (α (N+d)) ∧ β (N+d+(j₀-N)) = right (β (N+d)) := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero,Nat.add_sub_cancel' jN.le]; exact ⟨e1,e2⟩
    | succ d ih =>
      have nx := enum_next E (N+d)
      have c := child A nx (hN _ _ _ _ nx (by have := ge (N+d); omega)).1
      have q := enum_next E (N+d+(j₀-N))
      rw [ih.1,ih.2] at q
      have g := q.first c
      rw [show N+(d+1)+(j₀-N) = N+d+(j₀-N)+1 by omega,show N+(d+1) = N+d+1 by omega]
      exact ⟨g.2.1,g.2.2⟩
  have cnt : j₀-N ≤ {r | Root Supply r}.ncard := by
    have ex (i : ℕ) : ∃ p, Root Supply p ∧ ∃ t, left^[t] p = α i := by
      obtain ⟨t,p,q,g,pq,u,_⟩ := from_root A _ _ (E.mem i)
      exact ⟨p,⟨q,g,pq⟩,t,u⟩
    choose f hf g hg using ex
    have := Set.ncard_le_ncard (s := f '' (Finset.Ico N j₀ : Set ℕ)) (t := {r | Root Supply r})
      (by rintro _ ⟨i,_,rfl⟩; exact hf i) fin
    rw [Set.InjOn.ncard_image,Set.ncard_coe_finset,Nat.card_Ico] at this
    · exact this
    have key (i j : ℕ) (hi : N ≤ i) (ij : i < j) (hj : j < j₀) (e : f i = f j) : False := by
      have p3 : 3 ≤ f j := by obtain ⟨_,q,_⟩ := hf j; have := q.1; omega
      have a1 := hg i
      have a2 := hg j
      rw [e] at a1
      have lt : g i < g j := by
        by_contra! o
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le o
        rw [hd,Nat.add_comm,Function.iterate_add_apply,a2] at a1
        have := left_iter_ge (show 3 ≤ α j by have := four j; omega) d
        have := E.mono ij
        omega
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt lt
      rw [hd,show g i+d+1 = d+(1+g i) by omega,Function.iterate_add_apply,
        Function.iterate_add_apply,a1] at a2
      change left^[d] (left (α i)) = α j at a2
      have := left_grows (show 3 ≤ α i by have := four i; omega)
      have := four i
      have := left_iter_ge (show 3 ≤ left (α i) by omega) d
      have m1 := left_monotone (E.mono.monotone hi)
      have := E.mono hj
      omega
    intro i hi j hj e
    have hi := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
    have hj := Finset.mem_Ico.mp (Finset.mem_coe.mp hj)
    rcases Nat.lt_trichotomy i j with l | l | l
    · exact (key i j hi.1 l hj.2 e).elim
    · exact l
    · exact (key j i hj.1 l hi.2 e.symm).elim
  have contact (i : ℕ) (hi : N ≤ i) : α (i+1) ≤ β i ∧ ¬ Hit 0 (α (i+1)-1) (β i+1) :=
    hN _ _ _ _ (enum_next E i) (by have := ge i; omega)
  have per' (i : ℕ) (hi : N ≤ i) : α (i+(j₀-N)) = left (α i) ∧ β (i+(j₀-N)) = right (β i) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact per d
  have gap (M : ℕ) : ∀ i ≥ N+M*(j₀-N), α (i+1)+M ≤ β i := by
    induction M with
    | zero => intro i hi; exact (contact i (by omega)).1
    | succ M ih =>
      intro i hi
      rw [Nat.add_mul,Nat.one_mul] at hi
      have g := ih (i-(j₀-N)) (by omega)
      have p := per' (i-(j₀-N)) (by omega)
      have p' := per' (i-(j₀-N)+1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at p
      rw [show i-(j₀-N)+1+(j₀-N) = i+1 by omega] at p'
      rw [p'.1,p.2,left_eq,right_eq]
      have := SQ.P_add_ge (show α (i-(j₀-N)+1) ≤ β (i-(j₀-N)) by omega)
      have := le_P (α (i-(j₀-N)+1))
      have := four (i-(j₀-N)+1)
      omega
  refine ⟨α,β,j₀-N,E,⟨by omega,cnt.trans five,E.mono,mo',⟨N,per'⟩,fun M => ⟨_,gap M⟩,
    last_starts A h E,⟨0,fun i _ => ?_⟩,counts_agree A h⟩,cnt,N,contact⟩
  have m := E.mem i
  exact supply_strong A h m.1 m.2.1 m.2.2.1

end

#print axioms strong_five
#print axioms ends_five
#print axioms ends_listed
end Kol.Sg
