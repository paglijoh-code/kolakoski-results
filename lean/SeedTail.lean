import SeedMass

/-! Stabilization at bounded depth for a fixed finite family of targets. -/
namespace Kol.Seeds
open Filter
open scoped Classical
noncomputable section

abbrev Stream := ℕ → Word

def prep (b : Bool) : Stream
  | 0 => []
  | n+1 => b :: phs n 11

def direct : Finset Stream :=
  {fun n => phs n 9,fun n => phs n 8,prep false,prep true}

def signedFamily := direct ∪ direct.image (fun f => flip ∘ f)

def Exact (x : ℕ) := ∃ f ∈ signedFamily, ∀ i, phs i x = f i
def Depth (j : ℕ) := 0 < j ∧ ∃ x ∈ cuts j, Exact x

lemma target_family (n : ℕ) (hn : 0 < n) (w : Word) :
    w ∈ targets n true ↔ ∃ f ∈ signedFamily, w = f n := by
  cases n with
  | zero => omega
  | succ n =>
    simp [signedFamily,direct,targets,prep,flip,Function.comp,or_and_right,
      exists_or]
    tauto

lemma stream_take {f : Stream} (h : f ∈ signedFamily) {i n : ℕ} (le : i ≤ n) :
    (f n).take i = f i := by
  have base (q : Stream) (hq : q ∈ direct) : (q n).take i = q i := by
    simp only [direct,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact take_phs le _
    · exact take_phs le _
    all_goals
      cases i with
      | zero => simp [prep]
      | succ i =>
        cases n with
        | zero => omega
        | succ n => simp [prep,take_phs (show i ≤ n by omega)]
  rcases Finset.mem_union.mp h with h|h
  · exact base _ h
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  simp [Function.comp,flip,← List.map_take,base q hq]

lemma eventual_match (x j : ℕ) :
    ∀ᶠ n in atTop, ∀ f ∈ signedFamily, ∀ u,
      out n j x u = f n → ∀ i, phs i x = f i := by
  refine (eventually_all_finset _).2 ?_
  intro f hf
  by_cases yes : ∀ i, phs i x = f i
  · exact Eventually.of_forall (fun _ _ _ => yes)
  push Not at yes
  obtain ⟨i,miss⟩ := yes
  filter_upwards [eventually_ge_atTop (j+i)] with n hn
  intro u hit
  have e := forced (x := x) (u := u) (show j ≤ n by omega)
  rw [hit,stream_take hf (by omega)] at e
  have t := congrArg (List.take i) e
  rw [take_phs (by omega),stream_take hf (by omega)] at t
  exact (miss t.symm).elim

theorem shallow (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j ∈ Finset.Ioc 0 m, ∀ u ∈ level n j,
      Depth j ∧ u ∈ cylinder n j (truth n) := by
  refine (eventually_all_finset _).2 ?_
  intro j hj
  obtain ⟨jp,_⟩ := Finset.mem_Ioc.mp hj
  have allx : ∀ᶠ n in atTop, ∀ x ∈ cuts j, ∀ f ∈ signedFamily, ∀ u,
      out n j x u = f n → ∀ i, phs i x = f i :=
    (eventually_all_finset _).2 fun x _ => eventual_match x j
  filter_upwards [allx,eventually_ge_atTop j] with n ok le
  intro u hu
  obtain ⟨x,hx,mem⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hc,ht⟩ := Finset.mem_filter.mp mem
  obtain ⟨f,hf,e⟩ := (target_family n (by omega) _).mp ht
  have eq := ok x hx f hf u e
  exact ⟨⟨jp,x,hx,f,hf,eq⟩,Finset.mem_filter.mpr ⟨hc,(same_output (x := x) le).mp
    (e.trans ((eq n).symm.trans (true_output le).symm))⟩⟩

theorem certain {j n : ℕ} (h : Depth j) (le : j ≤ n) :
    cylinder n j (truth n) ⊆ above n 0 := by
  obtain ⟨jp,x,hx,f,hf,eq⟩ := h
  intro u hu
  obtain ⟨mem,t⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_Ioc.mpr ⟨jp,le⟩,Finset.mem_biUnion.mpr
    ⟨x,hx,Finset.mem_filter.mpr ⟨mem,?_⟩⟩⟩
  rw [(same_output (x := x) le).mpr t,true_output le]
  exact (target_family n (by omega) _).mpr ⟨f,hf,eq n⟩

theorem fixed_path : (∃ j, Depth j) ↔
    ∃ p : Path, 0 < p.length ∧ ∃ f ∈ signedFamily,
      ∀ i, follow (phs (i+p.length) 9) p = f i := by
  have actual_path (p : Path) (i : ℕ) :
      follow (phs (i+p.length) 9) p = phs i (dest p) := by
    have e := common p (i+p.length) [] (by omega)
    have inv (w : Word) : Binvf w [] = [] := rfl
    simpa [encode,inv,actual_label] using e
  constructor
  · rintro ⟨j,jp,x,hx,f,hf,eq⟩
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hx
    obtain ⟨p,hp,rfl⟩ := all_cuts j x l r
    exact ⟨p,by omega,f,hf,fun i => (actual_path p i).trans (eq i)⟩
  · rintro ⟨p,hp,f,hf,eq⟩
    exact ⟨p.length,hp,dest p,Finset.mem_Icc.mpr (inside p),f,hf,
      fun i => (actual_path p i).symm.trans (eq i)⟩

#print axioms shallow
#print axioms certain
#print axioms fixed_path
end
end Kol.Seeds
