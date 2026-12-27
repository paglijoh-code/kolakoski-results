import MorWord

/-! Some power of a nonerasing substitution is idempotent in the respects that `Good` asks for. -/
namespace Kol.Mor
open List
variable {α : Type} {σ : α → List α} {m n : ℕ} {a b c : α} {w : List α}

/-- A sequence with finitely many values, each of which determines the next one, is constant on the
multiples of some index. -/
lemma period_index {X : Type} (x : ℕ → X) (fin : (Set.range x).Finite)
    (step : ∀ m m', x m = x m' → x (m+1) = x (m'+1)) : ∃ N ≥ 1, x (2*N) = x N := by
  have inj : ¬ Function.Injective x := fun h => Set.infinite_range_of_injective h fin
  obtain ⟨i,j,e,l⟩ : ∃ i j, x i = x j ∧ i < j := by
    simp only [Function.Injective] at inj
    push Not at inj
    obtain ⟨i,j,e,ne⟩ := inj
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · exact ⟨i,j,e,l⟩
    · exact ⟨j,i,e.symm,l⟩
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_lt l
  have go (d : ℕ) : x (i+d) = x (i+d+(p+1)) := by
    induction d with
    | zero => exact e
    | succ d ih => have := step _ _ ih; rw [← Nat.add_assoc,this]; congr 1; omega
  have all (k d : ℕ) : x (i+d) = x (i+d+k*(p+1)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih,Nat.add_assoc i d,go,Nat.succ_mul]; congr 1; omega
  refine ⟨(i+1)*(p+1),Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),?_⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le
    ((Nat.le_succ i).trans (Nat.le_mul_of_pos_right (i+1) (Nat.succ_pos p)))
  have := all (i+1) d
  rw [← hd] at this
  rw [this]; congr 1; simp only [Nat.succ_eq_add_one]; ring

lemma find_flat {gr : α → Bool} {τ : α → List α} (h : ∀ b, gr b = false → Nb gr (τ b))
    (g : ∀ b, gr b = true → ∃ c ∈ τ b, gr c = true) (w : List α) :
    (w.flatMap τ).find? gr = (w.find? gr).bind fun c => (τ c).find? gr := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [flatMap_cons,find?_append,find?_cons]
    cases e : gr b
    · rw [find_nb (h b e),ih]; rfl
    · obtain ⟨d,hd⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 (g b e))
      simp [hd]

theorem good_power [Finite α] (ne : ∀ b, σ b ≠ []) (st : a ∈ σ a)
    (ua : ∀ n, ∃ m, n ≤ (it σ m [a]).length) :
    ∃ N ≥ 1, ∃ gr C M, Good (fun b => it σ N [b]) gr a C M := by
  classical
  let gr : α → Bool := fun b => decide (∀ n, ∃ m, n ≤ (it σ m [b]).length)
  have grt {b} : gr b = true ↔ ∀ n, ∃ m, n ≤ (it σ m [b]).length := decide_eq_true_iff
  have grf {b} : gr b = false ↔ ∃ n, ∀ m, (it σ m [b]).length ≤ n := by
    rw [← Bool.not_eq_true,grt]; push Not
    exact ⟨fun ⟨n,h⟩ => ⟨n,fun m => (h m).le⟩,fun ⟨n,h⟩ => ⟨n+1,fun m => Nat.lt_succ_of_le (h m)⟩⟩
  have cb (b : α) : ∃ n, gr b = false → ∀ m, (it σ m [b]).length ≤ n := by
    cases e : gr b
    · obtain ⟨n,h⟩ := grf.1 e; exact ⟨n,fun _ => h⟩
    · exact ⟨0,fun q => Bool.noConfusion q⟩
  choose f hf using cb
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  have bd (b : α) (e : gr b = false) (m : ℕ) : (it σ m [b]).length ≤ C+1 :=
    ((hf b e m).trans (hC ⟨b,rfl⟩)).trans (Nat.le_succ C)
  have bb (b : α) (e : gr b = false) : Nb gr (σ b) := fun c hc => grf.2 ⟨C+1,fun m => by
    have := bd b e (m+1)
    rw [it_succ,flatMap_singleton] at this
    exact (it_infix (one_infix hc)).length_le.trans this⟩
  have gg (b : α) (e : gr b = true) : ∃ c ∈ σ b, gr c = true := by
    by_contra q
    have nb : Nb gr (σ b) := fun c hc => by
      by_contra z; exact q ⟨c,hc,by simpa using z⟩
    obtain ⟨m,hm⟩ := grt.1 e ((σ b).length*(C+1)+2)
    cases m with
    | zero => change _ ≤ 1 at hm; omega
    | succ m =>
      rw [it_step] at hm
      have := flat_len (g := fun c => it σ m [c]) fun c hc => bd c (nb c hc) m
      omega
  have bbm (m : ℕ) (b : α) (e : gr b = false) : Nb gr (it σ m [b]) := by
    induction m with
    | zero => intro c hc; rw [mem_singleton.1 hc]; exact e
    | succ m ih => rw [it_succ']; exact nb_flat bb ih
  have ggm (m : ℕ) (b : α) (e : gr b = true) : ∃ c ∈ it σ m [b], gr c = true := by
    induction m with
    | zero => exact ⟨b,mem_singleton_self b,e⟩
    | succ m ih =>
      obtain ⟨y,hy,gy⟩ := ih
      obtain ⟨c,hc,gc⟩ := gg y gy
      exact ⟨c,by rw [it_succ']; exact mem_flatMap.2 ⟨y,hy,hc⟩,gc⟩
  let x : ℕ → (α → Set α) × (α → Option (List α)) × (α → Option α) × (α → Option α) := fun m =>
    (fun b => {c | c ∈ it σ m [b]},fun b => if gr b then none else some (it σ m [b]),
      fun b => (it σ m [b]).find? gr,fun b => (it σ m [b]).reverse.find? gr)
  have fx : (Set.range x).Finite := by
    have f2 : {g : α → Option (List α) | ∀ b, g b ∈ insert none (some '' {l | l.length ≤ C+1})}.Finite :=
      Set.Finite.pi' fun b => ((finite_length_le α (C+1)).image some).insert none
    refine ((Set.finite_univ (α := α → Set α)).prod (f2.prod
      (Set.finite_univ (α := (α → Option α) × (α → Option α))))).subset ?_
    rintro _ ⟨m,rfl⟩
    refine ⟨trivial,fun b => ?_,trivial⟩
    change (if gr b then none else some (it σ m [b])) ∈ _
    split_ifs with e
    · exact Or.inl rfl
    · exact Or.inr ⟨_,bd b (by simpa using e) m,rfl⟩
  obtain ⟨N,N1,hN⟩ := period_index x fx fun m m' e => by
    simp only [x,Prod.mk.injEq] at e ⊢
    obtain ⟨e1,e2,e3,e4⟩ := e
    refine ⟨funext fun b => ?_,funext fun b => ?_,funext fun b => ?_,funext fun b => ?_⟩
    · ext c
      have q (y : α) : y ∈ it σ m [b] ↔ y ∈ it σ m' [b] := Set.ext_iff.1 (congrFun e1 b) y
      simp only [Set.mem_ofPred_eq,it_succ',mem_flatMap,q]
    · have q := congrFun e2 b
      split_ifs at q ⊢ with z
      · rfl
      · rw [it_succ',it_succ',Option.some.inj q]
    · rw [it_succ',it_succ',find_flat bb gg,find_flat bb gg,congrFun e3 b]
    · have r (w : List α) : (w.flatMap σ).reverse.find? gr =
          (w.reverse.find? gr).bind fun c => (σ c).reverse.find? gr := by
        rw [reverse_flatMap]
        exact find_flat (τ := fun b => (σ b).reverse) (fun b e y hy => bb b e y (mem_reverse.1 hy))
          (fun b e => by obtain ⟨c,hc,gc⟩ := gg b e; exact ⟨c,mem_reverse.2 hc,gc⟩) _
      rw [it_succ',it_succ',r,r,congrFun e4 b]
  simp only [x,Prod.mk.injEq] at hN
  obtain ⟨h1,h2,h3,h4⟩ := hN
  obtain ⟨M,hM⟩ := (Set.finite_range fun b => (it σ N [b]).length).bddAbove
  have two (b : α) : it (fun b => it σ N [b]) 2 [b] = it σ (2*N) [b] := it_pow N 2 [b]
  have pos (b : α) : 1 ≤ (it σ N [b]).length := it_mono ne [b] (Nat.zero_le N)
  refine ⟨N,N1,gr,C+1,M,⟨fun b z => ?_,fun b => hM ⟨b,rfl⟩,fun b e m => ?_,bbm N,ggm N,
    fun b e => ?_,fun b e n => ?_,fun b c => ?_,fun b => ?_,fun b => ?_,?_,grt.2 ua,Nat.succ_pos C⟩⟩
  · have := pos b
    rw [z] at this; simp at this
  · rw [it_pow]; exact bd b e _
  · have q := congrFun h2 b
    rw [e] at q
    rw [two,it_pow,Nat.one_mul]
    simpa using q
  · obtain ⟨m,hm⟩ := grt.1 e n
    exact ⟨m,hm.trans (by rw [it_pow]; exact it_mono ne [b] (Nat.le_mul_of_pos_right m N1))⟩
  · rw [two]; exact Set.ext_iff.1 (congrFun h1 b) c
  · rw [two]; exact congrFun h3 b
  · rw [two]; exact congrFun h4 b
  · exact (it_up st (Nat.zero_le N)).subset (mem_singleton_self a)

end Kol.Mor
