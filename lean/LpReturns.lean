import LpLoss
import EndBase

/-! results/structure/lift-path-returns: consequences for a graph all of whose finite paths are
realized arbitrarily late. -/
namespace Kol.Lp
open Filter Topology Function
open Kol.Stat
open Kol.EndsTest (Strong)
variable {c i : Bool} {m n r s j N b R x x' v h k : ℕ} {A : ℝ}
  {V : Set (List Bool)} {W U l l' f : List Bool} {δ : List Bool → Bool → ℤ}
  {S : List Bool → Prop}

/-! ### Returns of the whole window -/

/-- Every history of an actual occurrence of a vertex recurs arbitrarily late at that vertex. -/
theorem Gr.returns (G : Gr R b V δ) (A : AllLate R V δ) (hW : W ∈ V) (h : At R x W) (n N : ℕ) :
    ∃ v ≥ N, At R v W ∧ phs n v = phs n x := by
  obtain ⟨l,rfl,g⟩ := G.follow hW h n
  obtain ⟨v,hv,g'⟩ := A W hW l g.valid N
  exact ⟨v,hv,g'.at,G.bits hW g' g⟩

/-- **Strong returns of the whole marked window** at every actual occurrence of a vertex. -/
theorem Gr.strong (G : Gr R b V δ) (A : AllLate R V δ) (hW : W ∈ V) (h : At R x W) :
    Strong (x-R) (x+R) := by
  intro q N
  obtain ⟨v,hv,a,e⟩ := G.returns A hW h q (N+x+1)
  have hx := h.1
  have hv' := a.1
  have t := (cross_iff (d := -(R:ℤ)) (at_agr h a) (by omega) (by omega) (by omega) (by omega) q).mpr
    e.symm
  rw [show ((x:ℤ)+-(R:ℤ)).toNat = x-R by omega,show ((v:ℤ)+-(R:ℤ)).toNat = v-R by omega] at t
  refine ⟨v-x,by omega,by omega,?_,?_⟩
  · rw [h.2,show x-R+(v-x) = v-R by omega,show x+R+(v-x) = v+R by omega,a.2]
  · rw [t]; congr 1; omega

/-- **(F) gives, for every width, marked words with strong returns at arbitrarily large cuts.** -/
theorem marked_returns (F : ∃ F b, CondF F b) (d M : ℕ) : ∃ a ≥ M, Strong a (a+d) := by
  obtain ⟨F,b,h⟩ := F
  obtain ⟨R₀,t⟩ := h.tested
  let R := R₀+3*b+3+d
  obtain ⟨δ,G,A⟩ := h.graph (t R (by omega)) (by omega)
  obtain ⟨W,hW⟩ := G.ne
  obtain ⟨x,hx,a⟩ := A W hW [] trivial (M+R)
  exact ⟨x-R,by omega,(G.strong A hW a).sub le_rfl (by omega) (by omega)⟩

/-! ### Infinite paths -/

/-- The parities met along the first `n` steps from the cut `x`. -/
def trail (R : ℕ) (δ : List Bool → Bool → ℤ) (W : List Bool) (x : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => trail R δ W x n ++ [(fin R δ W (trail R δ W x n) x).bodd]

/-- **Every actual occurrence of a vertex follows an infinite path.** -/
theorem Gr.infinite_path (G : Gr R b V δ) (hW : W ∈ V) (h : At R x W) :
    ∃ p : ℕ → Bool, ∀ n, Real R δ W ((List.range n).map p) x := by
  have t (n) : Real R δ W (trail R δ W x n) x := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have a := ih.fin_at
      have m := G.dest_mem hW ih.valid
      have p : Par R (dest R δ W (trail R δ W x n)) (fin R δ W (trail R δ W x n) x).bodd :=
        ⟨_,a,rfl⟩
      refine real_snoc.mpr ⟨ih,rfl,?_⟩
      rw [fin_snoc,dest_snoc]
      exact (step_at G.mar (G.lo _ m _ p) (G.hi _ m _ p) a).2.2
  refine ⟨fun n => (fin R δ W (trail R δ W x n) x).bodd,fun n => ?_⟩
  convert t n using 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,ih]; rfl

lemma real_same (h : Real R δ W l x) (h' : Real R δ W l' x) (e : l.length = l'.length) :
    l = l' := by
  induction l generalizing W l' x with
  | nil => exact (List.length_eq_zero_iff.mp e.symm).symm
  | cons i l ih =>
    cases l' with
    | nil => exact absurd e (by simp)
    | cons j l' =>
      obtain rfl : i = j := h.2.1.symm.trans h'.2.1
      rw [ih h.2.2 h'.2.2 (by simpa using e)]

/-- Paths of the same length realized with the same bits are equal. -/
theorem Gr.path_unique (G : Gr R b V δ) (hW : W ∈ V) (h : Real R δ W l x) (h' : Real R δ W l' x')
    (e : l.length = l'.length) (p : phs l.length x = phs l.length x') : l = l' :=
  real_same (G.congr hW h'.at p h) h' e

/-! ### Binary choices -/

/-- Both parities occur at the vertex: two edges leave it. -/
def Binary (R : ℕ) (W : List Bool) := ∀ i, Par R W i

lemma Gr.some_par (G : Gr R b V δ) (hW : W ∈ V) : ∃ i, Par R W i :=
  (G.occ W hW).elim fun x h => ⟨_,x,h,rfl⟩

lemma one_par (h : ¬ Binary R W) (hi : Par R W i) (hj : Par R W c) : i = c := by
  by_contra! e
  refine h fun a => ?_
  cases a <;> cases i <;> cases c <;> first | exact hi | exact hj | exact absurd rfl e

/-- A closed path all of whose vertices have a single outgoing edge. -/
def SingCycle (R : ℕ) (δ : List Bool → Bool → ℤ) (W l : List Bool) :=
  l ≠ [] ∧ Valid R δ W l ∧ dest R δ W l = W ∧ ∀ k < l.length, ¬ Binary R (dest R δ W (l.take k))

/-- One plus the number of vertices with a single outgoing edge. -/
noncomputable def Bd (R : ℕ) (V : Set (List Bool)) : ℕ := 1+{W ∈ V | ¬ Binary R W}.ncard

/-- **Without a cycle of singleton vertices, every `B` consecutive steps include a binary
choice.** -/
theorem Gr.binary_soon (G : Gr R b V δ) (no : ∀ W ∈ V, ∀ l, ¬ SingCycle R δ W l) (hW : W ∈ V)
    (hl : Valid R δ W l) (e : Bd R V ≤ l.length) :
    ∃ k < Bd R V, Binary R (dest R δ W (l.take k)) := by
  classical
  by_contra! g
  have val (k) : Valid R δ W (l.take k) ∧ Valid R δ (dest R δ W (l.take k)) (l.drop k) := by
    rw [← valid_append,List.take_append_drop]; exact hl
  have fin : {W ∈ V | ¬ Binary R W}.Finite := G.finite.subset fun _ h => h.1
  obtain ⟨i,hi,j,hj,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Bd R V)) (t := fin.toFinset) (f := fun k => dest R δ W (l.take k))
    (by rw [Finset.card_range,← Set.ncard_eq_toFinset_card _ fin,Bd]; omega)
    fun k hk => Finset.mem_coe.mpr (fin.mem_toFinset.mpr
      ⟨G.dest_mem hW (val k).1,g k (Finset.mem_range.mp (Finset.mem_coe.mp hk))⟩)
  have main : ∀ i j : ℕ, i < j → j < Bd R V → dest R δ W (l.take i) = dest R δ W (l.take j) →
      False := fun i j ij hj eq => by
    have cut (k) (hk : k ≤ j-i) : dest R δ (dest R δ W (l.take i)) (((l.drop i).take (j-i)).take k)
        = dest R δ W (l.take (i+k)) := by
      rw [← dest_append,List.take_take,min_eq_left hk,← List.take_add]
    have len : ((l.drop i).take (j-i)).length = j-i := by
      rw [List.length_take,List.length_drop]; omega
    refine no _ (G.dest_mem hW (val i).1) ((l.drop i).take (j-i))
      ⟨fun z => by rw [z] at len; simp at len; omega,?_,?_,fun k hk => ?_⟩
    · have := (val i).2
      rw [← List.take_append_drop (j-i) (l.drop i),valid_append] at this
      exact this.1
    · have := cut (j-i) le_rfl
      rw [List.take_take,min_self,show i+(j-i) = j by omega] at this
      rw [this,eq]
    · rw [len] at hk
      rw [cut k hk.le]
      exact g _ (by omega)
  rw [Finset.mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne ne with a | a
  · exact main i j a hj eq
  · exact main j i a hi eq.symm

/-- **At a binary choice the opposite edge gives arbitrarily late first disagreements at that
exact height.** -/
theorem Gr.diverge (G : Gr R b V δ) (A : AllLate R V δ) (hW : W ∈ V) (h : Real R δ W l x)
    (t : Binary R (dest R δ W l)) (N : ℕ) :
    ∃ v ≥ N, At R v W ∧ phs l.length v = phs l.length x ∧
      (P^[l.length] v).bodd ≠ (P^[l.length] x).bodd := by
  let i := (fin R δ W l x).bodd
  obtain ⟨v,hv,g⟩ := A W hW (l++[!i]) ((valid_append _).mpr ⟨h.valid,t _,trivial⟩) N
  have g1 := (real_snoc.mp g).1
  have e := G.bits hW g1 h
  refine ⟨v,hv,g.at,e,fun z => ?_⟩
  have m := G.dest_mem hW h.valid
  have p : Par R (dest R δ W l) i := ⟨_,h.fin_at,rfl⟩
  have rx : Real R δ W (l++[i]) x := by
    refine real_snoc.mpr ⟨h,rfl,?_⟩
    rw [fin_snoc,dest_snoc]
    exact (step_at G.mar (G.lo _ m _ p) (G.hi _ m _ p) h.fin_at).2.2
  have := G.path_unique hW g rx (by simp) (by
    rw [List.length_append,List.length_singleton,phs,phs,List.range_succ,List.map_append,
      List.map_append]
    change phs _ v ++ [(P^[l.length] v).bodd] = phs _ x ++ [(P^[l.length] x).bodd]
    rw [e,z])
  have := (List.append_right_inj l).mp this
  exact Bool.not_ne_self i (List.cons.inj this).1

/-! ### Counting paths and columns -/

/-- The `h`-bit columns at the actual occurrences of `W`. -/
def Cols (R : ℕ) (W : List Bool) (h : ℕ) : Set (List Bool) := {c | ∃ x, At R x W ∧ phs h x = c}

/-- Those occurring arbitrarily late. -/
def LateCols (R : ℕ) (W : List Bool) (h : ℕ) : Set (List Bool) :=
  {c | ∀ N, ∃ x ≥ N, At R x W ∧ phs h x = c}

theorem Gr.cols_late (G : Gr R b V δ) (A : AllLate R V δ) (hW : W ∈ V) (h) :
    LateCols R W h = Cols R W h := by
  ext c
  constructor
  · intro g
    obtain ⟨x,-,k⟩ := g 0
    exact ⟨x,k⟩
  · rintro ⟨x,k,rfl⟩ N
    exact G.returns A hW k h N

/-- Number of paths of length `h` with the property `S`, as a sum over edges. -/
noncomputable def cnt (R : ℕ) (δ : List Bool → Bool → ℤ) (h : ℕ) (W : List Bool)
    (S : List Bool → Prop) : ℝ := pr R δ (fun _ _ => 1) h W S

lemma paths_finite (h : ℕ) : {l : List Bool | l.length = h ∧ Valid R δ W l ∧ S l}.Finite :=
  (List.finite_length_eq Bool h).subset fun _ g => g.1

theorem cnt_eq (h) : ∀ W S, cnt R δ h W S =
    ({l : List Bool | l.length = h ∧ Valid R δ W l ∧ S l}.ncard:ℝ) := by
  classical
  induction h with
  | zero =>
    intro W S
    unfold cnt pr
    split_ifs with g
    · rw [show {l : List Bool | l.length = 0 ∧ Valid R δ W l ∧ S l} = {[]} by
        ext l
        rw [Set.mem_ofPred_eq,List.length_eq_zero_iff,Set.mem_singleton_iff]
        exact ⟨fun k => k.1,fun k => by subst k; exact ⟨rfl,trivial,g⟩⟩,Set.ncard_singleton]
      norm_num
    · rw [show {l : List Bool | l.length = 0 ∧ Valid R δ W l ∧ S l} = ∅ by
        ext l
        rw [Set.mem_ofPred_eq,List.length_eq_zero_iff]
        exact ⟨fun k => g (by obtain ⟨rfl,-,k⟩ := k; exact k),fun k => k.elim⟩,Set.ncard_empty]
      norm_num
  | succ h ih =>
    intro W S
    let T (i : Bool) : Set (List Bool) := {l | Par R W i ∧ l.length = h ∧
      Valid R δ (nxt R δ W i) l ∧ S (i :: l)}
    have fT (i) : (T i).Finite := (List.finite_length_eq Bool h).subset fun _ g => g.2.1
    have e : {l : List Bool | l.length = h+1 ∧ Valid R δ W l ∧ S l} =
        List.cons true '' T true ∪ List.cons false '' T false := by
      ext l
      constructor
      · rintro ⟨h1,h2,h3⟩
        cases l with
        | nil => simp at h1
        | cons i l =>
          have g : l ∈ T i := ⟨h2.1,by simpa using h1,h2.2,h3⟩
          cases i
          · exact Or.inr ⟨l,g,rfl⟩
          · exact Or.inl ⟨l,g,rfl⟩
      · rintro (⟨l,⟨a1,a2,a3,a4⟩,rfl⟩ | ⟨l,⟨a1,a2,a3,a4⟩,rfl⟩) <;>
          exact ⟨by rw [List.length_cons,a2],⟨a1,a3⟩,a4⟩
    have t (i) : (if Par R W i then 1*pr R δ (fun _ _ => 1) h (nxt R δ W i) (fun l => S (i :: l))
        else 0) = ((T i).ncard:ℝ) := by
      split_ifs with p
      · rw [one_mul]
        refine (ih _ _).trans ?_
        congr 2
        ext l
        exact ⟨fun g => ⟨p,g⟩,fun g => g.2⟩
      · rw [show T i = ∅ from Set.eq_empty_of_forall_notMem fun l g => p g.1,Set.ncard_empty]
        norm_num
    rw [e,Set.ncard_union_eq (Set.disjoint_left.mpr (by
        rintro _ ⟨l,-,rfl⟩ ⟨l',-,q⟩
        exact Bool.false_ne_true (List.cons.inj q).1))
      ((fT true).image _) ((fT false).image _),
      Set.ncard_image_of_injective _ List.cons_injective,
      Set.ncard_image_of_injective _ List.cons_injective,Nat.cast_add,
      ← Fintype.sum_bool fun i => ((T i).ncard:ℝ),cnt,pr]
    exact Finset.sum_congr rfl fun i _ => t i

/-- **Realized paths and actual columns have the same number.** -/
theorem Gr.cols_count (G : Gr R b V δ) (hW : W ∈ V) (h) :
    ((Cols R W h).ncard:ℝ) = cnt R δ h W fun l => ∃ x, Real R δ W l x := by
  classical
  rw [cnt_eq]
  let f (l : List Bool) : List Bool := if g : ∃ x, Real R δ W l x then phs h g.choose else []
  have hf {l} (g : ∃ x, Real R δ W l x) : f l = phs h g.choose := dite_eq_left g
  have im : Cols R W h = f '' {l | l.length = h ∧ Valid R δ W l ∧ ∃ x, Real R δ W l x} := by
    ext c
    constructor
    · rintro ⟨x,a,rfl⟩
      obtain ⟨l,hl,g⟩ := G.follow hW a h
      have e : ∃ x, Real R δ W l x := ⟨x,g⟩
      refine ⟨l,⟨hl,g.valid,e⟩,?_⟩
      rw [hf e,← hl]
      exact G.bits hW e.choose_spec g
    · rintro ⟨l,⟨hl,-,e⟩,rfl⟩
      exact ⟨e.choose,e.choose_spec.at,(hf e).symm⟩
  rw [im,Set.InjOn.ncard_image]
  rintro l ⟨h1,-,e⟩ l' ⟨h2,-,e'⟩ q
  rw [hf e,hf e'] at q
  exact G.path_unique hW e.choose_spec e'.choose_spec (h1.trans h2.symm) (by rw [h1]; exact q)

/-- The number of all paths of length `h`. -/
noncomputable def tot (R : ℕ) (δ : List Bool → Bool → ℤ) (h : ℕ) (W : List Bool) : ℝ :=
  cnt R δ h W fun _ => True

lemma tot_zero : tot R δ 0 W = 1 := ite_eq_left trivial

open Classical in
lemma tot_succ : tot R δ (h+1) W = ∑ i, if Par R W i then tot R δ h (nxt R δ W i) else 0 := by
  rw [tot,cnt,pr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul]
  rfl

lemma tot_nonneg (h W) : 0 ≤ tot R δ h W := by
  rw [tot,cnt_eq]; exact Nat.cast_nonneg _

lemma tot_edge (p : Par R W i) : tot R δ h (nxt R δ W i) ≤ tot R δ (h+1) W := by
  classical
  rw [tot_succ]
  have := Finset.single_le_sum (f := fun i => if Par R W i then tot R δ h (nxt R δ W i) else 0)
    (fun i _ => by split_ifs; exacts [tot_nonneg _ _,le_rfl]) (Finset.mem_univ i)
  simpa only [p,ite_true] using this

lemma Gr.tot_step (G : Gr R b V δ) (h) : ∀ W ∈ V, tot R δ h W ≤ tot R δ (h+1) W := by
  classical
  induction h with
  | zero =>
    intro W hW
    obtain ⟨i,p⟩ := G.some_par hW
    have := tot_edge (δ := δ) (h := 0) p
    rw [tot_zero] at this ⊢
    exact this
  | succ h ih =>
    intro W hW
    rw [tot_succ,tot_succ (h := h+1)]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with p
    · exact ih _ (G.step W hW i p)
    · exact le_rfl

lemma Gr.tot_mono (G : Gr R b V δ) (hW : W ∈ V) (h : m ≤ n) : tot R δ m W ≤ tot R δ n W := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (G.tot_step n W hW)

lemma Gr.double (G : Gr R b V δ) (a : ∀ U ∈ V, A ≤ tot R δ h U) (hW : W ∈ V) (hl : Valid R δ W l)
    (t : Binary R (dest R δ W l)) : 2*A ≤ tot R δ (l.length+1+h) W := by
  classical
  induction l generalizing W with
  | nil =>
    rw [List.length_nil,show 0+1+h = h+1 by omega,tot_succ,Fintype.sum_bool]
    have t' (i) : Par R W i := t i
    simp only [t',ite_true]
    have := a _ (G.step W hW true (t' _))
    have := a _ (G.step W hW false (t' _))
    linarith
  | cons i l ih =>
    rw [List.length_cons,show l.length+1+1+h = l.length+1+h+1 by omega]
    exact (ih (G.step W hW i hl.1) hl.2 t).trans (tot_edge hl.1)

lemma Gr.tot_pow (G : Gr R b V δ) (no : ∀ W ∈ V, ∀ l, ¬ SingCycle R δ W l) (t : ℕ) :
    ∀ W ∈ V, (2:ℝ)^t ≤ tot R δ (Bd R V*t) W := by
  induction t with
  | zero => intro W _; rw [mul_zero,tot_zero,pow_zero]
  | succ t ih =>
    intro W hW
    obtain ⟨x,hx⟩ := G.occ W hW
    obtain ⟨l,hl,g⟩ := G.follow hW hx (Bd R V)
    obtain ⟨k,hk,t'⟩ := G.binary_soon no hW g.valid hl.ge
    have v : Valid R δ W (l.take k) := by
      have := g.valid
      rw [← List.take_append_drop k l,valid_append] at this
      exact this.1
    rw [pow_succ']
    refine (G.double ih hW v t').trans (G.tot_mono hW ?_)
    have : (l.take k).length = k := by rw [List.length_take]; omega
    rw [this,mul_add,mul_one]
    omega

/-- **Without a cycle of singleton vertices a single window supplies at least `2^⌊h/B⌋`
recurrent `h`-bit columns.** -/
theorem Gr.many_columns (G : Gr R b V δ) (A : AllLate R V δ)
    (no : ∀ W ∈ V, ∀ l, ¬ SingCycle R δ W l) (hW : W ∈ V) (h : ℕ) :
    2^(h/Bd R V) ≤ (LateCols R W h).ncard := by
  rw [G.cols_late A hW]
  have e : cnt R δ h W (fun l => ∃ x, Real R δ W l x) = tot R δ h W := by
    rw [tot,cnt_eq,cnt_eq]
    congr 2
    ext l
    exact ⟨fun g => ⟨g.1,g.2.1,trivial⟩,fun g => ⟨g.1,g.2.1,(A W hW l g.2.1 0).imp fun _ k => k.2⟩⟩
  have a := (G.tot_pow no (h/Bd R V) W hW).trans (G.tot_mono hW (Nat.mul_div_le h (Bd R V)))
  rw [← e,← G.cols_count hW] at a
  exact_mod_cast a

/-! ### A cycle of singleton vertices -/

lemma cycle_stays (C : SingCycle R δ W f) (hl : Valid R δ W l) :
    ∃ k < f.length, dest R δ W l = dest R δ W (f.take k) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0,List.length_pos_iff.mpr C.1,rfl⟩
  | append_singleton l i ih =>
    obtain ⟨h1,h2,-⟩ := (valid_append _).mp hl
    obtain ⟨k,hk,e⟩ := ih h1
    rw [e] at h2
    have tk : f.take (k+1) = f.take k ++ [f[k]] := (List.take_append_getElem hk).symm
    have p : Par R (dest R δ W (f.take k)) f[k] := by
      have := C.2.1
      rw [← List.take_append_drop (k+1) f,valid_append,tk,valid_append] at this
      exact this.1.2.1
    have ii : i = f[k] := one_par (C.2.2.2 k hk) h2 p
    have d : dest R δ W (l++[i]) = dest R δ W (f.take (k+1)) := by
      rw [dest_snoc,e,ii,tk,dest_snoc]
    rcases Nat.lt_or_ge (k+1) f.length with q | q
    · exact ⟨k+1,q,d⟩
    · refine ⟨0,by omega,?_⟩
      rw [d,List.take_of_length_le q,C.2.2.1]
      rfl

/-- From a vertex on a cycle of singleton vertices there is one path of each length. -/
theorem cycle_unique (C : SingCycle R δ W f) (n : ℕ) : ∀ l l' : List Bool, l.length = n →
    l'.length = n → Valid R δ W l → Valid R δ W l' → l = l' := by
  induction n with
  | zero => intro l l' a b _ _; rw [List.length_eq_zero_iff.mp a,List.length_eq_zero_iff.mp b]
  | succ n ih =>
    intro l l' a a' v v'
    rcases List.eq_nil_or_concat' l with rfl | ⟨m,i,rfl⟩
    · simp at a
    rcases List.eq_nil_or_concat' l' with rfl | ⟨m',i',rfl⟩
    · simp at a'
    obtain ⟨v1,v2,-⟩ := (valid_append _).mp v
    obtain ⟨w1,w2,-⟩ := (valid_append _).mp v'
    obtain rfl := ih m m' (by simpa using a) (by simpa using a') v1 w1
    obtain ⟨k,hk,e⟩ := cycle_stays C v1
    rw [e] at v2 w2
    rw [one_par (C.2.2.2 k hk) v2 w2]

/-- **On a cycle of singleton vertices all occurrences of the window follow the same itinerary
for ever**: they are exact copies, with the same full history. -/
theorem Gr.exact_copies (G : Gr R b V δ) (C : SingCycle R δ W f) (hW : W ∈ V) (h : At R x W)
    (h' : At R x' W) (n : ℕ) : phs n x = phs n x' := by
  obtain ⟨l,hl,g⟩ := G.follow hW h n
  obtain ⟨l',hl',g'⟩ := G.follow hW h' n
  rw [← cycle_unique C n l l' hl hl' g.valid g'.valid] at g'
  rw [← hl]
  exact G.bits hW g g'

end Kol.Lp
