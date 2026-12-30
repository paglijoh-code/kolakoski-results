import SrCross

/-! exact-birth, Lemma 3(a): the interior runs of a factor, and the letters of the rows above it.
inn w is the word of the lengths of the interior runs of w (it is empty if w has at most two runs).
up i x z is the index of the letter of the row i levels above x that lies above the site z. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG List
variable {x : ℤ → Bool}

/-- The word w′ of the note. -/
def inn (w : List Bool) : List Bool := ((DB.rl w).tail.dropLast).map (· == 2)

lemma inn_nil : inn [] = [] := rfl
lemma inn_it_nil (i : ℕ) : inn^[i] [] = [] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply,inn_nil,ih]

lemma bumpL_snoc (l : List ℕ) (j : ℕ) : DB.bumpL (l++[j]) = l++[j+1] := by
  simp [DB.bumpL,DB.bump]

/-- The place where the run k of x begins. -/
def Sg (x : ℤ → Bool) (k : ℤ) : ℤ := st x+rs (hd x) k

lemma Sg_mono (hN : NoTri x) : StrictMono (Sg x) := fun a b h => by
  have := strictMono_rs (noTri_hd hN) (isRS_hd hN) h
  unfold Sg; omega

lemma Sg_succ (hN : NoTri x) (k : ℤ) : Sg x (k+1) = Sg x k+(val (DD x k) : ℤ) := by
  unfold Sg
  rw [rs_succ_eq (noTri_hd hN) (isRS_hd hN),DD]; ring

lemma inRun_iff {z k : ℤ} : InRun x z k ↔ Sg x k ≤ z ∧ z < Sg x (k+1) := Iff.rfl

lemma run_unique (hN : NoTri x) {z k l : ℤ} (h : InRun x z k) (h' : InRun x z l) : k = l := by
  have m := Sg_mono hN
  have a := m.lt_iff_lt.1 (h.1.trans_lt h'.2)
  have b := m.lt_iff_lt.1 (h'.1.trans_lt h.2)
  omega

lemma run_mono (hN : NoTri x) {y z k l : ℤ} (h : InRun x y k) (h' : InRun x z l) (e : y ≤ z) :
    k ≤ l ∧ l-k ≤ z-y := by
  have m := Sg_mono hN
  have a := m.lt_iff_lt.1 ((h.1.trans e).trans_lt h'.2)
  refine ⟨by omega,?_⟩
  by_cases hk : k = l
  · omega
  -- the runs k+1, …, l begin between y and z
  have s : ∀ n : ℕ, Sg x (k+1)+n ≤ Sg x (k+1+n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := m (show k+1+(n:ℤ) < k+1+((n+1:ℕ):ℤ) by push_cast; omega)
      push_cast at *; omega
  have t := s (l-k-1).toNat
  rw [show k+1+((l-k-1).toNat:ℤ) = l by omega] at t
  have := h.2; have := h'.1
  change y < Sg x (k+1) at *
  change Sg x l ≤ z at *
  omega

lemma val_eq_two (b : Bool) : (val b == 2) = b := by cases b <;> rfl

/-- The run lengths of a factor of x. -/
lemma rl_wd (hN : NoTri x) {a p : ℤ} (hp : InRun x a p) (n : ℕ) : ∀ q, InRun x (a+n) q →
    (p = q ∧ DB.rl (wd x a (n+1)) = [n+1]) ∨ (p < q ∧ ∃ i j : ℕ,
      DB.rl (wd x a (n+1)) = i :: ((wd (DD x) (p+1) (q-p-1).toNat).map val++[j]) ∧
        (j:ℤ) = a+n-Sg x q+1 ∧ (i:ℤ) = Sg x (p+1)-a) := by
  have m := Sg_mono hN
  induction n with
  | zero =>
    intro q hq
    rw [Nat.cast_zero,add_zero] at hq
    exact .inl ⟨run_unique hN hp hq,by rw [wd_one]; rfl⟩
  | succ n ih =>
    intro q hq
    obtain ⟨q',hq'⟩ := exists_inRun hN (a+n)
    have g := run_mono hN hq' hq (by push_cast; omega)
    have r : DB.rl (wd x a (n+1+1)) = if x (a+n) = x (a+n+1) then
        DB.bumpL (DB.rl (wd x a (n+1))) else DB.rl (wd x a (n+1))++[1] := by
      rw [wd_succ,DB.rl_snoc,wd_succ,getLast?_append]
      simp only [getLast?_singleton,Option.some_or,Option.some.injEq]
      rw [show a+((n+1:ℕ):ℤ) = a+n+1 by push_cast; ring]
    have s : (x (a+n) = x (a+n+1)) ↔ q' = q := by
      have l := hq.letter hN
      rw [show a+((n+1:ℕ):ℤ) = a+n+1 by push_cast; ring] at l
      rw [hq'.letter hN,l]
      have : q = q' ∨ q = q'+1 := by push_cast at g; omega
      rcases this with rfl | rfl
      · simp
      · rw [Int.bodd_add]; simp
    by_cases e : q' = q
    · subst e
      rw [r,ite_eq_left (s.2 rfl)]
      rcases ih q' hq' with ⟨h,ht⟩ | ⟨h,i,j,ht,hj,hi⟩
      · exact .inl ⟨h,by rw [ht]; exact bumpL_snoc [] (n+1)⟩
      · refine .inr ⟨h,i,j+1,?_,by push_cast at *; omega,hi⟩
        rw [ht,← cons_append,bumpL_snoc]; rfl
    · rw [r,ite_eq_right (fun h => e (s.1 h))]
      have qq : q = q'+1 := by push_cast at g; omega
      have u := hq'.2; have v := hq.1
      change a+n < Sg x (q'+1) at u
      change Sg x q ≤ a+((n+1:ℕ):ℤ) at v
      rw [qq] at v
      push_cast at v
      rcases ih q' hq' with ⟨h,ht⟩ | ⟨h,i,j,ht,hj,hi⟩
      · refine .inr ⟨by omega,n+1,1,?_,by rw [qq]; push_cast; omega,by rw [h]; push_cast; omega⟩
        rw [ht,show (q-p-1).toNat = 0 by omega,wd_zero]; rfl
      · refine .inr ⟨by omega,i,1,?_,by rw [qq]; push_cast; omega,hi⟩
        have w := Sg_succ hN q'
        rw [ht,show (q-p-1).toNat = (q'-p-1).toNat+1 by omega,wd_succ,map_append,map_singleton,
          show p+1+((q'-p-1).toNat:ℤ) = q' by omega,show val (DD x q') = j by omega]
        simp

lemma inn_wd (hN : NoTri x) {a b p q : ℤ} (h : a ≤ b) (hp : InRun x a p) (hq : InRun x b q) :
    inn (wd x a (b-a+1).toNat) = wd (DD x) (p+1) (q-p-1).toNat := by
  have := rl_wd hN hp (b-a).toNat q (by rwa [show a+((b-a).toNat:ℤ) = b by omega])
  rw [show (b-a+1).toNat = (b-a).toNat+1 by omega,inn]
  rcases this with ⟨e,hr⟩ | ⟨e,i,j,hr,-⟩
  · rw [hr,show (q-p-1).toNat = 0 by omega,wd_zero]; rfl
  · rw [hr,tail_cons,dropLast_concat,map_map]
    refine (map_congr_left fun c _ => ?_).trans (map_id _)
    exact val_eq_two c

/-- Among three letters in a row there is a 2: four runs further on is at least four sites on. -/
lemma three_runs (hx : x ∈ Xs) (k : ℤ) : Sg x k+4 ≤ Sg x (k+3) := by
  have hN := noTri_of_mem_Xs hx
  have hD := noTri_of_mem_Xs (DD_mem_Xs hx) k
  have a := Sg_succ hN k
  have b := Sg_succ hN (k+1)
  have c := Sg_succ hN (k+1+1)
  rw [show k+3 = k+1+1+1 by ring]
  rw [show k+2 = k+1+1 by ring] at hD
  revert hD a b c
  cases DD x k <;> cases DD x (k+1) <;> cases DD x (k+1+1) <;> simp [val] <;> omega

lemma run_four (hx : x ∈ Xs) {a b p q : ℤ} (hp : InRun x a p) (hq : InRun x b q)
    (d : b-a ≤ 4) : q-p ≤ 3 := by
  by_contra h
  have a1 := hp.2; have b1 := hq.1
  change a < Sg x (p+1) at a1
  change Sg x q ≤ b at b1
  have t := three_runs hx (p+1)
  have := (Sg_mono (noTri_of_mem_Xs hx)).monotone (show p+1+3 ≤ q by omega)
  omega

/-! ### The rows above a site -/
open Classical in
/-- The index of the run of x with the site z. -/
noncomputable def ka (x : ℤ → Bool) (z : ℤ) : ℤ := if h : ∃ k, InRun x z k then h.choose else 0

lemma ka_run (hN : NoTri x) (z : ℤ) : InRun x z (ka x z) := by
  rw [ka,dite_eq_left (exists_inRun hN z)]; exact (exists_inRun hN z).choose_spec

noncomputable def up : ℕ → (ℤ → Bool) → ℤ → ℤ
  | 0,_,z => z
  | i+1,x,z => up i (DD x) (ka x z)

lemma up_zero (i : ℕ) (hx : x ∈ Xs) : up i x 0 = 0 := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have hN := noTri_of_mem_Xs hx
    rw [up,run_unique hN (ka_run hN 0) (inRun_zero hN),ih (DD_mem_Xs hx)]

lemma up_mono (i : ℕ) (hx : x ∈ Xs) {a b : ℤ} (h : a ≤ b) :
    up i x a ≤ up i x b ∧ up i x b-up i x a ≤ b-a := by
  induction i generalizing x a b with
  | zero => exact ⟨h,le_rfl⟩
  | succ i ih =>
    have hN := noTri_of_mem_Xs hx
    have r := run_mono hN (ka_run hN a) (ka_run hN b) h
    have s := ih (DD_mem_Xs hx) r.1
    exact ⟨s.1,s.2.trans r.2⟩

/-- The rows above the shifted point. -/
lemma up_zsh (i : ℕ) (hx : x ∈ Xs) (z : ℤ) : DD^[i] (zsh z x) = zsh (up i x z) (DD^[i] x) := by
  induction i generalizing x z with
  | zero => rfl
  | succ i ih =>
    have hN := noTri_of_mem_Xs hx
    rw [Function.iterate_succ_apply,(ka_run hN z).DD_eq hN,ih (DD_mem_Xs hx),up,
      Function.iterate_succ_apply]

/-- Sites of the (i+j)-cell lie below letters of the j-cell i rows up. -/
lemma up_mem (i j : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl (j+i) x ≤ z ∧ z < th (j+i) x) :
    tl j (DD^[i] x) ≤ up i x z ∧ up i x z < th j (DD^[i] x) := by
  induction i generalizing x z with
  | zero => exact hz
  | succ i ih =>
    have hN := noTri_of_mem_Xs hx
    rw [Function.iterate_succ_apply,up]
    exact ih (DD_mem_Xs hx) (idx_mem hx (ka_run hN z) hz)

/-- The induction behind Lemma 3(a): the word on [a,b], with at most four more letters of [u,v] on
each side. -/
lemma cover (i : ℕ) (hx : x ∈ Xs) {u a b v : ℤ} (h1 : u ≤ a) (h2 : a ≤ b) (h3 : b ≤ v)
    (h4 : a-u ≤ 4) (h5 : v-b ≤ 4) :
    up i x v-up i x u+1 ≤ (inn^[i] (wd x a (b-a+1).toNat)).length+8 := by
  induction i generalizing x u a b v with
  | zero =>
    change v-u+1 ≤ ((wd x a (b-a+1).toNat).length:ℤ)+8
    rw [length_wd]; omega
  | succ i ih =>
    have hN := noTri_of_mem_Xs hx
    have hu := ka_run hN u; have ha := ka_run hN a
    have hb := ka_run hN b; have hv := ka_run hN v
    have r1 := run_mono hN hu ha h1
    have r2 := run_mono hN ha hb h2
    have r3 := run_mono hN hb hv h3
    have r4 := run_four hx hu ha h4
    have r5 := run_four hx hb hv h5
    rw [Function.iterate_succ_apply,inn_wd hN h2 ha hb,up,up]
    by_cases e : ka x a+1 ≤ ka x b-1
    · have := ih (DD_mem_Xs hx) (u := ka x u) (a := ka x a+1) (b := ka x b-1) (v := ka x v)
        (by omega) e (by omega) (by omega) (by omega)
      rwa [show ka x b-1-(ka x a+1)+1 = ka x b-ka x a-1 by ring] at this
    · rw [show (ka x b-ka x a-1).toNat = 0 by omega,wd_zero,inn_it_nil,length_nil]
      have := (up_mono i (DD_mem_Xs hx) (show ka x u ≤ ka x v by omega)).2
      push_cast; omega

/-- **Lemma 3(a)**, the consequence that is used: the letters of the row i levels up that lie above
the word on [a,b] are at most 8 more than the letters of its i-th interior word. -/
theorem three_a (i : ℕ) (hx : x ∈ Xs) {a b : ℤ} (h : a ≤ b) :
    up i x b-up i x a+1 ≤ (inn^[i] (wd x a (b-a+1).toNat)).length+8 :=
  cover i hx le_rfl h le_rfl (by omega) (by omega)

/-! ### Interior runs of a factor of a tile -/
lemma rl_tail_suffix {u w : List Bool} (h : u <:+ w) : (DB.rl u).tail <:+ (DB.rl w).tail := by
  induction w with
  | nil => rw [suffix_nil.1 h]
  | cons a w ih =>
    rcases suffix_cons_iff.1 h with rfl | h
    · exact suffix_rfl
    · refine (ih h).trans ?_
      rw [DB.rl_cons]
      split_ifs
      · cases DB.rl w with
        | nil => exact nil_suffix
        | cons b r => exact suffix_rfl
      · exact tail_suffix _

lemma dropLast_suffix {α : Type*} {u w : List α} (h : u <:+ w) : u.dropLast <:+ w.dropLast := by
  obtain ⟨t,rfl⟩ := h
  rcases eq_or_ne u [] with rfl | n
  · exact nil_suffix
  · rw [dropLast_append_of_ne_nil n]; exact suffix_append _ _

lemma inn_suffix {u w : List Bool} (h : u <:+ w) : inn u <:+ inn w :=
  (dropLast_suffix (rl_tail_suffix h)).map _

lemma inn_reverse (w : List Bool) : inn w.reverse = (inn w).reverse := by
  rw [inn,inn,DB.rl_reverse,tail_reverse,dropLast_reverse,map_reverse,tail_dropLast]

lemma inn_prefix {u w : List Bool} (h : u <+: w) : inn u <+: inn w := by
  have := inn_suffix (reverse_suffix.2 h)
  rw [inn_reverse,inn_reverse] at this
  exact reverse_suffix.1 this

lemma inn_infix {u w : List Bool} (h : u <:+: w) : inn u <:+: inn w := by
  obtain ⟨s,t,e⟩ := h
  exact ((inn_suffix (suffix_append s u)).isInfix).trans (inn_prefix ⟨t,e⟩).isInfix

lemma inn_E (b : Bool) (z : List Bool) : inn (E b z) = z.tail.dropLast := by
  rw [inn,DB.rl_E,← map_tail,← map_dropLast,map_map]
  exact (map_congr_left fun c _ => val_eq_two c).trans (map_id _)

/-- Interior runs of a factor of a row are complete, so they are read off from the row above. -/
lemma inn_up {u z : List Bool} {b : Bool} (h : u <:+: E b z) : inn u <:+: z := by
  have := inn_infix h
  rw [inn_E] at this
  exact this.trans ((dropLast_prefix _).isInfix.trans (tail_suffix _).isInfix)

lemma inn_tile {u z ts : List Bool} (h : u <:+: Wf z ts) : inn^[ts.length] u <:+: z := by
  induction ts using reverseRecOn generalizing u with
  | nil => exact h
  | append_singleton ts t ih =>
    rw [DZ.Ray.Wf_app] at h
    rw [length_append,length_singleton,Function.iterate_succ_apply]
    exact ih (inn_up h)

end Kol.Xb
#print axioms Kol.Xb.three_a
