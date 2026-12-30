import CycAvg
import MixBound

/-! different-means: cycles of substitutions. The symbols of row i+1 are the images of the symbols
of row i, and after P steps the rows repeat. -/
namespace Kol.Cy
open Finset
open Kol.MA (Pre chainSeq Su Su_succ IsD block determ)
variable {S : Type} {σ : S → List S} {p h : S → ℕ} {P i j m n : ℕ} {A : ℕ → Finset S} {z : ℕ → S}
  {R : S → S → Prop} {x y : S} {b : ℕ}

/-- The word after m steps from the word l. -/
def It (σ : S → List S) (m : ℕ) (l : List S) : List S := (fun l => l.flatMap σ)^[m] l

/-- The word after m steps from the symbol x. -/
def W (σ : S → List S) (m : ℕ) (x : S) : List S := It σ m [x]

lemma it_succ (m : ℕ) (l : List S) : It σ (m+1) l = (It σ m l).flatMap σ :=
  Function.iterate_succ_apply' _ _ _

lemma it_append (m : ℕ) (l r : List S) : It σ m (l++r) = It σ m l++It σ m r := by
  induction m with
  | zero => rfl
  | succ m ih => rw [it_succ,ih,List.flatMap_append,← it_succ,← it_succ]

lemma it_flat (m : ℕ) (l : List S) : It σ m l = l.flatMap (W σ m) := by
  induction l with
  | nil =>
    induction m with
    | zero => rfl
    | succ m ih => rw [it_succ,ih]; rfl
  | cons x l ih => rw [show x::l = [x]++l from rfl,it_append,ih]; rfl

lemma W_zero : W σ 0 x = [x] := rfl

lemma W_one : W σ 1 x = σ x := by
  show List.flatMap σ [x] = _
  simp

lemma W_add (m n : ℕ) (x : S) : W σ (m+n) x = (W σ m x).flatMap (W σ n) := by
  rw [← it_flat]; unfold W It; rw [Nat.add_comm,Function.iterate_add_apply]

lemma W_succ (m : ℕ) (x : S) : W σ (m+1) x = (σ x).flatMap (W σ m) := by
  rw [Nat.add_comm,W_add,W_one]

lemma flat_prefix {g : S → List S} {l r : List S} (h : l <+: r) : l.flatMap g <+: r.flatMap g := by
  obtain ⟨t,rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

/-- A cycle of rows. `p x` is the letter of the symbol x, `h x` the letter of the run below it,
`A i` holds the symbols of the row i, `z i` is its first symbol, R the pairs of neighbours. -/
structure Cyc (σ : S → List S) (p h : S → ℕ) (P : ℕ) (A : ℕ → Finset S) (z : ℕ → S)
    (R : S → S → Prop) : Prop where
  P0 : 0 < P
  zA : ∀ i, z i ∈ A i
  zP : ∀ i, z (i+P) = z i
  AP : ∀ i, A (i+P) = A i
  mem : ∀ i, ∀ x ∈ A i, ∀ y ∈ σ x, y ∈ A (i+1)
  len : ∀ x, (σ x).length = p x
  pos : ∀ x, 0 < p x
  letter : ∀ x, ∀ y ∈ σ x, p y = h x
  first : ∀ i, [z (i+1)] <+: σ (z i)
  chain : ∀ x, (σ x).IsChain R
  joint : ∀ x y, R x y → ∀ u ∈ (σ x).getLast?, ∀ v ∈ (σ y).head?, R u v
  alt : ∀ x y, R x y → h x ≠ h y
  two : ∀ i, 2 ≤ (A i).card
  all : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, y ∈ W σ P x

lemma Cyc.ne (H : Cyc σ p h P A z R) (x : S) : σ x ≠ [] := fun e => by
  have := H.len x
  have := H.pos x
  rw [e] at *
  simp at *
  omega

lemma Cyc.zPm (H : Cyc σ p h P A z R) (i m : ℕ) : z (i+P*m) = z i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,H.zP,ih]

lemma Cyc.APm (H : Cyc σ p h P A z R) (i m : ℕ) : A (i+P*m) = A i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,H.AP,ih]

lemma Cyc.W_mem (H : Cyc σ p h P A z R) (m : ℕ) : ∀ i, ∀ x ∈ A i, ∀ y ∈ W σ m x, y ∈ A (i+m) := by
  induction m with
  | zero => intro i x hx y hy; rw [W_zero,List.mem_singleton] at hy; rw [hy]; exact hx
  | succ m ih =>
    intro i x hx y hy
    rw [W_succ,List.mem_flatMap] at hy
    obtain ⟨u,hu,hy⟩ := hy
    have := ih (i+1) u (H.mem i x hx u hu) y hy
    rwa [show i+1+m = i+(m+1) by omega] at this

lemma Cyc.W_first (H : Cyc σ p h P A z R) (m : ℕ) : ∀ i, [z (i+m)] <+: W σ m (z i) := by
  induction m with
  | zero => intro i; exact List.prefix_refl _
  | succ m ih =>
    intro i
    rw [W_succ]
    have a := flat_prefix (g := W σ m) (H.first i)
    have b := ih (i+1)
    rw [show i+1+m = i+(m+1) by omega] at b
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at a
    exact b.trans a

lemma Cyc.W_ne (H : Cyc σ p h P A z R) (m : ℕ) : ∀ x, 1 ≤ (W σ m x).length := by
  induction m with
  | zero => intro x; exact le_rfl
  | succ m ih =>
    intro x
    rw [W_succ,List.length_flatMap]
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (H.ne x)
    exact (ih u).trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hu))

lemma sum_flat (g : S → List S) (q : S → ℝ) (l : List S) :
    ((l.flatMap g).map q).sum = (l.map fun x => ((g x).map q).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,
      List.sum_cons]

lemma Cyc.avg (H : Cyc σ p h P A z R) (i : ℕ) (q : S → ℝ) : ∃ l, Avg (A i) (fun _ => W σ P)
    (fun m x => (W σ (P*m) x).length) (fun m x => ((W σ (P*m) x).map q).sum) l 0 := by
  refine ⟨(A i).sup fun x => (W σ P x).length,{
    two := H.two i
    mem := fun _ x hx y hy => by have := H.W_mem P i x hx y hy; rwa [H.AP] at this
    all := fun _ => H.all i
    len := fun _ x hx => le_sup (f := fun x => (W σ P x).length) hx
    L0 := fun x _ => H.W_ne _ x
    Ls := fun m x _ => by
      rw [show P*(m+1) = P+P*m by ring,W_add,List.length_flatMap]
    cs := fun m x _ => by
      rw [show P*(m+1) = P+P*m by ring,W_add,sum_flat]
      simp
    C0 := le_rfl }⟩

lemma Cyc.big (H : Cyc σ p h P A z R) (i m : ℕ) : m < (W σ (P*m) (z i)).length := by
  obtain ⟨l,h⟩ := H.avg i fun _ => 0
  exact Nat.lt_two_pow_self.trans_le (h.big m _ (H.zA i))

lemma Cyc.pfx (H : Cyc σ p h P A z R) (i j m n : ℕ) (hm : m ≤ n) :
    W σ (P*m+j) (z i) <+: W σ (P*n+j) (z i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show P*(m+r)+j = P*r+(P*m+j) by ring,W_add (P*r)]
  have a := flat_prefix (g := W σ (P*m+j)) (H.W_first (P*r) i)
  rw [H.zPm] at a
  simpa using a

/-- The row i: the limit of the words after P, 2P, … steps from its first symbol. -/
def xi (σ : S → List S) (P : ℕ) (z : ℕ → S) (i : ℕ) : ℕ → S :=
  haveI : Inhabited S := ⟨z 0⟩
  chainSeq fun m => W σ (P*m) (z i)

lemma Cyc.pre (H : Cyc σ p h P A z R) (i m : ℕ) : Pre (W σ (P*m) (z i)) (xi σ P z i) := by
  exact @Kol.MA.pre_chainSeq S ⟨z 0⟩ (c := fun m => W σ (P*m) (z i))
    (fun m => H.pfx i 0 m (m+1) (Nat.le_succ m)) (H.big i) m

lemma pre_of {l r : List S} {s : ℕ → S} (h : l <+: r) (a : Pre r s) : Pre l s := fun i hi => by
  rw [h.getElem hi]; exact a i _

/-- The image of the beginning of a row begins the row j steps below. -/
lemma Cyc.pre' (H : Cyc σ p h P A z R) (i j m : ℕ) :
    Pre (W σ (P*m+j) (z i)) (xi σ P z (i+j)) := by
  let M := m+(W σ (P*m+j) (z i)).length
  have a := H.pfx i j m M (Nat.le_add_right _ _)
  have b := flat_prefix (g := W σ (P*M)) (H.W_first j i)
  rw [← W_add] at b
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at b
  rw [Nat.add_comm j] at b
  refine pre_of (List.prefix_of_prefix_length_le a b ?_) (H.pre (i+j) M)
  have := H.big (i+j) M
  omega

/-- The row i+j consists of the words W j (x) for the symbols x of the row i. -/
lemma Cyc.cat (H : Cyc σ p h P A z R) (i j r t : ℕ)
    (ht : t < (W σ j (xi σ P z i r)).length) : (W σ j (xi σ P z i r))[t]? =
      some (xi σ P z (i+j) (Su (fun m => (W σ j (xi σ P z i m)).length) r+t)) := by
  refine block (W σ j) (W σ (P*r) (z i)) _ _ (fun a ha => ?_) (fun a ha => ?_) r (H.big i r) t ht
  · rw [List.getElem?_eq_getElem ha,H.pre i r a ha]
  · rw [List.getElem?_eq_getElem ha]
    simp only [← W_add] at ha ⊢
    rw [H.pre' i j r a ha]

lemma Cyc.xi_mem (H : Cyc σ p h P A z R) (i r : ℕ) : xi σ P z i r ∈ A i := by
  have a := H.big i r
  rw [← H.pre i r r a]
  have := H.W_mem (P*r) i _ (H.zA i) _ (List.getElem_mem a)
  rwa [H.APm] at this

lemma Cyc.good (H : Cyc σ p h P A z R) (m : ℕ) (x : S) : (W σ m x).IsChain R := by
  induction m with
  | zero => exact List.isChain_singleton _
  | succ m ih =>
    rw [W_add]
    have e : (W σ m x).flatMap (W σ 1) = (W σ m x).flatMap σ := by congr 1; funext y; exact W_one
    rw [e,List.flatMap_def,List.isChain_flatten (by
      intro w
      obtain ⟨y,-,hy⟩ := List.mem_map.mp w
      exact H.ne y hy)]
    refine ⟨fun l hl => ?_,?_⟩
    · obtain ⟨y,-,rfl⟩ := List.mem_map.mp hl; exact H.chain y
    · rw [List.isChain_map]
      exact ih.imp fun a b r => H.joint a b r

lemma Cyc.adj (H : Cyc σ p h P A z R) (i r : ℕ) : R (xi σ P z i r) (xi σ P z i (r+1)) := by
  have a := H.big i (r+1)
  have := List.isChain_iff_getElem.mp (H.good (P*(r+1)) (z i)) r a
  rwa [H.pre i (r+1) r (by omega),H.pre i (r+1) (r+1) a] at this

/-- The letters of the row i. -/
def Row (σ : S → List S) (p : S → ℕ) (P : ℕ) (z : ℕ → S) (i r : ℕ) : ℕ := p (xi σ P z i r)

/-- Every row is the derivative of the next. -/
theorem Cyc.der (H : Cyc σ p h P A z R) (i : ℕ) :
    IsD (Row σ p P z (i+1)) (Row σ p P z i) := by
  have key : ∀ r, ∀ t < Row σ p P z i r,
      Row σ p P z (i+1) (Su (Row σ p P z i) r+t) = h (xi σ P z i r) := by
    intro r t ht
    have e : (fun m => (W σ 1 (xi σ P z i m)).length) = Row σ p P z i := by
      funext m; rw [W_one]; exact H.len _
    have a := H.cat i 1 r t (by rw [W_one,H.len]; exact ht)
    rw [e,W_one] at a
    exact H.letter _ _ (List.mem_of_getElem? a)
  intro r
  refine ⟨H.pos _,fun t ht => ?_,?_⟩
  · rw [key r t ht]; exact (key r 0 (H.pos _)).symm
  · have a : Row σ p P z (i+1) (Su (Row σ p P z i) r) = _ := key r 0 (H.pos _)
    have b : Row σ p P z (i+1) (Su (Row σ p P z i) (r+1)) = _ := key (r+1) 0 (H.pos _)
    rw [a,b]
    exact (H.alt _ _ (H.adj i r)).symm

lemma xi_zero (H : Cyc σ p h P A z R) (i : ℕ) : xi σ P z i 0 = z i := by
  have a := H.pre i 0 0 Nat.zero_lt_one
  exact a.symm

lemma row_zero (H : Cyc σ p h P A z R) (i : ℕ) : Row σ p P z i 0 = p (z i) := by
  unfold Row; rw [xi_zero H]

lemma row_of {i j : ℕ} (e : z i = z j) : Row σ p P z i = Row σ p P z j := by
  unfold Row xi; rw [e]

theorem Cyc.smooth (H : Cyc σ p h P A z R) (two : ∀ x, p x = 1 ∨ p x = b) (i : ℕ) :
    MA.Smooth b (Row σ p P z i) := by
  have P0 := H.P0
  refine ⟨fun j => Row σ p P z (i+P+(P-1)*j),?_,fun j r => two _,fun j => ?_⟩
  · exact row_of (H.zP i)
  · have a := H.der (i+P+(P-1)*j-1)
    rw [Nat.sub_add_cancel (by omega)] at a
    have e : Row σ p P z (i+P+(P-1)*(j+1)) = Row σ p P z (i+P+(P-1)*j-1) := by
      rw [← row_of (H.zP (i+P+(P-1)*j-1))]
      congr 1
      rw [Nat.mul_succ]
      omega
    show IsD (Row σ p P z (i+P+(P-1)*j)) (Row σ p P z (i+P+(P-1)*(j+1)))
    rw [e]
    exact a

theorem Cyc.morphic (H : Cyc σ p h P A z R) [Fintype S] (i : ℕ) : MA.Morphic (Row σ p P z i) := by
  have e : ∀ n, (fun l => l.flatMap (W σ P))^[n] [z i] = W σ (P*n) (z i) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,Nat.mul_succ,W_add]
  refine ⟨S,inferInstance,W σ P,z i,p,xi σ P z i,?_,fun n => ?_,fun n => ?_,fun _ => rfl⟩
  · obtain ⟨t,ht⟩ := H.W_first P i
    rw [H.zP] at ht
    exact ⟨t,ht.symm⟩
  · rw [e]; exact H.big i n
  · rw [e]; exact H.pre i n

/-- A cycle of derivatives over two letters is given by its first letters. -/
theorem cycle_unique {a b n : ℕ} (n0 : 0 < n) {Y Y' : ℕ → ℕ → ℕ} (per : ∀ i, Y (i+n) = Y i)
    (per' : ∀ i, Y' (i+n) = Y' i) (d : ∀ i, IsD (Y (i+1)) (Y i)) (d' : ∀ i, IsD (Y' (i+1)) (Y' i))
    (two : ∀ i r, Y i r = a ∨ Y i r = b) (two' : ∀ i r, Y' i r = a ∨ Y' i r = b)
    (e : ∀ i, Y i 0 = Y' i 0) : Y = Y' := by
  have go : ∀ m i, ∀ r ≤ m, Y i r = Y' i r := by
    intro m
    induction m with
    | zero => intro i r hr; obtain rfl := Nat.le_zero.mp hr; exact e i
    | succ m ih =>
      have next : ∀ i, ∀ r ≤ m+1, Y (i+1) r = Y' (i+1) r := fun i r hr =>
        determ (d i) (d' i) (two _) (two' _) (e _) (m+1) (fun j hj => ih i j (by omega)) r
          (hr.trans (MA.le_Su (fun j => (d i j).1) _))
      intro i
      have := next (i+n-1)
      rwa [Nat.sub_add_cancel (by omega),per,per'] at this
  exact funext fun i => funext fun r => go r i r le_rfl

/-! Frequencies. -/

/-- The mean of q over the row i. -/
def Mean (σ : S → List S) (P : ℕ) (A : ℕ → Finset S) (i : ℕ) (q : S → ℝ) (f : ℝ) : Prop :=
  Lm (A i) (fun m x => (W σ (P*m) x).length) (fun m x => ((W σ (P*m) x).map q).sum) f

theorem Cyc.mean_ex (H : Cyc σ p h P A z R) (i : ℕ) (q : S → ℝ) : ∃ f, Mean σ P A i q f :=
  (H.avg i q).choose_spec.lim

lemma list_sum_range (l : List S) (q : S → ℝ) (s : ℕ → S)
    (h : ∀ t < l.length, l[t]? = some (s t)) : ∑ t ∈ range l.length, q (s t) = (l.map q).sum := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,sum_range_succ',List.map_cons,List.sum_cons,
      ih (fun t => s (t+1)) fun t ht => h (t+1) (Nat.succ_lt_succ ht)]
    have := Option.some.inj (h 0 (Nat.succ_pos _))
    rw [this,add_comm]

/-- The mean is uniform over all windows of the row. -/
theorem Cyc.window (H : Cyc σ p h P A z R) {i : ℕ} {q : S → ℝ} {f : ℝ} (F : Mean σ P A i q f)
    (q0 : ∀ x, 0 ≤ q x ∧ q x ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a, |∑ j ∈ range n, q (xi σ P z i (a+j))-f*n| ≤ ε*n := by
  obtain ⟨l,h⟩ := H.avg i q
  obtain ⟨N,hN⟩ := h.window F (fun m => (A i).sup fun x => (W σ (P*m) x).length) 0 he
  refine ⟨N,fun n hn a => hN (fun j => q (xi σ P z i (a+j))) (fun j => q0 _) (fun m => ?_) n hn⟩
  let c := Su fun r => (W σ (P*m) (xi σ P z i r)).length
  have cs : ∀ r, c (r+1) = c r+(W σ (P*m) (xi σ P z i r)).length := Su_succ _
  have cg : ∀ r, r ≤ c r := MA.le_Su fun r => H.W_ne _ _
  have ex : ∃ r, a ≤ c r := ⟨a,cg a⟩
  classical
  have mono : ∀ s, a ≤ c (Nat.find ex+s) := by
    intro s
    induction s with
    | zero => exact Nat.find_spec ex
    | succ s ih => rw [← Nat.add_assoc,cs]; omega
  refine ⟨fun s => c (Nat.find ex+s)-a,?_,fun s => ⟨xi σ P z i (Nat.find ex+s),H.xi_mem _ _,?_,?_⟩⟩
  · show c (Nat.find ex)-a ≤ _
    rcases Nat.eq_zero_or_pos (Nat.find ex) with w | w
    · rw [w,show c 0 = 0 from rfl,Nat.zero_sub]; exact Nat.zero_le _
    · obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
      have k : ¬ a ≤ c t := Nat.find_min ex (show t < Nat.find ex by omega)
      have u : c (t+1) = c t+(W σ (P*m) (xi σ P z i t)).length := cs t
      have v : (W σ (P*m) (xi σ P z i t)).length ≤ _ := le_sup (f := fun x => (W σ (P*m) x).length) (H.xi_mem i t)
      rw [ht,Nat.succ_eq_add_one]
      have g : c (t+1)-a ≤ (W σ (P*m) (xi σ P z i t)).length := by
        rw [u]; generalize c t = o at *; omega
      exact g.trans v
  · have := mono s
    show c (Nat.find ex+s+1)-a = c (Nat.find ex+s)-a+_
    rw [cs]; exact Nat.sub_add_comm this
  · have := mono s
    have k := list_sum_range (W σ (P*m) (xi σ P z i (Nat.find ex+s))) q
      (fun t => xi σ P z i (a+(c (Nat.find ex+s)-a+t))) fun t ht => by
        rw [H.cat i (P*m) _ t ht,← Nat.add_assoc a,Nat.add_sub_cancel' this]
        congr 1
        show xi σ P z (i+P*m) _ = _
        have e : xi σ P z (i+P*m) = xi σ P z i := by unfold xi; rw [H.zPm]
        rw [e]
    rw [k,sub_self,abs_zero]

/-- The indicator of the letter b. -/
def ib (p : S → ℕ) (b : ℕ) (x : S) : ℝ := if p x = b then 1 else 0

lemma ib_01 (x : S) : 0 ≤ ib p b x ∧ ib p b x ≤ 1 := by unfold ib; split <;> norm_num

theorem Cyc.ufreq (H : Cyc σ p h P A z R) {f : ℝ} (F : Mean σ P A i (ib p b) f) :
    MA.UFreq b (Row σ p P z i) f := fun ε he => by
  obtain ⟨N,hN⟩ := H.window F ib_01 he
  refine ⟨N,fun l hl a => ?_⟩
  have := hN l hl a
  have e : ∑ j ∈ range l, ib p b (xi σ P z i (a+j)) =
      (((range l).filter fun j => Row σ p P z i (a+j) = b).card : ℝ) := by
    rw [card_filter,Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold ib Row; split <;> simp
  rwa [e] at this

/-- The number of letters b in a word. -/
def Z (p : S → ℕ) (b : ℕ) (l : List S) : ℕ := (l.map fun x => if p x = b then 1 else 0).sum

lemma Z_ib (l : List S) : (l.map (ib p b)).sum = Z p b l := by
  unfold Z
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,ib]; push_cast; split <;> simp

/-- Bounds of the share of b after P steps hold for the frequency. -/
theorem Cyc.mean_le (H : Cyc σ p h P A z R) {f g : ℝ} (F : Mean σ P A i (ib p b) f)
    (u : ∀ x ∈ A i, (Z p b (W σ P x) : ℝ) ≤ g*(W σ P x).length) : f ≤ g := by
  obtain ⟨l,h⟩ := H.avg i (ib p b)
  exact h.le_of F 1 fun x hx => by rw [Z_ib,Nat.mul_one]; exact u x hx

theorem Cyc.le_mean (H : Cyc σ p h P A z R) {f g : ℝ} (F : Mean σ P A i (ib p b) f)
    (u : ∀ x ∈ A i, g*(W σ P x).length ≤ (Z p b (W σ P x) : ℝ)) : g ≤ f := by
  obtain ⟨l,h⟩ := H.avg i (ib p b)
  exact h.ge_of F 1 fun x hx => by rw [Z_ib,Nat.mul_one]; exact u x hx

/-- The comparison of two rows by the words after P steps. -/
theorem Cyc.mean_lt (H : Cyc σ p h P A z R) {i j : ℕ} {f g : ℝ} (F : Mean σ P A i (ib p b) f)
    (G : Mean σ P A j (ib p b) g) (u : ∀ x ∈ A i, ∀ y ∈ A j,
      Z p b (W σ P x)*(W σ P y).length < Z p b (W σ P y)*(W σ P x).length) : f < g := by
  have pos : ∀ x, (0:ℝ) < (W σ P x).length := fun x => by exact_mod_cast H.W_ne P x
  obtain ⟨x,hx,mx⟩ := exists_max_image (A i)
    (fun x => (Z p b (W σ P x) : ℝ)/(W σ P x).length) ⟨_,H.zA i⟩
  obtain ⟨y,hy,my⟩ := exists_min_image (A j)
    (fun x => (Z p b (W σ P x) : ℝ)/(W σ P x).length) ⟨_,H.zA j⟩
  have a := H.mean_le F fun v hv => (div_le_iff₀ (pos v)).mp (mx v hv)
  have b' := H.le_mean G fun v hv => (le_div_iff₀ (pos v)).mp (my v hv)
  refine (a.trans_lt ?_).trans_le b'
  rw [div_lt_div_iff₀ (pos x) (pos y)]
  exact_mod_cast u x hx y hy

/-- Left eigenvectors: weights that a step of the substitution carries to the next row give the
means. -/
theorem Cyc.mean_wt (H : Cyc σ p h P A z R) {q : S → ℝ} {f : ℝ} (w : ℕ → S → ℝ) (c : ℕ → ℝ)
    (c0 : ∀ i, 0 < c i) (w0 : ∀ i, ∀ x ∈ A i, 0 < w i x) (wP : ∀ i, w (i+P) = w i)
    (st : ∀ i (g : S → ℝ), ∑ x ∈ A i, w i x*((σ x).map g).sum = c i*∑ y ∈ A (i+1), w (i+1) y*g y)
    {i : ℕ} (F : Mean σ P A i q f) : f*∑ x ∈ A i, w i x = ∑ x ∈ A i, w i x*q x := by
  have go : ∀ m i, ∃ C : ℝ, 0 < C ∧ ∀ g : S → ℝ, ∑ x ∈ A i, w i x*((W σ m x).map g).sum =
      C*∑ y ∈ A (i+m), w (i+m) y*g y := by
    intro m
    induction m with
    | zero => intro i; exact ⟨1,one_pos,fun g => by simp [W_zero]⟩
    | succ m ih =>
      intro i
      obtain ⟨C,hC,e⟩ := ih (i+1)
      refine ⟨c i*C,mul_pos (c0 i) hC,fun g => ?_⟩
      have a := st i fun y => ((W σ m y).map g).sum
      rw [e,← mul_assoc,show i+1+m = i+(m+1) by omega] at a
      rw [← a]
      exact sum_congr rfl fun x _ => by rw [W_succ,sum_flat]
  have wPm : ∀ m, w (i+P*m) = w i := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,wP,ih]
  have W0 : 0 < ∑ x ∈ A i, w i x := sum_pos (w0 i) ⟨_,H.zA i⟩
  have key : ∀ ε > 0, |∑ x ∈ A i, w i x*q x-f*∑ x ∈ A i, w i x| ≤ ε*∑ x ∈ A i, w i x := by
    intro ε he
    obtain ⟨N,hN⟩ := F ε he
    have b := hN N le_rfl
    obtain ⟨C,hC,e⟩ := go (P*N) i
    rw [H.APm,wPm] at e
    have e1 := e q
    have e2 : ∑ x ∈ A i, w i x*((W σ (P*N) x).length : ℝ) = C*∑ x ∈ A i, w i x := by
      have := e fun _ => 1
      simpa using this
    have k : |∑ x ∈ A i, w i x*(((W σ (P*N) x).map q).sum-f*(W σ (P*N) x).length)| ≤
        ε*(C*∑ x ∈ A i, w i x) := by
      rw [← e2,mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
      rw [abs_mul,abs_of_pos (w0 i x hx),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (b x hx) (w0 i x hx).le
    have r : ∑ x ∈ A i, w i x*(((W σ (P*N) x).map q).sum-f*(W σ (P*N) x).length) =
        C*(∑ x ∈ A i, w i x*q x-f*∑ x ∈ A i, w i x) := by
      rw [mul_sub,← e1,mul_left_comm,← e2,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [r,abs_mul,abs_of_pos hC,mul_left_comm] at k
    exact le_of_mul_le_mul_left k hC
  have z : |∑ x ∈ A i, w i x*q x-f*∑ x ∈ A i, w i x| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    have := key (ε/∑ x ∈ A i, w i x) (div_pos he W0)
    rwa [div_mul_cancel₀ _ W0.ne',← zero_add ε] at this
  have := abs_nonpos_iff.mp z
  linarith

/-- Two rows with the same symbols have the same words. -/
theorem Cyc.same (H : Cyc σ p h P A z R) {i j : ℕ} (e : A i = A j) (a l : ℕ) :
    ∃ b, ∀ t < l, xi σ P z i (a+t) = xi σ P z j (b+t) := by
  let m := a+l
  have a1 := H.big i m
  have a2 : z i ∈ W σ P (z j) := H.all j _ (H.zA j) _ (e ▸ H.zA i)
  obtain ⟨u,v,huv⟩ := List.append_of_mem a2
  have a3 : W σ (P*(m+1)) (z j) = u.flatMap (W σ (P*m))++(W σ (P*m) (z i)++
      v.flatMap (W σ (P*m))) := by
    rw [show P*(m+1) = P+P*m by ring,W_add,huv,List.flatMap_append,List.flatMap_cons]
  have a4 := H.pre j (m+1)
  rw [a3] at a4
  refine ⟨(u.flatMap (W σ (P*m))).length+a,fun t ht => ?_⟩
  have lt : a+t < (W σ (P*m) (z i)).length := by omega
  have c := a4 ((u.flatMap (W σ (P*m))).length+(a+t)) (by
    rw [List.length_append,List.length_append]; omega)
  rw [List.getElem_append_right (by omega),List.getElem_append_left (by omega)] at c
  rw [Nat.add_assoc,← c,← H.pre i m (a+t) lt]
  congr 1
  omega

#print axioms Cyc.mean_wt
#print axioms Cyc.same
#print axioms Cyc.smooth
#print axioms Cyc.morphic
#print axioms Cyc.ufreq
#print axioms Cyc.mean_lt
#print axioms cycle_unique
end Kol.Cy
