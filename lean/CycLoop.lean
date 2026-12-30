import CycLoopRunA
import CycLoopRunB
import CycTab
import CycVar

/-! different-means, Theorem 3: what the runs of the program for the two loops mean. -/
namespace Kol.Cy.Lp
open Finset
open Kol.Cy.Dat (fM_eq dg dg_ev coef_le)
variable {k u n m c d x y q : ℕ} {l : Bool} {L A B P Q ds : List ℕ} {t : Tr ℕ} {e : ℕ → Bool}

/-! The program. -/

lemma tb_iff : tb q c = true ↔ q.testBit c = true := by
  unfold tb
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_iff]
  show Nat.beq ((q >>> c)%2) 1 = true ↔ _
  rw [Nat.beq_eq,Nat.shiftRight_eq_div_pow]

lemma tb_mk : ∀ {L : List ℕ}, tb (mk L) c = true ↔ c ∈ L
  | [] => by rw [tb_iff]; simp [mk]
  | a::L => by
    have ih : tb (mk L) c = true ↔ c ∈ L := tb_mk
    rw [tb_iff] at ih ⊢
    show (2^a ||| mk L).testBit c = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_iff,List.mem_cons,
      eq_comm]

lemma al_iff {p : ℕ → Bool} : ∀ {L : List ℕ}, al p L = true ↔ ∀ x ∈ L, p x = true
  | [] => by simp [al]
  | a::L => by
    unfold al
    rw [Bool.cond_false_right,Bool.and_eq_true,al_iff,List.forall_mem_cons]

/-- Neighbours: the pair is in the list. -/
def Nb (Q : List ℕ) (x y : ℕ) : Prop := y < 256 ∧ 256*x+y ∈ Q

lemma aj_iff : ∀ {L : List ℕ}, aj (mk Q) L = true → (∀ y ∈ L, y < 256) → L.IsChain (Nb Q)
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | a::b::L, h, g => by
    unfold aj at h
    rw [Bool.cond_false_right,Bool.and_eq_true,tb_mk] at h
    exact List.isChain_cons_cons.mpr ⟨⟨g b (by simp),h.1⟩,
      aj_iff h.2 fun y hy => g y (List.mem_cons_of_mem _ hy)⟩

lemma la_eq : ∀ {L : List ℕ}, L ≠ [] → L.getLast? = some (la L)
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a::b::L, _ => by
    rw [List.getLast?_cons_cons]; exact la_eq (List.cons_ne_nil b L)

lemma cy_succ (n t : ℕ) : cy (n+1) t = t::cy n (fl t) := by
  show fN t _ = _
  rw [fN_eq]

lemma cy_len : ∀ n t, (cy n t).length = n
  | 0, _ => rfl
  | n+1, t => by rw [cy_succ,List.length_cons,cy_len n]

lemma tg_eq : tg d x = (2*x+d)%256 := rfl

lemma tg_lt : tg d x < 256 := Nat.mod_lt _ (by omega)

lemma im_eq : im d x = if x < 128 then [tg d x] else cy 16 (tg d x) := by
  unfold im
  by_cases h : x < 128
  · rw [ite_eq_left h,(Nat.blt_eq).mpr h]; rfl
  · rw [ite_eq_right h,Bool.eq_false_iff.mpr fun e => h (Nat.blt_eq.mp e)]; rfl

lemma im_head : (im d x).head? = some (tg d x) := by
  rw [im_eq]; split
  · rfl
  · rw [cy_succ]; rfl

lemma im_ne : im d x ≠ [] := fun e => by
  have := im_head (d := d) (x := x)
  rw [e] at this; simp at this

/-- What one step of the check says. -/
structure St (d : ℕ) (A B P Q : List ℕ) : Prop where
  mem : ∀ x ∈ A, ∀ y ∈ im d x, y ∈ B ∧ y/128 = lb x
  chain : ∀ x ∈ A, (im d x).IsChain (Nb Q)
  wrap : ∀ x ∈ A, 128 ≤ x → Nb Q (la (im d x)) (tg d x)
  ne : ∀ x y, Nb P x y → lb x ≠ lb y
  joint : ∀ x y, Nb P x y → Nb Q (la (im d x)) (tg d y)

lemma lb_lt : lb x < 2 := Nat.mod_lt _ (by omega)

lemma stq_iff (h : stq d A B P Q = true) : St d A B P Q := by
  unfold stq at h
  simp only [fN_eq,fL_eq] at h
  rw [Bool.and_eq_true,al_iff,al_iff] at h
  obtain ⟨h,g⟩ := h
  have h' : ∀ x ∈ A, (∀ y ∈ im d x, y ∈ B ∧ y/128 = lb x) ∧ aj (mk Q) (im d x) = true ∧
      (x < 128 ∨ 256*la (im d x)+tg d x ∈ Q) := fun x hx => by
    have a := h x hx
    rw [Bool.and_eq_true,Bool.and_eq_true,al_iff,Bool.or_eq_true,Nat.blt_eq,tb_mk] at a
    refine ⟨fun y hy => ?_,a.1.2,a.2⟩
    have b := a.1.1 y hy
    rw [Bool.and_eq_true,tb_mk,Nat.beq_eq] at b
    exact b
  have g' : ∀ x y, Nb P x y → lb x ≠ lb y ∧ 256*la (im d x)+tg d y ∈ Q := fun x y ⟨hy,hc⟩ => by
    have a := g _ hc
    rw [show Nat.div (256*x+y) 256 = x from by show (256*x+y)/256 = x; omega,
      show Nat.mod (256*x+y) 256 = y from by show (256*x+y)%256 = y; omega,
      Bool.and_eq_true,tb_mk] at a
    refine ⟨fun w => ?_,a.2⟩
    have := a.1
    rw [w,(Nat.beq_eq).mpr rfl] at this
    exact absurd this (by decide)
  exact ⟨fun x hx => (h' x hx).1,fun x hx => aj_iff (h' x hx).2.1 fun y hy => by
      have := ((h' x hx).1 y hy).2
      have := lb_lt (x := x)
      omega,
    fun x hx q => ⟨tg_lt,(h' x hx).2.2.resolve_left (by omega)⟩,
    fun x y r => (g' x y r).1,fun x y r => ⟨tg_lt,(g' x y r).2⟩⟩

lemma stl_iff : ∀ {ds : List ℕ} {m : ℕ}, stl l m ds = true → ∀ i < ds.length,
    St (ds.getD i 0) (rowA l (m+i+1)) (rowA l (m+i)) (rowP l (m+i+1)) (rowP l (m+i))
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | d::ds, m, h, i, hi => by
    unfold stl at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => exact stq_iff h.1
    | succ i =>
      have := stl_iff h.2 i (Nat.lt_of_succ_lt_succ hi)
      rw [show m+1+i = m+(i+1) by omega] at this
      exact this

lemma hdl_iff : ∀ {ds : List ℕ} {m : ℕ}, hdl l m ds = true → ∀ i < ds.length,
    tg (ds.getD i 0) ((sH l).getD (m+i+1) 0) = (sH l).getD (m+i) 0 ∧
      (sH l).getD (m+i) 0 ∈ rowA l (m+i)
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | d::ds, m, h, i, hi => by
    unfold hdl at h
    rw [Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,tb_mk] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have := hdl_iff h.2 i (Nat.lt_of_succ_lt_succ hi)
      rw [show m+1+i = m+(i+1) by omega] at this
      exact this

lemma rd_len : (rd l).length = 18 := by cases l <;> rfl

lemma steps (l : Bool) (i : ℕ) (hi : i < 18) :
    St ((rd l).getD i 0) (rowA l (i+1)) (rowA l i) (rowP l (i+1)) (rowP l i) := by
  have h : stl l 0 (rd l) = true := by cases l; exacts [st0,st1]
  have := stl_iff h i (by rw [rd_len]; exact hi)
  rwa [Nat.zero_add] at this

lemma heads (l : Bool) (i : ℕ) (hi : i < 18) :
    tg ((rd l).getD i 0) ((sH l).getD (i+1) 0) = (sH l).getD i 0 ∧ (sH l).getD i 0 ∈ rowA l i := by
  have h : hdl l 0 (rd l) = true := by cases l; exacts [hd0,hd1]
  have := hdl_iff h i (by rw [rd_len]; exact hi)
  rwa [Nat.zero_add] at this

/-! The words. -/

/-- The word below x in a step with the digit d. -/
def wd (k d x : ℕ) : List ℕ := if x < 128 then [tg d x] else (List.replicate k (cy 16 (tg d x))).flatten

def pl (k x : ℕ) : ℕ := if x < 128 then 1 else 16*k
def hl (k x : ℕ) : ℕ := if lb x = 0 then 1 else 16*k

lemma wd_len : (wd k d x).length = pl k x := by
  unfold wd pl; split
  · rfl
  · simp [cy_len,Nat.mul_comm]

lemma wd_mem (h : y ∈ wd k d x) : y ∈ im d x := by
  rw [im_eq]
  unfold wd at h
  split at h
  · rwa [ite_eq_left (by assumption)]
  · rw [ite_eq_right (by assumption)]
    obtain ⟨s,hs,hy⟩ := List.mem_flatten.mp h
    rwa [List.eq_of_mem_replicate hs] at hy

lemma wd_head (k1 : 1 ≤ k) : (wd k d x).head? = some (tg d x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' k1
  unfold wd; split
  · rfl
  · rw [List.replicate_succ,List.flatten_cons,cy_succ]; rfl

lemma wd_last (k1 : 1 ≤ k) : (wd k d x).getLast? = some (la (im d x)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' k1
  unfold wd; split
  · rw [im_eq,ite_eq_left (by assumption)]; rfl
  · have : cy 16 (tg d x) ≠ [] := by rw [cy_succ]; exact List.cons_ne_nil _ _
    rw [List.replicate_succ',List.flatten_append,List.flatten_singleton,
      List.getLast?_append_of_ne_nil _ this,la_eq this,im_eq,ite_eq_right (by assumption)]

lemma St.wd (H : St d A B P Q) (hx : x ∈ A) : (wd k d x).IsChain (Nb Q) := by
  have c := H.chain x hx
  have w := H.wrap x hx
  rw [im_eq] at c w
  unfold Lp.wd
  split
  · exact List.isChain_singleton _
  · rw [ite_eq_right (by assumption)] at c w
    have ne : cy 16 (tg d x) ≠ [] := by rw [cy_succ]; exact List.cons_ne_nil _ _
    refine MA.chain_pow ne c (fun y hy z hz => ?_) k
    rw [la_eq ne] at hy
    rw [cy_succ] at hz
    obtain rfl := Option.some.inj hy
    obtain rfl := Option.some.inj hz
    exact w (by omega)

/-! The rules for a sequence e of loops. The rows 18j, …, 18j+17 belong to the loop e j. -/

def sg (k : ℕ) (e : ℕ → Bool) (n x : ℕ) : List ℕ := wd k ((rd (e (n/18))).getD (n%18) 0) x
def Ge (e : ℕ → Bool) (n x : ℕ) : Prop := x ∈ rowA (e (n/18)) (n%18)
def Re (e : ℕ → Bool) (n x y : ℕ) : Prop := Nb (rowP (e (n/18)) (n%18)) x y
def he (e : ℕ → Bool) (n : ℕ) : ℕ := (sH (e (n/18))).getD (n%18) 0

lemma nxt {α : Type} (f : Bool → ℕ → α) (h : ∀ l l', f l 0 = f l' 18) (e : ℕ → Bool) (n : ℕ) :
    f (e ((n+1)/18)) ((n+1)%18) = f (e (n/18)) (n%18+1) := by
  by_cases q : n%18+1 < 18
  · rw [show (n+1)/18 = n/18 by omega,show (n+1)%18 = n%18+1 by omega]
  · rw [show (n+1)%18 = 0 by omega,show n%18+1 = 18 by omega]; exact h _ _

lemma nA (e : ℕ → Bool) (n : ℕ) : rowA (e ((n+1)/18)) ((n+1)%18) = rowA (e (n/18)) (n%18+1) :=
  nxt rowA (fun l l' => by cases l <;> cases l' <;> rfl) e n

lemma nP (e : ℕ → Bool) (n : ℕ) : rowP (e ((n+1)/18)) ((n+1)%18) = rowP (e (n/18)) (n%18+1) :=
  nxt rowP (fun l l' => by cases l <;> cases l' <;> rfl) e n

lemma nH (e : ℕ → Bool) (n : ℕ) : he e (n+1) = (sH (e (n/18))).getD (n%18+1) 0 :=
  nxt (fun l i => (sH l).getD i 0) (fun l l' => by cases l <;> cases l' <;> rfl) e n

lemma step (e : ℕ → Bool) (n : ℕ) : St ((rd (e (n/18))).getD (n%18) 0)
    (rowA (e ((n+1)/18)) ((n+1)%18)) (rowA (e (n/18)) (n%18))
    (rowP (e ((n+1)/18)) ((n+1)%18)) (rowP (e (n/18)) (n%18)) := by
  rw [nA,nP]; exact steps _ _ (Nat.mod_lt _ (by omega))

/-! The values of the words, as tables. -/

lemma get_mT : ∀ n s o i, (mT n s o).get i = o+s*(i%2^n)
  | 0, s, o, i => by show o = _; rw [Nat.pow_zero,Nat.mod_one,Nat.mul_zero,Nat.add_zero]
  | n+1, s, o, i => by
    show (bif Nat.beq (i%2) 0 then (mT n (2*s) o).get (i/2) else (mT n (2*s) (o+s)).get (i/2)) = _
    have e : i%2^(n+1) = i%2+2*(i/2%2^n) := by rw [Nat.pow_succ',Nat.mod_mul]
    rw [get_mT n,get_mT n,e]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [h]; show o+2*s*_ = _; ring
    · rw [h]; show o+s+2*s*_ = _; ring

lemma get_idt (hx : x < 256) : idt.get x = x := by
  unfold idt
  rw [get_mT,Nat.zero_add,Nat.one_mul]; exact Nat.mod_eq_of_lt hx

lemma get_map (f : ℕ → ℕ) (hx : x < 256) : (idt.map f).get x = f x := by
  rw [Tr.get_map,get_idt hx]

/-- The table after the steps of the list. -/
def tv (o : ℕ → ℕ → ℕ) (c : ℕ) : List ℕ → Tr ℕ → Tr ℕ
  | [], t => t
  | d::ds, t => tv o c ds (tst o c d t)

lemma trun_eq {γ : Type*} (o : ℕ → ℕ → ℕ) (c : ℕ) (K : Tr ℕ → γ) :
    ∀ ds t, trun o c ds t K = K (tv o c ds t)
  | [], _ => rfl
  | d::ds, t => by unfold trun; rw [fM_eq,trun_eq o c K ds]; rfl

lemma cy_lt {t : ℕ} (ht : t < 256) : ∀ n, ∀ y ∈ cy n t, y < 256 := by
  have fl_lt : ∀ t < 256, fl t < 256 := by decide +kernel
  intro n
  induction n generalizing t with
  | zero => intro y hy; exact absurd hy List.not_mem_nil
  | succ n ih =>
    intro y hy
    rw [cy_succ,List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ht
    · exact ih (fl_lt t ht) y hy

lemma tst_get (o : ℕ → ℕ → ℕ) (hx : x < 256) : (tst o c d t).get x =
    if x < 128 then t.get (tg d x) else c*fo o t (cy 16 (tg d x)) := by
  unfold tst
  rw [get_map _ hx]
  by_cases h : x < 128
  · rw [ite_eq_left h,(Nat.blt_eq).mpr h]; rfl
  · rw [ite_eq_right h,Bool.eq_false_iff.mpr fun e => h (Nat.blt_eq.mp e)]; rfl

lemma fo_add {g : ℕ → ℕ} (h : ∀ y < 256, t.get y = g y) :
    ∀ L : List ℕ, (∀ y ∈ L, y < 256) → fo Nat.add t L = (L.map g).sum
  | [], _ => rfl
  | a::L, q => by
    show t.get a+fo Nat.add t L = _
    rw [h a (q a (by simp)),fo_add h L fun y hy => q y (List.mem_cons_of_mem _ hy)]; rfl

lemma sum_flatten (g : ℕ → ℕ) (L : List ℕ) : ∀ k : ℕ,
    ((List.replicate k L).flatten.map g).sum = k*(L.map g).sum
  | 0 => by simp
  | k+1 => by
    rw [List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append,sum_flatten g L k]
    ring

lemma sum_fm (g : ℕ → ℕ) (f : ℕ → List ℕ) : ∀ L : List ℕ,
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum
  | [] => rfl
  | a::L => by
    rw [List.flatMap_cons,List.map_append,List.sum_append,sum_fm g f L]; rfl

/-- Sums over the words are the entries of the table. -/
lemma tv_sum {δ : ℕ → ℕ} : ∀ (ds : List ℕ) (n : ℕ) (t : Tr ℕ) (g : ℕ → ℕ),
    (∀ i < ds.length, δ (n+i) = ds.getD i 0) → (∀ y < 256, t.get y = g y) → ∀ x < 256,
    (tv Nat.add k ds t).get x = ((V (fun n => wd k (δ n)) n ds.length x).map g).sum
  | [], n, t, g, _, h, x, hx => by
    show t.get x = ([x].map g).sum
    rw [h x hx]; simp
  | d::ds, n, t, g, hd, h, x, hx => by
    have d0 : δ n = d := hd 0 (Nat.succ_pos _)
    rw [List.length_cons,V_down,sum_fm]
    refine tv_sum ds (n+1) _ _ (fun i hi => ?_) (fun y hy => ?_) x hx
    · rw [show n+1+i = n+(i+1) by omega]; exact hd (i+1) (Nat.succ_lt_succ hi)
    · rw [tst_get _ hy,d0]
      unfold wd
      split
      · rw [h _ tg_lt]; simp
      · rw [fo_add h _ (cy_lt tg_lt _),sum_flatten]

lemma fo_lor (i : ℕ) : ∀ L : List ℕ, (fo Nat.lor t L).testBit i = true →
    ∃ y ∈ L, (t.get y).testBit i = true
  | [], h => by simp [fo] at h
  | a::L, h => by
    change (t.get a ||| fo Nat.lor t L).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨y,a,b⟩ := fo_lor i L h
      exact ⟨y,List.mem_cons_of_mem _ a,b⟩

lemma tv_lor (k1 : 1 ≤ k) {δ : ℕ → ℕ} (i : ℕ) : ∀ (ds : List ℕ) (n : ℕ) (t : Tr ℕ) (g : ℕ → Prop),
    (∀ i < ds.length, δ (n+i) = ds.getD i 0) → (∀ y < 256, (t.get y).testBit i = true → g y) →
    ∀ x < 256, ((tv Nat.lor 1 ds t).get x).testBit i = true →
      ∃ y ∈ V (fun n => wd k (δ n)) n ds.length x, g y
  | [], n, t, g, _, h, x, hx, q => ⟨x,List.mem_singleton_self x,h x hx q⟩
  | d::ds, n, t, g, hd, h, x, hx, q => by
    have d0 : δ n = d := hd 0 (Nat.succ_pos _)
    obtain ⟨y,hy,z,hz,gz⟩ := tv_lor k1 i ds (n+1) _ (fun y => ∃ z ∈ wd k (δ n) y, g z)
      (fun i hi => by
        rw [show n+1+i = n+(i+1) by omega]; exact hd (i+1) (Nat.succ_lt_succ hi))
      (fun y hy w => by
        rw [tst_get _ hy] at w
        rw [d0]
        unfold wd
        split at w
        · rw [ite_eq_left (by assumption)]
          exact ⟨_,List.mem_singleton_self _,h _ tg_lt w⟩
        · rw [ite_eq_right (by assumption)]
          rw [Nat.one_mul] at w
          obtain ⟨z,a,b⟩ := fo_lor i _ w
          exact ⟨z,List.mem_flatten.mpr ⟨_,List.mem_replicate.mpr ⟨by omega,rfl⟩,a⟩,
            h z (cy_lt tg_lt _ z a) b⟩) x hx q
    rw [List.length_cons,V_down]
    exact ⟨z,List.mem_flatMap.mpr ⟨y,hy,hz⟩,gz⟩

lemma fo_poly {T : ℕ → Tr ℕ} (h : ∀ y < 256, ∃ q : List ℕ, ∀ u, ev u q = (T u).get y) :
    ∀ L : List ℕ, (∀ y ∈ L, y < 256) → ∃ q : List ℕ, ∀ u, ev u q = fo Nat.add (T u) L
  | [], _ => ⟨[],fun _ => rfl⟩
  | a::L, g => by
    obtain ⟨p,hp⟩ := h a (g a (by simp))
    obtain ⟨q,hq⟩ := fo_poly h L fun y hy => g y (List.mem_cons_of_mem _ hy)
    exact ⟨pa p q,fun u => by rw [ev_pa,hp,hq]; rfl⟩

/-- The entries are polynomials in u = k-1. -/
lemma tv_poly : ∀ (ds : List ℕ) (T : ℕ → Tr ℕ),
    (∀ y < 256, ∃ q : List ℕ, ∀ u, ev u q = (T u).get y) →
    ∀ x < 256, ∃ q : List ℕ, ∀ u, ev u q = (tv Nat.add (u+1) ds (T u)).get x
  | [], _, h, x, hx => h x hx
  | d::ds, T, h, x, hx => by
    refine tv_poly ds (fun u => tst Nat.add (u+1) d (T u)) (fun y hy => ?_) x hx
    by_cases w : y < 128
    · obtain ⟨q,hq⟩ := h (tg d y) tg_lt
      exact ⟨q,fun u => by rw [tst_get _ hy,ite_eq_left w,hq]⟩
    · obtain ⟨q,hq⟩ := fo_poly h (cy 16 (tg d y)) (cy_lt tg_lt _)
      exact ⟨pa q (0::q),fun u => by
        rw [tst_get _ hy,ite_eq_right w,ev_pa,ev,hq]; ring⟩

/-! The two loops. -/

/-- The word that the loop l makes of x. -/
def lw (k : ℕ) (l : Bool) (x : ℕ) : List ℕ := V (fun n => wd k ((rd l).getD n 0)) 0 18 x

/-- The number of letters b in it. -/
def lz (k : ℕ) (l : Bool) (x : ℕ) : ℕ := ((lw k l x).map fun x => x/128).sum

/-- The share of b in it. -/
noncomputable def shr (k : ℕ) (l : Bool) (x : ℕ) : ℝ := (lz k l x : ℝ)/(lw k l x).length

lemma lw_sum (g : ℕ → ℕ) {t : Tr ℕ} (h : ∀ y < 256, t.get y = g y) (hx : x < 256) :
    (tv Nat.add k (rd l) t).get x = ((lw k l x).map g).sum := by
  have := tv_sum (k := k) (δ := fun n => (rd l).getD n 0) (rd l) 0 t g (fun i _ => by
    rw [Nat.zero_add]) h x hx
  rwa [rd_len] at this

/-- Between the rows 18j and 18j+18 the words are those of the loop e j. -/
lemma V_sum (g : ℕ → ℕ) (hx : x < 256) (e : ℕ → Bool) (j : ℕ) :
    ((V (sg k e) (18*j) 18 x).map g).sum = ((lw k (e j) x).map g).sum := by
  have := tv_sum (k := k) (δ := fun n => (rd (e (n/18))).getD (n%18) 0) (rd (e j)) (18*j)
    (idt.map g) g (fun i hi => by
      rw [rd_len] at hi
      show (rd (e ((18*j+i)/18))).getD ((18*j+i)%18) 0 = _
      rw [show (18*j+i)/18 = j by omega,show (18*j+i)%18 = i by omega])
    (fun y hy => get_map g hy) x hx
  rw [rd_len] at this
  exact this.symm.trans (lw_sum g (fun y hy => get_map g hy) hx)

lemma root_lt : ∀ x ∈ root, x < 256 := by decide

lemma V_all (k1 : 1 ≤ k) (e : ℕ → Bool) (j : ℕ) (hx : x ∈ root) (hy : y ∈ root) :
    y ∈ V (sg k e) (18*j) 18 x := by
  have h : rch (rd (e j)) root = true := by cases e j; exacts [rc0,rc1]
  unfold rch at h
  rw [trun_eq,al_iff] at h
  have a := h x hx
  rw [al_iff] at a
  have b := tb_iff.mp (a y hy)
  obtain ⟨z,hz,e1⟩ := tv_lor (k := k) k1 (δ := fun n => (rd (e (n/18))).getD (n%18) 0) y
    (rd (e j)) (18*j) _ (fun z => z = y) (fun i hi => by
      rw [rd_len] at hi
      show (rd (e ((18*j+i)/18))).getD ((18*j+i)%18) 0 = _
      rw [show (18*j+i)/18 = j by omega,show (18*j+i)%18 = i by omega])
    (fun z hz w => by
      rw [get_map _ hz] at w
      change (2^z).testBit y = true at w
      rwa [Nat.testBit_two_pow,decide_eq_true_iff] at w) x (root_lt x hx) b
  rw [rd_len] at hz
  rw [← e1]; exact hz

lemma len_sum (L : List ℕ) : (L.map fun _ => 1).sum = L.length := by simp

lemma sum_pack (C : ℕ) (L : List ℕ) : (L.map fun x => 1+C*(x/128)).sum =
    L.length+C*(L.map fun x => x/128).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; ring

lemma lw_lt (hx : x < 256) : ∀ y ∈ lw k l x, y < 256 := by
  have go : ∀ m n, ∀ x < 256, ∀ y ∈ V (fun n => wd k ((rd l).getD n 0)) n m x, y < 256 := by
    intro m
    induction m with
    | zero => intro n x hx y hy; rwa [List.mem_singleton.mp hy]
    | succ m ih =>
      intro n x hx y hy
      obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp hy
      refine ih n z ?_ y hy
      have := wd_mem hz
      rw [im_eq] at this
      split at this
      · rw [List.mem_singleton.mp this]; exact tg_lt
      · exact cy_lt tg_lt _ z this
  exact go 18 0 x hx

lemma lz_le (hx : x < 256) : lz k l x ≤ (lw k l x).length := by
  rw [← len_sum]
  exact List.sum_le_sum fun y hy => by have := lw_lt hx y hy; omega

/-- The digits of the values at u = B are the coefficients. -/
lemma digs {F : ℕ → ℕ} {f B : ℕ} (b0 : 0 < B) (h : ∃ q : List ℕ, ∀ u, ev u q = F u) (h1 : F 1 < B)
    (h2 : F B < B^f) (u : ℕ) : ev u (dg f B (F B)) = F u := by
  obtain ⟨q,hq⟩ := h
  rw [← hq,← hq u]
  refine dg_ev b0 q (fun a ha => ?_) f (by rw [hq]; exact h2)
  exact ((coef_le q a ha).trans_eq (hq 1)).trans_lt h1

lemma lw_poly (hx : x < 256) (g : ℕ → ℕ) :
    ∃ q : List ℕ, ∀ u, ev u q = ((lw (u+1) l x).map g).sum := by
  obtain ⟨q,hq⟩ := tv_poly (rd l) (fun _ => idt.map g) (fun y _ => ⟨[(idt.map g).get y],fun u => by
    simp [ev]⟩) x hx
  exact ⟨q,fun u => by rw [hq,lw_sum g (fun y hy => get_map g hy) hx]⟩

lemma wd_le (k1 : 1 ≤ k) : (wd k d x).length ≤ 16*k := by
  rw [wd_len]; unfold pl; split <;> omega

lemma lw_le (k1 : 1 ≤ k) : (lw k l x).length ≤ (16*k)^18 := by
  have go : ∀ m n x, (V (fun n => wd k ((rd l).getD n 0)) n m x).length ≤ (16*k)^m := by
    intro m
    induction m with
    | zero => intro n x; exact le_rfl
    | succ m ih =>
      intro n x
      rw [V,List.length_flatMap,Nat.pow_succ']
      refine (List.sum_le_length_nsmul _ ((16*k)^m) fun a ha => ?_).trans ?_
      · obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
        exact ih n y
      · rw [List.length_map,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (wd_le k1)
  exact go 18 0 x

/-- The two sides of the comparison with V/W. -/
lemma sides {up : Bool} {B f : ℕ} {V W : List ℕ} (b0 : 0 < B) (hC : (16*(B+1))^18 < B^(f+1))
    (h1 : onq B (rd l) root = true)
    (h2 : spq up B f V W (rd l) root = true) (hx : x ∈ root) (u : ℕ) :
    if up then ev u V*(lw (u+1) l x).length < lz (u+1) l x*ev u W
      else lz (u+1) l x*ev u W < ev u V*(lw (u+1) l x).length := by
  have x2 := root_lt x hx
  unfold onq at h1
  rw [trun_eq,al_iff] at h1
  have a := Nat.blt_eq.mp (h1 x hx)
  rw [lw_sum (fun _ => 1) (fun y hy => get_map _ hy) x2,len_sum] at a
  unfold spq at h2
  simp only [fN_eq,trun_eq] at h2
  rw [al_iff] at h2
  have b := h2 x hx
  have e : (tv Nat.add (Nat.succ B) (rd l) (idt.map fun x => Nat.add 1 (Nat.mul (Nat.pow B
      (Nat.succ f)) (Nat.div x 128)))).get x = (lw (B+1) l x).length+B^(f+1)*lz (B+1) l x :=
    (lw_sum (k := B+1) (fun x => 1+B^(f+1)*(x/128)) (fun y hy => get_map _ hy) x2).trans
      (sum_pack _ _)
  have cN : (lw (B+1) l x).length < B^(f+1) := (lw_le (Nat.succ_pos B)).trans_lt hC
  have m1 : Nat.mod ((lw (B+1) l x).length+B^(f+1)*lz (B+1) l x) (Nat.pow B (Nat.succ f)) =
      (lw (B+1) l x).length := by
    show (_+B^(f+1)*_)%B^(f+1) = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cN]
  have m2 : Nat.div ((lw (B+1) l x).length+B^(f+1)*lz (B+1) l x) (Nat.pow B (Nat.succ f)) =
      lz (B+1) l x := by
    show (_+B^(f+1)*_)/B^(f+1) = _
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos b0),Nat.div_eq_of_lt cN,Nat.zero_add]
  rw [e,m1,m2,Bool.and_eq_true,Nat.blt_eq] at b
  obtain ⟨bn,b⟩ := b
  change (lw (B+1) l x).length < B^f at bn
  have dn : ev u (dg f B (lw (B+1) l x).length) = (lw (u+1) l x).length := by
    refine digs (F := fun u => (lw (u+1) l x).length) b0 ?_ a bn u
    obtain ⟨q,hq⟩ := lw_poly (l := l) x2 fun _ => 1
    exact ⟨q,fun u => by rw [hq,len_sum]⟩
  have dz : ev u (dg f B (lz (B+1) l x)) = lz (u+1) l x :=
    digs (F := fun u => lz (u+1) l x) b0 (lw_poly x2 _) ((lz_le x2).trans_lt a)
      ((lz_le x2).trans_lt bn) u
  cases up
  · have := ev_plt (u := u) _ _ b
    rwa [ev_pm,ev_pm,dn,dz] at this
  · have := ev_plt (u := u) _ _ b
    rwa [ev_pm,ev_pm,dn,dz] at this

lemma side_false (hx : x ∈ root) (u : ℕ) :
    lz (u+1) false x*ev u sW < ev u sV*(lw (u+1) false x).length :=
  sides (up := false) (B := 2^80) (f := 19) (by positivity) (by norm_num) on0 sp0 hx u

lemma side_true (hx : x ∈ root) (u : ℕ) :
    ev u sV*(lw (u+1) true x).length < lz (u+1) true x*ev u sW :=
  sides (up := true) (B := 2^80) (f := 19) (by positivity) (by norm_num) on1 sp1 hx u

end Kol.Cy.Lp
