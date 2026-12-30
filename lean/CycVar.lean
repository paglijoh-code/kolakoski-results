import CycSub

/-! different-means, Theorem 3: rows made by rules that may change from step to step. The row n is
the image of the row n+1 under σ n; every Q steps the symbols are those of one set A. -/
namespace Kol.Cy
open Finset
open Kol.MA (Pre chainSeq Su Su_succ IsD block)
variable {S : Type} {σ : ℕ → S → List S} {p h : S → ℕ} {G : ℕ → S → Prop} {R : ℕ → S → S → Prop}
  {hd : ℕ → S} {Q : ℕ} {A : Finset S} {l j m n : ℕ} {x y : S} {b : ℕ} {w : List ℕ}

/-- The word in the row n below the symbol x of the row n+m. -/
def V (σ : ℕ → S → List S) (n : ℕ) : ℕ → S → List S
  | 0, x => [x]
  | m+1, x => (σ (n+m) x).flatMap (V σ n m)

lemma V_add (n a : ℕ) : ∀ b x, V σ n (a+b) x = (V σ (n+a) b x).flatMap (V σ n a)
  | 0, x => by simp [V]
  | b+1, x => by
    show (σ (n+(a+b)) x).flatMap (V σ n (a+b)) = ((σ (n+a+b) x).flatMap (V σ (n+a) b)).flatMap _
    rw [List.flatMap_assoc,Nat.add_assoc]
    congr 1
    funext y
    exact V_add n a b y

lemma V_one (n : ℕ) (x : S) : V σ n 1 x = σ n x := by
  show (σ n x).flatMap (fun y => [y]) = _
  exact List.flatMap_singleton' _

lemma V_down (n m : ℕ) (x : S) : V σ n (m+1) x = (V σ (n+1) m x).flatMap (σ n) := by
  rw [Nat.add_comm m 1,V_add]
  congr 1
  funext y
  exact V_one n y

/-- The conditions on the rules: symbols, lengths, letters, first symbols, neighbours; after each
block of Q steps every symbol of A gives every symbol of A. -/
structure Var (σ : ℕ → S → List S) (p h : S → ℕ) (G : ℕ → S → Prop) (R : ℕ → S → S → Prop)
    (hd : ℕ → S) (Q : ℕ) (A : Finset S) (l : ℕ) : Prop where
  Q0 : 0 < Q
  pos : ∀ x, 0 < p x
  mem : ∀ n x, G (n+1) x → ∀ y ∈ σ n x, G n y
  len : ∀ n x, G (n+1) x → (σ n x).length = p x
  letter : ∀ n x, G (n+1) x → ∀ y ∈ σ n x, p y = h x
  hG : ∀ n, G n (hd n)
  first : ∀ n, [hd n] <+: σ n (hd (n+1))
  chain : ∀ n x, G (n+1) x → (σ n x).IsChain (R n)
  joint : ∀ n x y, R (n+1) x y → ∀ u ∈ (σ n x).getLast?, ∀ v ∈ (σ n y).head?, R n u v
  alt : ∀ n x y, R (n+1) x y → h x ≠ h y
  GA : ∀ j x, G (Q*j) x ↔ x ∈ A
  two : 2 ≤ A.card
  all : ∀ j, ∀ x ∈ A, ∀ y ∈ A, y ∈ V σ (Q*j) Q x
  lenl : ∀ j, ∀ x ∈ A, (V σ (Q*j) Q x).length ≤ l

namespace Var

lemma V_mem (H : Var σ p h G R hd Q A l) (n : ℕ) : ∀ m x, G (n+m) x → ∀ y ∈ V σ n m x, G n y
  | 0, x, g, y, hy => by rw [List.mem_singleton.mp hy]; exact g
  | m+1, x, g, y, hy => by
    obtain ⟨t,a,b⟩ := List.mem_flatMap.mp hy
    exact V_mem H n m t (H.mem (n+m) x g t a) y b

lemma V_first (H : Var σ p h G R hd Q A l) (n : ℕ) : ∀ m, [hd n] <+: V σ n m (hd (n+m))
  | 0 => List.prefix_rfl
  | m+1 => by
    have a := flat_prefix (g := V σ n m) (H.first (n+m))
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at a
    exact (V_first H n m).trans a

lemma V_len (H : Var σ p h G R hd Q A l) (n : ℕ) : ∀ m x, G (n+m) x → 1 ≤ (V σ n m x).length
  | 0, _, _ => le_rfl
  | m+1, x, g => by
    have e := H.len (n+m) x g
    have := H.pos x
    obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos (l := σ (n+m) x) (by omega)
    have a := V_len H n m t (H.mem (n+m) x g t ht)
    obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos a
    exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨t,ht,hu⟩)

lemma flat_ge {g : S → List S} {B : ℕ} (q : List S) (e : ∀ x ∈ q, B ≤ (g x).length) :
    q.length*B ≤ (q.flatMap g).length := by
  rw [List.length_flatMap]; exact sum_ge e

lemma flat_chain {R' : S → S → Prop} {R : S → S → Prop} {g : S → List S} {q : List S}
    (c : q.IsChain R) (a : ∀ x ∈ q, g x ≠ [] ∧ (g x).IsChain R')
    (jo : ∀ x y, R x y → ∀ u ∈ (g x).getLast?, ∀ v ∈ (g y).head?, R' u v) :
    (q.flatMap g).IsChain R' := by
  rw [List.flatMap_def,List.isChain_flatten (by
    intro w
    obtain ⟨y,yq,hy⟩ := List.mem_map.mp w
    exact (a y yq).1 hy)]
  refine ⟨fun l hl => ?_,?_⟩
  · obtain ⟨y,yq,rfl⟩ := List.mem_map.mp hl; exact (a y yq).2
  · rw [List.isChain_map]
    exact c.imp fun a b r => jo a b r

lemma V_chain (H : Var σ p h G R hd Q A l) : ∀ m n x, G (n+m) x → (V σ n m x).IsChain (R n)
  | 0, _, _, _ => List.isChain_singleton _
  | m+1, n, x, g => by
    rw [V_down]
    have g' : G (n+1+m) x := by rwa [show n+1+m = n+(m+1) by omega]
    refine flat_chain (V_chain H m (n+1) x g') (fun y hy => ?_) (H.joint n)
    have gy := H.V_mem (n+1) m x g' y hy
    refine ⟨fun e => ?_,H.chain n y gy⟩
    have a := H.len n y gy
    have := H.pos y
    rw [e] at a
    simp at a
    omega

/-- The averages over the blocks above the row Qj. -/
lemma avg (H : Var σ p h G R hd Q A l) (j : ℕ) {c : ℕ → S → ℝ} {C : ℝ} (C0 : 0 ≤ C)
    (cs : ∀ m, ∀ x ∈ A, |c (m+1) x-((V σ (Q*(j+m)) Q x).map (c m)).sum| ≤
      C*(V σ (Q*(j+m)) Q x).length) :
    Avg A (fun m => V σ (Q*(j+m)) Q) (fun m x => (V σ (Q*j) (Q*m) x).length) c l C where
  two := H.two
  mem m x hx y hy := (H.GA (j+m) y).mp (H.V_mem _ Q x (by
    rw [← Nat.mul_succ]; exact (H.GA _ x).mpr hx) y hy)
  all m := H.all (j+m)
  len m := H.lenl (j+m)
  L0 _ _ := le_rfl
  Ls m x _ := by
    show (V σ (Q*j) (Q*(m+1)) x).length = _
    rw [Nat.mul_succ,V_add,List.length_flatMap,Nat.mul_add]
  cs := cs
  C0 := C0

lemma sum_avg (H : Var σ p h G R hd Q A l) (j : ℕ) (q : S → ℝ) :
    Avg A (fun m => V σ (Q*(j+m)) Q) (fun m x => (V σ (Q*j) (Q*m) x).length)
      (fun m x => ((V σ (Q*j) (Q*m) x).map q).sum) l 0 :=
  H.avg j le_rfl fun m x _ => by
    rw [Nat.mul_succ,V_add,sum_flat,Nat.mul_add,sub_self,abs_zero,zero_mul]

/-- The words that begin the row n. -/
def pw (σ : ℕ → S → List S) (hd : ℕ → S) (Q n N : ℕ) : List S :=
  V σ n (Q*(n+N)-n) (hd (Q*(n+N)))

lemma le_Q (H : Var σ p h G R hd Q A l) (n N : ℕ) : n ≤ Q*(n+N) :=
  (Nat.le_add_right n N).trans (Nat.le_mul_of_pos_left _ H.Q0)

lemma pw_big (H : Var σ p h G R hd Q A l) (n N : ℕ) : N < (pw σ hd Q n N).length := by
  have a : n ≤ Q*n := H.le_Q n 0
  have hA : hd (Q*(n+N)) ∈ A := (H.GA _ _).mp (H.hG _)
  have c : 2^N ≤ (V σ (Q*n) (Q*N) (hd (Q*(n+N)))).length := (H.sum_avg n fun _ => 0).big N _ hA
  have e : Q*(n+N)-n = (Q*n-n)+Q*N := by rw [Nat.mul_add]; omega
  unfold pw
  rw [e,V_add]
  have f : n+(Q*n-n) = Q*n := by omega
  have d := flat_ge (g := V σ n (Q*n-n)) (B := 1) (V σ (n+(Q*n-n)) (Q*N) (hd (Q*(n+N)))) fun y hy =>
    H.V_len _ _ _ (H.V_mem _ _ _ (by rw [f,← Nat.mul_add]; exact H.hG _) y hy)
  rw [Nat.mul_one] at d
  refine lt_of_lt_of_le ?_ d
  rw [f]
  exact Nat.lt_two_pow_self.trans_le c

lemma V_pfx (H : Var σ p h G R hd Q A l) (n a b : ℕ) :
    V σ n a (hd (n+a)) <+: V σ n (a+b) (hd (n+(a+b))) := by
  rw [V_add,← Nat.add_assoc]
  have := flat_prefix (g := V σ n a) (H.V_first (n+a) b)
  simpa using this

/-- The row n. -/
def xi (σ : ℕ → S → List S) (hd : ℕ → S) (Q n : ℕ) : ℕ → S :=
  haveI : Inhabited S := ⟨hd 0⟩
  chainSeq (pw σ hd Q n)

lemma pre (H : Var σ p h G R hd Q A l) (n m : ℕ) : Pre (V σ n m (hd (n+m))) (xi σ hd Q n) := by
  have a : ∀ N, pw σ hd Q n N <+: pw σ hd Q n (N+1) := fun N => by
    have a := H.le_Q n N
    have e : Q*(n+(N+1)) = Q*(n+N)+Q := by ring
    have := H.V_pfx n (Q*(n+N)-n) Q
    unfold pw
    rwa [show n+(Q*(n+N)-n) = Q*(n+N) by omega,show n+(Q*(n+N)-n+Q) = Q*(n+(N+1)) by omega,
      show Q*(n+N)-n+Q = Q*(n+(N+1))-n by omega] at this
  have b := @Kol.MA.pre_chainSeq S ⟨hd 0⟩ (c := pw σ hd Q n) a (H.pw_big n) m
  refine pre_of ?_ b
  have le : m ≤ Q*(n+m)-n := by
    have : 1*(n+m) ≤ Q*(n+m) := Nat.mul_le_mul_right _ H.Q0
    omega
  have c := H.V_pfx n m (Q*(n+m)-n-m)
  have := H.le_Q n m
  unfold pw
  rwa [show m+(Q*(n+m)-n-m) = Q*(n+m)-n by omega,
    show n+(Q*(n+m)-n) = Q*(n+m) by omega] at c

lemma big (H : Var σ p h G R hd Q A l) (n N : ℕ) : ∃ m, N < (V σ n m (hd (n+m))).length := by
  have := H.pw_big n N
  have a := H.le_Q n N
  unfold pw at this
  exact ⟨Q*(n+N)-n,by rwa [show n+(Q*(n+N)-n) = Q*(n+N) by omega]⟩

/-- The row n consists of the words below the symbols of the row n+m. -/
lemma cat (H : Var σ p h G R hd Q A l) (n m r t : ℕ)
    (ht : t < (V σ n m (xi σ hd Q (n+m) r)).length) : (V σ n m (xi σ hd Q (n+m) r))[t]? =
      some (xi σ hd Q n (Su (fun i => (V σ n m (xi σ hd Q (n+m) i)).length) r+t)) := by
  obtain ⟨M,hM⟩ := H.big (n+m) r
  refine block (V σ n m) (V σ (n+m) M (hd (n+m+M))) _ _ (H.pre (n+m) M).at (fun a ha => ?_) r hM t ht
  have := (H.pre n (m+M)).at
  rw [V_add,← Nat.add_assoc] at this
  exact this a ha

lemma xi_mem (H : Var σ p h G R hd Q A l) (n r : ℕ) : G n (xi σ hd Q n r) := by
  obtain ⟨m,hm⟩ := H.big n r
  rw [← H.pre n m r hm]
  exact H.V_mem n m _ (H.hG _) _ (List.getElem_mem hm)

lemma adj (H : Var σ p h G R hd Q A l) (n r : ℕ) : R n (xi σ hd Q n r) (xi σ hd Q n (r+1)) := by
  obtain ⟨m,hm⟩ := H.big n (r+1)
  have := List.isChain_iff_getElem.mp (H.V_chain m n _ (H.hG _)) r hm
  rwa [H.pre n m r (by omega),H.pre n m (r+1) hm] at this

/-- The letters of the row n. -/
def row (σ : ℕ → S → List S) (p : S → ℕ) (hd : ℕ → S) (Q n r : ℕ) : ℕ := p (xi σ hd Q n r)

/-- The row n+1 is the derivative of the row n. -/
theorem der (H : Var σ p h G R hd Q A l) (n : ℕ) : IsD (row σ p hd Q n) (row σ p hd Q (n+1)) := by
  have g := H.xi_mem (n+1)
  have key : ∀ r, ∀ t < row σ p hd Q (n+1) r,
      row σ p hd Q n (Su (row σ p hd Q (n+1)) r+t) = h (xi σ hd Q (n+1) r) := by
    intro r t ht
    have e : (fun i => (V σ n 1 (xi σ hd Q (n+1) i)).length) = row σ p hd Q (n+1) := by
      funext i; rw [V_one]; exact H.len _ _ (g i)
    have a := H.cat n 1 r t (by rw [V_one,H.len _ _ (g r)]; exact ht)
    rw [e,V_one] at a
    exact H.letter n _ (g r) _ (List.mem_of_getElem? a)
  intro r
  refine ⟨H.pos _,fun t ht => ?_,?_⟩
  · rw [key r t ht]; exact (key r 0 (H.pos _)).symm
  · have a : row σ p hd Q n (Su (row σ p hd Q (n+1)) r) = _ := key r 0 (H.pos _)
    have b : row σ p hd Q n (Su (row σ p hd Q (n+1)) (r+1)) = _ := key (r+1) 0 (H.pos _)
    rw [a,b]
    exact (H.alt n _ _ (H.adj (n+1) r)).symm

theorem smooth (H : Var σ p h G R hd Q A l) (two : ∀ x, p x = 1 ∨ p x = b) (n : ℕ) :
    MA.Smooth b (row σ p hd Q n) :=
  ⟨fun i => row σ p hd Q (n+i),rfl,fun _ _ => two _,fun i => H.der (n+i)⟩

/-- A window sequence that is tiled by the blocks above the row Qj. -/
lemma tiles (H : Var σ p h G R hd Q A l) (j : ℕ) {c : ℕ → S → ℝ} {D : ℝ} (g : ℕ → ℝ)
    (hg : ∀ m, ∀ x ∈ A, ∀ e, (∀ t < (V σ (Q*j) (Q*m) x).length, (V σ (Q*j) (Q*m) x)[t]? =
      some (xi σ hd Q (Q*j) (e+t))) →
      |∑ t ∈ range (V σ (Q*j) (Q*m) x).length, g (e+t)-c m x| ≤ D) (a m : ℕ) :
    Tl A (fun m x => (V σ (Q*j) (Q*m) x).length) c D
      (A.sup fun x => (V σ (Q*j) (Q*m) x).length) (fun t => g (a+t)) m := by
  have e0 : Q*j+Q*m = Q*(j+m) := (Nat.mul_add _ _ _).symm
  let u := xi σ hd Q (Q*j+Q*m)
  have um : ∀ r, u r ∈ A := fun r => by
    have := H.xi_mem (Q*j+Q*m) r
    rwa [e0,H.GA,← e0] at this
  let c' := Su fun r => (V σ (Q*j) (Q*m) (u r)).length
  have cs : ∀ r, c' (r+1) = c' r+(V σ (Q*j) (Q*m) (u r)).length := Su_succ _
  have cg : ∀ r, r ≤ c' r := MA.le_Su fun r => H.V_len _ _ _ (by rw [e0]; exact (H.GA _ _).mpr (um r))
  have ex : ∃ r, a ≤ c' r := ⟨a,cg a⟩
  classical
  have mono : ∀ s, a ≤ c' (Nat.find ex+s) := by
    intro s
    induction s with
    | zero => exact Nat.find_spec ex
    | succ s ih => rw [← Nat.add_assoc,cs]; omega
  refine ⟨fun s => c' (Nat.find ex+s)-a,?_,fun s => ⟨u (Nat.find ex+s),um _,?_,?_⟩⟩
  · show c' (Nat.find ex)-a ≤ _
    rcases Nat.eq_zero_or_pos (Nat.find ex) with w | w
    · rw [w,show c' 0 = 0 from rfl,Nat.zero_sub]; exact Nat.zero_le _
    · obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
      have k : ¬ a ≤ c' t := Nat.find_min ex (show t < Nat.find ex by omega)
      have q : c' (t+1) = c' t+(V σ (Q*j) (Q*m) (u t)).length := cs t
      have v : (V σ (Q*j) (Q*m) (u t)).length ≤ _ :=
        le_sup (f := fun x => (V σ (Q*j) (Q*m) x).length) (um t)
      rw [ht,Nat.succ_eq_add_one]
      have g : c' (t+1)-a ≤ (V σ (Q*j) (Q*m) (u t)).length := by
        rw [q]; generalize c' t = o at *; omega
      exact g.trans v
  · have := mono s
    show c' (Nat.find ex+s+1)-a = c' (Nat.find ex+s)-a+_
    rw [cs]; exact Nat.sub_add_comm this
  · have := mono s
    have k := hg m _ (um (Nat.find ex+s)) (c' (Nat.find ex+s)) fun t ht => H.cat (Q*j) (Q*m) _ t ht
    refine le_of_eq_of_le ?_ k
    congr 2
    refine sum_congr rfl fun t _ => ?_
    show g (a+(c' (Nat.find ex+s)-a+t)) = _
    rw [← Nat.add_assoc,Nat.add_sub_cancel' this]

/-- The frequency of the letter b in the row Qj. -/
theorem ufreq (H : Var σ p h G R hd Q A l) (j : ℕ) : ∃ f, MA.UFreq b (row σ p hd Q (Q*j)) f ∧
    (∀ g : ℝ, (∀ x ∈ A, ((V σ (Q*j) Q x).map (ib p b)).sum ≤ g*(V σ (Q*j) Q x).length) → f ≤ g) ∧
    ∀ g : ℝ, (∀ x ∈ A, g*(V σ (Q*j) Q x).length ≤ ((V σ (Q*j) Q x).map (ib p b)).sum) → g ≤ f := by
  have h' := H.sum_avg j (ib p b)
  obtain ⟨f,F⟩ := h'.lim
  refine ⟨f,fun ε he => ?_,fun g u => h'.le_of F 1 fun x hx => ?_,
    fun g u => h'.ge_of F 1 fun x hx => ?_⟩
  · obtain ⟨N,hN⟩ := h'.window F (fun m => A.sup fun x => (V σ (Q*j) (Q*m) x).length) 0 he
    refine ⟨N,fun n hn a => ?_⟩
    have := hN (fun t => ib p b (xi σ hd Q (Q*j) (a+t))) (fun _ => ib_01 _) (fun m => by
      refine H.tiles j (fun t => ib p b (xi σ hd Q (Q*j) t)) (fun m x _ e q => ?_) a m
      rw [list_sum_range _ (ib p b) (fun t => xi σ hd Q (Q*j) (e+t)) q,sub_self,abs_zero]) n hn
    have e : ∑ t ∈ range n, ib p b (xi σ hd Q (Q*j) (a+t)) =
        (((range n).filter fun t => row σ p hd Q (Q*j) (a+t) = b).card : ℝ) := by
      rw [card_filter,Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold ib row; split <;> simp
    rwa [e] at this
  · rw [Nat.mul_one]; exact u x hx
  · rw [Nat.mul_one]; exact u x hx

/-! Words. -/

/-- The number of places of the word w in the list q. -/
def cn (w q : List ℕ) : ℕ :=
  ((range q.length).filter fun j => j+w.length ≤ q.length ∧ ∀ i < w.length, q[j+i]? = w[i]?).card

lemma near {L W : ℕ} {P P' : ℕ → Prop} [DecidablePred P] [DecidablePred P'] (a : ∀ j, P' j → P j)
    (c : ∀ j < L, P j → j+W ≤ L → P' j) :
    ((range L).filter P').card ≤ ((range L).filter P).card ∧
      ((range L).filter P).card ≤ ((range L).filter P').card+W := by
  refine ⟨card_le_card fun j hj => ?_,?_⟩
  · rw [mem_filter] at hj ⊢; exact ⟨hj.1,a j hj.2⟩
  · have : (range L).filter P ⊆ (range L).filter P' ∪ Ico (L-W) L := fun j hj => by
      rw [mem_filter,mem_range] at hj
      rw [mem_union,mem_filter,mem_range,mem_Ico]
      by_cases q : j+W ≤ L
      · exact Or.inl ⟨hj.1,c j hj.1 hj.2 q⟩
      · exact Or.inr ⟨by omega,hj.1⟩
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    rw [Nat.card_Ico]; omega

lemma cn_append (w q r : List ℕ) : cn w q+cn w r ≤ cn w (q++r) ∧
    cn w (q++r) ≤ cn w q+cn w r+w.length := by
  have e : cn w (q++r) = ((range q.length).filter fun j => j+w.length ≤ (q++r).length ∧
      ∀ i < w.length, (q++r)[j+i]? = w[i]?).card+cn w r := by
    unfold cn
    rw [List.length_append,card_filter,sum_range_add,← card_filter,card_filter _ (range r.length)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    congr 1
    rw [Nat.add_assoc,Nat.add_le_add_iff_left]
    refine propext (and_congr_right fun _ => forall₂_congr fun i _ => ?_)
    rw [List.getElem?_append_right (by omega),show q.length+j+i-q.length = j+i by omega]
  have a := near (L := q.length) (W := w.length)
    (P := fun j => j+w.length ≤ (q++r).length ∧ ∀ i < w.length, (q++r)[j+i]? = w[i]?)
    (P' := fun j => j+w.length ≤ q.length ∧ ∀ i < w.length, q[j+i]? = w[i]?)
    (fun j hj => ⟨by rw [List.length_append]; omega,fun i hi => by
      rw [List.getElem?_append_left (by omega)]; exact hj.2 i hi⟩)
    (fun j _ hj q => ⟨q,fun i hi => by
      rw [← hj.2 i hi,List.getElem?_append_left (by omega)]⟩)
  rw [e]
  unfold cn at *
  omega

lemma cn_flat {α : Type*} (w : List ℕ) (g : α → List ℕ) (q : List α) :
    (q.map fun x => cn w (g x)).sum ≤ cn w (q.flatMap g) ∧
      cn w (q.flatMap g) ≤ (q.map fun x => cn w (g x)).sum+w.length*q.length := by
  induction q with
  | nil => simp [cn]
  | cons x q ih =>
    have := cn_append w (g x) (q.flatMap g)
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_cons,Nat.mul_succ]
    omega

/-- The word w stands at the place j of the sequence s. -/
def At (w : List ℕ) (s : ℕ → ℕ) (j : ℕ) : Prop := ∀ i < w.length, w[i]? = some (s (j+i))

open Classical in
/-- Every word has a uniform frequency in the row Qj. -/
theorem word (H : Var σ p h G R hd Q A l) (j : ℕ) (w : List ℕ) : ∃ f : ℝ, ∀ ε > 0, ∃ N : ℕ,
    ∀ n ≥ N, ∀ a, |(((range n).filter fun t => At w (row σ p hd Q (Q*j)) (a+t)).card : ℝ)-f*n| ≤
      ε*n := by
  have h' := H.avg j (c := fun m x => (cn w ((V σ (Q*j) (Q*m) x).map p) : ℝ)) (C := w.length)
    (Nat.cast_nonneg _) fun m x _ => by
      rw [Nat.mul_succ,V_add,List.map_flatMap,Nat.mul_add]
      obtain ⟨a,b⟩ := cn_flat w (fun x => (V σ (Q*j) (Q*m) x).map p) (V σ (Q*j+Q*m) Q x)
      have e : ((V σ (Q*j+Q*m) Q x).map fun x => (cn w ((V σ (Q*j) (Q*m) x).map p) : ℝ)).sum =
          (((V σ (Q*j+Q*m) Q x).map fun x => cn w ((V σ (Q*j) (Q*m) x).map p)).sum : ℕ) := by
        rw [Nat.cast_list_sum,List.map_map]; rfl
      rw [e]
      generalize ((V σ (Q*j+Q*m) Q x).map fun x => cn w ((V σ (Q*j) (Q*m) x).map p)).sum = s at a b
      have a' : (s:ℝ) ≤ _ := Nat.cast_le.mpr a
      have b' := (Nat.cast_le (α := ℝ)).mpr b
      push_cast at b'
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w.length)
        (Nat.cast_nonneg (α := ℝ) (V σ (Q*j+Q*m) Q x).length)]
  obtain ⟨f,F⟩ := h'.lim
  refine ⟨f,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h'.window F (fun m => A.sup fun x => (V σ (Q*j) (Q*m) x).length) w.length he
  refine ⟨N,fun n hn a => ?_⟩
  let g : ℕ → ℝ := fun t => if At w (row σ p hd Q (Q*j)) t then 1 else 0
  have := hN (fun t => g (a+t)) (fun t => by dsimp only [g]; split <;> norm_num) (fun m => by
    refine H.tiles j g (fun m x _ e q => ?_) a m
    have s : ∑ t ∈ range (V σ (Q*j) (Q*m) x).length, g (e+t) =
        (((range (V σ (Q*j) (Q*m) x).length).filter
          fun t => At w (row σ p hd Q (Q*j)) (e+t)).card : ℝ) := by
      rw [card_filter,Nat.cast_sum]
      refine sum_congr rfl fun t _ => ?_
      dsimp only [g]; split <;> simp
    have q' : ∀ t < (V σ (Q*j) (Q*m) x).length, ((V σ (Q*j) (Q*m) x).map p)[t]? =
        some (row σ p hd Q (Q*j) (e+t)) := fun t ht => by
      rw [List.getElem?_map,q t ht]; rfl
    have z := near (L := (V σ (Q*j) (Q*m) x).length) (W := w.length)
      (P := fun t => At w (row σ p hd Q (Q*j)) (e+t))
      (P' := fun t => t+w.length ≤ (V σ (Q*j) (Q*m) x).length ∧
        ∀ i < w.length, ((V σ (Q*j) (Q*m) x).map p)[t+i]? = w[i]?)
      (fun t ht i hi => by rw [← ht.2 i hi,q' _ (by omega),Nat.add_assoc])
      (fun t _ ht k => ⟨k,fun i hi => by rw [ht i hi,q' _ (by omega),Nat.add_assoc]⟩)
    have c : cn w ((V σ (Q*j) (Q*m) x).map p) = ((range (V σ (Q*j) (Q*m) x).length).filter
        fun t => t+w.length ≤ (V σ (Q*j) (Q*m) x).length ∧
        ∀ i < w.length, ((V σ (Q*j) (Q*m) x).map p)[t+i]? = w[i]?).card := by
      unfold cn
      rw [List.length_map]
    rw [s,c]
    have z1 := (Nat.cast_le (α := ℝ)).mpr z.1
    have z2 := (Nat.cast_le (α := ℝ)).mpr z.2
    push_cast at z2
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) w.length]) n hn
  have e : ∑ t ∈ range n, g (a+t) =
      (((range n).filter fun t => At w (row σ p hd Q (Q*j)) (a+t)).card : ℝ) := by
    rw [card_filter,Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [g]; split <;> simp
  rwa [e] at this

/-- Every word of the row Qj comes back within bounded distance. -/
theorem recur (H : Var σ p h G R hd Q A l) (j a n : ℕ) : ∃ K, ∀ c, ∃ d, c ≤ d ∧ d+n ≤ c+K ∧
    ∀ t < n, row σ p hd Q (Q*j) (d+t) = row σ p hd Q (Q*j) (a+t) := by
  obtain ⟨M,hM⟩ := H.sum_avg j (fun _ => 0) |> fun h' =>
    (⟨a+n,Nat.lt_two_pow_self.trans_le (h'.big (a+n) _ ((H.GA _ _).mp (H.hG (Q*(j+(a+n))))))⟩ :
      ∃ m, a+n < (V σ (Q*j) (Q*m) (hd (Q*(j+m)))).length)
  have e1 : Q*j+Q*(M+1) = Q*(j+(M+1)) := (Nat.mul_add _ _ _).symm
  let L := A.sup fun x => (V σ (Q*j) (Q*(M+1)) x).length
  refine ⟨L+L,fun c => ?_⟩
  obtain ⟨e,h0,he⟩ := H.tiles j (c := fun _ _ => 0) (D := 0) (fun _ => 0) (fun m x _ e _ => by simp)
    c (M+1)
  have um : ∀ r, xi σ hd Q (Q*j+Q*(M+1)) r ∈ A := fun r => by
    have := H.xi_mem (Q*j+Q*(M+1)) r
    rwa [e1,H.GA,← e1] at this
  let c' := Su fun r => (V σ (Q*j) (Q*(M+1)) (xi σ hd Q (Q*j+Q*(M+1)) r)).length
  have cs : ∀ r, c' (r+1) = c' r+_ := Su_succ _
  have cg : ∀ r, r ≤ c' r := MA.le_Su fun r => H.V_len _ _ _ (H.xi_mem _ r)
  have ex : ∃ r, c ≤ c' r := ⟨c,cg c⟩
  classical
  let r := Nat.find ex
  have rs : c ≤ c' r := Nat.find_spec ex
  have rl : c' r ≤ c+L := by
    rcases Nat.eq_zero_or_pos r with w | w
    · rw [w,show c' 0 = 0 from rfl]; exact Nat.zero_le _
    · obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
      have k : ¬ c ≤ c' t := Nat.find_min ex (show t < Nat.find ex by omega)
      have v : _ ≤ L := le_sup (f := fun x => (V σ (Q*j) (Q*(M+1)) x).length) (um t)
      rw [ht,Nat.succ_eq_add_one,cs]
      omega
  have in1 := H.all (j+M) _ (um r) (hd (Q*(j+M))) ((H.GA _ _).mp (H.hG _))
  obtain ⟨u,v,huv⟩ := List.append_of_mem in1
  have a3 : V σ (Q*j) (Q*(M+1)) (xi σ hd Q (Q*j+Q*(M+1)) r) = u.flatMap (V σ (Q*j) (Q*M))++
      (V σ (Q*j) (Q*M) (hd (Q*(j+M)))++v.flatMap (V σ (Q*j) (Q*M))) := by
    generalize xi σ hd Q (Q*j+Q*(M+1)) r = y at huv
    rw [Nat.mul_succ,V_add,← Nat.mul_add,huv,List.flatMap_append,List.flatMap_cons]
  have al : _ ≤ L := le_sup (f := fun x => (V σ (Q*j) (Q*(M+1)) x).length) (um r)
  have a4 := congrArg List.length a3
  rw [List.length_append,List.length_append] at a4
  refine ⟨c' r+((u.flatMap (V σ (Q*j) (Q*M))).length+a),by omega,by omega,fun t ht => ?_⟩
  have b1 := H.cat (Q*j) (Q*(M+1)) r ((u.flatMap (V σ (Q*j) (Q*M))).length+(a+t)) (by omega)
  have b2 := (H.pre (Q*j) (Q*M)).at (a+t) (by rw [← Nat.mul_add]; omega)
  rw [a3,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)] at b1
  rw [← Nat.mul_add,b1] at b2
  have b3 := Option.some.inj b2
  unfold row
  rw [← b3]
  rw [Nat.add_assoc,Nat.add_assoc]

#print axioms smooth
#print axioms ufreq
#print axioms word
#print axioms recur
end Var
end Kol.Cy
