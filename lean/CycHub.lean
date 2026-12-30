import CycTab
import CycProgB

/-! different-means: positivity of a large table through one symbol of each phase. Soundness. -/
namespace Kol.Cy.Dat
open Finset

variable {n : ℕ} [NeZero n] {d : Dat} {ml : List (ℕ × ℕ)}

omit [NeZero n] in
lemma itn_eq {γ : Type v} (f : ℕ → ℕ) (m : ℕ) : ∀ s (k : ℕ → γ), itn f m s k = k (f^[m] s) := by
  induction m with
  | zero => intro s k; rfl
  | succ m ih => intro s k; unfold itn; rw [fN_eq,ih]; rfl

omit [NeZero n] in
lemma fwd_bit {s y : ℕ} (l : List (ℕ × ℕ)) (h : (fwd l s).testBit y = true) :
    ∃ a ∈ l, s.testBit a.1 = true ∧ a.2.testBit y = true := by
  induction l with
  | nil => simp [fwd] at h
  | cons a l ih =>
    unfold fwd at h
    cases e : Nat.testBit s a.1 with
    | false =>
      rw [e,Bool.cond_false] at h
      obtain ⟨c,m,r⟩ := ih h; exact ⟨c,List.mem_cons_of_mem _ m,r⟩
    | true =>
      rw [e,Bool.cond_true] at h
      change (a.2 ||| fwd l s).testBit y = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨a,List.mem_cons_self,e,h⟩
      · obtain ⟨c,m,r⟩ := ih h; exact ⟨c,List.mem_cons_of_mem _ m,r⟩

omit [NeZero n] in
lemma bwd_bit {s y : ℕ} (l : List (ℕ × ℕ)) (h : (bwd l s).testBit y = true) :
    ∃ a ∈ l, a.1 = y ∧ ∃ v, a.2.testBit v = true ∧ s.testBit v = true := by
  induction l with
  | nil => simp [bwd] at h
  | cons a l ih =>
    unfold bwd at h
    cases e : Nat.beq (Nat.land a.2 s) 0 with
    | true =>
      rw [e,Bool.cond_true] at h
      obtain ⟨c,m,r⟩ := ih h; exact ⟨c,List.mem_cons_of_mem _ m,r⟩
    | false =>
      rw [e,Bool.cond_false] at h
      change (2^a.1 ||| bwd l s).testBit y = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.testBit_two_pow] at h
        have ne : a.2 &&& s ≠ 0 := Nat.ne_of_beq_eq_false e
        obtain ⟨v,hv⟩ := Nat.exists_testBit_of_ne_zero ne
        rw [Nat.testBit_and,Bool.and_eq_true] at hv
        exact ⟨a,List.mem_cons_self,of_decide_eq_true h,v,hv⟩
      · obtain ⟨c,m,r⟩ := ih h; exact ⟨c,List.mem_cons_of_mem _ m,r⟩

section
variable (lU : ∀ x : Fin n, ∀ y ∈ (d.D.get x.val).1, y < n) (hm : ckM n d ml = true)
include lU hm

omit [NeZero n] lU in
lemma ckM_mem : ∀ a ∈ ml, a.1 < n ∧ a.2 = (d.D.get a.1).1.foldl (fun s i => Nat.lor s (Nat.pow 2 i)) 0 := by
  induction ml with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons c l ih =>
    unfold ckM at hm
    rw [Bool.cond_false_right,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hm
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hm.1.1,Nat.eq_of_beq_eq_true hm.1.2⟩
    · exact ih hm.2 a ha

omit [NeZero n] lU hm in
lemma fold_bit {v : ℕ} (l : List ℕ) : ∀ s : ℕ,
    (l.foldl (fun s i => Nat.lor s (Nat.pow 2 i)) s).testBit v = true → s.testBit v = true ∨ v ∈ l := by
  induction l with
  | nil => intro s h; exact Or.inl h
  | cons i l ih =>
    intro s h
    rcases ih _ h with h | h
    · change (s ||| 2^i).testBit v = true at h
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow] at h
      rcases h with h | h
      · exact Or.inl h
      · rw [of_decide_eq_true h]; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

lemma mask {a : ℕ × ℕ} (ha : a ∈ ml) {v : ℕ} (h : a.2.testBit v = true) :
    ∃ x y : Fin n, x.val = a.1 ∧ y.val = v ∧ y ∈ d.U x := by
  obtain ⟨l,e⟩ := ckM_mem hm a ha
  rw [e] at h
  rcases fold_bit _ _ h with h | h
  · exact absurd h (by simp)
  · have b := lU ⟨a.1,l⟩ v h
    exact ⟨⟨a.1,l⟩,Fin.ofNat n v,rfl,Nat.mod_eq_of_lt b,List.mem_map.mpr ⟨v,h,rfl⟩⟩

lemma fwd_sound (u : ℕ) (z : Fin n) (m : ℕ) : ∀ v, ((fwd ml)^[m] (2^z.val)).testBit v = true →
    ∃ y : Fin n, y.val = v ∧ y ∈ W (d.sg u) m z := by
  induction m with
  | zero =>
    intro v h
    rw [Function.iterate_zero_apply,Nat.testBit_two_pow] at h
    exact ⟨z,of_decide_eq_true h,by rw [W_zero]; exact List.mem_singleton_self _⟩
  | succ m ih =>
    intro v h
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨a,ha,h1,h2⟩ := fwd_bit _ h
    obtain ⟨x,y,e1,e2,hy⟩ := mask lU hm ha h2
    obtain ⟨x',e,hx⟩ := ih _ h1
    obtain rfl : x' = x := Fin.ext (e.trans e1.symm)
    refine ⟨y,e2,?_⟩
    rw [W_add,List.mem_flatMap]
    exact ⟨x',hx,by rw [W_one]; exact List.mem_append_left _ hy⟩

lemma bwd_sound (u : ℕ) (z : Fin n) (m : ℕ) : ∀ v, ((bwd ml)^[m] (2^z.val)).testBit v = true →
    ∃ y : Fin n, y.val = v ∧ z ∈ W (d.sg u) m y := by
  induction m with
  | zero =>
    intro v h
    rw [Function.iterate_zero_apply,Nat.testBit_two_pow] at h
    exact ⟨z,of_decide_eq_true h,by rw [W_zero]; exact List.mem_singleton_self _⟩
  | succ m ih =>
    intro v h
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨a,ha,h1,w,h2,h3⟩ := bwd_bit _ h
    obtain ⟨x,y,e1,e2,hy⟩ := mask lU hm ha h2
    obtain ⟨y',e,hx⟩ := ih _ h3
    obtain rfl : y' = y := Fin.ext (e.trans e2.symm)
    refine ⟨x,e1.trans h1,?_⟩
    rw [W_succ,List.mem_flatMap]
    exact ⟨y',List.mem_append_left _ hy,hx⟩

theorem hub_sound {a b : ℕ} (r : ∀ i < d.c, hub n d ml a b i = true)
    (hp : ∀ x : Fin n, d.ph.get x.val < d.c) (u : ℕ) (x y : Fin n)
    (e : d.ph.get x.val = d.ph.get y.val) : y ∈ W (d.sg u) (a+b) x := by
  have q := r _ (hp x)
  unfold hub at q
  rw [itn_eq,itn_eq] at q
  have h1 := of_allN q x.val x.isLt
  have h2 := of_allN q y.val y.isLt
  rw [Nat.beq_eq.mpr rfl,Bool.cond_true] at h1
  rw [Nat.beq_eq.mpr e.symm,Bool.cond_true] at h2
  rw [Bool.and_eq_true] at h1 h2
  obtain ⟨x',e1,m1⟩ := bwd_sound lU hm u _ a _ h1.1
  obtain ⟨y',e2,m2⟩ := fwd_sound lU hm u _ b _ h2.2
  obtain rfl := Fin.ext e1
  obtain rfl := Fin.ext e2
  rw [W_add,List.mem_flatMap]
  exact ⟨_,m1,m2⟩
end

/-! The conditions with numbers in place of symbols. -/

omit [NeZero n] in
lemma memb_mem {x : ℕ} (l : List ℕ) (h : memb x l = true) : x ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [memb])
  | cons y l ih =>
    unfold memb at h
    cases e : Nat.beq x y with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact List.mem_cons_self
    | false => rw [e] at h; exact List.mem_cons_of_mem _ (ih h)

omit [NeZero n] in
lemma allL_mem {p : ℕ → Bool} (l : List ℕ) (h : allL p l = true) : ∀ y ∈ l, p y = true := by
  induction l with
  | nil => intro y hy; exact absurd hy List.not_mem_nil
  | cons z l ih =>
    unfold allL at h
    cases e : p z with
    | false => rw [e] at h; exact absurd h (by simp)
    | true =>
      rw [e] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact e
      · exact ih h y hy

omit [NeZero n] in
lemma lst_eq (l : List ℕ) : ∀ v, (v::l).getLast? = some (lst v l) := by
  induction l with
  | nil => intro v; rfl
  | cons w l ih => intro v; rw [List.getLast?_cons_cons,ih]; rfl

lemma val_of {y : ℕ} (h : y < n) : (Fin.ofNat n y).val = y := Nat.mod_eq_of_lt h

lemma R_of {v w : ℕ} (hv : v < n) (hw : w < n) (h : memb w (d.adj.get v) = true) :
    d.R (Fin.ofNat n v) (Fin.ofNat n w) := by
  unfold R
  rw [val_of hv,val_of hw]
  exact memb_mem _ h

lemma chn_chain (l : List ℕ) : ∀ v, (∀ y ∈ v::l, y < n) → chn d.adj v l = true →
    (wd n (v::l)).IsChain d.R := by
  induction l with
  | nil => intro v _ _; exact List.isChain_singleton _
  | cons w l ih =>
    intro v b h
    unfold chn at h
    rw [Bool.cond_false_right,Bool.and_eq_true] at h
    exact List.isChain_cons_cons.mpr ⟨R_of (b v List.mem_cons_self)
      (b w (List.mem_cons_of_mem _ List.mem_cons_self)) h.1,
      ih w (fun y hy => b y (List.mem_cons_of_mem _ hy)) h.2⟩

omit [NeZero n] in
lemma lst_mem (l : List ℕ) (v : ℕ) : lst v l ∈ v::l :=
  List.mem_of_getLast? (lst_eq l v)

lemma last_wd (v : ℕ) (l : List ℕ) :
    (wd n (v::l)).getLast? = some (Fin.ofNat n (lst v l)) := by
  unfold wd
  rw [List.getLast?_map,lst_eq]
  rfl

omit [NeZero n] in
lemma ckA_iff (h : ckA n d = true) (x : Fin n) :
    (if d.big x.val then (d.D.get x.val).1.length = d.a ∧
      (d.D.get x.val).2.length = d.t else (d.D.get x.val).1.length = 1) ∧
    ∀ y ∈ (d.D.get x.val).1++(d.D.get x.val).2, y < n ∧ d.big y = d.hb.get x.val ∧
      d.ph.get y = (d.ph.get x.val+1)%d.c := by
  have a := of_allN h x.val x.isLt
  have e : d.big x.val = !(d.D.get x.val).2.isEmpty := rfl
  rw [e]
  generalize d.D.get x.val = A at a ⊢
  obtain ⟨U,T⟩ := A
  simp only [fN_eq,Bool.cond_false_right,Bool.and_eq_true] at a
  obtain ⟨a1,a2,a3⟩ := a
  constructor
  · cases T with
    | nil => exact Nat.eq_of_beq_eq_true a1
    | cons t T =>
      change (Nat.beq U.length d.a && Nat.beq (t::T).length d.t) = true at a1
      rw [Bool.and_eq_true] at a1
      exact ⟨Nat.eq_of_beq_eq_true a1.1,Nat.eq_of_beq_eq_true a1.2⟩
  · intro y hy
    have k : kid n d (d.hb.get x.val) (Nat.mod (Nat.succ (d.ph.get x.val)) d.c) y = true := by
      rcases List.mem_append.mp hy with hy | hy
      · exact allL_mem _ a2 y hy
      · exact allL_mem _ a3 y hy
    unfold kid at k
    rw [Bool.and_eq_true,Bool.and_eq_true (_ == _),Nat.blt_eq,beq_iff_eq] at k
    exact ⟨k.1,k.2.1,Nat.eq_of_beq_eq_true k.2.2⟩

section
variable (h : ckA n d = true)
include h

omit [NeZero n] in
lemma len_of (x : Fin n) : if d.big x.val then (d.D.get x.val).1.length = d.a ∧
    (d.D.get x.val).2.length = d.t else (d.D.get x.val).1.length = 1 := (ckA_iff h x).1

lemma mem_UT {x y : Fin n} (hy : y ∈ d.U x++d.T x) : d.big y.val = d.hb.get x.val ∧
    d.ph.get y.val = (d.ph.get x.val+1)%d.c := by
  unfold U T wd at hy
  rw [← List.map_append,List.mem_map] at hy
  obtain ⟨i,hi,rfl⟩ := hy
  obtain ⟨a,b⟩ := (ckA_iff h x).2 i hi
  rwa [val_of a]

lemma ckB_iff (g : ckB n d = true) (x : Fin n) :
    (d.big x.val = true → (d.T x).getLast? = (d.U x).getLast?) ∧ (d.U x++d.T x).IsChain d.R ∧
    ∀ v ∈ (d.T x).getLast?, ∀ w ∈ (d.T x).head?, d.R v w := by
  have a := of_allN g x.val x.isLt
  have b := fun y hy => ((ckA_iff h x).2 y hy).1
  have e : d.big x.val = !(d.D.get x.val).2.isEmpty := rfl
  rw [e]
  unfold U T
  generalize d.D.get x.val = A at a b ⊢
  obtain ⟨U,T⟩ := A
  match U,T,a,b with
  | v::U,[],a,b =>
    refine ⟨fun q => absurd q (by simp),?_,fun q hq => absurd hq (by simp [wd])⟩
    show (wd n (v::U)++[]).IsChain d.R
    rw [List.append_nil]
    exact chn_chain U v (fun y hy => b y (List.mem_append_left _ hy)) a
  | v::U,w::T,a,b =>
    change (chn d.adj v U && (memb w (d.adj.get (lst v U)) && (chn d.adj w T &&
      (Nat.beq (lst w T) (lst v U) && memb w (d.adj.get (lst w T)))))) = true at a
    simp only [Bool.and_eq_true] at a
    obtain ⟨a1,a2,a3,a4,a5⟩ := a
    have bU := fun y (hy : y ∈ v::U) => b y (List.mem_append_left _ hy)
    have bT := fun y (hy : y ∈ w::T) => b y (List.mem_append_right _ hy)
    have a4 : lst w T = lst v U := Nat.eq_of_beq_eq_true a4
    refine ⟨fun _ => ?_,?_,?_⟩
    · show (wd n (w::T)).getLast? = (wd n (v::U)).getLast?
      rw [last_wd,last_wd,a4]
    · refine List.isChain_append.mpr ⟨chn_chain U v bU a1,chn_chain T w bT a3,?_⟩
      intro p hp q hq
      change p ∈ (wd n (v::U)).getLast? at hp
      rw [last_wd] at hp
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj hq
      exact R_of (bU _ (lst_mem U v)) (bT w List.mem_cons_self) a2
    · intro p hp q hq
      change p ∈ (wd n (w::T)).getLast? at hp
      rw [last_wd] at hp
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj hq
      exact R_of (bT _ (lst_mem T w)) (bT w List.mem_cons_self) a5

lemma ckC_iff (g : ckC n d = true) (x y : Fin n) (hy : y ∈ wd n (d.adj.get x.val)) :
    (∀ v ∈ (d.U x).getLast?, ∀ w ∈ (d.U y).head?, d.R v w) ∧ d.hb.get x.val ≠ d.hb.get y.val := by
  have a := of_allN g x.val x.isLt
  have b := fun z hz => ((ckA_iff h x).2 z (List.mem_append_left _ hz)).1
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  unfold U
  generalize d.D.get x.val = A at a b ⊢
  obtain ⟨U,T⟩ := A
  match U,a,b with
  | v::U,a,b =>
    have k := allL_mem _ a i hi
    rw [Bool.and_eq_true,Bool.and_eq_true (_ != _),Nat.blt_eq] at k
    obtain ⟨k1,k2,k3⟩ := k
    have c := fun z hz => ((ckA_iff h (Fin.ofNat n i)).2 z (List.mem_append_left _ hz)).1
    rw [val_of k1] at c ⊢
    refine ⟨?_,by simpa using k2⟩
    generalize d.D.get i = A at k3 c ⊢
    obtain ⟨U',T'⟩ := A
    match U',k3,c with
    | w::U',k3,c =>
      intro p hp q hq
      change p ∈ (wd n (v::U)).getLast? at hp
      rw [last_wd] at hp
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj hq
      exact R_of (b _ (lst_mem U v)) (c w List.mem_cons_self) k3
end

/-! Both tables in one run. -/

section
omit [NeZero n]

lemma qsum_lin (C : ℕ) (q : Cl) (a b : List (ℕ × ℕ) × List (ℕ × ℕ) → ℕ) (e : List (ℕ × ℕ)) :
    qsum (q.map fun L => a L+C*b L) e = qsum (q.map a) e+C*qsum (q.map b) e := by
  induction e with
  | nil => rfl
  | cons x e ih =>
    show x.2*Tr.get _ x.1+qsum _ e = (x.2*Tr.get _ x.1+qsum _ e)+C*(x.2*Tr.get _ x.1+qsum _ e)
    rw [ih,Tr.get_map,Tr.get_map,Tr.get_map]
    ring

lemma qpk_run (C u : ℕ) (q : Cl) (m : ℕ) : ∃ a b, (qst u q)^[m] (qone q) = q.map a ∧
    (qst u q)^[m] (qbs q) = q.map b ∧ (qst u q)^[m] (qpk C q) = q.map fun L => a L+C*b L := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1,fun L => bif L.2.isEmpty then 0 else 1,rfl,rfl,?_⟩
    rw [Function.iterate_zero_apply]
    unfold qpk
    congr 1
    funext L
    have e : ∀ t : Bool, (bif t then 1 else Nat.add 1 C) = 1+C*(bif t then 0 else 1) := by
      intro t
      cases t
      · show 1+C = 1+C*1; rw [Nat.mul_one]
      · rfl
    exact e _
  | succ m ih =>
    obtain ⟨a,b,h1,h2,h3⟩ := ih
    refine ⟨fun L => qsum (q.map a) L.1+u*qsum (q.map a) L.2,
      fun L => qsum (q.map b) L.1+u*qsum (q.map b) L.2,?_,?_,?_⟩
    · rw [Function.iterate_succ_apply',h1]; rfl
    · rw [Function.iterate_succ_apply',h2]; rfl
    · rw [Function.iterate_succ_apply',h3]
      unfold qst
      congr 1
      funext L
      show qsum _ L.1+u*qsum _ L.2 = _
      rw [qsum_lin,qsum_lin]
      ring

lemma allN_of {p : ℕ → Bool} {m : ℕ} (h : ∀ i < m, p i = true) : allN p m = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold allN
    rw [h m (Nat.lt_succ_self m)]
    exact ih fun i hi => h i (hi.trans (Nat.lt_succ_self m))

theorem sepr_iff {m f B P i j : ℕ} {q : Cl} {ph : Tr ℕ} {V V' : List ℕ}
    (s : small m f B P q = true) (h : sepr m f B P i j q ph V V' = true) :
    lo m f B ph i V V' ((qst B q)^[P] (qone q)) ((qst B q)^[P] (qbs q)) = true ∧
    up m f B ph j V V' ((qst B q)^[P] (qone q)) ((qst B q)^[P] (qbs q)) = true := by
  unfold small at s
  rw [qgo_eq,Bool.and_eq_true,qgo_eq,fN_eq] at s
  have s2 := of_allN s.2
  unfold sepr at h
  rw [fN_eq,qgo_eq,fM_eq,fM_eq,Bool.and_eq_true] at h
  obtain ⟨a,b,h1,h2,h3⟩ := qpk_run (Nat.pow B f) B q P
  rw [h3] at h
  rw [h1] at s2
  rw [h1,h2]
  have g : ∀ c < m, ((q.map fun L => a L+Nat.pow B f*b L).map fun x => Nat.mod x (Nat.pow B f)).get c =
      (q.map a).get c ∧ ((q.map fun L => a L+Nat.pow B f*b L).map
        fun x => Nat.div x (Nat.pow B f)).get c = (q.map b).get c := by
    intro c hc
    have l := Nat.blt_eq.mp (s2 c hc)
    rw [Tr.get_map] at l
    simp only [Tr.get_map]
    constructor
    · show (a (q.get c)+Nat.pow B f*b (q.get c))%Nat.pow B f = _
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
    · show (a (q.get c)+Nat.pow B f*b (q.get c))/Nat.pow B f = _
      rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt l),Nat.div_eq_of_lt l,Nat.zero_add]
  constructor
  · refine allN_of fun c hc => ?_
    have := of_allN h.1 c hc
    rwa [(g c hc).1,(g c hc).2] at this
  · refine allN_of fun c hc => ?_
    have := of_allN h.2 c hc
    rwa [(g c hc).1,(g c hc).2] at this
end

/-! Columns. -/

/-- The first symbol of the image. -/
def fst (n : ℕ) [NeZero n] (d : Dat) (x : Fin n) : Fin n := Fin.ofNat n (d.hd x.val)

section
variable (h : ckA n d = true) (g : ckB n d = true)
include h g

omit [NeZero n] in
lemma U_cons (x : Fin n) : ∃ l, (d.D.get x.val).1 = d.hd x.val::l ∧ d.hd x.val < n := by
  have a := of_allN g x.val x.isLt
  have b := fun y hy => ((ckA_iff h x).2 y (List.mem_append_left _ hy)).1
  unfold hd
  generalize d.D.get x.val = A at a b ⊢
  obtain ⟨U,T⟩ := A
  match U,a,b with
  | v::U,_,b => exact ⟨U,rfl,b v List.mem_cons_self⟩

lemma fst_val (x : Fin n) : (fst n d x).val = d.hd x.val := val_of (U_cons h g x).choose_spec.2

lemma head_fst (u : ℕ) (x : Fin n) : (d.sg u x).head? = some (fst n d x) := by
  obtain ⟨l,e,-⟩ := U_cons h g x
  unfold sg U
  rw [e]; rfl

lemma fst_it (k : ℕ) (x : Fin n) : ((fst n d)^[k] x).val = d.hd^[k] x.val := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,fst_val h g]

variable {cc qn cl : Tr ℕ} (F : ckF n d cc = true)
include F

lemma cc_bit : ∀ k < 20, ∀ x : Fin n, (cc.get x.val).testBit k = d.big ((fst n d)^[k] x).val := by
  intro k
  induction k with
  | zero =>
    intro _ x
    rw [Nat.eq_of_beq_eq_true (of_allN F x.val x.isLt),Function.iterate_zero_apply,
      Nat.testBit_zero]
    change decide (((bif d.big x.val then 1 else 0)+2*_)%2 = 1) = _
    rw [Nat.add_mul_mod_self_left]
    cases d.big x.val <;> rfl
  | succ k ih =>
    intro hk x
    rw [Nat.eq_of_beq_eq_true (of_allN F x.val x.isLt),Function.iterate_succ_apply,
      ← ih (by omega),fst_val h g,Nat.testBit_succ]
    change (((bif d.big x.val then 1 else 0)+2*(cc.get (d.hd x.val)%2^19))/2).testBit k = _
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2),
      show (bif d.big x.val then 1 else 0)/2 = 0 by cases d.big x.val <;> rfl,Nat.zero_add,
      Nat.testBit_mod_two_pow,decide_eq_true (by omega : k < 19),Bool.true_and]

lemma ckO_iff (O : ckO n d cc qn cl = true) {x y : Fin n} (r : d.R x y) (t : d.big x.val = true)
    {k : ℕ} (hk : k < 18) : (d.big ((fst n d)^[k+2] x).val = d.big ((fst n d)^[k+2] y).val ↔
      ¬ (k = 8 ∧ qn.get (cl.get x.val) = 1)) := by
  have a := of_allN O x.val x.isLt
  rw [t,Bool.cond_true] at a
  have b := Nat.eq_of_beq_eq_true (allL_mem _ a y.val r)
  have c : (((cc.get x.val) ^^^ (cc.get y.val))/2^2).testBit k =
      (bif Nat.beq (qn.get (cl.get x.val)) 1 then 2^8 else 0 : ℕ).testBit k := congrArg (fun a : ℕ => a.testBit k) b
  rw [Nat.testBit_div_two_pow,Nat.testBit_xor,cc_bit h g F _ (by omega),
    cc_bit h g F _ (by omega)] at c
  cases e : Nat.beq (qn.get (cl.get x.val)) 1 with
  | true =>
    rw [e,Bool.cond_true,Nat.testBit_two_pow] at c
    have e := Nat.eq_of_beq_eq_true e
    by_cases k8 : k = 8
    · subst k8
      rw [decide_eq_true rfl] at c
      constructor
      · intro q; rw [q,Bool.xor_self] at c; exact absurd c (by simp)
      · intro q; exact absurd ⟨rfl,e⟩ q
    · rw [decide_eq_false (Ne.symm k8)] at c
      exact ⟨fun _ q => k8 q.1,fun _ => by simpa using c⟩
  | false =>
    rw [e,Bool.cond_false,Nat.zero_testBit] at c
    exact ⟨fun _ q => Nat.ne_of_beq_eq_false e q.2,fun _ => by simpa using c⟩
end

/-- All conditions on a large table. -/
theorem ok_of {P a b : ℕ} (c0 : 0 < d.c) (P0 : 0 < a+b) (cP : d.c ∣ a+b) (a2 : 2 ≤ d.a)
    (kA : ckA n d = true) (kB : ckB n d = true) (kC : ckC n d = true)
    (sd : ∀ i < d.c, d.ph.get (z n d i).val = i ∧ (d.U (z n d i)).head? = some (z n d (i+1)))
    (other : ∀ i < d.c, ∃ y : ℕ, y < n ∧ d.ph.get y = i ∧ (z n d i).val ≠ y)
    (hm : ckM n d ml = true) (r : ∀ i < d.c, hub n d ml a b i = true)
    (hp : allN (fun x => Nat.blt (d.ph.get x) d.c) n = true) (e : a+b = P) : Ok n d P := by
  subst e
  exact {
    c0 := c0
    P0 := P0
    cP := cP
    a2 := a2
    len := len_of kA
    letter := fun _ _ hy => (mem_UT kA hy).1
    phase := fun _ _ hy => (mem_UT kA hy).2
    last := fun x => (ckB_iff kA kB x).1
    chain := fun x => (ckB_iff kA kB x).2.1
    round := fun x => (ckB_iff kA kB x).2.2
    joint := fun x y hy => (ckC_iff kA kC x y hy).1
    alt := fun x y hy => (ckC_iff kA kC x y hy).2
    seed := sd
    two := fun i hi => by
      obtain ⟨y,a,b,c⟩ := other i hi
      exact one_lt_card.mpr ⟨z n d i,mem_filter.mpr ⟨mem_univ _,(sd i hi).1⟩,⟨y,a⟩,
        mem_filter.mpr ⟨mem_univ _,b⟩,fun e => c (congrArg Fin.val e)⟩
    all := hub_sound (fun x y hy => ((ckA_iff kA x).2 y (List.mem_append_left _ hy)).1) hm r
      fun x => Nat.blt_eq.mp (of_allN hp x.val x.isLt) }

lemma fst_per (h : ckA n d = true) (g : ckB n d = true)
    (p : allN (fun x => itn d.hd 18 x fun y => itn d.hd 12 x fun w => Nat.beq y w) n = true)
    (k : ℕ) (x : Fin n) : (fst n d)^[k+18] x = (fst n d)^[k+12] x := by
  rw [Function.iterate_add_apply (fst n d) k 18,Function.iterate_add_apply (fst n d) k 12]
  congr 1
  refine Fin.ext ?_
  have a := of_allN p x.val x.isLt
  rw [itn_eq,itn_eq] at a
  rw [fst_it h g,fst_it h g]
  exact Nat.eq_of_beq_eq_true a

/-- The columns before and after the run below a letter b agree, except at the ninth letter below
the marked symbols. -/
theorem diff {cc qn cl : Tr ℕ} (h : ckA n d = true) (g : ckB n d = true)
    (p : allN (fun x => itn d.hd 18 x fun y => itn d.hd 12 x fun w => Nat.beq y w) n = true)
    (F : ckF n d cc = true) (O : ckO n d cc qn cl = true) {x y : Fin n} (r : d.R x y)
    (t : d.big x.val = true) (k : ℕ) :
    d.big ((fst n d)^[k+2] x).val = d.big ((fst n d)^[k+2] y).val ↔
      ¬ (k = 8 ∧ qn.get (cl.get x.val) = 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases w : k < 18
    · exact ckO_iff h g F O r t w
    · have a := ih (k-6) (by omega)
      have e : ∀ x, (fst n d)^[k-16+12] x = (fst n d)^[k+2] x := fun x => by
        rw [← fst_per h g p (k-16) x,show k-16+18 = k+2 by omega]
      rw [show k-6+2 = k-16+12 by omega,e,e] at a
      rw [a]
      constructor <;> intro _ q <;> omega

#print axioms ok_of
#print axioms ckO_iff
#print axioms ckC_iff
#print axioms hub_sound
end Kol.Cy.Dat
