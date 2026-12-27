import MorGood
import ChFive
import KolakoskiCore.SmoothHullPeriodic

/-! parity-lock-morphicity, both directions: K is morphic if and only if it has a parity lock. -/
namespace Kol.Mor
open List
variable {α β : Type} {σ : α → List α} {x : ℕ → α} {m n p N : ℕ}

/-! ### The factors of a fixed point -/

lemma win_infix (y : ℕ → β) (h : p+n ≤ N) :
    ((range n).map fun i => y (p+i)) <:+: (range N).map y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [range_add,range_add,map_append,map_append,map_map]
  exact ⟨_,_,rfl⟩

lemma infix_win (y : ℕ → β) {w : List β} (h : w <:+: (range N).map y) :
    ∃ p, w = (range w.length).map fun i => y (p+i) := by
  obtain ⟨s,t,e⟩ := h
  refine ⟨s.length,ext_getElem (by simp) fun i h1 h2 => ?_⟩
  have q := congrArg (fun l => l[s.length+i]?) e
  have l : s.length+i < N := by
    have := congrArg length e; simp at this; omega
  simp only [append_assoc] at q
  rw [getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,getElem?_append_left h1,
    getElem?_map,getElem?_range l,getElem?_eq_getElem h1] at q
  simpa using q

lemma fixed_flat {pos : ℕ → ℕ} (p0 : pos 0 = 0) (hp : ∀ i, pos (i+1) = pos i+(σ (x i)).length ∧
    ∀ j (hj : j < (σ (x i)).length), x (pos i+j) = (σ (x i))[j]) (i : ℕ) :
    ((range i).map x).flatMap σ = (range (pos i)).map x := by
  induction i with
  | zero => rw [p0]; rfl
  | succ i ih =>
    rw [range_succ,map_append,flatMap_append,ih,(hp i).1,range_add,map_append,map_map]
    congr 1
    rw [map_singleton,flatMap_singleton]
    exact ext_getElem (by simp) fun j h1 h2 => by simp [(hp i).2 j h1]

/-- The language of the first letter is the set of factors of the fixed point. -/
theorem fixed_words (ne : ∀ b, σ b ≠ []) (fx : PL.IsFixedPt σ x) (two : 2 ≤ (σ (x 0)).length) :
    x 0 ∈ σ (x 0) ∧ (∀ n, ∃ m, n ≤ (it σ m [x 0]).length) ∧
      ∀ w, w ∈ Fa σ (x 0) ↔ ∃ p, w = (range w.length).map fun i => x (p+i) := by
  obtain ⟨pos,p0,hp⟩ := fx
  have up (n : ℕ) : n+2 ≤ pos (n+1) := by
    induction n with
    | zero => rw [(hp 0).1,p0]; omega
    | succ n ih => rw [(hp _).1]; have := length_pos_iff.2 (ne (x (n+1))); omega
  have itp (m : ℕ) : it σ m [x 0] = (range (pos^[m] 1)).map x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [it_succ',ih,fixed_flat p0 hp,Function.iterate_succ_apply']
  have big (m : ℕ) : m+1 ≤ pos^[m] 1 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ih
      have := up (m+r)
      rw [hr,show m+1+r = m+r+1 by omega]; omega
  refine ⟨?_,fun n => ⟨n,?_⟩,fun w => ⟨fun ⟨m,h⟩ => ?_,fun ⟨p,h⟩ => ⟨p+w.length,?_⟩⟩⟩
  · have := (hp 0).2 0 (by omega)
    rw [p0,Nat.add_zero] at this
    exact mem_iff_getElem.2 ⟨0,by omega,this.symm⟩
  · rw [itp,length_map,length_range]; have := big n; omega
  · rw [itp] at h; exact infix_win x h
  · rw [itp]; nth_rw 1 [h]
    exact win_infix x ((Nat.le_succ _).trans (big _))

lemma pre_map (n : ℕ) : pre n = (range n).map k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre_succ,ih,range_succ,map_append]; rfl

lemma seg_map (p n : ℕ) : seg p (p+n) = (range n).map fun i => k (p+i) := by
  have := pre_append_seg (Nat.le_add_right p n)
  rw [pre_map,pre_map,range_add,map_append,map_map] at this
  exact append_cancel_left this

/-! ### Powers in K -/

lemma rep_shift (V : List β) (n i : ℕ) (h : i+V.length < n*V.length) :
    (replicate n V).flatten[i+V.length]? = (replicate n V).flatten[i]? := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_mul] at h
    have l : (replicate n V).flatten.length = n*V.length := by simp
    have a : (replicate (n+1) V).flatten = V ++ (replicate n V).flatten := by
      rw [replicate_succ,flatten_cons]
    have b : (replicate (n+1) V).flatten = (replicate n V).flatten ++ V := by
      rw [replicate_succ',flatten_append,flatten_singleton]
    rw [a,getElem?_append_right (by omega),Nat.add_sub_cancel,← a,b,getElem?_append_left (by omega)]

open TT TZ OM FG DZ Kol.FS in
/-- No word has all its powers in K. -/
theorem no_powers (V : List Bool) (hV : V ≠ []) :
    ∃ n, ∀ p, seg p (p+(replicate n V).flatten.length) ≠ (replicate n V).flatten := by
  by_contra! q
  have V1 := length_pos_iff.2 hV
  obtain ⟨x,hx⟩ := limit (fun v => ∃ n, v <:+: (replicate n V).flatten)
    (fun u v i ⟨n,h⟩ => ⟨n,i.trans h⟩) fun n => ⟨_,⟨n,infix_rfl⟩,by
      simpa using Nat.le_mul_of_pos_right n V1⟩
  have hY : x ∈ FC.Yh := fun a n => by
    obtain ⟨m,h⟩ := hx a n
    obtain ⟨p,hp⟩ := q m
    rw [← hp,seg_map] at h
    obtain ⟨s,t,e⟩ := h
    have l := congrArg length e
    simp only [length_append,length_wd,length_map,length_range] at l
    refine ⟨p+s.length,?_⟩
    rw [seg_map]
    have h' : wd x a n <:+: (range (replicate m V).flatten.length).map fun i => k (p+i) := ⟨s,t,e⟩
    refine ext_getElem (by simp) fun i h1 h2 => ?_
    have c := congrArg (fun l => l[s.length+i]?) e
    rw [length_wd] at h1
    simp only [append_assoc] at c
    rw [getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      getElem?_append_left (by simpa using h1),getElem?_map,getElem?_range (by omega),
      getElem?_eq_getElem (by simpa using h1)] at c
    simpa [Nat.add_assoc] using c
  refine SH.no_periodic V.length x (Yh_sub_Xs hY) V1 (funext fun z => ?_)
  obtain ⟨m,s,t,e⟩ := hx z (V.length+1)
  have l := congrArg length e
  simp only [length_append,length_wd,length_flatten,map_replicate,sum_replicate,smul_eq_mul] at l
  have r := rep_shift V m s.length (by omega)
  rw [← e,append_assoc,getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    getElem?_append_left (by simp),getElem?_append_right le_rfl,Nat.sub_self,
    getElem?_append_left (by simp),getElem?_eq_getElem (by simp),getElem?_eq_getElem (by simp)] at r
  simpa [wd,-ofFn_succ] using r

/-! ### A morphic K has a parity lock -/

open Kol.FS OM DZ CX in
/-- If K is morphic, its hull has finitely many minimal subsystems, each of at most linear
complexity. -/
theorem few_linear (h : PL.Morphic k) : Finite (Ms FC.Yh) ∧
    ∀ A : Ms FC.Yh, ∃ K, ∀ n, 1 ≤ n → CH.cx A.1 n ≤ K*n := by
  classical
  obtain ⟨α,fin,σ₀,x,τ,ne,fx,two,hk⟩ := h
  obtain ⟨st,ua,words⟩ := fixed_words ne fx two
  obtain ⟨N,N1,gr,C,M,g⟩ := good_power ne st ua
  have FF := fa_pow st N1
  have occ (w : List Bool) (p : ℕ) (hw : seg p (p+w.length) = w) :
      ∃ u ∈ Fa (fun b => it σ₀ N [b]) (x 0), w = u.map τ := by
    refine ⟨(range w.length).map fun i => x (p+i),?_,?_⟩
    · rw [FF,words]; exact ⟨p,by simp⟩
    · rw [← hw,seg_map]; simp [hk]
  have np : Np (Fa (fun b => it σ₀ N [b]) (x 0)) := fun W hW => by
    obtain ⟨n,hn⟩ := no_powers (W.map τ) (by simpa using hW)
    refine ⟨n,fun q => ?_⟩
    rw [FF,words] at q
    obtain ⟨p,hp⟩ := q
    refine hn p ?_
    have e : (replicate n (W.map τ)).flatten = ((replicate n W).flatten).map τ := by
      rw [map_flatten,map_replicate]
    rw [e,length_map,seg_map]
    nth_rw 2 [hp]
    simp [hk]
  have low (A : Ms FC.Yh) : Low (Lg A.1) (Fa (fun b => it σ₀ N [b]) (x 0)) τ :=
    ⟨fun _ _ i h => Lg_infix i h,fun _ h => CH.returns A.2.2 h,fun n => by
      obtain ⟨w,hw,l⟩ := some_word A.2.2.ne n; exact ⟨w,hw,l.ge⟩,fun v hv => by
      obtain ⟨p,hp⟩ := Lg_Yh (Lg_mono A.2.1 hv); exact occ v p hp⟩
  have gap := fun y => g.gap np (x := y)
  choose f gf of hf irr using fun A : Ms FC.Yh => g.letter (low A) gap
  refine ⟨Finite.of_injective f fun A B e => ?_,fun A => ?_⟩
  · have a := g.eq (low A) (gf A) (hf A)
    have b := g.eq (low B) (gf B) (hf B)
    rw [e,← b] at a
    exact Subtype.ext (eq_of_sub B.2.2 A.2.2
      (sub_of_words B.2.2.closed B.2.2.inv fun w hw => a ▸ hw))
  · obtain ⟨K,hK⟩ := g.count (low A) gap (gf A) (hf A) (of A) (irr A)
    refine ⟨K,fun n hn => ?_⟩
    obtain ⟨s,hs,cov⟩ := hK n hn
    refine le_trans (Finset.card_le_card fun v hv => ?_) hs
    obtain ⟨l,hv⟩ := CX.mem_wn.1 hv
    exact cov v hv l

open Kol.FS OM in
/-- The harder direction. -/
theorem lock_of_morphic (h : PL.Morphic k) : ∃ n, PL.Lock n := by
  by_contra c
  obtain ⟨fin,lin⟩ := few_linear h
  obtain ⟨Y,-,hY⟩ := CH.some_loose fin c
  obtain ⟨L,H⟩ := CH.lang_chain fin Y
  obtain ⟨j,hj⟩ := (CH.loose_iff fin).1 hY
  obtain ⟨K,hK⟩ := lin Y
  obtain ⟨n₀,h₀⟩ := H.unbounded hj (K+1) 0
  have big : K+1 ≤ CH.bn (CH.lang fin Y) 0 n₀ := (Nat.lt_two_pow_self).le.trans h₀
  have grow (t : ℕ) : t*(K+1) ≤ CH.cx Y.1 (n₀+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have a := H.diff_ge 0 (n₀+t)
      have b := CH.bn_mono (CH.lang fin Y) 0 (Nat.le_add_right n₀ t)
      rw [CH.lang_zero fin Y,CH.lang_zero fin Y] at a
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (Nat.add_le_add ih (big.trans b)).trans a
  have a := grow (K*n₀+1)
  have b := hK (n₀+(K*n₀+1)) (by omega)
  have c := a.trans b
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm _ K] at c
  omega

/-! ### A parity lock makes K morphic -/

/-- The easier direction, for K itself with its first letter. -/
theorem morphic_of_lock {h : ℕ} (hl : PL.Lock h) : PL.Morphic k := by
  have h1 := PL.lock_pos hl
  have k0 : k 0 = false := by have := k_P 0; rwa [P_zero] at this
  have P1 : P 1 = 1 := by rw [P_succ,P_zero,k0]; rfl
  have k1 : k 1 = true := by have := k_P 1; rwa [P1] at this
  have P2 : P 2 = 3 := by rw [P_succ,P1,k1]; rfl
  have big (i : ℕ) : 3 ≤ P (i+2) := P2 ▸ P_mono (Nat.le_add_left 2 i)
  let x : ℕ → ℕ × List Bool := fun i =>
    if i = 0 then (1,[false]) else if i = 1 then (2,[true]) else (0,seg i (i+h))
  have x2 (i : ℕ) : x (i+2) = (0,seg (i+2) (i+2+h)) := rfl
  let pos : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then 2 else P i
  let c : ℕ → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else val (k i)
  obtain ⟨σ,ne,fx,len⟩ := PL.fixedPt_of_determined x pos c rfl
    (fun i => by
      match i with
      | 0 => rfl
      | 1 => exact P2
      | i+2 => exact P_succ _)
    (fun i => by
      match i with
      | 0 => exact Nat.le_succ 1
      | 1 => exact le_rfl
      | i+2 => exact val_pos _)
    (fun i m e => by
      match i, m with
      | 0, 0 => exact ⟨rfl,fun _ _ => rfl⟩
      | 1, 1 => exact ⟨rfl,fun _ _ => rfl⟩
      | 0, 1 => simp [x] at e
      | 1, 0 => simp [x] at e
      | 0, m+2 => simp [x] at e
      | 1, m+2 => simp [x] at e
      | i+2, 0 => simp [x] at e
      | i+2, 1 => simp [x] at e
      | i+2, m+2 =>
        rw [x2,x2] at e
        obtain ⟨a,b⟩ := PL.lock_children hl (Prod.mk.inj e).2
        refine ⟨congrArg val a,fun j hj => ?_⟩
        change x (P (i+2)+j) = x (P (m+2)+j)
        have q := b j hj
        obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (big i)
        obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (big m)
        rw [show P (i+2)+j = (1+r+j)+2 by omega,show P (m+2)+j = (1+s+j)+2 by omega] at q ⊢
        rw [x2,x2,q])
  have hfin : (Set.range x).Finite := by
    refine ((Set.finite_Iic 2).prod (finite_length_le Bool (h+1))).subset ?_
    rintro _ ⟨i,rfl⟩
    match i with
    | 0 => simp [x]
    | 1 => simp [x]
    | i+2 => rw [x2]; exact ⟨Nat.zero_le _,by simp [length_seg]⟩
  have := hfin.to_subtype
  refine ⟨Set.range x,inferInstance,σ,fun i => ⟨x i,i,rfl⟩,fun a => a.1.2.headD false,ne,fx,
    (len 0).ge,fun i => ?_⟩
  match i with
  | 0 => exact k0
  | 1 => exact k1
  | i+2 =>
    change _ = (x (i+2)).2.headD false
    rw [x2,seg_cons (by omega)]; rfl

/-- **The main theorem.** The Kolakoski sequence is morphic if and only if it has a parity lock. -/
theorem morphic_iff_lock : PL.Morphic k ↔ ∃ h ≥ 1, PL.Lock h :=
  ⟨fun h => by obtain ⟨n,hn⟩ := lock_of_morphic h; exact ⟨n,PL.lock_pos hn,hn⟩,
    fun ⟨_,_,h⟩ => morphic_of_lock h⟩

end Kol.Mor
#print axioms Kol.Mor.few_linear
#print axioms Kol.Mor.lock_of_morphic
#print axioms Kol.Mor.morphic_iff_lock
