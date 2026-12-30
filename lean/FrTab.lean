import FrRun
import FrFork
import KolakoskiCore.ReturnsScan

/-! first-repeats, §7: the table of ρ_t, f_t and B_t for t ≤ 34 (compiled code). -/
namespace Kol.Fr
open List Function Kol.Hist Kol.Frn
variable {a b c m n s t x y z : ℕ} {l : List ℕ}

/-! ### Columns as numbers -/

/-- A string of digits as a number, the first digit the highest. -/
def cdl : List Bool → ℕ
  | [] => 0
  | b::u => (if b then 2^u.length else 0)+cdl u

lemma cdl_lt : ∀ u, cdl u < 2^u.length
  | [] => by simp [cdl]
  | b::u => by
    have := cdl_lt u
    rw [cdl,length_cons,pow_succ]
    split_ifs <;> omega

lemma cdl_inj : ∀ {u v : List Bool}, u.length = v.length → cdl u = cdl v → u = v
  | [],[],_,_ => rfl
  | b::u,c::v,h,e => by
    have h' : u.length = v.length := by simpa using h
    have a := cdl_lt u
    have a' := cdl_lt v
    rw [cdl,cdl,h'] at e
    rw [h'] at a
    cases b <;> cases c
    · rw [cdl_inj h' (by simpa using e)]
    · simp at e; omega
    · simp at e; omega
    · rw [cdl_inj h' (by simpa using e)]

noncomputable def cd (n x : ℕ) : ℕ := cdl (phs n x)

lemma cd_zero (x : ℕ) : cd 0 x = 0 := rfl
lemma cd_succ (n x : ℕ) : cd (n+1) x = (if x.bodd then 2^n else 0)+cd n (P x) := by
  unfold cd; rw [phs_succ,cdl,length_phs]
lemma cd_lt (n x : ℕ) : cd n x < 2^n := by
  have := cdl_lt (phs n x); rwa [length_phs] at this
lemma cd_iff : cd n x = cd n y ↔ phs n x = phs n y :=
  ⟨cdl_inj (by rw [length_phs,length_phs]),fun h => by unfold cd; rw [h]⟩
lemma cd_div (s : ℕ) : ∀ n x, cd (n+s) x/2^s = cd n x := fun n => by
  induction n with
  | zero => intro x; rw [Nat.zero_add,cd_zero]; exact Nat.div_eq_of_lt (cd_lt s x)
  | succ n ih =>
    intro x
    rw [Nat.succ_add,cd_succ,cd_succ,← ih (P x)]
    split_ifs
    · rw [pow_add,Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.add_comm]
    · rw [Nat.zero_add,Nat.zero_add]

/-! ### Crossing a letter -/

lemma cross_one (h : k x = false) (n : ℕ) : cd (n+1) (x+1) = (if x.bodd then 0 else 2^n)+cd n (P x+1) := by
  rw [cd_succ,P_succ,h,Nat.bodd_succ]; cases x.bodd <;> rfl
lemma cross_two (h : k x = true) (n : ℕ) : cd (n+1) (x+1) = (if x.bodd then 0 else 2^n)+cd n (P x+1+1) := by
  rw [cd_succ,P_succ,h,Nat.bodd_succ]; cases x.bodd <;> rfl

lemma at_mk {N i : ℕ} (f : ℕ → ℕ) (h : i < N) : at' (mk N f) i = f i := by
  unfold at' mk
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h]; rfl

lemma tab_ok : ∀ n x, (k x = false → at' (tab n).1 (cd n x) = cd n (x+1)) ∧
    (k x = true → at' (tab n).2 (cd n x) = cd n (x+1)) := by
  intro n
  induction n with
  | zero => exact fun x => ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    intro x
    have l := cd_lt n (P x)
    have l' := cd_lt (n+1) x
    rw [pow_succ,Nat.mul_two] at l'
    have kp := k_P x
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rw [cross_one h]
      change at' (mk _ _) _ = _
      rw [at_mk _ l',cd_succ]
      cases e : x.bodd <;> rw [e] at kp
      · simp only [Bool.false_eq_true,ite_false,Nat.zero_add]
        rw [ite_eq_left l,(ih (P x)).1 kp,Nat.add_comm]
      · simp only [ite_true]
        rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,(ih (P x)).2 kp,Nat.zero_add]
    · have kq : k (P x+1) = x.bodd := by rw [Restart.second,h]; simp
      rw [cross_two h]
      change at' (mk _ _) _ = _
      rw [at_mk _ l',cd_succ]
      cases e : x.bodd <;> rw [e] at kp kq
      · simp only [Bool.false_eq_true,ite_false,Nat.zero_add]
        rw [ite_eq_left l,(ih (P x)).1 kp,(ih _).1 kq,Nat.add_comm]
      · simp only [ite_true]
        rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,(ih (P x)).2 kp,(ih _).2 kq,Nat.zero_add]

lemma step_ok (m : ℕ) : ∀ n x, step (tab m) n (2^(m+n)) (k x) (cd (m+n) x) = cd (m+n) (x+1) := by
  intro n
  induction n with
  | zero =>
    intro x
    unfold step
    cases h : k x
    · exact (tab_ok m x).1 h
    · exact (tab_ok m x).2 h
  | succ n ih =>
    intro x
    unfold step
    have hg : 2^(m+(n+1))/2 = 2^(m+n) := by rw [← Nat.add_assoc,pow_succ]; omega
    have l := cd_lt (m+n) (P x)
    have kp := k_P x
    dsimp only
    rw [hg]
    have hd : Nat.ble (2^(m+n)) (cd (m+(n+1)) x) = x.bodd := by
      rw [Bool.eq_iff_iff,Nat.ble_eq,← Nat.add_assoc,cd_succ]
      cases x.bodd
      · simp; omega
      · simp
    rw [hd]
    have hr : (if x.bodd = true then cd (m+(n+1)) x-2^(m+n) else cd (m+(n+1)) x) = cd (m+n) (P x) := by
      rw [← Nat.add_assoc,cd_succ]; cases x.bodd <;> simp
    rw [hr]
    have s1 := ih (P x)
    rw [kp] at s1
    rw [s1,← Nat.add_assoc]
    cases h : k x
    · rw [cross_one h]; cases x.bodd <;> simp [Nat.add_comm]
    · have kq : k (P x+1) = x.bodd := by rw [Restart.second,h]; simp
      have s2 := ih (P x+1)
      rw [kq] at s2
      rw [cross_two h]; simp only [ite_true]; rw [s2]; cases x.bodd <;> simp [Nat.add_comm]

/-! ### The list of all cuts -/

lemma gen_eq (N : ℕ) : ∀ f x w a, Frn.gen N f x w a = Kol.RN.gen N f x w a := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro x w a
    unfold Frn.gen Kol.RN.gen
    split
    · rfl
    · exact ih _ _ _

lemma letters {N : ℕ} {a : ByteArray} (h : Frn.kbytes N = some a) : RN.Kb a (N+1) := by
  refine RN.kbytes_sound ?_
  unfold Frn.kbytes at h
  unfold Kol.RN.kbytes
  rwa [← gen_eq]

/-- The number of the cut x in the list. -/
noncomputable def en (x : ℕ) : ℕ := 2*cd 35 x+(if k x then 1 else 0)

lemma go_ok {a : ByteArray} {N : ℕ} (h : RN.Kb a N) : ∀ f x, x+f ≤ N →
    go (tab 20) a f x (cd 35 x) ((range x).reverse.map en) = (range (x+f)).reverse.map en := by
  intro f
  induction f with
  | zero => exact fun _ _ => rfl
  | succ f ih =>
    intro x hx
    unfold go
    have e : (a.get! x == 1) = k x := by rw [h x (by omega)]; cases k x <;> rfl
    dsimp only
    rw [e]
    have := step_ok 20 15 x
    rw [show 20+15 = 35 by norm_num] at this
    have e2 : (range (x+1)).reverse.map en = (2*cd 35 x+(if k x then 1 else 0))::(range x).reverse.map en := by
      rw [range_succ,reverse_append,reverse_singleton,singleton_append,map_cons,en]
    rw [this,show x+(f+1) = x+1+f by omega,← ih (x+1) (by omega),e2]

/-- The list of the cuts below N. -/
noncomputable def cuts (N : ℕ) : List ℕ := (range N).reverse.map en

lemma cuts_drop (h : n ≤ m) : (cuts m).drop (m-n) = cuts n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold cuts
  rw [range_add,reverse_append,map_append,Nat.add_sub_cancel_left]
  exact drop_left' (by simp)
lemma cuts_get (h : x < m) : (cuts m).getD (m-1-x) 0 = en x := by
  have : (cuts m)[m-1-x]? = some (en x) := by
    unfold cuts
    rw [getElem?_map,getElem?_reverse (by rw [length_range]; omega),length_range,
      getElem?_range (by omega),show m-1-(m-1-x) = x by omega]; rfl
  rw [getD_eq_getElem?_getD,this]; rfl
lemma mem_cuts : c ∈ cuts n ↔ ∃ x < n, en x = c := by
  unfold cuts; simp
lemma mem_pos (hn : 1 ≤ n) : c ∈ (cuts n).dropLast ↔ ∃ x, 1 ≤ x ∧ x < n ∧ en x = c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold cuts
  rw [range_succ_eq_map,reverse_cons,map_append,map_cons,map_nil,dropLast_concat]
  simp only [mem_map,mem_reverse,mem_range]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩; exact ⟨x+1,by omega,by omega,rfl⟩
  · rintro ⟨x,h1,h2,rfl⟩; exact ⟨x,⟨x-1,by omega,by omega⟩,rfl⟩

lemma en_mod (x : ℕ) : en x%2 = if k x then 1 else 0 := by unfold en; split_ifs <;> omega
lemma en_div (h : n+s = 35) (x : ℕ) : en x/2^(s+1) = cd n x := by
  rw [pow_succ',← Nat.div_div_eq_div_mul,← cd_div s n x,h]
  have : en x/2 = cd 35 x := by unfold en; split_ifs <;> omega
  rw [this]

/-! ### The tests on sorted lists -/

lemma sort_mem : c ∈ sort l ↔ c ∈ l := (mergeSort_perm l _).mem_iff
lemma sort_le (l : List ℕ) : (sort l).Pairwise (· ≤ ·) := by
  have := pairwise_mergeSort (le := Nat.ble) (fun a b c h1 h2 => by
    rw [Nat.ble_eq] at *; omega) (fun a b => by
    rw [Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq]; omega) l
  exact this.imp fun h => Nat.le_of_ble_eq_true h

lemma inc_ok : ∀ l : List ℕ, inc l = true → l.Pairwise (· < ·)
  | [],_ => Pairwise.nil
  | [a],_ => pairwise_singleton _ _
  | a::b::l,h => by
    unfold inc at h
    split_ifs at h with g
    have g : a < b := Nat.blt_eq.mp g
    have ih := inc_ok (b::l) h
    refine pairwise_cons.2 ⟨fun c hc => ?_,ih⟩
    rcases mem_cons.1 hc with rfl | hc
    · exact g
    · exact g.trans ((pairwise_cons.1 ih).1 c hc)

/-- The numbers m with 2m and 2m+1 in the list. -/
def two (l : List ℕ) : Set ℕ := {m | 2*m ∈ l ∧ 2*m+1 ∈ l}
lemma two_fin (l : List ℕ) : (two l).Finite :=
  (l.map (·/2)).toFinset.finite_toSet.subset fun m hm => by
    simp only [coe_toFinset,Set.mem_ofPred_eq,mem_map]
    exact ⟨2*m,hm.1,by omega⟩

lemma adj_ok : ∀ (l : List ℕ) s, l.Pairwise (· ≤ ·) → adj l s = s+(two l).ncard
  | [],s,_ => by
    have : two [] = ∅ := Set.eq_empty_of_forall_notMem fun m hm => by simp [two] at hm
    rw [this,Set.ncard_empty]; rfl
  | [a],s,_ => by
    have : two [a] = ∅ := Set.eq_empty_of_forall_notMem fun m hm => by
      have h1 := mem_singleton.1 hm.1
      have h2 := mem_singleton.1 hm.2
      omega
    rw [this,Set.ncard_empty]; rfl
  | a::b::l,s,h => by
    obtain ⟨h1,h2⟩ := pairwise_cons.1 h
    have low : ∀ c ∈ b::l, b ≤ c := fun c hc => by
      rcases mem_cons.1 hc with rfl | hc
      · exact le_rfl
      · exact (pairwise_cons.1 h2).1 c hc
    have ab := h1 b mem_cons_self
    unfold adj
    rw [adj_ok (b::l) _ h2]
    have e : (Nat.beq (a/2) (b/2) && !Nat.beq a b) = true ↔ a/2 = b/2 ∧ a ≠ b := by
      rw [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq]
    by_cases g : a/2 = b/2 ∧ a ≠ b
    · rw [ite_eq_left (e.2 g)]
      have : two (a::b::l) = insert (a/2) (two (b::l)) := by
        ext m
        rw [Set.mem_insert_iff]
        constructor
        · rintro ⟨u,v⟩
          rcases mem_cons.1 u with q | q
          · exact Or.inl (by omega)
          · rcases mem_cons.1 v with r | r
            · have := low _ q; omega
            · exact Or.inr ⟨q,r⟩
        · rintro (rfl | ⟨u,v⟩)
          · exact ⟨mem_cons.2 (Or.inl (by omega)),mem_cons_of_mem _ (mem_cons.2 (Or.inl (by omega)))⟩
          · exact ⟨mem_cons_of_mem _ u,mem_cons_of_mem _ v⟩
      rw [this,Set.ncard_insert_of_notMem (fun q => by have := low _ q.1; omega) (two_fin _)]; omega
    · rw [ite_eq_right (fun q => g (e.1 q))]
      have : two (a::b::l) = two (b::l) := by
        ext m
        constructor
        · rintro ⟨u,v⟩
          rcases mem_cons.1 u with q | q <;> rcases mem_cons.1 v with r | r
          · omega
          · have := low _ r
            rcases Nat.eq_or_lt_of_le ab with t | t
            · exact ⟨mem_cons.2 (Or.inl (q.trans t)),r⟩
            · exact absurd ⟨by omega,by omega⟩ g
          · have := low _ q; omega
          · exact ⟨q,r⟩
        · exact fun q => ⟨mem_cons_of_mem _ q.1,mem_cons_of_mem _ q.2⟩
      rw [this]

lemma count_ok (l : List ℕ) : adj (sort l) 0 = (two l).ncard := by
  rw [adj_ok _ _ (sort_le l),Nat.zero_add]
  congr 1; ext m; exact and_congr sort_mem sort_mem

/-! ### A row -/

/-- What a row says. -/
def Says (w : Row) : Prop := rho w.t = w.r ∧ ft w.t = w.f ∧ (Bt w.t).ncard = w.b

lemma row_ok {M : ℕ} {w : Row} (h : Frn.row M (cuts M) w = true) : Says w := by
  obtain ⟨t,r,p,f,y,b⟩ := w
  unfold Frn.row at h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨t1,t2⟩,hr⟩,hf⟩,hp⟩,hy⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩ := h
  have e4 := Nat.ne_of_beq_eq_false e4
  obtain ⟨s,hs⟩ : ∃ s, t+1+s = 35 := ⟨34-t,by omega⟩
  have d1 : ∀ x, en x/2^(36-t) = cd t x := fun x => by
    rw [show 36-t = s+1+1 by omega]; exact en_div (by omega) x
  have d2 : ∀ x, en x/2^(35-t) = cd (t+1) x := fun x => by
    rw [show 35-t = s+1 by omega]; exact en_div hs x
  rw [cuts_get (by omega),cuts_get hr,d1,d1,cd_iff] at e1
  rw [cuts_get (by omega),cuts_get hf,d1,d1,cd_iff] at e3
  rw [cuts_get (by omega),cuts_get hf,d2,d2] at e4
  rw [cuts_drop hr.le] at e2
  rw [cuts_drop hf.le] at e5 e6
  have half : ∀ x, cd (t+1) x/2 = cd t x := fun x => by have := cd_div 1 t x; rwa [pow_one] at this
  change rho t = r ∧ ft t = f ∧ (Bt t).ncard = b
  have fe : ft t = f := by
    refine le_antisymm (least_le ⟨y,f,hy.le,le_rfl,e3,fun g => e4 (cd_iff.2 g)⟩) (le_iInf₂ fun N hN => ?_)
    obtain ⟨x,z,hx,hz,g1,g2⟩ := hN
    rw [Nat.cast_le]
    by_contra! g
    rw [count_ok,Set.ncard_eq_zero (two_fin _)] at e5
    have a1 := half x
    have a2 := half z
    rw [cd_iff.2 g1] at a1
    have a3 : cd (t+1) x ≠ cd (t+1) z := fun q => g2 (cd_iff.1 q)
    have mem : ∀ x < f, cd (t+1) x ∈ (cuts f).map fun e => e/2^(35-t) := fun x hx =>
      mem_map.2 ⟨en x,mem_cuts.2 ⟨x,hx,rfl⟩,d2 x⟩
    have m1 := mem x (by omega)
    have m2 := mem z (by omega)
    refine Set.eq_empty_iff_forall_notMem.1 e5 (cd t z) ?_
    rcases Nat.lt_or_gt_of_ne a3 with q | q
    · exact ⟨by rwa [show 2*cd t z = cd (t+1) x by omega],by rwa [show 2*cd t z+1 = cd (t+1) z by omega]⟩
    · exact ⟨by rwa [show 2*cd t z = cd (t+1) z by omega],by rwa [show 2*cd t z+1 = cd (t+1) x by omega]⟩
  refine ⟨le_antisymm (rho_le hp e1) ?_,fe,?_⟩
  · obtain ⟨q,hq,e⟩ := rho_spec t
    by_contra! g
    have nd : ((cuts r).map fun e => e/2^(36-t)).Nodup :=
      (mergeSort_perm _ _).nodup_iff.1 ((inc_ok _ e2).imp Nat.ne_of_lt)
    unfold cuts at nd
    rw [map_map] at nd
    have := inj_on_of_nodup_map nd (show q ∈ (range r).reverse by rw [mem_reverse,mem_range]; omega)
      (show rho t ∈ (range r).reverse by rw [mem_reverse,mem_range]; omega)
      (by change en q/_ = en _/_; rw [d1,d1,cd_iff]; exact e)
    omega
  · rw [count_ok] at e6
    refine Eq.trans ?_ e6
    have len : ∀ u ∈ Bt t, u.length = t := by
      rintro u ⟨x,-,-,-,-,-,e,-⟩; rw [← e]; exact length_phs t x
    rw [← Set.InjOn.ncard_image (f := cdl) fun u hu v hv e => cdl_inj ((len u hu).trans (len v hv).symm) e]
    congr 1
    ext m
    have num : ∀ x, 2*(en x/2^(36-t))+en x%2 = 2*cd t x+(if k x then 1 else 0) := fun x => by rw [d1,en_mod]
    simp only [two,Set.mem_image,Set.mem_ofPred_eq,mem_map,mem_pos (show 1 ≤ f by omega)]
    constructor
    · rintro ⟨u,⟨x,z,x1,z1,xf,zf,rfl,e,ne⟩,rfl⟩
      rw [fe,Nat.cast_lt] at xf zf
      have e' : cd t z = cdl (phs t x) := by rw [← e]; rfl
      have e'' : cd t x = cdl (phs t x) := rfl
      cases kx : k x <;> cases kz : k z
      · exact absurd (kx.trans kz.symm) ne
      · exact ⟨⟨_,⟨x,x1,xf,rfl⟩,by rw [num,kx,e'']; rfl⟩,⟨_,⟨z,z1,zf,rfl⟩,by rw [num,kz,e']; rfl⟩⟩
      · exact ⟨⟨_,⟨z,z1,zf,rfl⟩,by rw [num,kz,e']; rfl⟩,⟨_,⟨x,x1,xf,rfl⟩,by rw [num,kx,e'']; rfl⟩⟩
      · exact absurd (kx.trans kz.symm) ne
    · rintro ⟨⟨_,⟨x,x1,xf,rfl⟩,ex⟩,⟨_,⟨z,z1,zf,rfl⟩,ez⟩⟩
      rw [num] at ex ez
      have kx : k x = false := by
        cases q : k x
        · rfl
        · rw [q] at ex; simp at ex; omega
      have kz : k z = true := by
        cases q : k z
        · rw [q] at ez; simp at ez; omega
        · rfl
      rw [kx] at ex; rw [kz] at ez
      simp only [Bool.false_eq_true,ite_false,ite_true] at ex ez
      refine ⟨phs t x,⟨x,z,x1,z1,by rw [fe,Nat.cast_lt]; exact xf,by rw [fe,Nat.cast_lt]; exact zf,rfl,
        cd_iff.1 (by omega),by rw [kx,kz]; exact Bool.false_ne_true⟩,?_⟩
      change cd t x = m; omega

lemma cd_at_zero : ∀ n, cd n 0 = 0 := fun n => by
  induction n with
  | zero => rfl
  | succ n ih => rw [cd_succ,P_zero,ih]; rfl

lemma testN_ok {M : ℕ} (h : testN M = true) : ∀ w ∈ rows, Says w := by
  unfold testN at h
  rcases e : Frn.kbytes M with _ | a
  · rw [e] at h; exact absurd h Bool.false_ne_true
  · rw [e] at h
    have g := go_ok (letters e) M 0 (by omega)
    rw [cd_at_zero,Nat.zero_add,range_zero,reverse_nil,map_nil] at g
    dsimp only at h
    rw [g] at h
    exact fun w hw => row_ok (all_eq_true.1 h w hw)

/-- first-repeats, §7: the table. Each row is t, ρ_t, an earlier cut, f_t, an earlier cut, B_t. -/
theorem table : ∀ w ∈ rows, Says w := testN_ok Frn.run

lemma rows_t : rows.map Row.t = (range 34).map (·+1) := by decide +kernel

/-- For 1 ≤ t ≤ 34 the table has a row. -/
lemma has_row (h1 : 1 ≤ t) (h2 : t ≤ 34) : ∃ w ∈ rows, w.t = t := by
  have : t ∈ rows.map Row.t := by
    rw [rows_t]; exact mem_map.2 ⟨t-1,mem_range.2 (by omega),by omega⟩
  exact mem_map.1 this

lemma rows_eq : ∀ w ∈ rows, (w.r = w.f ↔ w.t ∈ [1,3,5,6,7,11,13,16,18,19,20,21,22,23,28,30,32,33,34]) ∧
    (w.b = 0 ↔ w.r = w.f) := by decide +kernel

/-- first-repeats, §7: ρ_t = f_t, and B_t = 0, at the same 19 depths t ≤ 34. -/
theorem equal_depths (h1 : 1 ≤ t) (h2 : t ≤ 34) :
    ((rho t:ℕ∞) = ft t ↔ t ∈ [1,3,5,6,7,11,13,16,18,19,20,21,22,23,28,30,32,33,34]) ∧
    ((Bt t).ncard = 0 ↔ (rho t:ℕ∞) = ft t) := by
  obtain ⟨w,hw,rfl⟩ := has_row h1 h2
  obtain ⟨a,b,c⟩ := table w hw
  obtain ⟨d,e⟩ := rows_eq w hw
  rw [a,b,c,Nat.cast_inj]
  exact ⟨d,e⟩

end Kol.Fr
#print axioms Kol.Fr.table
