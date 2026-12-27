import MoveRows

/-! moving-cuts: synchronizing codes in every minimal subsystem give late copies everywhere. -/
namespace Kol.Move
open List Function Kol.Hist
variable {x y a b i j m n p N : ℕ} {d : Fin 3} {w : List (Fin 3)} {r : Rw}

/-- A synchronizing code. -/
def Syn (v : List Tag) := v ≠ [] ∧ v ∈ L ∧ ∀ u w, u++v ∈ L → v++w ∈ L → u++v++w ∈ L

/-- Cuts showing the same m letters on each side and the same m history bits. -/
def Loc (m a b : ℕ) := m ≤ a ∧ m ≤ b ∧ seg (a-m) (a+m) = seg (b-m) (b+m) ∧ phs m a = phs m b

lemma Loc.parts (h : Loc m a b) : seg (a-m) a = seg (b-m) b ∧ seg a (a+m) = seg b (b+m) := by
  obtain ⟨ha,hb,s,-⟩ := h
  rw [← seg_append (show a-m ≤ a by omega) (show a ≤ a+m by omega),
    ← seg_append (show b-m ≤ b by omega) (show b ≤ b+m by omega)] at s
  exact append_inj s (by rw [length_seg,length_seg]; omega)

lemma sub_of (hab : seg a x = seg b y) (ex : x-a = y-b) (ab : a ≤ x) (cd : b ≤ y)
    (i j : ℕ) (hj : a+j ≤ x) : seg (a+i) (a+j) = seg (b+i) (b+j) := by
  have e := congrArg (fun l => (l.take j).drop i) hab
  rwa [PL.seg_take hj,PL.seg_take (by omega),PL.seg_drop,PL.seg_drop] at e

lemma letter_eq (hab : seg a x = seg b y) (ex : x-a = y-b) (ab : a ≤ x) (cd : b ≤ y)
    (i : ℕ) (hi : a+i < x) : k (a+i) = k (b+i) := by
  have := sub_of hab ex ab cd i (i+1) (by omega)
  rw [← Nat.add_assoc,← Nat.add_assoc,seg_single,seg_single] at this
  exact (List.cons.inj this).1

lemma bodd_sub (l : m ≤ a) : (a-m).bodd = (a.bodd ^^ m.bodd) := by
  have : (a-m+m).bodd = a.bodd := by rw [Nat.sub_add_cancel l]
  rw [← this,Nat.bodd_add]; cases (a-m).bodd <;> cases m.bodd <;> rfl

/-- One step needs one more letter and one more bit. -/
lemma Loc.step (h : Loc (m+1) a b) (d : Fin 3) : Loc m (Q d a) (Q d b) := by
  obtain ⟨s1,s2⟩ := h.parts
  obtain ⟨ha,hb,-,hp⟩ := h
  have e := bodd_of_phs hp
  have e1 := congrArg (E (a-(m+1)).bodd) s1
  have e2 := congrArg (E a.bodd) s2
  have q : (a-(m+1)).bodd = (b-(m+1)).bodd := by rw [bodd_sub ha,bodd_sub hb,e]
  rw [E_seg (by omega),q,E_seg (by omega)] at e1
  rw [E_seg (by omega),e,E_seg (by omega)] at e2
  have l1 := congrArg length e1
  have l2 := congrArg length e2
  rw [length_seg,length_seg] at l1 l2
  have g1 := SQ.P_add_ge (show a-(m+1) ≤ a by omega)
  have g2 := SQ.P_add_ge (show b-(m+1) ≤ b by omega)
  have g3 := SQ.P_add_ge (show a ≤ a+(m+1) by omega)
  have g4 := SQ.P_add_ge (show b ≤ b+(m+1) by omega)
  have pa := le_P a
  have pb := le_P b
  have big : seg (P (a-(m+1))) (P (a+(m+1))) = seg (P (b-(m+1))) (P (b+(m+1))) := by
    rw [← seg_append (show P (a-(m+1)) ≤ P a by omega) (by omega),
      ← seg_append (show P (b-(m+1)) ≤ P b by omega) (by omega),e1,e2]
  have hd := d.isLt
  refine ⟨by unfold Q; omega,by unfold Q; omega,?_,(undo (by omega) (by omega) e d m).2 hp⟩
  have := sub_of big (by omega) (by omega) (by omega) (Q d a-m-P (a-(m+1)))
    (Q d a+m-P (a-(m+1))) (by unfold Q; omega)
  unfold Q at this ⊢
  rwa [show P (a-(m+1))+(P a+d.val-1-m-P (a-(m+1))) = P a+d.val-1-m by omega,
    show P (a-(m+1))+(P a+d.val-1+m-P (a-(m+1))) = P a+d.val-1+m by omega,
    show P (b-(m+1))+(P a+d.val-1-m-P (a-(m+1))) = P b+d.val-1-m by omega,
    show P (b-(m+1))+(P a+d.val-1+m-P (a-(m+1))) = P b+d.val-1+m by omega] at this

lemma Loc.win (h : Loc (m+6) a b) : win a = win b := by
  obtain ⟨ha,hb,s,-⟩ := h
  funext i
  have hi := i.isLt
  have := letter_eq s (by omega) (by omega) (by omega) (m+i.val) (by omega)
  unfold Move.win
  rwa [show a-(m+6)+(m+i.val) = a-6+i.val by omega,
    show b-(m+6)+(m+i.val) = b-6+i.val by omega] at this

/-- The code read along w depends only on |w|+6 letters on each side and as many history bits. -/
theorem local_code (w : List (Fin 3)) (h : Loc (w.length+6) a b) : code w a = code w b := by
  induction w generalizing a b with
  | nil => rfl
  | cons d w ih =>
    rw [length_cons] at h
    have e : a.bodd = b.bodd := bodd_of_phs (n := w.length+1+5) h.2.2.2
    have h' : Loc (w.length+6+1) a b := by
      rwa [show w.length+6+1 = w.length+1+6 by omega]
    unfold code
    rw [ih (h'.step d),e,h.win]

/-- The code c can be read from coordinate i of the row r: some word of steps gives it at every
cut showing the same letters and history bits around i. -/
def Reads (r : Rw) (i : ℤ) (c : List Tag) :=
  ∃ w : List (Fin 3), ∀ a : ℕ, w.length+6 ≤ a → Ag (w.length+6) (rw a) (sh i r) → code w a = c

lemma loc_of_Ag (ha : m ≤ a) (hb : m ≤ b) (h : Ag m (rw a) (rw b)) : Loc m a b := by
  refine ⟨ha,hb,?_,?_⟩
  · have la : a+m = a-m+2*m := by omega
    have lb : b+m = b-m+2*m := by omega
    rw [la,lb,SQ.seg_eq_map,SQ.seg_eq_map]
    refine List.map_congr_left fun t ht => ?_
    rw [List.mem_range] at ht
    have := (h ((t : ℤ)-m) (Finset.mem_Icc.2 ⟨by omega,by omega⟩)).1
    unfold rw at this
    dsimp only at this
    rwa [show ((a : ℤ)+((t : ℤ)-m)).toNat = a-m+t by omega,
      show ((b : ℤ)+((t : ℤ)-m)).toNat = b-m+t by omega] at this
  · refine (phs_iff m).2 fun j hj => ?_
    have := (h 0 (Finset.mem_Icc.2 ⟨by omega,by omega⟩)).2 j (Finset.mem_range.2 hj)
    unfold rw at this
    simpa using this

/-- Every word of steps reads exactly one code at every coordinate of a hull row, and L has it. -/
theorem reads_one (h : r ∈ X) (i : ℤ) (w : List (Fin 3)) : ∃ c ∈ L, ∀ a : ℕ, w.length+6 ≤ a →
    Ag (w.length+6) (rw a) (sh i r) → code w a = c := by
  have hr := X_shift h i
  obtain ⟨b,lb,eb⟩ := hr (w.length+6) (w.length+6)
  have all : ∀ a : ℕ, w.length+6 ≤ a → Ag (w.length+6) (rw a) (sh i r) → code w a = code w b :=
    fun a la ea => local_code w (loc_of_Ag la lb (ea.trans eb.sym))
  refine ⟨code w b,fun N => ?_,all⟩
  obtain ⟨a,la,ea⟩ := hr (w.length+6) (max N (w.length+6))
  exact ⟨a,by omega,w,all a (by omega) ea⟩

lemma Reads.mem {c : List Tag} {i : ℤ} (h : r ∈ X) (hc : Reads r i c) : c ∈ L := by
  obtain ⟨w,hw⟩ := hc
  obtain ⟨c',m,hc'⟩ := reads_one h i w
  obtain ⟨a,la,ea⟩ := X_shift h i (w.length+6) (w.length+6)
  rw [← hw a la ea,hc' a la ea]; exact m

/-- No synchronizing code can be read anywhere on the row. -/
def Avoid (r : Rw) := ∀ i c, Syn c → ¬ Reads r i c

lemma avoid_closed : IsClosed {r | r ∈ X ∧ Avoid r} := by
  refine isClosed_of_closure_subset fun r hr => ?_
  refine ⟨closure_minimal
    (show {r | r ∈ X ∧ Avoid r} ⊆ X from fun s hs => hs.1) X_closed hr,fun i c hc ⟨w,hw⟩ => ?_⟩
  obtain ⟨s,hs,h⟩ := mem_closure_iff.1 hr _ (isOpen_Ag (w.length+6+i.natAbs) r)
    (show Ag _ r r from fun _ _ => ⟨rfl,fun _ _ => rfl⟩)
  exact h.2 i c hc ⟨w,fun a la ea => hw a la (ea.trans (Ag.shift i hs))⟩

lemma avoid_shift {r : Rw} : sh 1 r ∈ X ∧ Avoid (sh 1 r) ↔ r ∈ X ∧ Avoid r := by
  have fw : ∀ {r : Rw} (j : ℤ), Avoid r → Avoid (sh j r) := by
    intro r j h i c hc ⟨w,hw⟩
    refine h (i+j) c hc ⟨w,fun a la ea => hw a la ?_⟩
    rw [sh_sh]; exact ea
  constructor
  · rintro ⟨a,b⟩
    have a' := X_shift a (-1)
    have b' := fw (-1) b
    rw [sh_sh,show (-1 : ℤ)+1 = 0 by omega,sh_zero] at a' b'
    exact ⟨a',b'⟩
  · rintro ⟨a,b⟩; exact ⟨X_shift a 1,fw 1 b⟩

/-- The hypothesis of the claim. -/
def Hyp := ∀ Z ⊆ X, Mn Z → ∃ r ∈ Z, ∃ i c, Syn c ∧ Reads r i c

/-- Every row of the hull reads a synchronizing code. -/
lemma every_row (H : Hyp) (hr : r ∈ X) : ¬ Avoid r := by
  intro h
  obtain ⟨Z,hZ,mn⟩ := exists_min (Y := {r | r ∈ X ∧ Avoid r}) ⟨r,hr,h⟩ avoid_closed
    fun _ => avoid_shift
  obtain ⟨s,hs,i,c,hc,q⟩ := H Z (fun _ h => (hZ h).1) mn
  exact (hZ hs).2 i c hc q

/-- Late cuts are within a fixed distance of a synchronizing start. -/
lemma near (H : Hyp) : ∃ B, ∀ x ≥ B, ∃ y, y ≤ x+B ∧ x ≤ y+B ∧
    ∃ w : List (Fin 3), w.length ≤ B ∧ Syn (code w y) := by
  by_contra! g
  choose f lf hf using g
  obtain ⟨r,hr⟩ := limit_row (S := Set.range f) fun N => ⟨f N,⟨N,rfl⟩,lf N⟩
  have rX : r ∈ X := fun m N => by obtain ⟨a,-,l,e⟩ := hr m N; exact ⟨a,l,e⟩
  have no := every_row H rX
  unfold Avoid at no
  push Not at no
  obtain ⟨i,c,hc,w,hw⟩ := no
  obtain ⟨a,⟨B,rfl⟩,la,ea⟩ := hr (w.length+6+i.natAbs)
    ((Finset.range (w.length+6+i.natAbs)).sup f+1+w.length+6+i.natAbs)
  have big : w.length+6+i.natAbs ≤ B := by
    by_contra h
    have := Finset.le_sup (f := f) (Finset.mem_range.2 (by omega : B < w.length+6+i.natAbs))
    omega
  have q := hw ((f B : ℤ)+i).toNat (by omega) (by
    rw [← rw_shift (by omega)]; exact Ag.shift i ea)
  exact hf B _ (by omega) (by omega) w (by omega) (q ▸ hc)

/-- In n steps a cut reaches every cut of an interval of length 2n. -/
lemma reach (hx : 3 ≤ x) (n : ℕ) : ∃ l, x ≤ l ∧ ∀ y, l ≤ y → y ≤ l+2*n →
    ∃ w : List (Fin 3), w.length = n ∧ Qs w x = y := by
  induction n with
  | zero => exact ⟨x,le_rfl,fun y a b => ⟨[],rfl,by change x = y; omega⟩⟩
  | succ n ih =>
    obtain ⟨l,lx,hl⟩ := ih
    have pl := P_ge (by omega : 3 ≤ l)
    have pm := SQ.P_add_ge (show l ≤ l+2*n by omega)
    have one : ∀ z d, l ≤ z → z ≤ l+2*n → d < 3 →
        ∃ w : List (Fin 3), w.length = n+1 ∧ Qs w x = P z+d-1 := by
      intro z d a b c
      obtain ⟨w,e,q⟩ := hl z a b
      refine ⟨w++[⟨d,c⟩],by rw [length_append,e]; rfl,?_⟩
      rw [Qs_append,q]; rfl
    refine ⟨P l-1,by omega,fun y a b => ?_⟩
    obtain ⟨c,c1,c2⟩ := exists_run (y+1)
    have cl : l ≤ c := by
      by_contra h
      have := P_mono (show c+1 ≤ l by omega)
      omega
    by_cases h : c ≤ l+2*n
    · have s : P (c+1) = P c+val (k c) := P_succ _
      have v : val (k c) ≤ 2 := by cases k c <;> decide
      obtain ⟨w,e,q⟩ := one c (y+1-P c) cl h (by omega)
      exact ⟨w,e,q.trans (by omega)⟩
    · have := P_mono (show l+2*n ≤ c by omega)
      obtain ⟨w,e,q⟩ := one (l+2*n) (y+1-P (l+2*n)) (by omega) le_rfl (by omega)
      exact ⟨w,e,q.trans (by omega)⟩

/-- Every late cut reaches a synchronizing start in exactly B steps. -/
lemma useful (H : Hyp) : ∃ B, ∀ x ≥ B+3, ∃ w v : List (Fin 3), w.length = B ∧ v.length ≤ B ∧
    Syn (code v (Qs w x)) := by
  obtain ⟨B,hB⟩ := near H
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨l,lx,hl⟩ := reach (by omega : 3 ≤ x) B
  obtain ⟨y,a,b,v,lv,sv⟩ := hB (l+B) (by omega)
  obtain ⟨w,lw,q⟩ := hl y (by omega) (by omega)
  exact ⟨w,v,lw,lv,by rw [q]; exact sv⟩

/-- From every late cut some path has every prefix of its code in L. -/
lemma chain (H : Hyp) : ∃ A ≥ 3, ∀ a ≥ A, ∀ n, ∃ w : List (Fin 3), n ≤ w.length ∧
    code w a ∈ L := by
  obtain ⟨B,hB⟩ := useful H
  obtain ⟨A,hA⟩ := late_codes (3*B)
  refine ⟨A+B+3,by omega,fun a ha n => ?_⟩
  have main : ∃ w v : List (Fin 3), n ≤ w.length ∧ v.length ≤ B ∧ Syn (code v (Qs w a)) ∧
      code (w++v) a ∈ L := by
    induction n with
    | zero =>
      obtain ⟨w,v,lw,lv,s⟩ := hB a (by omega)
      exact ⟨w,v,by omega,lv,s,hA a (by omega) _ (by rw [length_append]; omega)⟩
    | succ n ih =>
      obtain ⟨w,v,lw,lv,s,m⟩ := ih
      have g1 := Qs_ge (by omega : 3 ≤ a) w
      have g2 := Qs_ge (by omega : 3 ≤ Qs w a) v
      obtain ⟨u,v',lu,lv',s'⟩ := hB (Qs v (Qs w a)) (by omega)
      have pos : v.length ≠ 0 := by
        intro z
        rw [length_eq_zero_iff] at z
        subst z
        exact s.1 rfl
      have m' := hA (Qs w a) (by omega) (v++(u++v')) (by
        rw [length_append,length_append]; omega)
      rw [code_append] at m m'
      have j := s.2.2 _ _ m m'
      refine ⟨w++(v++u),v',by rw [length_append,length_append]; omega,lv',?_,?_⟩
      · rw [Qs_append,Qs_append]; exact s'
      · rw [show w++(v++u)++v' = w++(v++(u++v')) by simp only [List.append_assoc],
          code_append,code_append,← List.append_assoc]
        exact j
  obtain ⟨w,v,l,-,-,m⟩ := main
  exact ⟨w++v,by rw [length_append]; omega,m⟩

/-- moving-cuts, first claim: one bound A serves every cut and every precision. -/
theorem copies (H : Hyp) : ∃ A, ∀ a ≥ A, ∀ h ≥ 1, ∀ N, ∃ x ≥ N,
    win x = win a ∧ phs h x = phs h a := by
  obtain ⟨A,A3,hA⟩ := chain H
  refine ⟨A,fun a ha h hh N => ?_⟩
  obtain ⟨w,lw,m⟩ := hA a ha h
  obtain ⟨x,lx,w',e⟩ := m (max N 3)
  obtain ⟨rfl,p,q⟩ := code_inj (by omega) (by omega) e
  exact ⟨x,by omega,q (by rintro rfl; rw [length_nil] at lw; omega),phs_le p lw⟩

/-- A code of L with a synchronizing factor is synchronizing. -/
lemma Syn.infix {v c : List Tag} (h : Syn v) (vc : v <:+: c) (hc : c ∈ L) : Syn c := by
  obtain ⟨p,q,rfl⟩ := vc
  refine ⟨fun z => h.1 ?_,hc,fun u w a b => ?_⟩
  · exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 z).1).2
  · have := h.2.2 (u++p) (q++w) (L_infix ⟨[],q,by simp only [nil_append,List.append_assoc]⟩ a)
      (L_infix ⟨p,[],by simp only [append_nil,List.append_assoc]⟩ b)
    simpa only [List.append_assoc] using this

/-- If no bound exists, some minimal subsystem avoids every synchronizing code, also as a factor of
a longer code. -/
theorem avoided (H : ¬ ∃ A, ∀ a ≥ A, ∀ h ≥ 1, ∀ N, ∃ x ≥ N, win x = win a ∧ phs h x = phs h a) :
    ∃ Z ⊆ X, Mn Z ∧ ∀ r ∈ Z, ∀ i c, Reads r i c → ∀ v, v <:+: c → ¬ Syn v := by
  have no := mt copies H
  unfold Hyp at no
  push Not at no
  obtain ⟨Z,hZ,mn,h⟩ := no
  exact ⟨Z,hZ,mn,fun r hr i c hc v hv s => h r hr i c (s.infix hv (hc.mem (hZ hr))) hc⟩

end Kol.Move
#print axioms Kol.Move.reads_one
#print axioms Kol.Move.copies
#print axioms Kol.Move.avoided
