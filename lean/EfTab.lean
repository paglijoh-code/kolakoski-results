import EfRunA
import EfRunB
import EfWords
import FrTab

/-! early-forks, §8: what the runs of the programs mean. -/
namespace Kol.Efn
open List Function Kol.Hist Kol.Fr Kol.Ef
variable {a b c d e f i j m n x y A B M N t : ℕ} {β γ : Type*}

/-! ### First occurrences -/

/-- The first place at which g has the value g x. -/
noncomputable def fst (g : ℕ → β) (x : ℕ) : ℕ := sInf {y | g y = g x}

lemma fst_spec (g : ℕ → β) (x : ℕ) : g (fst g x) = g x := Nat.sInf_mem (s := {y | g y = g x}) ⟨x,rfl⟩
lemma fst_min {g : ℕ → β} (h : g y = g x) : fst g x ≤ y := Nat.sInf_le h
lemma fst_le (g : ℕ → β) (x : ℕ) : fst g x ≤ x := fst_min rfl
lemma fst_iff {g : ℕ → β} : fst g x = fst g y ↔ g x = g y :=
  ⟨fun h => by rw [← fst_spec g x,h]; exact fst_spec g y,fun h => by unfold fst; rw [h]⟩
lemma fst_self {g : ℕ → β} : fst g x = x ↔ ∀ y < x, g y ≠ g x := by
  constructor
  · intro h y hy e; have := fst_min e; omega
  · intro h
    refine Nat.le_antisymm (fst_le g x) (not_lt.1 fun l => h _ l (fst_spec g x))
lemma fst_congr {g : ℕ → β} {h : ℕ → γ} (e : ∀ x y, g x = g y ↔ h x = h y) : fst g = fst h := by
  funext x; unfold fst; congr 1; ext y; exact e y x

lemma firstsGo_ok (g : ℕ → ℕ) : ∀ f i (m : Std.HashMap ℕ ℕ) acc,
    (∀ e j, m[e]? = some j ↔ j < i ∧ g j = e ∧ ∀ y < j, g y ≠ e) → acc.reverse = (range i).map (fst g) →
    firstsGo ((range' i f).map g) i m acc = (range (i+f)).map (fst g) := by
  intro f
  induction f with
  | zero => intro i m acc _ h; exact h
  | succ f ih =>
    intro i m acc hm h
    rw [range'_succ,map_cons]
    unfold firstsGo
    rw [show i+(f+1) = i+1+f by omega]
    rcases q : m[g i]? with _ | j
    · have new : ∀ y < i, g y ≠ g i := by
        intro y hy e
        have := (hm (g i) (fst g i)).2 ⟨(fst_min e).trans_lt hy,fst_spec g i,fun z hz e' => by
          have := fst_min e'; omega⟩
        rw [q] at this; exact absurd this (by simp)
      refine ih (i+1) _ _ (fun e j => ?_) ?_
      · rw [Std.HashMap.getElem?_insert]
        by_cases r : g i = e
        · rw [ite_eq_left (beq_iff_eq.2 r),Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨Nat.lt_succ_self _,r,fun y hy => by rw [← r]; exact new y hy⟩
          · rintro ⟨h1,h2,h3⟩
            by_contra ne
            exact new j (by omega) (h2.trans r.symm)
        · rw [ite_eq_right (fun s => r (beq_iff_eq.1 s)),hm]
          constructor
          · rintro ⟨h1,h2⟩; exact ⟨by omega,h2⟩
          · rintro ⟨h1,h2,h3⟩
            refine ⟨?_,h2,h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with s | rfl
            · exact s
            · exact absurd h2 r
      · rw [reverse_cons,h,range_succ,map_append,map_singleton,fst_self.2 new]
    · obtain ⟨h1,h2,h3⟩ := (hm _ _).1 q
      have e : fst g i = j := by
        refine Nat.le_antisymm (fst_min h2) (not_lt.1 fun l => h3 _ l (fst_spec g i))
      refine ih (i+1) _ _ (fun e' j' => ?_) ?_
      · rw [hm]
        constructor
        · rintro ⟨h1,h2⟩; exact ⟨by omega,h2⟩
        · rintro ⟨g1,g2,g3⟩
          refine ⟨?_,g2,g3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 g1 with s | rfl
          · exact s
          · exact absurd (h2.trans g2) (g3 j h1)
      · rw [reverse_cons,h,range_succ,map_append,map_singleton,e]

theorem firsts_ok (g : ℕ → ℕ) (N : ℕ) : firsts ((range N).map g) = (range N).map (fst g) := by
  unfold firsts
  rw [range_eq_range']
  have := firstsGo_ok g N 0 ∅ [] (fun e j => by simp) rfl
  rwa [Nat.zero_add,range_eq_range'] at this

/-! ### The scans -/

lemma conf_ok (F : ℕ → ℕ) : ∀ f x, conf ((range' x f).map F) x = some c →
    x ≤ c ∧ c < x+f ∧ F c%2 ≠ c%2 ∧ ∀ y, x ≤ y → y < c → F y%2 = y%2 := by
  intro f
  induction f with
  | zero => intro x h; exact absurd h (by simp [conf])
  | succ f ih =>
    intro x h
    rw [range'_succ,map_cons] at h
    unfold conf at h
    split_ifs at h with q
    · rw [Nat.beq_eq] at q
      obtain ⟨h1,h2,h3,h4⟩ := ih (x+1) h
      refine ⟨by omega,by omega,h3,fun y y1 y2 => ?_⟩
      rcases Nat.eq_or_lt_of_le y1 with rfl | s
      · exact q
      · exact h4 y s y2
    · rw [Nat.beq_eq] at q
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl,by omega,q,fun y _ _ => by omega⟩

lemma card_head (p : ℕ → Prop) [DecidablePred p] (x f : ℕ) : ((Finset.Ico x (x+(f+1))).filter p).card =
    (if p x then 1 else 0)+((Finset.Ico (x+1) (x+1+f)).filter p).card := by
  rw [← Finset.insert_Ico_add_one_left_eq_Ico (show x < x+(f+1) by omega),Finset.filter_insert,
    show x+(f+1) = x+1+f by omega]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp),Nat.add_comm]
  · rw [Nat.zero_add]

lemma cb_ok (F G : ℕ → ℕ) : ∀ f x A B c, f ≤ A → f ≤ B →
    cb f ((range' x A).map F) ((range' x B).map G) x c =
      c+((Finset.Ico x (x+f)).filter fun y => G y = y ∧ F y ≠ y).card := by
  intro f
  induction f with
  | zero => intro x A B c _ _; unfold cb; simp
  | succ f ih =>
    intro x A B c hA hB
    obtain ⟨A,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ A by omega)
    obtain ⟨B,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ B by omega)
    rw [range'_succ,range'_succ,map_cons,map_cons]
    unfold cb
    rw [ih _ _ _ _ (by omega) (by omega),card_head]
    have e : (Nat.beq (G x) x && !Nat.beq (F x) x) = true ↔ G x = x ∧ F x ≠ x := by
      rw [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq]
    by_cases q : G x = x ∧ F x ≠ x
    · rw [ite_eq_left (e.2 q),ite_eq_left q]; omega
    · rw [ite_eq_right (fun s => q (e.1 s)),ite_eq_right q]; omega

/-- A run of new entries begins at y. -/
def Beg (G : ℕ → ℕ) (y : ℕ) : Prop := G y = y ∧ (y = 0 ∨ G (y-1) ≠ y-1)

open Classical in
lemma cr_ok (G : ℕ → ℕ) : ∀ f x B b c, f ≤ B → (b = true ↔ x ≠ 0 ∧ G (x-1) = x-1) →
    cr f ((range' x B).map G) x b c = c+((Finset.Ico x (x+f)).filter (Beg G)).card := by
  intro f
  induction f with
  | zero => intro x B b c _ _; unfold cr; simp
  | succ f ih =>
    intro x B b c hB hb
    obtain ⟨B,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ B by omega)
    rw [range'_succ,map_cons]
    unfold cr
    rw [ih _ _ _ _ (by omega) (by rw [Nat.beq_eq,Nat.add_sub_cancel]; exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩),
      card_head]
    have e : (Nat.beq (G x) x && !b) = true ↔ Beg G x := by
      unfold Beg
      rw [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',← Bool.not_eq_true,hb]
      tauto
    by_cases q : Beg G x
    · rw [ite_eq_left (e.2 q),ite_eq_left q]; omega
    · rw [ite_eq_right (fun s => q (e.1 s)),ite_eq_right q]; omega

lemma cn_ok (G : ℕ → ℕ) : ∀ f x c, cn ((range' x f).map G) x c =
    c+((Finset.Ico x (x+f)).filter fun y => G y = y).card := by
  intro f
  induction f with
  | zero => intro x c; unfold cn; simp
  | succ f ih =>
    intro x c
    rw [range'_succ,map_cons]
    unfold cn
    rw [ih,card_head]
    by_cases q : G x = x
    · rw [ite_eq_left (Nat.beq_eq.symm ▸ q : Nat.beq (G x) x = true),ite_eq_left q]; omega
    · rw [ite_eq_right (fun s => q (Nat.beq_eq.mp s)),ite_eq_right q]; omega

/-- The number of new entries is the number of values. -/
lemma new_card (g : ℕ → β) (N : ℕ) : ((Finset.Ico 0 N).filter fun y => fst g y = y).card = (g '' {y | y < N}).ncard := by
  rw [← Set.ncard_coe_finset,← Set.InjOn.ncard_image (f := g)]
  · congr 1; ext v
    simp only [Set.mem_image,Finset.coe_filter,Finset.mem_Ico,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y,⟨h,-⟩,rfl⟩; exact ⟨y,h.2,rfl⟩
    · rintro ⟨y,h,rfl⟩
      exact ⟨fst g y,⟨⟨Nat.zero_le _,(fst_le g y).trans_lt h⟩,fst_iff.2 (fst_spec g y)⟩,fst_spec g y⟩
  · intro x hx y hy e
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hy).2
    rw [← h1,← h2]; exact fst_iff.2 e

/-! ### Words -/

/-- The letter after x, minus 1. -/
def kn (x : ℕ) : ℕ := if k x then 1 else 0
lemma kn_iff : kn x = kn y ↔ k x = k y := by unfold kn; cases k x <;> cases k y <;> simp

/-- The first cut with the word of n letters after x. -/
noncomputable def Fw (n : ℕ) : ℕ → ℕ := fst fun x => seg x (x+n)

/-- The list of the numbers for all cuts x with x+n ≤ M. -/
noncomputable def Fl (M n : ℕ) : List ℕ := (range (M+1-n)).map (Fw n)

lemma zip_range (h : ℕ → ℕ → ℕ) (F G : ℕ → ℕ) (hm : min A B = N) :
    zipWith h ((range A).map F) ((range B).map G) = (range N).map fun x => h (F x) (G x) := by
  subst hm
  refine ext_getElem (by simp) fun i h1 h2 => by simp

lemma drop_range (F : ℕ → ℕ) (M n : ℕ) : ((range M).map F).drop n = (range (M-n)).map fun x => F (n+x) := by
  refine ext_getElem (by simp) fun i h1 h2 => by simp

lemma Fl_one (M : ℕ) : firsts ((range M).map kn) = Fl M 1 := by
  rw [firsts_ok]; unfold Fl
  rw [Nat.add_sub_cancel]
  congr 1
  refine fst_congr fun x y => ?_
  rw [kn_iff,win_iff]
  exact ⟨fun h i hi => by rw [Nat.lt_one_iff.1 hi]; exact h,fun h => h 0 (by omega)⟩

lemma Fl_next (M n : ℕ) : next (Fl M n) (((range M).map kn).drop n) = Fl M (n+1) := by
  unfold next
  rw [drop_range]; unfold Fl
  rw [zip_range (N := M-n) _ _ _ (by omega),firsts_ok,show M+1-(n+1) = M-n by omega]
  congr 1
  refine fst_congr fun x y => ?_
  have l1 : kn (n+x) < 2 := by unfold kn; split_ifs <;> omega
  have l2 : kn (n+y) < 2 := by unfold kn; split_ifs <;> omega
  have : 2*Fw n x+kn (n+x) = 2*Fw n y+kn (n+y) ↔ Fw n x = Fw n y ∧ kn (n+x) = kn (n+y) := by omega
  rw [this,kn_iff]
  unfold Fw
  rw [fst_iff,win_iff,win_iff]
  constructor
  · rintro ⟨h1,h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with s | rfl
    · exact h1 i s
    · rwa [Nat.add_comm x,Nat.add_comm y]
  · intro h
    exact ⟨fun i hi => h i (by omega),by rw [Nat.add_comm n x,Nat.add_comm n y]; exact h n (by omega)⟩

lemma fst_local {g : ℕ → β} {h : ℕ → γ} (e : ∀ x < N, ∀ y < N, g x = g y ↔ h x = h y) :
    (range N).map (fst g) = (range N).map (fst h) := by
  refine map_congr_left fun x hx => ?_
  have hx := mem_range.1 hx
  have a := (fst_le g x).trans_lt hx
  have b := (fst_le h x).trans_lt hx
  exact Nat.le_antisymm (fst_min ((e _ b _ hx).2 (fst_spec h x))) (fst_min ((e _ a _ hx).1 (fst_spec g x)))

lemma mul_add_inj {p q p' q' : ℕ} (h : q < M) (h' : q' < M) : p*M+q = p'*M+q' ↔ p = p' ∧ q = q' := by
  constructor
  · intro e
    have m0 : 0 < M := by omega
    have a := congrArg (·/M) e
    have b := congrArg (·%M) e
    rw [Nat.mul_comm p,Nat.mul_comm p',Nat.mul_add_div m0,Nat.mul_add_div m0,Nat.div_eq_of_lt h,
      Nat.div_eq_of_lt h'] at a
    rw [Nat.mul_comm p,Nat.mul_comm p',Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt h'] at b
    exact ⟨a,b⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma Fl_dbl (hn : 1 ≤ n) : dbl M n (Fl M n) = Fl M (2*n) := by
  unfold dbl Fl
  rw [drop_range,zip_range (N := M+1-2*n) _ _ _ (by omega),firsts_ok]
  refine fst_local fun x hx y hy => ?_
  have l1 : Fw n (n+x) < M := (fst_le _ _).trans_lt (by omega)
  have l2 : Fw n (n+y) < M := (fst_le _ _).trans_lt (by omega)
  rw [mul_add_inj l1 l2]
  unfold Fw
  rw [fst_iff,fst_iff,win_iff,win_iff,win_iff]
  constructor
  · rintro ⟨h1,h2⟩ i hi
    by_cases s : i < n
    · exact h1 i s
    · have := h2 (i-n) (by omega)
      rwa [show n+x+(i-n) = x+i by omega,show n+y+(i-n) = y+i by omega] at this
  · intro h
    refine ⟨fun i hi => h i (by omega),fun i hi => ?_⟩
    have := h (n+i) (by omega)
    rwa [show x+(n+i) = n+x+i by omega,show y+(n+i) = n+y+i by omega] at this

/-- The runs of new edges in K₁…K_N (Section 7.2): cuts x < N-n at which the word of n+1 letters is
new, while the one at x-1 is not, or x = 0. -/
def Rw (n N : ℕ) : Set ℕ := {x | x < N-n ∧ (∀ y < x, seg y (y+(n+1)) ≠ seg x (x+(n+1))) ∧
  (x = 0 ∨ ∃ y < x-1, seg y (y+(n+1)) = seg (x-1) (x-1+(n+1)))}

lemma parity (h : ∀ y, y < c → Fw n y%2 = y%2) (hx : x < c) (hy : y < c) (e : seg x (x+n) = seg y (y+n)) :
    x.bodd = y.bodd := by
  have a := h x hx
  have b := h y hy
  have : Fw n x = Fw n y := (fst_iff (g := fun x => seg x (x+n))).2 e
  rw [this,b,Nat.mod_two_of_bodd,Nat.mod_two_of_bodd] at a
  cases p : x.bodd <;> cases q : y.bodd <;> simp_all

/-- What the first cut c with a wrong parity means. -/
lemma conf_L (h : conf (Fl M n) 0 = some c) : 1 ≤ c ∧ c < M+1-n ∧ L n = ((c+n-1:ℕ)+1:ℕ) ∧
    Bw n = Both n (c+n-1) := by
  unfold Fl at h
  rw [range_eq_range'] at h
  obtain ⟨-,h2,h3,h4⟩ := conf_ok _ _ _ h
  have c1 : 1 ≤ c := by
    refine Nat.pos_of_ne_zero fun z => h3 ?_
    have q : Fw n 0 = 0 := Nat.le_zero.1 (fst_le _ 0)
    rw [z,q]
  have w : L n = ((c+n-1:ℕ)+1:ℕ) := by
    rw [show c+n-1+1 = c+n by omega]
    refine le_antisymm (least_le ?_) (le_iInf₂ fun N hN => ?_)
    · have l := fst_le (fun x => seg x (x+n)) c
      refine ⟨Fw n c,c,Nat.add_le_add_right l n,le_rfl,fst_spec (fun x => seg x (x+n)) c,fun e => h3 ?_⟩
      rw [Nat.mod_two_of_bodd,Nat.mod_two_of_bodd,e]
    · obtain ⟨x,y,hx,hy,e,ne⟩ := hN
      rw [Nat.cast_le]
      by_contra! g
      exact ne (parity (fun y hy => h4 y (Nat.zero_le _) hy) (by omega) (by omega) e)
  exact ⟨c1,by omega,w,Bw_eq w⟩

/-- The branching words are counted by the cuts at which the edge is new and the word is not. -/
lemma both_card (n f : ℕ) : ((Finset.Ico 0 f).filter fun y => Fw (n+1) y = y ∧ Fw n y ≠ y).card =
    (Both n (f+n)).ncard := by
  have edge : ∀ x y, seg x (x+(n+1)) = seg y (y+(n+1)) ↔ seg x (x+n) = seg y (y+n) ∧ k (x+n) = k (y+n) := by
    intro x y
    rw [win_iff,win_iff]
    refine ⟨fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩,fun ⟨h1,h2⟩ i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with s | rfl
    · exact h1 i s
    · exact h2
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun x _ => seg x (x+n)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.1 hx
    rw [Finset.mem_Ico] at h1
    have a := fst_spec (fun x => seg x (x+n)) x
    have l := lt_of_le_of_ne (fst_le (fun x => seg x (x+n)) x) h3
    refine ⟨fst (fun x => seg x (x+n)) x,x,by omega,by omega,a,rfl,fun e => ?_⟩
    exact fst_self.1 h2 _ l ((edge _ _).2 ⟨a,e⟩)
  · have key : ∀ x y, x < y → Fw (n+1) y = y → Fw (n+1) x = x → Fw n x ≠ x → seg x (x+n) ≠ seg y (y+n) := by
      intro x y l h1 h2 h3 e
      have a := fst_spec (fun x => seg x (x+n)) x
      have l' := lt_of_le_of_ne (fst_le (fun x => seg x (x+n)) x) h3
      have b1 := fst_self.1 h2 _ l'
      have b2 := fst_self.1 h1 _ l
      have b3 := fst_self.1 h1 _ (l'.trans l)
      rw [ne_eq,edge] at b1 b2 b3
      have c1 := fun q => b1 ⟨a,q⟩
      have c2 := fun q => b2 ⟨e,q⟩
      have c3 := fun q => b3 ⟨a.trans e,q⟩
      revert c1 c2 c3
      cases k (fst (fun x => seg x (x+n)) x+n) <;> cases k (x+n) <;> cases k (y+n) <;> simp
    intro x y hx hy e
    obtain ⟨-,h2,h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨-,g2,g3⟩ := Finset.mem_filter.1 hy
    rcases lt_trichotomy x y with l | l | l
    · exact absurd e (key x y l g2 h2 h3)
    · exact l
    · exact absurd e.symm (key y x l h2 g2 g3)
  · rintro u ⟨x,y,hx,hy,rfl,e,ne⟩
    have half : ∀ x y, x < f → y < f → seg y (y+n) = seg x (x+n) → k (x+n) ≠ k (y+n) →
        Fw (n+1) x < Fw (n+1) y → ∃ z, ∃ _ : z ∈ ((Finset.Ico 0 f).filter fun y => Fw (n+1) y = y ∧ Fw n y ≠ y : Set ℕ),
          seg z (z+n) = seg x (x+n) := by
      intro x y hx hy e ne l
      have a := (edge _ _).1 (fst_spec (fun x => seg x (x+(n+1))) x)
      have b := (edge _ _).1 (fst_spec (fun x => seg x (x+(n+1))) y)
      refine ⟨Fw (n+1) y,Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _,
        (fst_le _ _).trans_lt hy⟩,fst_iff.2 (fst_spec (fun x => seg x (x+(n+1))) y),fun q => ?_⟩),b.1.trans e⟩
      exact fst_self.1 q _ l (a.1.trans (e.symm.trans b.1.symm))
    rcases lt_trichotomy (Fw (n+1) x) (Fw (n+1) y) with l | l | l
    · exact half x y (by omega) (by omega) e ne l
    · exact absurd ((edge _ _).1 ((fst_iff (g := fun x => seg x (x+(n+1)))).1 l)).2 ne
    · obtain ⟨z,hz,q⟩ := half y x (by omega) (by omega) e.symm ne.symm l
      exact ⟨z,hz,q.trans e⟩

lemma cb_L (h : conf (Fl M n) 0 = some c) : cb (c-1) (Fl M n) (Fl M (n+1)) 0 0 = bn n := by
  obtain ⟨h1,h2,-,h4⟩ := conf_L h
  unfold Fl bn
  rw [h4,range_eq_range',range_eq_range',cb_ok _ _ _ _ _ _ _ (by omega) (by omega),Nat.zero_add,Nat.zero_add,
    both_card,show c-1+n = c+n-1 by omega]

lemma cr_L (h : conf (Fl M n) 0 = some c) : cr (c-1) (Fl M (n+1)) 0 false 0 = (Rw n (c+n-1)).ncard := by
  classical
  obtain ⟨h1,h2,-,-⟩ := conf_L h
  unfold Fl
  rw [range_eq_range',cr_ok _ _ _ _ _ _ (by omega) (by simp),Nat.zero_add,Nat.zero_add,← Set.ncard_coe_finset]
  congr 1; ext x
  rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_Ico]
  unfold Beg Fw Rw
  rw [fst_self,ne_eq,fst_self,Set.mem_ofPred_eq]
  push Not
  rw [show c+n-1-n = c-1 by omega]
  constructor
  · rintro ⟨a,b⟩; exact ⟨a.2,b⟩
  · rintro ⟨a,b⟩; exact ⟨⟨Nat.zero_le _,a⟩,b⟩

/-- What a row of the second table says. -/
def SaysW (w : Row) : Prop := L w.n = w.L ∧ bn w.n = w.b ∧ (Rw w.n (w.L-1)).ncard = w.r

lemma check_ok {w : Row} (h : check (Fl M w.n) (Fl M (w.n+1)) w = true) : SaysW w := by
  unfold check at h
  rcases e : conf (Fl M w.n) 0 with _ | c
  · rw [e] at h; exact absurd h Bool.false_ne_true
  · rw [e] at h
    simp only [Bool.and_eq_true,Nat.beq_eq] at h
    rw [cb_L e,cr_L e] at h
    obtain ⟨h1,-,h3,-⟩ := conf_L e
    refine ⟨?_,h.1.2,?_⟩
    · rw [h3,← h.1.1]; congr 1; omega
    · rw [← h.1.1]; exact h.2

lemma big_ok : ∀ f n, 1 ≤ n → big M ((range M).map kn) f n (Fl M n) = true →
    ∀ i < f, ∀ w ∈ rows, w.n = n*2^i → SaysW w := by
  intro f
  induction f with
  | zero => intro n _ _ i hi; omega
  | succ f ih =>
    intro n hn h i hi w hw e
    unfold big at h
    rw [Bool.and_eq_true,Fl_dbl hn] at h
    rcases i with _ | i
    · rw [pow_zero,Nat.mul_one] at e
      subst e
      have h := h.1
      rw [ite_eq_left (any_eq_true.2 ⟨w,hw,Nat.beq_eq.mpr rfl⟩)] at h
      have h := all_eq_true.1 h w hw
      rw [Fl_next,Nat.beq_eq.mpr rfl,Bool.not_true,Bool.false_or] at h
      exact check_ok h
    · exact ih (2*n) (by omega) h.2 i (by omega) w hw (by rw [e,pow_succ]; ring)

lemma gen_eq (N : ℕ) : ∀ f x w a, Efn.gen N f x w a = Kol.RN.gen N f x w a := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro x w a
    unfold Efn.gen Kol.RN.gen
    split
    · rfl
    · exact ih _ _ _

lemma letters {N : ℕ} {a : ByteArray} (h : Efn.kbytes N = some a) : RN.Kb a (N+1) := by
  refine RN.kbytes_sound ?_
  unfold Efn.kbytes at h
  unfold Kol.RN.kbytes
  rwa [← gen_eq]

lemma get_k {N : ℕ} {a : ByteArray} (h : RN.Kb a N) (hx : x < N) : (a.get! x == 1) = k x := by
  rw [h x hx]; cases k x <;> rfl

lemma lets_ok {N : ℕ} {a : ByteArray} (h : RN.Kb a N) : ∀ x acc, x ≤ N → lets a x acc = (range x).map kn++acc := by
  intro x
  induction x with
  | zero => intros; rfl
  | succ x ih =>
    intro acc hx
    unfold lets
    rw [ih _ (by omega),get_k h (by omega),range_succ,map_append,append_assoc]; rfl

lemma ps_ok {N : ℕ} {a : ByteArray} (h : RN.Kb a N) : ∀ x acc, x ≤ N → ps a x acc = P x+acc := by
  intro x
  induction x with
  | zero => intro acc _; unfold ps; rw [P_zero,Nat.zero_add]
  | succ x ih =>
    intro acc hx
    unfold ps
    rw [ih _ (by omega),get_k h (by omega),P_succ]; unfold val; omega

lemma big_test (h : testBig M = true) : ∀ i < 13, ∀ w ∈ rows, w.n = 1*2^i → SaysW w := by
  unfold testBig at h
  rcases e : Efn.kbytes M with _ | a
  · rw [e] at h; exact absurd h Bool.false_ne_true
  · rw [e] at h
    dsimp only at h
    rw [lets_ok (letters e) _ _ (Nat.le_succ _),append_nil,Fl_one] at h
    exact big_ok 13 1 le_rfl h

/-- early-forks, §8, second table: L(n), b(n) and the runs of Section 7.2 with N = L(n)-1. -/
theorem word_table : ∀ w ∈ rows, SaysW w := by
  have p : ∀ w ∈ rows, ∃ i < 13, w.n = 1*2^i := by decide +kernel
  intro w hw
  obtain ⟨i,hi,e⟩ := p w hw
  exact big_test run_big i hi w hw e

lemma small_ok {T : Option ℕ} : ∀ f n s, small T f (Fl M n) (((range M).map kn).drop n) s = true →
    (∀ i, n ≤ i → i < n+f → L i ≠ ⊤ ∧ bn i ≤ 6) ∧ ∀ t ∈ T, s+∑ i ∈ Finset.Ico n (n+f), bn i = t := by
  intro f
  induction f with
  | zero =>
    intro n s h
    refine ⟨fun i _ _ => by omega,?_⟩
    rintro t rfl
    unfold small at h
    simpa using h
  | succ f ih =>
    intro n s h
    unfold small at h
    dsimp only at h
    rcases e : conf (Fl M n) 0 with _ | c
    · rw [e] at h; exact absurd h Bool.false_ne_true
    · rw [e] at h
      dsimp only at h
      rw [Fl_next,cb_L e,Bool.and_eq_true,Nat.ble_eq,tail_drop] at h
      obtain ⟨a,b⟩ := ih (n+1) _ h.2
      refine ⟨fun i h1 h2 => ?_,fun t ht => ?_⟩
      · rcases Nat.eq_or_lt_of_le h1 with rfl | l
        · exact ⟨by rw [(conf_L e).2.2.1]; exact ENat.natCast_ne_top _,h.1⟩
        · exact a i l (by omega)
      · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega),← Nat.add_assoc,show n+(f+1) = n+1+f by omega]
        exact b t ht

lemma small_test {f : ℕ} {T : Option ℕ} (h : testSmall M f T = true) :
    (∀ i, 3 ≤ i → i < 3+f → L i ≠ ⊤ ∧ bn i ≤ 6) ∧ ∀ t ∈ T, ∑ i ∈ Finset.Ico 3 (3+f), bn i = t := by
  unfold testSmall at h
  rcases e : Efn.kbytes M with _ | a
  · rw [e] at h; exact absurd h Bool.false_ne_true
  · rw [e] at h
    dsimp only at h
    rw [lets_ok (letters e) _ _ (by omega),append_nil,Fl_one,Fl_next,Fl_next] at h
    have := small_ok f 3 0 h
    rwa [Nat.zero_add] at this

/-- §8: b(n) ≤ 6 for 3 ≤ n ≤ 2100. -/
theorem b_le_six (h1 : 3 ≤ n) (h2 : n ≤ 2100) : L n ≠ ⊤ ∧ bn n ≤ 6 := (small_test run_long).1 n h1 (by omega)
/-- §8: the sum of b(n) for 3 ≤ n ≤ 700 is 549; the mean is 549/698 = 0.786…. -/
theorem b_sum : ∑ i ∈ Finset.Ico 3 701, bn i = 549 := (small_test run_small).2 549 rfl

/-! ### D_j and the first table -/

lemma chain_ok {N : ℕ} {a : ByteArray} (h : RN.Kb a N) : ∀ l i, (∀ d ∈ l, d ≤ N) → chainD a l = true →
    l.getD 0 (Ds i) = Ds i → ∀ j < l.length, l.getD j 0 = Ds (i+j)
  | [],_,_,_,_ => fun j hj => absurd hj (by simp)
  | [d],i,_,_,h0 => fun j hj => by
    rw [length_singleton] at hj
    obtain rfl : j = 0 := by omega
    exact h0
  | d::e::l,i,hl,hc,h0 => fun j hj => by
    have h0 : d = Ds i := h0
    unfold chainD at hc
    rw [Bool.and_eq_true,Nat.beq_eq,ps_ok h _ _ (hl d mem_cons_self),Nat.add_zero] at hc
    rcases j with _ | j
    · exact h0
    · have := chain_ok h (e::l) (i+1) (fun d hd => hl d (mem_cons_of_mem _ hd)) hc.2
        (by change e = Ds (i+1); rw [Ds_succ,← h0,← hc.1]; rfl) j (by simpa using hj)
      rw [show i+(j+1) = i+1+j by omega]; exact this

lemma D_test (h : testD M = true) : ∀ j < Dl.length, Dl.getD j 0 = Ds j := by
  unfold testD at h
  rcases e : Efn.kbytes M with _ | a
  · rw [e] at h; exact absurd h Bool.false_ne_true
  · rw [e] at h
    dsimp only at h
    rw [Bool.and_eq_true,all_eq_true] at h
    intro j hj
    have := chain_ok (letters e) Dl 0 (fun d hd => (Nat.le_of_ble_eq_true (h.1 d hd)).trans (Nat.le_succ _)) h.2 rfl j hj
    rwa [Nat.zero_add] at this

/-- D₀, …, D₂₅. -/
theorem D_table : ∀ j < 26, Dl.getD j 0 = Ds j := D_test run_D

lemma en_all {M : ℕ} (h : Frn.kbytes M = some a') : (Frn.go (Frn.tab 20) a' M 0 0 []).reverse = (range M).map en := by
  have g := go_ok (Kol.Fr.letters h) M 0 (by omega)
  rw [cd_at_zero,Nat.zero_add,range_zero,reverse_nil,map_nil] at g
  rw [g,← map_reverse,reverse_reverse]

lemma part_ok (h : x+n ≤ M) (ht : t ≤ 35) : part ((range M).map en) t x n = (range n).map fun i => cd t (x+i) := by
  unfold part
  rw [drop_range,← map_take,take_range,map_map]
  rw [show min n (M-x) = n by omega]
  refine map_congr_left fun i _ => ?_
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le ht
  rw [show 36-t = s+1 by omega]
  exact en_div hs.symm _

/-- What a row of the first table says, with B_t from `Kol.Fr.table`. -/
def SaysC (w : Cut) : Prop := ft w.t = w.f ∧ Kol.Ef.J w.t = w.j ∧ rt w.t = w.r

lemma strings {r q D : ℕ} (d : Ds q = D) (h : cn (firsts ((range (D+1)).map fun i => cd t (0+i))) 0 0 = r) :
    ((phs t) '' {p | p ≤ Ds q}).ncard = r := by
  rw [firsts_ok,range_eq_range',cn_ok,Nat.zero_add,Nat.zero_add,new_card] at h
  have inj : Set.InjOn cdl ((phs t) '' {p | p ≤ Ds q}) := by
    rintro u ⟨x,-,rfl⟩ v ⟨y,-,rfl⟩ e
    exact cdl_inj (by rw [length_phs,length_phs]) e
  rw [← h,← inj.ncard_image,Set.image_image,d]
  congr 1
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨x,Nat.lt_succ_of_le hx,by dsimp only; rw [Nat.zero_add]; rfl⟩
  · rintro ⟨x,hx,rfl⟩; exact ⟨x,Nat.le_of_lt_succ hx,by dsimp only; rw [Nat.zero_add]; rfl⟩

theorem cut_test (h : cutTest M = true) (hM : 8743 ≤ M) : ((phs 20) '' {p | p ≤ Ds 20}).ncard = 8726 ∧
    ∀ w ∈ cutRows, ft w.t = w.f → 1 ≤ w.f → rt w.t = w.r := by
  classical
  unfold cutTest at h
  rcases e : Frn.kbytes M with _ | a
  · rw [e] at h; exact absurd h Bool.false_ne_true
  rw [e] at h
  dsimp only at h
  rw [en_all e,Bool.and_eq_true,Nat.beq_eq,all_eq_true] at h
  constructor
  · have h := h.1
    rw [part_ok (Nat.zero_add 8743 ▸ hM) (show 20 ≤ 35 by omega)] at h
    exact strings (D_table 20 (by omega)).symm h
  · intro w hw hf f1
    have h := h.2 w hw
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    obtain ⟨⟨h1,h2⟩,h3⟩ := h
    rw [part_ok (by omega) h2,firsts_ok,range_eq_range',cr_ok _ _ _ _ _ _ le_rfl (by simp),Nat.zero_add,
      Nat.zero_add] at h3
    rw [← h3,← Set.ncard_coe_finset]
    have mk : ∀ i, Mk w.t (i+1) ↔ i < w.f-1 ∧ fst (fun i => cd w.t (1+i)) i = i := by
      intro i
      unfold Mk
      rw [hf,Nat.cast_lt,fst_self]
      constructor
      · rintro ⟨-,b,c⟩
        exact ⟨by omega,fun y hy q => c (1+y) (by omega) (by omega) (by rw [Nat.add_comm i]; exact cd_iff.1 q)⟩
      · rintro ⟨b,c⟩
        refine ⟨by omega,by omega,fun q q1 q2 r => c (q-1) (by omega) ?_⟩
        rw [cd_iff,show 1+(q-1) = q by omega,Nat.add_comm 1]; exact r
    unfold rt
    refine Eq.symm (Set.ncard_congr (fun i _ => i+1) ?_ (fun i j _ _ q => by omega) ?_)
    · intro i hi
      obtain ⟨g1,g2,g3⟩ := Finset.mem_filter.1 hi
      have g1 := (Finset.mem_Ico.1 g1).2
      refine ⟨(mk i).2 ⟨g1,g2⟩,?_⟩
      rcases i with _ | i
      · exact fun q => absurd q.1 (by omega)
      · exact fun q => (g3.resolve_left (by omega)) ((mk i).1 q).2
    · rintro p ⟨g1,g2⟩
      have p1 := g1.1
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' p1
      obtain ⟨m1,m2⟩ := (mk i).1 g1
      refine ⟨i,Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _,m1⟩,m2,?_⟩),rfl⟩
      rcases i with _ | i
      · exact Or.inl rfl
      · exact Or.inr fun q => g2 ((mk i).2 ⟨by omega,q⟩)

theorem cut_run : ((phs 20) '' {p | p ≤ Ds 20}).ncard = 8726 ∧
    ∀ w ∈ cutRows, ft w.t = w.f → 1 ≤ w.f → rt w.t = w.r := cut_test run_cut (by omega)

/-- early-forks, §8, first table for all 1 ≤ t ≤ 30: f_t, J_t, r_t. -/
theorem cut_table : ∀ w ∈ cutRows, SaysC w := by
  have m : ∀ w ∈ cutRows, (∃ v ∈ Frn.rows, v.t = w.t ∧ v.f = w.f) ∧ 1 ≤ w.f ∧ 1 ≤ w.j ∧ w.j < 26 ∧
      w.f ≤ Dl.getD w.j 0 ∧ Dl.getD (w.j-1) 0 < w.f := by decide +kernel
  intro w hw
  obtain ⟨⟨v,hv,e1,e2⟩,f1,j1,j2,a,b⟩ := m w hw
  have hf : ft w.t = w.f := by rw [← e1,← e2]; exact (Kol.Fr.table v hv).2.1
  refine ⟨hf,?_,cut_run.2 w hw hf f1⟩
  rw [D_table _ j2] at a
  rw [D_table _ (by omega)] at b
  refine le_antisymm (least_le (show ft w.t ≤ (Ds w.j:ℕ) by rw [hf]; exact Nat.cast_le.2 a)) (le_iInf₂ fun N hN => ?_)
  change ft w.t ≤ _ at hN
  rw [hf,Nat.cast_le] at hN
  rw [Nat.cast_le]
  by_contra! g
  have := Ds_mono (show N ≤ w.j-1 by omega)
  omega

lemma cut_has (h1 : 1 ≤ t) (h2 : t ≤ 30) : ∃ w ∈ cutRows, w.t = t := by
  have e : cutRows.map Cut.t = (range 30).map (·+1) := by decide +kernel
  have : t ∈ cutRows.map Cut.t := by rw [e]; exact mem_map.2 ⟨t-1,mem_range.2 (by omega),by omega⟩
  exact mem_map.1 this

/-- §8, first item: J_t ≤ t+1, 0.66 < J_t/t ≤ 1.25, r_t ≤ 5, B_t ≤ 4, and J_t ≤ t for t ≥ 9;
1 ≤ f_t/2^{t/2} < 8. -/
theorem cut_facts (h1 : 1 ≤ t) (h2 : t ≤ 30) : ∃ f j : ℕ, ft t = f ∧ Kol.Ef.J t = j ∧ j ≤ t+1 ∧ 66*t < 100*j ∧ 4*j ≤ 5*t ∧
    (9 ≤ t → j ≤ t) ∧ rt t ≤ 5 ∧ (Bt t).ncard ≤ 4 ∧ 2^t ≤ f^2 ∧ f^2 < 64*2^t := by
  have m : ∀ w ∈ cutRows, w.j ≤ w.t+1 ∧ 66*w.t < 100*w.j ∧ 4*w.j ≤ 5*w.t ∧ (9 ≤ w.t → w.j ≤ w.t) ∧ w.r ≤ 5 ∧
      2^w.t ≤ w.f^2 ∧ w.f^2 < 64*2^w.t := by decide +kernel
  have m' : ∀ w ∈ Frn.rows, w.b ≤ 4 := by decide +kernel
  obtain ⟨w,hw,rfl⟩ := cut_has h1 h2
  obtain ⟨v,hv,e⟩ := has_row h1 (h2.trans (by omega))
  obtain ⟨a1,a2,a3⟩ := cut_table w hw
  obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := m w hw
  refine ⟨w.f,w.j,a1,a2,b1,b2,b3,b4,a3.trans_le b5,?_,b6,b7⟩
  rw [← e,(Kol.Fr.table v hv).2.2]; exact m' v hv

/-- §8: the sums of r_t and B_t for t ≤ 30 are 53 and 25; the means are 1.77 and 0.83. -/
theorem cut_means : ∑ i ∈ Finset.range 30, rt (i+1) = 53 ∧ ∑ i ∈ Finset.range 30, (Bt (i+1)).ncard = 25 := by
  have a : ∀ w ∈ cutRows, rt w.t = w.r := fun w hw => (cut_table w hw).2.2
  have b : ∀ w ∈ Frn.rows, (Bt w.t).ncard = w.b := fun w hw => (Kol.Fr.table w hw).2.2
  unfold cutRows at a
  unfold Frn.rows at b
  simp only [mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at a b
  constructor
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,a]
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,b]

/-- §8: the 8743 cuts 0, …, D₂₀ have 8726 different strings of 20 digits. -/
theorem strings_20 : Ds 20 = 8742 ∧ vn 20 20 = 8726 := ⟨(D_table 20 (by omega)).symm,cut_run.1⟩

end Kol.Efn
#print axioms Kol.Efn.word_table
#print axioms Kol.Efn.cut_facts
