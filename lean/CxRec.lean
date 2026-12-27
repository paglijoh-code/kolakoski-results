import KolakoskiCore.DZLR
import KolakoskiCore.BarrierAssemble
import KolakoskiCore.MarkedRep

/-! complexity-exponent, section 2: padded words, records, their sizes, and blocks under one
expansion (Lemma 2.1). Letters are bits, 2 = true. -/
namespace Kol.CX
open List IG
variable {a b c e : Bool} {i j m n h : ℕ} {p q u v w x y : List Bool}

/-- The padded word J_e(w): runs of lengths w₁, w₂, …, with one letter more on each side; the last
letter is e. -/
def Pd (e : Bool) (w : List Bool) : List Bool :=
  E (!(e ^^ w.length.bodd)) (false :: (w ++ [false]))

lemma Pd_eq (e : Bool) (w : List Bool) :
    Pd e w = (!(e ^^ w.length.bodd)) :: (E (e ^^ w.length.bodd) w ++ [e]) := by
  have : (e ^^ w.length.bodd ^^ w.length.bodd) = e := by
    cases e <;> cases w.length.bodd <;> rfl
  rw [Pd,E,E_append,Bool.not_not,this]; rfl

lemma length_Pd (e : Bool) (w : List Bool) : (Pd e w).length = valsum w+2 := by
  rw [Pd_eq]; simp [length_E]

lemma Pd_noTriple (e : Bool) (w : List Bool) : NoTriple (Pd e w) := (BT.noTriple_E _ _).1

lemma Pd_inj (h : Pd e u = Pd c v) : e = c ∧ u = v := by
  rw [Pd_eq,Pd_eq,cons_eq_cons] at h
  obtain ⟨h1,h2⟩ := h
  obtain ⟨h3,h4⟩ := append_inj' h2 rfl
  have h1 := Bool.not_inj h1
  rw [h1] at h3
  exact ⟨by simpa using h4,MR.E_inj _ _ _ h3⟩

/-- The word M(p) of a record p. New letters are added on the left. -/
def Mk : List Bool → List Bool
  | [] => []
  | e :: p => Pd e (Mk p)

/-- The size Y(p) = |M(p)|+4. -/
def Y (p : List Bool) : ℕ := (Mk p).length+4

lemma Mk_noTriple : ∀ p, NoTriple (Mk p)
  | [] => trivial
  | e :: p => Pd_noTriple e (Mk p)

lemma Mk_inj : ∀ p q, Mk p = Mk q → p = q
  | [], [], _ => rfl
  | [], e :: q, h => by have := congrArg length h; rw [Mk,Mk,length_Pd] at this; simp at this
  | e :: p, [], h => by have := congrArg length h; rw [Mk,Mk,length_Pd] at this; simp at this
  | e :: p, c :: q, h => by
    obtain ⟨h1,h2⟩ := Pd_inj h
    rw [h1,Mk_inj p q h2]

lemma counts (h : NoTriple w) : w.length/3 ≤ w.count true ∧ w.count true+w.length/3 ≤ w.length := by
  have a := count_ge true w h
  have b := count_ge false w h
  have c := count_true_add_count_false w
  omega

/-- (2.1), first formula. -/
lemma Y_cons (e : Bool) (p : List Bool) : Y (e :: p) = Y p+2+(Mk p).count true := by
  rw [Y,Mk,length_Pd,valsum_eq,Y]; omega

/-- (2.1), the bounds 4/3 and 5/3. -/
lemma Y_step (e : Bool) (p : List Bool) : 4*Y p ≤ 3*Y (e :: p) ∧ 3*Y (e :: p) ≤ 5*Y p := by
  have := counts (Mk_noTriple p)
  rw [Y_cons]; unfold Y; omega

/-- (2.1), last formula. -/
lemma Y_pair (a b : Bool) (p : List Bool) :
    Y (a :: false :: p)+Y (b :: true :: p) = 3*Y (a :: p) := by
  have l (e : Bool) : Y (e :: p) = Y (a :: p) := by rw [Y_cons,Y_cons]
  have c : (Mk (false :: p)).count true+(Mk (true :: p)).count true = (Mk (false :: p)).length := by
    have : Mk (true :: p) = comp (Mk (false :: p)) := by
      rw [Mk,Mk,Pd,Pd,← E_not]; congr 1; cases (Mk p).length.bodd <;> rfl
    rw [this,← count_true_add_count_false (Mk (false :: p))]
    congr 1
    rw [comp,count,count,countP_map]
    refine countP_congr fun x _ => ?_
    cases x <;> simp
  have l1 := l false
  have l2 := l true
  have l3 : Y (false :: p) = (Mk (false :: p)).length+4 := rfl
  rw [Y_cons a (false :: p),Y_cons b (true :: p)]; omega

lemma Y_ge (p : List Bool) : 4 ≤ Y p := Nat.le_add_left _ _

/-- 4(4/3)^k ≤ Y(p) ≤ 4(5/3)^k. -/
lemma Y_pow (p : List Bool) :
    4*(4/3 : ℝ)^p.length ≤ Y p ∧ (Y p : ℝ) ≤ 4*(5/3 : ℝ)^p.length := by
  induction p with
  | nil => simp [Y,Mk]
  | cons e p ih =>
    obtain ⟨a,b⟩ := Y_step e p
    have a : (4 : ℝ)*Y p ≤ 3*Y (e :: p) := by exact_mod_cast a
    have b : (3 : ℝ)*Y (e :: p) ≤ 5*Y p := by exact_mod_cast b
    rw [length_cons,pow_succ,pow_succ]
    constructor <;> linarith [ih.1,ih.2]

/-- Descendants grow. -/
lemma Y_append (b v : List Bool) :
    (4/3 : ℝ)^b.length*Y v ≤ Y (b ++ v) ∧ (Y (b ++ v) : ℝ) ≤ (5/3 : ℝ)^b.length*Y v := by
  induction b with
  | nil => simp
  | cons e u ih =>
    obtain ⟨a,b⟩ := Y_step e (u ++ v)
    have a : (4 : ℝ)*Y (u ++ v) ≤ 3*Y (e :: (u ++ v)) := by exact_mod_cast a
    have b : (3 : ℝ)*Y (e :: (u ++ v)) ≤ 5*Y (u ++ v) := by exact_mod_cast b
    rw [length_cons,pow_succ,pow_succ,cons_append]
    constructor <;> linarith [ih.1,ih.2]

/-! ### Blocks -/

/-- The block of w after its first i letters is u. -/
def At (w : List Bool) (i : ℕ) (u : List Bool) : Prop := ∃ x y, w = x ++ u ++ y ∧ x.length = i

lemma At.le (h : At w i u) : i+u.length ≤ w.length := by
  obtain ⟨x,y,rfl,rfl⟩ := h
  simp only [length_append]; omega

lemma At.infix (h : At w i u) : u <:+: w := by
  obtain ⟨x,y,rfl,-⟩ := h; exact ⟨x,y,rfl⟩

lemma E_last (b : Bool) (x : List Bool) :
    ∃ r, E b (false :: x) = r ++ [b ^^ x.length.bodd] := by
  rcases eq_nil_or_concat' x with rfl | ⟨x,c,rfl⟩
  · exact ⟨[],by cases b <;> rfl⟩
  · obtain ⟨r,hr⟩ := DZ.Cy.E_snoc_last b c (false :: x)
    exact ⟨r,by rw [← cons_append,hr]; simp⟩

lemma E_first (b : Bool) (y : List Bool) : ∃ r, E b (y ++ [false]) = b :: r := by
  cases y with
  | nil => exact ⟨[],rfl⟩
  | cons c y => exact DZ.Cy.E_cons_head b c _

/-- Lemma 2.1(i), (ii): the image of a block in the padded word, with its last letter. -/
lemma At.pad (H : At w i u) (e : Bool) :
    At (Pd e w) (valsum (w.take i)) (Pd (e ^^ (w.length-i-u.length).bodd) u) := by
  obtain ⟨x,y,rfl,rfl⟩ := H
  have ly : (x ++ u ++ y).length-x.length-u.length = y.length := by simp only [length_append]; omega
  have tk : (x ++ u ++ y).take x.length = x := by rw [append_assoc,take_left]
  rw [ly,tk]
  set c := e ^^ (x ++ u ++ y).length.bodd
  have ce : c = (e ^^ (x.length.bodd ^^ u.length.bodd ^^ y.length.bodd)) := by
    simp only [c,length_append,Nat.bodd_add]
  obtain ⟨r,hr⟩ := E_last (!c) x
  obtain ⟨t,ht⟩ := E_first (e ^^ y.length.bodd) y
  refine ⟨r,t,?_,?_⟩
  · rw [Pd_eq (e ^^ y.length.bodd) u,Pd,
      show false :: (x ++ u ++ y ++ [false]) = (false :: x) ++ (u ++ (y ++ [false])) by simp,
      E_append,E_append,hr]
    have g1 : ((!c) ^^ (false :: x).length.bodd) = (e ^^ y.length.bodd ^^ u.length.bodd) := by
      rw [ce,length_cons,Nat.bodd_succ]
      cases e <;> cases x.length.bodd <;> cases y.length.bodd <;> cases u.length.bodd <;> rfl
    have g2 : (e ^^ y.length.bodd ^^ u.length.bodd ^^ u.length.bodd) = (e ^^ y.length.bodd) := by
      cases e <;> cases y.length.bodd <;> cases u.length.bodd <;> rfl
    have g3 : ((!c) ^^ x.length.bodd) = !(e ^^ y.length.bodd ^^ u.length.bodd) := by
      rw [ce]
      cases e <;> cases x.length.bodd <;> cases y.length.bodd <;> cases u.length.bodd <;> rfl
    rw [g1,g2,ht,g3]; simp
  · have := congrArg length hr
    rw [length_E,length_append] at this
    simp only [valsum,map_cons,sum_cons,val,length_cons,length_nil] at this ⊢
    simp at this ⊢; omega

lemma NoTriple.left : ∀ {u v : List Bool}, NoTriple (u ++ v) → NoTriple u
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [_,_], _, _ => trivial
  | _ :: _ :: _ :: _, _, h => ⟨h.1,NoTriple.left h.2⟩

/-- Lemma 2.1(iii): blocks that are at least 6 letters apart stay at least 6 letters apart. -/
lemma At.apart (nt : NoTriple w) (H : At w i u) (h : i+u.length+6 ≤ j) (hj : j ≤ w.length) :
    valsum (w.take i)+(valsum u+2)+6 ≤ valsum (w.take j) := by
  obtain ⟨x,y,rfl,rfl⟩ := H
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show x.length+u.length ≤ j by omega)
  have tk : (x ++ u ++ y).take x.length = x := by rw [append_assoc,take_left]
  have tj : (x ++ u ++ y).take (x.length+u.length+t) = x ++ u ++ y.take t := by
    rw [← length_append,take_length_add_append]
  rw [tk,tj,valsum_append,valsum_append]
  have ny : NoTriple y := by
    have := BC.noTriple_drop (x ++ u).length nt
    rwa [drop_left] at this
  have nt : NoTriple (y.take t) := NoTriple.left (v := y.drop t) (by rwa [take_append_drop])
  have c := (counts nt).1
  have l : (y.take t).length = t := by
    rw [length_take]; simp only [length_append] at hj; omega
  rw [valsum_eq (y.take t)]; omega

/-! ### Images of the empty blocks under a history -/

/-- The image of the empty block after the first i letters of M(v) in M(bv): its place and its
record. -/
def img (v : List Bool) (i : ℕ) : List Bool → ℕ × List Bool
  | [] => (i,[])
  | c :: b => (valsum ((Mk (b ++ v)).take (img v i b).1),
      (c ^^ ((Mk (b ++ v)).length-(img v i b).1-(Mk (img v i b).2).length).bodd) :: (img v i b).2)

lemma img_at (h : i ≤ (Mk v).length) :
    ∀ b, At (Mk (b ++ v)) (img v i b).1 (Mk (img v i b).2)
  | [] => ⟨(Mk v).take i,(Mk v).drop i,by simp [img,Mk],by simpa [img] using h⟩
  | c :: b => (img_at h b).pad c

lemma img_length : ∀ b, (img v i b).2.length = b.length
  | [] => rfl
  | _ :: b => congrArg (·+1) (img_length b)

/-- For a fixed block the record of the image determines the history. -/
lemma img_inj : ∀ b c, (img v i b).2 = (img v i c).2 → b = c
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [img] at h
  | _ :: _, [], h => by simp [img] at h
  | a :: b, c :: d, h => by
    simp only [img,cons_eq_cons] at h
    obtain rfl := img_inj b d h.2
    have := h.1
    simp only [Bool.xor_left_inj] at this
    rw [this]

lemma img_apart (h : i+6 ≤ j) (hj : j ≤ (Mk v).length) : ∀ b,
    (img v i b).1+(Mk (img v i b).2).length+6 ≤ (img v j b).1
  | [] => by simpa [img,Mk] using h
  | c :: b => by
    have ih := img_apart h hj b
    have r := (img_at hj b).le
    have := At.apart (Mk_noTriple (b ++ v)) (img_at (show i ≤ _ by omega) b) ih (by omega)
    simp only [img,Mk,length_Pd]; exact this

/-- Total length of blocks in a row. -/
lemma sum_blocks (f l : ℕ → ℕ) (m : ℕ) (h : ∀ i, i+1 < m+1 → f i+l i ≤ f (i+1)) :
    ∑ i ∈ Finset.range (m+1), l i ≤ f m+l m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have := ih fun i hi => h i (by omega)
    have := h m (by omega)
    omega

/-- The images of the marks 0, 6, 12, … are disjoint blocks of M(bv). -/
lemma sum_images (v b : List Bool) :
    ∑ i ∈ Finset.range ((Mk v).length/6+1), (Mk (img v (6*i) b).2).length ≤
      (Mk (b ++ v)).length := by
  refine (sum_blocks (fun i => (img v (6*i) b).1) _ _ fun i hi => ?_).trans
    (img_at (by omega) b).le
  have := img_apart (v := v) (show 6*i+6 ≤ 6*(i+1) by omega) (by omega) b
  omega

/-- |M(p)| ≥ 2 for a nonempty record, so Y ≤ 3|M|. -/
lemma Y_le (h : p ≠ []) : Y p ≤ 3*(Mk p).length := by
  cases p with
  | nil => exact absurd rfl h
  | cons e p => rw [Y,Mk,length_Pd]; omega

end Kol.CX
