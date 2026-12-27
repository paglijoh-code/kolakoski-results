import GapCentre
import KolakoskiCore.DekkingField

/-! gap-centres: the equivalence of the three conditions, and what a centred pattern gives. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v L T K s g : ℕ} {β : Bool} {w m : List Bool}

/-- Every late cut with the bits m is the central cut of a gap 1221. -/
def Centred (M : ℕ) (m : List Bool) := ∃ Y, ∀ x ≥ Y, phs m.length x = m →
  ∃ e, V M e ∧ IsD e ∧ x = e+2

lemma Recur.bits (h : Recur w m) : Recur [] m := fun N => by
  obtain ⟨x,l,_,p⟩ := h N
  exact ⟨x,l,seg_self x,p⟩

section
variable (G : Good Strong M)
include G

/-- The step before a gap 1221 is not a gap 1221. -/
lemma V.back_two (h : V M e) (d : IsD (right^[2] e)) : IsD e := by
  by_contra q
  have d1 := h.other G q
  rcases ((h.next G).steps G d1).1 with ⟨_,X⟩ | ⟨_,Y⟩
  · exact not_DX d X
  · exact not_DY d Y

lemma V.back_even (h : V M e) (n : ℕ) (d : IsD (right^[2*n] e)) : IsD e := by
  induction n with
  | zero => exact d
  | succ n ih =>
    refine ih ((h.iter G _).back_two G ?_)
    rwa [← iterate_add_apply,show 2+2*n = 2*(n+1) by omega]

variable (A : ¬ Supply 3 3)
include A

/-- Deep copies stay away from every late gap. -/
theorem deep_far (h : Deep w m) (D N : ℕ) : ∃ x ≥ N, Rec w m x ∧
    Strong (x-D) (x+w.length+D) ∧ ∀ e, V M e → e+4+D < x ∨ x+w.length+D < e := by
  obtain ⟨x,l,Dx,r,s⟩ := h (D+4) (N+D+8)
  refine ⟨x,by omega,r,s.sub (by omega) (by omega) (by omega),fun e v => ?_⟩
  by_contra! q
  exact v.fail G A (z := x-(D+4)) (y := x+w.length+(D+4)) (by omega) (by omega) (by omega)
    (by omega) s

/-- A recurrent record without deep copies gives a recurrent centred bit string. -/
theorem centred (R : Rows Strong B) (hr : Recur w m) (no : ¬ Deep w m) :
    ∃ m', Recur [] m' ∧ Centred M m' := by
  obtain ⟨q,hq⟩ := trapped G A R hr no
  obtain ⟨n,hn⟩ := V.digits G A
  let Q := q+2*(n+1)
  have step : ∀ Z, ∃ c ≥ Z, V M c ∧ IsD c ∧ 4 ≤ c ∧ Trap M q (right^[2*(n+1)] c+2) := by
    intro Z
    obtain ⟨Z1,h1⟩ := V.backs A R (2*(n+1)) (Z+4)
    obtain ⟨g,lg,vg,dg,t⟩ := hq Z1
    obtain ⟨c,lc,vc,rfl⟩ := h1 g lg vg
    exact ⟨c,by omega,vc,vc.back_even G (n+1) dg,by omega,t⟩
  obtain ⟨m',hm⟩ := pigeon (fun c => phs Q (c+2))
    ((phs_range Q).subset (by rintro _ ⟨c,rfl⟩; exact ⟨c+2,rfl⟩)) step
  have len : m'.length = Q := by
    obtain ⟨c,_,_,e⟩ := hm 0
    rw [← e]; exact length_phs _ _
  refine ⟨m',fun N => ?_,?_⟩
  · obtain ⟨c,lc,_,e⟩ := hm N
    exact ⟨c+2,by omega,seg_self _,by rw [len]; exact e⟩
  · obtain ⟨c,_,⟨vc,dc,c4,t⟩,e⟩ := hm 0
    obtain ⟨Y,hY⟩ := alternatives G A R q n c vc dc c4 t
    refine ⟨Y,fun y hy p => ?_⟩
    rcases hY y hy (by rw [len] at p; exact p.trans e.symm) with h | ⟨_,β,_,_,_,all⟩
    · exact h
    · exfalso
      obtain ⟨i,hi,o⟩ := hn c vc dc (!β)
      rw [all i (by omega)] at o
      revert o
      cases β <;> decide

/-- A centred recurrent bit string has no deep copies as a bare record. -/
theorem centred_shallow (h : Centred M m) : ¬ Deep [] m := by
  intro d
  obtain ⟨Y,hY⟩ := h
  obtain ⟨x,l,r,_,far⟩ := deep_far G A d 0 Y
  obtain ⟨e,v,_,o⟩ := hY x l r.2
  have := far e v
  simp only [List.length_nil] at this
  omega

/-- The three conditions of the note are equivalent. -/
theorem parity_test (R : Rows Strong B) :
    ((∃ w m, Recur w m ∧ ¬ Deep w m) ↔ ∃ m, Recur [] m ∧ Centred M m) ∧
    ((∃ m, Recur [] m ∧ Centred M m) ↔ ∃ m, Recur [] m ∧ ¬ Deep [] m) := by
  have a : (∃ w m, Recur w m ∧ ¬ Deep w m) → ∃ m, Recur [] m ∧ Centred M m :=
    fun ⟨w,m,r,no⟩ => centred G A R r no
  have b : (∃ m, Recur [] m ∧ Centred M m) → ∃ m, Recur [] m ∧ ¬ Deep [] m :=
    fun ⟨m,r,c⟩ => ⟨m,r,centred_shallow G A c⟩
  exact ⟨⟨a,fun h => let ⟨m,r⟩ := b h; ⟨[],m,r⟩⟩,b,fun ⟨m,r⟩ => a ⟨[],m,r⟩⟩

omit A G in
/-- A centred string has no recurrent extension by an earlier bit. -/
theorem no_prefix (h : Centred M m) (b : Bool) : ¬ Recur [] (b::m) := by
  intro r
  obtain ⟨Y,hY⟩ := h
  obtain ⟨x,l,_,p⟩ := r (Y+1)
  change phs (m.length+1) x = _ at p
  rw [phs_succ] at p
  obtain ⟨e,_,d,o⟩ := hY (P x) (by have := le_P x; omega) (List.cons.inj p).2
  have a := k_P x
  have c := SQ.k_pred_P (i := x) (by omega)
  obtain ⟨_,k1,k2,_⟩ := letters_D d
  rw [o,k2] at a
  rw [o,show e+2-1 = e+1 by omega,k1,← a] at c
  exact absurd c (by decide)

omit G in
/-- The word given by padding the empty cut with a centred string is recurrent, and its late
occurrences are as far apart as wanted. -/
theorem lonely_word (R : Rows Strong B) (hr : Recur [] m) (h : Centred M m) :
    ∃ W : List Bool, (∀ N, ∃ s ≥ N, seg s (s+W.length) = W) ∧
      ∀ L, ∃ Z, ∀ s t, Z ≤ s → s < t → seg s (s+W.length) = W → seg t (t+W.length) = W →
        s+L ≤ t := by
  obtain ⟨x,x3,_,px⟩ := hr 3
  let j := m.length
  let W := seg (left^[j] x) (right^[j] x)
  have xl := left_iter_ge x3 j
  have ord := iter_order (le_refl x) j
  have len : W.length = right^[j] x-left^[j] x := length_seg _ _
  have back : ∀ s ≥ 3, seg s (s+W.length) = W → ∃ c, 3 ≤ c ∧ left^[j] c = s ∧
      phs m.length c = m := by
    intro s s3 e
    rw [len] at e
    obtain ⟨c,c3,o,a⟩ := decode_pads (r := 0) x3 le_rfl s3 j ⟨e,rfl⟩
    have t := a.bits
    rw [Nat.zero_add] at t
    exact ⟨c,c3,o,t.trans px⟩
  refine ⟨W,fun N => ?_,fun L => ?_⟩
  · obtain ⟨y,l,_,py⟩ := hr (N+3)
    have a := (pads_copy (r := 0) x3 le_rfl (show 3 ≤ y by omega) j
      ⟨by simp [seg_self],by rw [Nat.zero_add]; exact py.trans px.symm⟩).1
    have := left_iter_ge (show 3 ≤ y by omega) j
    refine ⟨left^[j] y,by omega,?_⟩
    rw [len]; exact a.word
  · obtain ⟨Y,hY⟩ := h
    obtain ⟨Z,hZ⟩ := V.apart A R L
    refine ⟨left^[j] (Y+Z+5),fun s t ls st es et => ?_⟩
    have big := left_iter_ge (show 3 ≤ Y+Z+5 by omega) j
    obtain ⟨c,c3,rfl,pc⟩ := back s (by omega) es
    obtain ⟨c',c3',rfl,pc'⟩ := back t (by omega) et
    have cl : Y+Z+5 ≤ c := by
      by_contra! q
      have := left_iter_mono c3 q j
      omega
    have cc : c < c' := by
      by_contra! q
      rcases q.eq_or_lt with q | q
      · rw [q] at st; omega
      · have := left_iter_mono c3' q j
        omega
    obtain ⟨e,v,_,o⟩ := hY c (by omega) pc
    obtain ⟨e',v',_,o'⟩ := hY c' (by omega) pc'
    have far := hZ e e' (by omega) (by omega) v v'
    have := lam_add c3 cc.le j
    omega
end

/-- If every recurrent record has deep copies, larger windows and longer marks of a late marked
limit are realized deep inside supplied intervals. -/
theorem deep_windows (all : ∀ w m, Recur w m → Deep w m) (L : ℕ) (W m : List Bool)
    (h : ∀ Z, ∃ x ≥ Z, seg (x-L) (x+L) = W ∧ phs m.length x = m) (D N : ℕ) :
    ∃ y ≥ N, seg (y-L) (y+L) = W ∧ phs m.length y = m ∧ Strong (y-L-D) (y+L+D) := by
  obtain ⟨m',hm⟩ := pigeon (fun x => phs m.length (x-L))
    ((phs_range m.length).subset (by rintro _ ⟨x,rfl⟩; exact ⟨x-L,rfl⟩)) h
  obtain ⟨x,lx,⟨wx,px⟩,bx⟩ := hm L
  have len : W.length = 2*L := by rw [← wx,length_seg]; omega
  have len' : m'.length = m.length := by rw [← bx]; exact length_phs _ _
  obtain ⟨z,lz,Dz,r,s⟩ := all W m' (fun Z => by
    obtain ⟨y,ly,⟨wy,_⟩,e⟩ := hm (Z+L)
    refine ⟨y-L,by omega,?_,by rw [len']; exact e⟩
    rw [len,show y-L+2*L = y+L by omega]; exact wy) D N
  have r1 := r.1
  have r2 := r.2
  rw [len] at r1 s
  rw [len'] at r2
  have a : At m.length (x-L) (x+L) z := by
    refine ⟨?_,r2.trans bx.symm⟩
    rw [show z+(x+L-(x-L)) = z+2*L by omega,r1,wx]
  have b := (a.sub (x := x) (z := x) (by omega) le_rfl (by omega)).bits
  rw [show z+(x-(x-L)) = z+L by omega] at b
  refine ⟨z+L,by omega,?_,b.trans px,?_⟩
  · rw [Nat.add_sub_cancel,show z+L+L = z+2*L by omega]; exact r1
  · rw [Nat.add_sub_cancel,show z+L+L+D = z+2*L+D by omega]; exact s

/-- Deleting the last letter of a shortest recurrent word without deep copies: in deep copies of
the shorter word the next letter is always the other one. -/
theorem last_changes {w : List Bool} {f : Bool} (no : ¬ Deep (w ++ [f]) [])
    (d : Deep w []) : ∃ D N, (∃ x ≥ N, Rec w [] x ∧ Strong (x-D) (x+w.length+D)) ∧
      ∀ x ≥ N, Rec w [] x → Strong (x-D) (x+w.length+D) → k (x+w.length) ≠ f := by
  unfold Deep at no
  push Not at no
  obtain ⟨D,N,h⟩ := no
  refine ⟨D+1,N+D,?_,fun x l r s e => ?_⟩
  · obtain ⟨x,l,_,r⟩ := d (D+1) (N+D)
    exact ⟨x,l,r⟩
  · refine h x (by omega) (by omega) ⟨?_,rfl⟩ (s.sub (by omega) (by omega) (by
      simp only [List.length_append,List.length_singleton]; omega))
    rw [List.length_append,List.length_singleton,← Nat.add_assoc,seg_snoc (by omega),r.1,e]

/-- The same at the first letter. -/
theorem first_changes {w : List Bool} {f : Bool} (no : ¬ Deep (f :: w) [])
    (d : Deep w []) : ∃ D N, (∃ x ≥ N, Rec w [] x ∧ Strong (x-D) (x+w.length+D)) ∧
      ∀ x ≥ N, Rec w [] x → Strong (x-D) (x+w.length+D) → k (x-1) ≠ f := by
  unfold Deep at no
  push Not at no
  obtain ⟨D,N,h⟩ := no
  refine ⟨D+1,N+D+1,?_,fun x l r s e => ?_⟩
  · obtain ⟨x,l,_,r⟩ := d (D+1) (N+D+1)
    exact ⟨x,l,r⟩
  · refine h (x-1) (by omega) (by omega) ⟨?_,rfl⟩ (s.sub (by omega) (by omega) (by
      simp only [List.length_cons]; omega))
    rw [List.length_cons,show x-1+(w.length+1) = x+w.length by omega,seg_cons (by omega),e,
      show x-1+1 = x by omega,r.1]

#print axioms deep_far
#print axioms parity_test
#print axioms no_prefix
#print axioms lonely_word
#print axioms deep_windows
#print axioms last_changes
#print axioms first_changes
end Kol.Pairs
