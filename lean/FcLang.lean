import FcWalk
import FcLaw
import FcTwo
import Mathlib.Dynamics.Ergodic.Conservative

/-! results/structure/finite-covers, Sections 2 and 3: the words of X_{p,q}, the Rauzy graphs,
recurrence of their edges, lifting of walks (Lemma 3) and windows (Lemma 5). -/
namespace Kol.Fc
open Set MeasureTheory

variable {p q : ℕ}

/-- L_N: the words of length N of X_{p,q}. -/
abbrev Wd (p q N : ℕ) := {v : Fin N → Bool // ∃ x ∈ X p q, ∀ i : Fin N, v i = x ((i : ℕ) : ℤ)}

/-- The word x[a,a+N). -/
def win (x : X p q) (a : ℤ) (N : ℕ) : Wd p q N :=
  ⟨fun i => x.1 (a+((i : ℕ) : ℤ)),sh a x.1,X_sh x.2 a,fun i => by simp only [sh]; rw [add_comm]⟩

/-- The subword of length n that starts at the place k. -/
def res (n k : ℕ) {N : ℕ} (h : k+n ≤ N) (e : Wd p q N) : Wd p q n :=
  ⟨fun i => e.1 ⟨k+i,by omega⟩,by
    obtain ⟨x,hx,g⟩ := e.2
    refine ⟨sh k x,X_sh hx k,fun i => (g _).trans ?_⟩
    change x ((k+i : ℕ) : ℤ) = x (i+k)
    rw [Nat.cast_add,add_comm]⟩

lemma win_iff {x y : X p q} {a b : ℤ} {N : ℕ} :
    win x a N = win y b N ↔ ∀ i : ℕ, i < N → x.1 (a+i) = y.1 (b+i) := by
  rw [Subtype.ext_iff,funext_iff]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.1 i.2⟩

lemma res_win (x : X p q) (a : ℤ) {n k N : ℕ} (h : k+n ≤ N) :
    res n k h (win x a N) = win x (a+k) n := by
  refine Subtype.ext (funext fun i => ?_)
  change x.1 (a+((k+i : ℕ) : ℤ)) = x.1 (a+k+i)
  rw [Nat.cast_add,add_assoc]

/-- Every word stands at every place. -/
lemma exists_win {N : ℕ} (v : Wd p q N) (a : ℤ) : ∃ x : X p q, win x a N = v := by
  obtain ⟨v,x,hx,h⟩ := v
  refine ⟨⟨sh (-a) x,X_sh hx _⟩,Subtype.ext (funext fun i => ?_)⟩
  simp only [win,h,sh]; congr 1; ring

lemma res_res {n k m l N : ℕ} (h : k+n ≤ m) (h' : l+m ≤ N) (e : Wd p q N) :
    res n k h (res m l h' e) = res n (l+k) (by omega) e := by
  refine Subtype.ext (funext fun i => congrArg e.1 (Fin.ext ?_))
  change l+(k+i) = l+k+i
  omega

lemma res_id {n : ℕ} (e : Wd p q n) : res n 0 (by omega) e = e := by
  refine Subtype.ext (funext fun i => congrArg e.1 (Fin.ext ?_))
  exact Nat.zero_add _

/-- The Rauzy graph G_N: its vertices are the words of length N, its edges those of length N+1. -/
def Rz (p q N : ℕ) : Gr (Wd p q N) (Wd p q (N+1)) where
  o := res N 0 (by omega)
  t := res N 1 (by omega)

lemma o_win (x : X p q) (a : ℤ) (N : ℕ) : (Rz p q N).o (win x a (N+1)) = win x a N := by
  simp [Rz,res_win]
lemma t_win (x : X p q) (a : ℤ) (N : ℕ) : (Rz p q N).t (win x a (N+1)) = win x (a+1) N := by
  simp [Rz,res_win]

lemma dir_win (x : X p q) (N n : ℕ) : ∀ a : ℤ, (Rz p q N).Dir n (win x a N) (win x (a+n) N) := by
  induction n with
  | zero => intro a; simpa using Gr.Dir.nil _
  | succ n ih =>
    intro a
    have h := ih (a+1)
    rw [← t_win] at h
    have := Gr.Dir.cons _ h
    rw [o_win] at this
    convert this using 2
    push_cast; ring

lemma sh_iter (n : ℕ) (x : X p q) (a : ℤ) (N : ℕ) : win ((Sx p q)^[n] x) a N = win x (a+n) N := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',win_iff]
    intro i hi
    have h (y : X p q) (t : ℤ) : (Sx p q y).1 t = y.1 (t+1) := rfl
    have := win_iff.1 (ih (a+1)) i hi
    rw [h,show a+(i:ℤ)+1 = a+1+i by ring,this,Nat.cast_succ,
      show a+1+(n:ℤ) = a+((n:ℤ)+1) by ring]

/-- The words of length N read at a depend continuously on the point. -/
lemma win_cont (a : ℤ) (N : ℕ) : Continuous fun x : X p q => win x a N := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (continuous_apply _).comp continuous_subtype_val

/-- **Every edge of a Rauzy graph lies on a closed directed walk**, for all p < q. -/
theorem Rz_rec (hp : 1 ≤ p) (hq : p < q) (N : ℕ) : (Rz p q N).Rec := by
  intro e
  have hA : IsClopen {x : X p q | win x 0 (N+1) = e} :=
    (isClopen_discrete {e}).preimage (win_cont 0 (N+1))
  have := law_prob hp hq
  have c := (law_inv hp hq).conservative
  have pos := (law_clopen hp hq hA).2 (exists_win e 0)
  have n0 : law hp hq {x : X p q | win x 0 (N+1) = e} ≠ 0 := fun h => by
    rw [Measure.real,h] at pos; simp at pos
  obtain ⟨x,hx,m,m0,hm⟩ := c.exists_mem_iterate_mem hA.isOpen.measurableSet.nullMeasurableSet n0
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
  have hx' : win x 0 (N+1) = e := hx
  have hm' : win ((Sx p q)^[m+1] x) 0 (N+1) = e := hm
  rw [sh_iter] at hm'
  refine ⟨m,?_⟩
  have h := dir_win x N m (0+1)
  rw [← t_win,hx'] at h
  have g := o_win x (0+((m+1 : ℕ) : ℤ)) N
  rw [hm'] at g
  rw [g]
  convert h using 2
  push_cast; ring

/-- The prefix map G_{N+1} → G_N. -/
def pre (p q N : ℕ) : Gr.Map (Rz p q (N+1)) (Rz p q N) where
  v := res N 0 (by omega)
  e := res (N+1) 0 (by omega)
  o _ := by simp only [Rz,res_res]
  t _ := by simp only [Rz,res_res]

/-- The suffix map G_{N+1} → G_N. -/
def suf (p q N : ℕ) : Gr.Map (Rz p q (N+1)) (Rz p q N) where
  v := res N 1 (by omega)
  e := res (N+1) 1 (by omega)
  o _ := by simp only [Rz,res_res]
  t _ := by simp only [Rz,res_res]

/-- Words extend, on both sides. -/
lemma res_surj {n k N : ℕ} (h : k+n ≤ N) :
    Function.Surjective (res n k h : Wd p q N → Wd p q n) := fun v => by
  obtain ⟨x,hx⟩ := exists_win v k
  exact ⟨win x 0 N,by rw [res_win,zero_add,hx]⟩

lemma red_pair {E : Type*} {e e' : E} (h : e = e') (b : Bool) :
    FreeGroup.Red [(e,b),(e',!b)] [] := by
  subst h
  exact Relation.ReflTransGen.single (by simp)

/-- **Lemma 3** for the prefix map, q = p+1. -/
theorem pre_lifts (hp : 1 ≤ p) (N : ℕ) : (pre p (p+1) N).Lifts := by
  refine Gr.Map.lifts_of _ (res_surj (by omega)) fun u u' h => ?_
  obtain ⟨x,rfl⟩ := exists_win u 0
  obtain ⟨x',rfl⟩ := exists_win u' 0
  change res N 0 (by omega) _ = res N 0 (by omega) _ at h
  rw [res_win,res_win,win_iff] at h
  -- two points with the same letter before the word
  obtain ⟨y,y',h1,h2,h3⟩ : ∃ y y' : X p (p+1), win y 0 (N+1) = win x 0 (N+1) ∧
      win y' 0 (N+1) = win x' 0 (N+1) ∧ y.1 (-1) = y'.1 (-1) := by
    by_cases g1 : x.1 (-1) = x'.1 (-1)
    · exact ⟨x,x',rfl,rfl,g1⟩
    by_cases g2 : x.1 N = x'.1 N
    · refine ⟨x,x,rfl,win_iff.2 fun i hi => ?_,rfl⟩
      rcases (show i ≤ N by omega).lt_or_eq with g | rfl
      · simpa using h i g
      · simpa using g2
    · have h' (t : ℤ) (t1 : 0 ≤ t) (t2 : t < N) : x.1 t = x'.1 t := by
        obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le t1
        simpa using h t (by omega)
      obtain ⟨z,hz,z1,z2⟩ := cross hp N 0 N x.1 x'.1 (by simp) x.2 x'.2 h'
        (by simpa using g1) g2
      rw [zero_sub] at z2
      rcases z2 with ⟨a,b⟩ | ⟨a,b⟩
      · refine ⟨x,⟨z,hz⟩,rfl,win_iff.2 fun i hi => ?_,a.symm⟩
        rcases (show i ≤ N by omega).lt_or_eq with g | rfl
        · have := z1 i (by omega) (by omega)
          simpa [this] using h i g
        · simpa using b
      · refine ⟨⟨z,hz⟩,x',win_iff.2 fun i hi => ?_,rfl,a⟩
        rcases (show i ≤ N by omega).lt_or_eq with g | rfl
        · simpa using z1 i (by omega) (by omega)
        · simpa using b
  have e : win y (-1) (N+1) = win y' (-1) (N+1) := win_iff.2 fun i hi => by
    rcases i with _ | i
    · simpa using h3
    · have a := win_iff.1 h1 i (by omega)
      have b := win_iff.1 h2 i (by omega)
      have c := h i (by omega)
      rw [show (-1:ℤ)+((i+1 : ℕ) : ℤ) = 0+i by push_cast; ring,a,b]
      simpa using c
  refine ⟨[(win y (-1) (N+2),false),(win y' (-1) (N+2),true)],?_,?_⟩
  · have w := Gr.Walk.fwd (G := Rz p (p+1) (N+1)) (win y' (-1) (N+2)) (.nil _)
    rw [o_win,← e,← o_win y (-1) (N+1)] at w
    have w := Gr.Walk.bwd (G := Rz p (p+1) (N+1)) (win y (-1) (N+2)) w
    rw [t_win,t_win,show (-1:ℤ)+1 = 0 from rfl,h1,h2] at w
    exact w
  · refine red_pair ?_ false
    change res (N+1) 0 (by omega) _ = res (N+1) 0 (by omega) _
    rw [res_win,res_win]
    simpa using e

/-- **Lemma 3** for the suffix map, q = p+1. -/
theorem suf_lifts (hp : 1 ≤ p) (N : ℕ) : (suf p (p+1) N).Lifts := by
  refine Gr.Map.lifts_of _ (res_surj (by omega)) fun u u' h => ?_
  obtain ⟨x,rfl⟩ := exists_win u (-1)
  obtain ⟨x',rfl⟩ := exists_win u' (-1)
  change res N 1 (by omega) _ = res N 1 (by omega) _ at h
  rw [res_win,res_win,win_iff] at h
  have h (i : ℕ) (hi : i < N) : x.1 i = x'.1 i := by simpa using h i hi
  have ext {y z : X p (p+1)} (a : y.1 (-1) = z.1 (-1)) (b : ∀ i : ℕ, i < N → y.1 i = z.1 i) :
      win y (-1) (N+1) = win z (-1) (N+1) := win_iff.2 fun i hi => by
    rcases i with _ | i
    · simpa using a
    · rw [show (-1:ℤ)+((i+1 : ℕ) : ℤ) = i by push_cast; ring]
      exact b i (by omega)
  -- two points with the same letter behind the word
  obtain ⟨y,y',h1,h2,h3⟩ : ∃ y y' : X p (p+1), win y (-1) (N+1) = win x (-1) (N+1) ∧
      win y' (-1) (N+1) = win x' (-1) (N+1) ∧ win y 0 (N+1) = win y' 0 (N+1) := by
    have ext' {y z : X p (p+1)} (a : y.1 N = z.1 N) (b : ∀ i : ℕ, i < N → y.1 i = z.1 i) :
        win y 0 (N+1) = win z 0 (N+1) := win_iff.2 fun i hi => by
      rw [zero_add]
      rcases (show i ≤ N by omega).lt_or_eq with g | rfl
      · exact b i g
      · exact a
    by_cases g1 : x.1 N = x'.1 N
    · exact ⟨x,x',rfl,rfl,ext' g1 h⟩
    by_cases g2 : x.1 (-1) = x'.1 (-1)
    · exact ⟨x,x,rfl,ext g2 h,rfl⟩
    · have h' (t : ℤ) (t1 : 0 ≤ t) (t2 : t < N) : x.1 t = x'.1 t := by
        obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le t1
        exact h t (by omega)
      obtain ⟨z,hz,z1,z2⟩ := cross hp N 0 N x.1 x'.1 (by simp) x.2 x'.2 h'
        (by simpa using g2) g1
      rw [zero_sub] at z2
      have z1 (i : ℕ) (hi : i < N) : z i = x.1 i := z1 i (by omega) (by omega)
      rcases z2 with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨⟨z,hz⟩,x',ext a z1,rfl,ext' b fun i hi => (z1 i hi).trans (h i hi)⟩
      · exact ⟨x,⟨z,hz⟩,rfl,ext a fun i hi => (z1 i hi).trans (h i hi),
          ext' b.symm fun i hi => (z1 i hi).symm⟩
  refine ⟨[(win y (-1) (N+2),true),(win y' (-1) (N+2),false)],?_,?_⟩
  · have w := Gr.Walk.bwd (G := Rz p (p+1) (N+1)) (win y' (-1) (N+2)) (.nil _)
    rw [t_win,show (-1:ℤ)+1 = 0 from rfl,← h3,show (0:ℤ) = -1+1 from rfl,← t_win] at w
    have w := Gr.Walk.fwd (G := Rz p (p+1) (N+1)) (win y (-1) (N+2)) w
    rw [o_win,o_win,h1,h2] at w
    exact w
  · refine red_pair ?_ true
    change res (N+1) 1 (by omega) _ = res (N+1) 1 (by omega) _
    rw [res_win,res_win]
    simpa using h3

variable {I : Type*} {n : ℕ}

/-- The lift of G_N with the label φ read at the place k: Γ_{a,b} is the case N = a+b, k = a, and
Γ_φ is the case N = n, k = 0. (φ reads n+1 letters.) -/
def Gam (φ : Wd p q (n+1) → Equiv.Perm I) (N k : ℕ) (h : k+n ≤ N) :
    Gr (Wd p q N × I) (Wd p q (N+1) × I) :=
  (Rz p q N).lift fun e => φ (res (n+1) k (by omega) e)

lemma Gam_rec [Finite I] (hp : 1 ≤ p) (hq : p < q) (φ : Wd p q (n+1) → Equiv.Perm I) (N k : ℕ)
    (h : k+n ≤ N) : (Gam φ N k h).Rec := (Rz_rec hp hq N).lift _

/-- **Lemma 5**: reading the word of length n at k is a bijection of the components of Γ_{a,b} and
of Γ_φ, and it preserves periods. -/
theorem Gam_same [Finite I] (hp : 1 ≤ p) (φ : Wd p (p+1) (n+1) → Equiv.Perm I) (N : ℕ) :
    ∀ (k : ℕ) (h : k+n ≤ N), (∀ (v w : Wd p (p+1) N) (i j : I),
      (Gam φ N k h).Weak (v,i) (w,j) ↔
        (Gam φ n 0 (by omega)).Weak (res n k h v,i) (res n k h w,j)) ∧
      ∀ (v : Wd p (p+1) N) (i : I),
        (Gam φ N k h).per (v,i) = (Gam φ n 0 (by omega)).per (res n k h v,i) := by
  have hq : p < p+1 := by omega
  have base : (∀ (v w : Wd p (p+1) n) (i j : I),
      (Gam φ n 0 (by omega)).Weak (v,i) (w,j) ↔
        (Gam φ n 0 (by omega)).Weak (res n 0 (by omega) v,i) (res n 0 (by omega) w,j)) ∧
      ∀ (v : Wd p (p+1) n) (i : I),
        (Gam φ n 0 (by omega)).per (v,i) = (Gam φ n 0 (by omega)).per (res n 0 (by omega) v,i) :=
    ⟨fun v w i j => by rw [res_id,res_id],fun v i => by rw [res_id]⟩
  induction N with
  | zero =>
    intro k h
    obtain rfl : n = 0 := by omega
    obtain rfl : k = 0 := by omega
    exact base
  | succ N ih =>
    intro k h
    rcases k with _ | k
    · rcases (show n ≤ N+1 by omega).lt_or_eq with g | rfl
      · obtain ⟨a,b⟩ := ih 0 (by omega)
        have e : Gam φ (N+1) 0 h = (Rz p (p+1) (N+1)).lift
            fun e => φ (res (n+1) 0 (by omega) ((pre p (p+1) N).e e)) := by
          simp only [Gam,pre,res_res]
        have r : (Gam φ (N+1) 0 h).Rec := Gam_rec hp hq _ _ _ _
        have s : (Gam φ N 0 (by omega)).Rec := Gam_rec hp hq _ _ _ _
        rw [e] at r ⊢
        refine ⟨fun v w i j => ?_,fun v i => ?_⟩
        · refine ((pre_lifts hp N).weak (φ := fun e => φ (res (n+1) 0 (by omega) e))).trans ?_
          refine (a _ _ i j).trans ?_
          simp only [pre,res_res]
        · refine ((pre_lifts hp N).per (φ := fun e => φ (res (n+1) 0 (by omega) e))
            (res_surj (by omega)) s r v i).trans ?_
          refine (b _ i).trans ?_
          simp only [pre,res_res]
      · exact base
    · obtain ⟨a,b⟩ := ih k (by omega)
      have e : Gam φ (N+1) (k+1) h = (Rz p (p+1) (N+1)).lift
          fun e => φ (res (n+1) k (by omega) ((suf p (p+1) N).e e)) := by
        simp only [Gam,suf,res_res,add_comm 1 k]
      have r : (Gam φ (N+1) (k+1) h).Rec := Gam_rec hp hq _ _ _ _
      have s : (Gam φ N k (by omega)).Rec := Gam_rec hp hq _ _ _ _
      rw [e] at r ⊢
      refine ⟨fun v w i j => ?_,fun v i => ?_⟩
      · refine ((suf_lifts hp N).weak (φ := fun e => φ (res (n+1) k (by omega) e))).trans ?_
        refine (a _ _ i j).trans ?_
        simp only [suf,res_res,add_comm 1 k]
      · refine ((suf_lifts hp N).per (φ := fun e => φ (res (n+1) k (by omega) e))
          (res_surj (by omega)) s r v i).trans ?_
        refine (b _ i).trans ?_
        simp only [suf,res_res,add_comm 1 k]

end Kol.Fc
#print axioms Kol.Fc.Gam_same
