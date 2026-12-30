import SlDist
import FinThree

/-! structure/split-lifts, "A forbidden interval for every pair of returns of a fixed band". -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.OM (Lg Fr)
open Kol.TT (Xs)
open Filter

variable {a d g g' p : ℕ}

/-! ### Consequences of a divisor of all deep ages -/

/-- From some precision on every age is divisible by `g`. -/
def Deep (a d g : ℕ) := ∃ m₀, ∀ k, Age a d m₀ k → g ∣ k

lemma Deep.lcm (h : Deep a d g) (h' : Deep a d g') : Deep a d (g.lcm g') := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,h'⟩ := h'
  exact ⟨m+n,fun k i => Nat.lcm_dvd (h k (i.down (by omega))) (h' k (i.down (by omega)))⟩

/-- The divisors of any finite list may be replaced by their least common multiple. -/
theorem Deep.list {l : List ℕ} (h : ∀ g ∈ l, Deep a d g) : Deep a d (l.foldr Nat.lcm 1) := by
  induction l with
  | nil => exact ⟨0,fun k _ => one_dvd k⟩
  | cons b l ih =>
    exact (h b List.mem_cons_self).lcm (ih fun g m => h g (List.mem_cons_of_mem b m))

/-- `x` is the starting cut of an occurrence of the band word of age `m`. -/
def Occ (a d m x : ℕ) := seg x (x+(wd a d m).length) = wd a d m

lemma iter_left (ha : 3 ≤ a) (j i : ℕ) : P^[i] (L a j)+1 ≤ L a (j+i)+2^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have l := (inside (d := 0) (j := j) (x := L a j) (z := R a 0 j) le_rfl le_rfl i).1
    have u := P_sub_le l
    have m := P_mono l
    have s : L a (j+i+1)+1 = P (L a (j+i)) := by
      rw [Ls]; exact left_succ (by have := LL ha (j+i); omega)
    rw [Function.iterate_succ_apply',← Nat.add_assoc,pow_succ]
    omega

variable (ha : 3 ≤ a) (gr : Growing a d)
include ha

/-- An occurrence inside a band has the residue of its indicated age. -/
theorem occ_age {m₀ m j x : ℕ} (h : ∀ k, Age a d m₀ k → g ∣ k) (hm : m₀ ≤ m) (mj : m ≤ j)
    (o : Occ a d m x) (l : L a j ≤ x) (r : x+(wd a d m).length ≤ R a d j) : j ≡ m [MOD g] := by
  have lm := Lmono ha mj
  have q := LR a d m
  have e : (wd a d m).length = R a d m-L a m := length_seg _ _
  have S : Sh 0 (L a m) (R a d m) (x-L a m) := by
    refine ⟨?_,rfl⟩
    rw [show L a m+(x-L a m) = x by omega,
      show R a d m+(x-L a m) = x+(wd a d m).length by omega]
    exact o.symm
  obtain ⟨y,hy,-⟩ := decodeBand' (k := j-m) ha S (by rw [Nat.add_sub_cancel' mj]; omega)
    (by rw [Nat.add_sub_cancel' mj]; omega)
  have := h _ (Age.down ⟨y,hy⟩ (show m₀ ≤ 0+m by omega))
  exact ((Nat.modEq_iff_dvd' mj).2 this).symm

include gr

/-- **Exactly one band.** Every late occurrence of a deep band word fits exactly one band, and its
age is congruent to `m`. -/
theorem occ_unique {m₀ m : ℕ} (h : ∀ k, Age a d m₀ k → g ∣ k) (g2 : 2 ≤ g) (hm : m₀ ≤ m) :
    ∃ N, ∀ x ≥ N, Occ a d m x → ∃ j, m ≤ j ∧ j ≡ m [MOD g] ∧ L a j ≤ x ∧
      x+(wd a d m).length ≤ R a d j ∧
      ∀ i, L a i ≤ x → x+(wd a d m).length ≤ R a d i → i = j := by
  obtain ⟨N,hN⟩ := cover ha gr (wd a d m).length
  refine ⟨N+R a d m+1,fun x hx o => ?_⟩
  have big {i : ℕ} (r : x+(wd a d m).length ≤ R a d i) : m ≤ i := by
    by_contra c
    have := Rmono a d (show i ≤ m by omega)
    omega
  obtain ⟨j,l,r⟩ := hN x (by omega)
  have no {i j : ℕ} (c : i < j) (l : L a j ≤ x) (r : x+(wd a d m).length ≤ R a d i) : False := by
    have e := occ_age ha h hm (big r) o ((Lmono ha c.le).trans l) r
    have e' := occ_age ha h hm ((big r).trans (Nat.le_succ i)) o ((Lmono ha c).trans l)
      (r.trans (Rmono a d (Nat.le_succ i)))
    have : i+0 ≡ i+1 [MOD g] := e.trans e'.symm
    have := (Nat.ModEq.add_left_cancel' i this)
    rw [Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine ⟨j,big r,occ_age ha h hm (big r) o l r,l,r,fun i l' r' => ?_⟩
  rcases lt_trichotomy i j with c | c | c
  · exact (no c l r').elim
  · exact c
  · exact (no c l' r).elim

/-- **The forbidden interval.** -/
theorem occ_pairs {m₀ m : ℕ} (h : ∀ k, Age a d m₀ k → g ∣ k) (g2 : 2 ≤ g) (hm : m₀ ≤ m) :
    ∃ N, (∀ x ≥ N, ∀ y > x, Occ a d m x → Occ a d m y → y < P x ∨ P^[g-1] x < y) ∧
      ∀ x ≥ N, ∀ y > x, ∀ i j, Occ a d m x → Occ a d m y → L a i ≤ x →
        x+(wd a d m).length ≤ R a d i → L a j ≤ y → y+(wd a d m).length ≤ R a d j → i ≠ j →
          P^[g-1] x < y := by
  obtain ⟨N,hN⟩ := occ_unique ha gr h g2 hm
  obtain ⟨J,hJ⟩ := gr ((wd a d m).length+2^(g-1))
  set n := (wd a d m).length with hn
  have far : ∀ x ≥ N+L a (J+1), ∀ y > x, ∀ i j, Occ a d m x → Occ a d m y → L a i ≤ x →
        x+n ≤ R a d i → L a j ≤ y → y+n ≤ R a d j → i ≠ j → P^[g-1] x < y := by
    intro x hx y xy i j ox oy li ri lj rj ne
    obtain ⟨i',mi,ei,_,_,ui⟩ := hN x (by omega) ox
    obtain ⟨j',mj,ej,_,_,uj⟩ := hN y (by omega) oy
    obtain rfl := ui i li ri
    obtain rfl := uj j lj rj
    have x1 : x < L a (i+1) := by
      by_contra c
      have := ui (i+1) (by omega) (ri.trans (Rmono a d (Nat.le_succ i)))
      omega
    have iJ : J ≤ i := by
      by_contra c
      have := Lmono ha (show i+1 ≤ J+1 by omega)
      omega
    have ij : i < j := by
      by_contra c
      have c : j < i := by omega
      have := uj i (li.trans xy.le) |> mt
      have b := uj (j+1) (((Lmono ha c).trans li).trans xy.le) (rj.trans (Rmono a d (Nat.le_succ j)))
      omega
    have gij : i+g ≤ j := by
      have := (Nat.modEq_iff_dvd' ij.le).1 (ei.trans ej.symm)
      have := Nat.le_of_dvd (by omega) this
      omega
    have y1 : R a d (j-1) < y+n := by
      by_contra c
      have := uj (j-1) ((Lmono ha (Nat.sub_le j 1)).trans lj) (by omega)
      omega
    have a1 := hJ (i+g-1) (by omega)
    rw [show i+g-1+1 = i+1+(g-1) by omega] at a1
    have a2 := Rmono a d (show i+g-1 ≤ j-1 by omega)
    have a3 := iter_left ha (i+1) (g-1)
    have a4 := P_iter_mono (g-1) x1.le
    omega
  refine ⟨N+L a (J+1),fun x hx y xy ox oy => ?_,far⟩
  obtain ⟨i,-,-,li,ri,ui⟩ := hN x (by omega) ox
  obtain ⟨j,-,-,lj,rj,uj⟩ := hN y (by omega) oy
  by_cases e : i = j
  · subst e
    left
    have y1 : y < L a (i+1) := by
      by_contra c
      have := uj (i+1) (by omega) (rj.trans (Rmono a d (Nat.le_succ i)))
      omega
    have s : L a (i+1)+1 = P (L a i) := by
      rw [Ls]; exact left_succ (by have := LL ha i; omega)
    have := P_mono li
    omega
  · exact .inr (far x hx y xy i j ox oy li ri lj rj e)

/-- No recurrent word contains two of `U_m,…,U_{m+g-1}`. -/
theorem occ_common {m₀ m : ℕ} (h : ∀ k, Age a d m₀ k → g ∣ k) (hm : m₀ ≤ m)
    {i i' : ℕ} (hi : i < i') (hg : i' < g) :
    ¬ ∃ W, Band.Rec W ∧ wd a d (m+i) <:+: W ∧ wd a d (m+i') <:+: W := by
  rintro ⟨W,rec,f,f'⟩
  obtain ⟨N,hN⟩ := cover ha gr W.length
  obtain ⟨c,hc,w⟩ := rec (N+R a d (m+i')+1)
  obtain ⟨j,lo,hi'⟩ := hN c (by omega)
  have key {k : ℕ} (hk : k ≤ i') (f : wd a d (m+k) <:+: W) : j ≡ m+k [MOD g] := by
    obtain ⟨x,h1,h2,h3⟩ := sub_at w f
    refine occ_age ha h (by omega) ?_ h3 (by omega) (by omega)
    by_contra b
    have := Rmono a d (show j ≤ m+i' by omega)
    omega
  have e : m+i ≡ m+i' [MOD g] := (key hi.le f).symm.trans (key le_rfl f')
  have e := Nat.ModEq.add_left_cancel' m e
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt hg] at e
  omega

omit ha gr in
lemma lg_of_rec {W : List Bool} (h : Band.Rec W) : W ∈ Lg FC.Yh := by
  obtain ⟨M,hM⟩ := FS.late_factor W.length
  obtain ⟨c,hc,w⟩ := h M
  exact w ▸ hM c hc

variable (unb : ∀ N, ∃ t ≥ N, Ht a d t)
include unb

omit gr in
lemma wd_rec (m : ℕ) : Band.Rec (wd a d m) := by
  have := LR a d m
  exact band_rec ha unb (j := m) ⟨L a m,le_rfl,by rw [wd,length_seg]; omega,by
    rw [wd,length_seg]; congr 1; omega⟩

/-- The second inequality holds for infinitely many consecutive pairs. -/
theorem occ_jumps {m₀ m : ℕ} (h : ∀ k, Age a d m₀ k → g ∣ k) (g2 : 2 ≤ g) (hm : m₀ ≤ m) (B : ℕ) :
    ∃ x ≥ B, ∃ y > x, Occ a d m x ∧ Occ a d m y ∧ (∀ z, x < z → z < y → ¬ Occ a d m z) ∧
      P^[g-1] x < y := by
  classical
  obtain ⟨N,-,far⟩ := occ_pairs ha gr h g2 hm
  obtain ⟨N',hN⟩ := occ_unique ha gr h g2 hm
  have late := wd_rec ha unb m
  obtain ⟨z,hz,oz⟩ := late (B+N+N')
  obtain ⟨i,-,-,lz,rz,-⟩ := hN z (by omega) oz
  let Q : ℕ → Prop := fun x => Occ a d m x ∧ L a i ≤ x ∧ x+(wd a d m).length ≤ R a d i
  have zR : z ≤ R a d i := by omega
  have qx : Q (Nat.findGreatest Q (R a d i)) := Nat.findGreatest_spec (P := Q) zR ⟨oz,lz,rz⟩
  have zx : z ≤ Nat.findGreatest Q (R a d i) := Nat.le_findGreatest zR ⟨oz,lz,rz⟩
  have top : ∀ y > Nat.findGreatest Q (R a d i), ¬ Q y := fun y hy q =>
    (Nat.le_findGreatest (P := Q) (by have := q.2.2; omega) q).not_gt hy
  generalize Nat.findGreatest Q (R a d i) = x at qx zx top
  have ex : ∃ y, x < y ∧ Occ a d m y := by
    obtain ⟨y,hy,oy⟩ := late (x+1)
    exact ⟨y,by omega,oy⟩
  obtain ⟨xy,oy⟩ := Nat.find_spec ex
  have least : ∀ w, x < w → w < Nat.find ex → ¬ Occ a d m w := fun w h1 h2 o =>
    Nat.find_min ex h2 ⟨h1,o⟩
  generalize Nat.find ex = y at xy oy least
  obtain ⟨j,-,-,lj,rj,-⟩ := hN y (by omega) oy
  refine ⟨x,by omega,y,xy,qx.1,oy,least,far x (by omega) y xy i j qx.1 oy qx.2.1 qx.2.2 lj rj ?_⟩
  rintro rfl
  exact top y xy ⟨oy,lj,rj⟩

/-- A divisor at least two rules out transitivity. -/
theorem deep_not_transitive (D : Deep a d g) (g2 : 2 ≤ g) :
    ¬ ∀ u ∈ Lg FC.Yh, ∀ v ∈ Lg FC.Yh, ∃ w ∈ Lg FC.Yh, u <:+: w ∧ v <:+: w := by
  intro tr
  obtain ⟨m,h⟩ := D
  obtain ⟨W,hW,f,f'⟩ := tr _ (lg_of_rec (wd_rec ha unb m)) _ (lg_of_rec (wd_rec ha unb (m+1)))
  exact occ_common ha gr h le_rfl Nat.zero_lt_one (by omega)
    ⟨W,fun N => FS.late_word hW N,f,f'⟩

omit unb in
/-- With `g ≥ 3` deep fixed bands have no late pairs with `P(x) ≤ y ≤ P²(x)`. -/
theorem deep_no_return (D : Deep a d g) (g3 : 3 ≤ g) : ∃ m₀, ∀ m ≥ m₀, ∃ N, ∀ x ≥ N, ∀ y,
    Occ a d m x → Occ a d m y → P x ≤ y → y ≤ P (P x) → False := by
  obtain ⟨m₀,h⟩ := D
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨N,hN,-⟩ := occ_pairs ha gr h (by omega) hm
  refine ⟨N+a,fun x hx y ox oy l r => ?_⟩
  have xy : x < y := by
    have := left_grows (show 3 ≤ x by omega)
    unfold left at this
    omega
  rcases hN x (by omega) y xy ox oy with c | c
  · omega
  · have := le_P_iter (g-1-2) (P^[2] x)
    rw [← Function.iterate_add_apply,show g-1-2+2 = g-1 by omega] at this
    change P (P x) ≤ _ at this
    omega

/-! ### Cycles of minimal subsystems -/

/-- A cycle of minimal subsystems: `DY_{i+1}=Y_i`, period `p`, and every exchanged system is equal
to its system or absent. -/
structure Cyc (Y : ℕ → Ms FC.Yh) (p : ℕ) : Prop where
  pos : 0 < p
  step : ∀ i, D (Y (i+1)) = Y i
  per : ∀ i, Y (i+p) = Y i
  dich : ∀ i, Self (Y i) ∨ ¬ FS.flip (Y i).1 ⊆ FC.Yh

variable {Y : ℕ → Ms FC.Yh} (C : Cyc Y p)

omit ha gr unb in
include C in
lemma Cyc.mod (i : ℕ) : Y (i%p) = Y i := by
  have h (k : ℕ) : Y (i%p+p*k) = Y (i%p) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,C.per,ih]
  rw [← h (i/p),Nat.mod_add_div]

omit ha gr unb in
include C in
lemma Cyc.congr {i j : ℕ} (h : i ≡ j [MOD p]) : Y i = Y j := by
  rw [← C.mod i,← C.mod j,h]

omit ha gr unb in
include C in
/-- Exchanged words of the locked phases have bounded length, so the path is tame. -/
theorem Cyc.tame : ∃ M, Tame Y M 0 := by
  have ex (i : ℕ) : ∃ m, ¬ Self (Y i) → ∀ W ∈ Lg (Y i).1, Band.Rec (DZ.cw W) → W.length ≤ m := by
    by_cases s : Self (Y i)
    · exact ⟨0,fun h => absurd s h⟩
    · obtain ⟨m,hm⟩ := FS.apart (Y i).2.2 ((C.dich i).resolve_left s)
      refine ⟨m,fun _ W hW r => ?_⟩
      by_contra c
      obtain ⟨q,-,e⟩ := r 0
      exact hm W hW (by omega) ⟨q,e⟩
  choose m hm using ex
  refine ⟨(Finset.range p).sup m,fun i _ => ?_⟩
  rw [rr]
  split_ifs with s
  · exact bot_le
  · refine iSup₂_le fun W hW => ?_
    have e := C.mod i
    have a := hm (i%p) (by rwa [e]) W (by rw [e]; exact hW.1) hW.2
    have b := Finset.le_sup (f := m) (Finset.mem_range.2 (Nat.mod_lt i C.pos))
    have c := mm_two i
    have : (Finset.range p).sup m*1 ≤ (Finset.range p).sup m*mm i := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast (a.trans b).trans (by omega)

variable (o : FC.Yh ≠ Xs)
include o C

open scoped Classical in
/-- **Main theorem.** A cycle gives a divisor `g ≥ 3` of `p` that divides all deep ages, and high
splits occupy at most `⌊(g-1)/2⌋` residues modulo `g`. -/
theorem cycle : ∃ g, g ∣ p ∧ 3 ≤ g ∧ Deep a d g ∧
    ((Finset.range g).filter (Hi a d g)).card ≤ (g-1)/2 ∧
    ∃ N, ∀ t ≥ N, Ht a d t → t%g ∈ (Finset.range g).filter (Hi a d g) := by
  have p0 := C.pos
  obtain ⟨M,T⟩ := C.tame
  obtain ⟨g,g0,gp,hg⟩ := stable (d := d) ha p0
  let n := 3*(M*2^p+1)
  have big {s : ℕ} (h : s < p) : M*2^s < n/3 := by
    have := Nat.mul_le_mul_left M (Nat.pow_le_pow_right (show 0 < 2 by decide) h.le)
    omega
  let E : ℕ → Prop := fun r => ∃ s j x, s < p ∧ Pat Y a d n s j x ∧ s ≡ r+j [MOD p]
  have ne : ∃ e, E e := by
    obtain ⟨x,hx⟩ := (Y 0).2.2.ne
    have hW : TT.wd x 0 n ∈ Lg (Y 0).1 := ⟨x,hx,0,by rw [TT.length_wd]⟩
    obtain ⟨N,hN⟩ := cover ha gr n
    obtain ⟨c,hc,w⟩ := FS.late_word (show TT.wd x 0 n ∈ Lg FC.Yh from
      let ⟨z,hz,e⟩ := hW; ⟨z,(Y 0).2.1 hz,e⟩) N
    rw [TT.length_wd] at w
    obtain ⟨j,l,r⟩ := hN c hc
    refine ⟨j*(p-1),0,j,c,p0,⟨l,r,by rwa [w]⟩,?_⟩
    have : j*(p-1)+j = p*j := by
      obtain ⟨q,rfl⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
      simp; ring
    rw [this]
    exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right p j)).symm
  have move {r r' : ℕ} (h : E r) (e : r ≡ r' [MOD g]) : E r' := by
    obtain ⟨s,j,x,sp,q,es⟩ := h
    have st : Stab a d p (r+r'*(p-1)) := (hg _).2 (by
      have a1 : r+r'*(p-1) ≡ r'+r'*(p-1) [MOD g] := e.add_right _
      have a2 : r'+r'*(p-1) = p*r' := by
        obtain ⟨q,rfl⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
        simp; ring
      rw [a2] at a1
      exact (Nat.modEq_zero_iff_dvd.1 (a1.trans (Nat.modEq_zero_iff_dvd.2 (gp.mul_right r')))))
    obtain ⟨k,⟨y,hy⟩,ek⟩ := st (0+j)
    obtain ⟨F,S,-,l1,r1⟩ := place ha hy
    refine ⟨s,j+k,x+F,sp,⟨by have := q.lo; omega,by have := q.hi; omega,?_⟩,?_⟩
    · have := (S.inner q.lo (Nat.le_add_right x n) q.hi).word
      rw [show x+F+n = x+n+F by omega,← this]
      exact q.mem
    · refine es.trans ?_
      have a1 : r'+(j+k) ≡ r'+(j+(r+r'*(p-1))) [MOD p] := (ek.add_left j).add_left r'
      have a2 : r'+(j+(r+r'*(p-1))) = r+j+p*r' := by
        obtain ⟨q,rfl⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
        simp; ring
      rw [a2] at a1
      refine (a1.trans ?_).symm
      simp [Nat.ModEq]
  obtain ⟨T₀,hT⟩ := free_target ha gr unb C.step T
  have free {e u : ℕ} (h : E e) (hu : Hi a d p u) : Self (Y (e+u+1)) := by
    obtain ⟨s,j,x,sp,q,es⟩ := h
    obtain ⟨t,ht,et,H⟩ := hu (T₀+j)
    have f := hT t (by omega) H (Nat.zero_le s) (big sp) q (by omega)
    rwa [C.congr (j := e+u+1) (Nat.ModEq.add_right 1 (by
      have a1 := (es.add_right (t-j)).trans (Nat.ModEq.refl _)
      rw [show e+j+(t-j) = e+t by omega] at a1
      exact a1.trans (et.add_left e)))] at f
  have lift {r : ℕ} (hr : Hi a d g r) : ∃ u, u ≡ r [MOD g] ∧ Hi a d p u := by
    by_contra! c
    have c' : ∀ v < p, v ≡ r [MOD g] → ∃ N, ∀ t ≥ N, t ≡ v [MOD p] → ¬ Ht a d t := by
      intro v _ e
      have := c v e
      unfold Hi at this
      push Not at this
      exact this
    choose! N hN using c'
    obtain ⟨t,ht,et,H⟩ := hr ((Finset.range p).sup N)
    have tp := Nat.mod_lt t p0
    have e2 : t%p ≡ r [MOD g] := ((Nat.mod_modEq t p).of_dvd gp).trans et
    exact hN (t%p) tp e2 t ((Finset.le_sup (f := N) (Finset.mem_range.2 tp)).trans ht)
      (Nat.mod_modEq t p).symm H
  obtain ⟨e,he⟩ := ne
  have all {r u : ℕ} (hr : Hi a d g r) (eu : u ≡ r [MOD g]) : Self (Y (e+u+1)) := by
    obtain ⟨v,ev,hv⟩ := lift hr
    have q : g*v+u ≡ v [MOD g] := by
      have : g*v+u ≡ u [MOD g] := by simp [Nat.ModEq]
      exact this.trans (eu.trans ev.symm)
    -- move the source by a multiple of `g`
    have m := move (r' := e+u+v*(p-1)) he (by
      have a1 : v*(p-1)+v = p*v := by
        obtain ⟨q,rfl⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
        simp; ring
      have a2 : e+u+v*(p-1)+v ≡ e+v [MOD g] := by
        rw [Nat.add_assoc,a1]
        have : e+u+p*v ≡ e+u+0 [MOD g] :=
          (Nat.modEq_zero_iff_dvd.2 (gp.mul_right v)).add_left (e+u)
        exact this.trans ((eu.trans ev.symm).add_left e)
      exact (Nat.ModEq.add_right_cancel' v a2).symm)
    have f := free m hv
    rwa [C.congr (j := e+u+1) (Nat.ModEq.add_right 1 (by
      have a1 : e+u+v*(p-1)+v = e+u+p*v := by
        obtain ⟨q,rfl⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
        simp; ring
      rw [a1]; simp [Nat.ModEq]))] at f
  have down (z i : ℕ) (h : i ≤ z) : D^[i] (Y z) = Y (z-i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),show z-i = z-(i+1)+1 by omega,C.step]
  have per : Function.IsPeriodicPt D p (Y (e+p)) := by
    change D^[p] (Y (e+p)) = _
    rw [down _ _ (by omega),Nat.add_sub_cancel,C.per]
  have two : 2*((Finset.range p).filter fun i => Self (D^[i] (Y (e+p)))).card < p := by
    have := FS.lemma_two_two o (Y (e+p)) p0 per
    unfold FS.free at this
    exact lt_of_eq_of_lt (congrArg (2*·) (congrArg Finset.card
      (Finset.filter_congr fun _ _ => Iff.rfl))) this
  set Tg := (Finset.range g).filter (Hi a d g) with hTg
  obtain ⟨q,rfl⟩ := gp
  have q0 : 0 < q := Nat.pos_of_mul_pos_left p0 |> fun h => h
  have cnt : Tg.card*q ≤ ((Finset.range (g*q)).filter fun i => Self (D^[i] (Y (e+g*q)))).card := by
    rw [← Finset.card_range q,← Finset.card_product,Finset.card_range]
    refine Finset.card_le_card_of_injOn (fun z => g*q-1-(z.1+g*z.2)) ?_ ?_
    · rintro ⟨r,c⟩ h
      rw [Finset.mem_coe,Finset.mem_product,hTg,Finset.mem_filter,Finset.mem_range,
        Finset.mem_range] at h
      obtain ⟨⟨rg,hr⟩,cq⟩ := h
      have b : g*(c+1) ≤ g*q := Nat.mul_le_mul_left g cq
      rw [Nat.mul_succ] at b
      rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
      change g*q-1-(r+g*c) < g*q ∧ Self (D^[g*q-1-(r+g*c)] _)
      refine ⟨by omega,?_⟩
      rw [down _ _ (by omega),show e+g*q-(g*q-1-(r+g*c)) = e+(r+g*c)+1 by omega]
      exact all hr (by simp [Nat.ModEq])
    · rintro ⟨r,c⟩ h ⟨r',c'⟩ h' eq
      rw [Finset.mem_coe,Finset.mem_product,hTg,Finset.mem_filter,Finset.mem_range,
        Finset.mem_range] at h h'
      have b : g*(c+1) ≤ g*q := Nat.mul_le_mul_left g h.2
      have b' : g*(c'+1) ≤ g*q := Nat.mul_le_mul_left g h'.2
      rw [Nat.mul_succ] at b b'
      have r1 := h.1.1
      have r2 := h'.1.1
      change g*q-1-(r+g*c) = g*q-1-(r'+g*c') at eq
      dsimp only at r1 r2
      have eq : r+g*c = r'+g*c' := by omega
      have m := congrArg (·%g) eq
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r1,Nat.mod_eq_of_lt r2] at m
      subst m
      rw [Nat.eq_of_mul_eq_mul_left g0 (Nat.add_left_cancel eq)]
  have small : 2*Tg.card < g := by
    by_contra c
    have := Nat.mul_le_mul_right q (not_lt.1 c)
    rw [Nat.mul_assoc] at this
    omega
  have tail : ∃ N, ∀ t ≥ N, Ht a d t → t%g ∈ Tg := by
    have ex (r : ℕ) : ∃ N, ¬ Hi a d g r → ∀ t ≥ N, t ≡ r [MOD g] → ¬ Ht a d t := by
      by_cases h : Hi a d g r
      · exact ⟨0,fun c => absurd h c⟩
      · unfold Hi at h
        push Not at h
        obtain ⟨N,hN⟩ := h
        exact ⟨N,fun _ => hN⟩
    choose N hN using ex
    refine ⟨(Finset.range g).sup N,fun t ht H => ?_⟩
    have tg := Finset.mem_range.2 (Nat.mod_lt t g0)
    rw [hTg,Finset.mem_filter]
    refine ⟨tg,?_⟩
    by_contra c
    exact hN _ c t ((Finset.le_sup (f := N) tg).trans ht) (Nat.mod_modEq t g).symm H
  have one : 0 < Tg.card := by
    obtain ⟨N,hN⟩ := tail
    obtain ⟨t,ht,H⟩ := unb N
    exact Finset.card_pos.2 ⟨_,hN t ht H⟩
  have half : Tg.card ≤ (g-1)/2 := by omega
  refine ⟨g,dvd_mul_right g q,by omega,?_,half,tail⟩
  have ex (r : ℕ) : ∃ N, ¬ g ∣ r → ∀ k, Age a d N k → ¬ k ≡ r [MOD g*q] := by
    by_cases h : g ∣ r
    · exact ⟨0,fun c => absurd h c⟩
    · have := mt (hg r).1 h
      unfold Stab at this
      push Not at this
      obtain ⟨N,hN⟩ := this
      exact ⟨N,fun _ => hN⟩
  choose N hN using ex
  refine ⟨(Finset.range (g*q)).sup N,fun k hk => ?_⟩
  by_contra c
  have kp := Finset.mem_range.2 (Nat.mod_lt k p0)
  refine hN (k%(g*q)) (fun h => c ?_) k (hk.down (Finset.le_sup (f := N) kp))
    (Nat.mod_modEq k (g*q)).symm
  exact (Nat.dvd_mod_iff (dvd_mul_right g q)).1 h

/-- One eligible cycle rules out transitivity of the hull. -/
theorem cycle_not_transitive :
    ¬ ∀ u ∈ Lg FC.Yh, ∀ v ∈ Lg FC.Yh, ∃ w ∈ Lg FC.Yh, u <:+: w ∧ v <:+: w := by
  obtain ⟨g,-,g3,D,-⟩ := cycle ha gr unb C o
  exact deep_not_transitive ha gr unb D (by omega)

/-- One eligible cycle rules out late pairs with `P(x) ≤ y ≤ P²(x)` for all deep fixed bands. -/
theorem cycle_no_return : ∃ m₀, ∀ m ≥ m₀, ∃ N, ∀ x ≥ N, ∀ y,
    Occ a d m x → Occ a d m y → P x ≤ y → y ≤ P (P x) → False := by
  obtain ⟨g,-,g3,D,-⟩ := cycle ha gr unb C o
  exact deep_no_return ha gr D g3

end Kol.Sl
