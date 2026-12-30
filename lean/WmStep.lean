import WmDef

/-!
# structure/self-reading-model, Section 3: from one level to the next

`Nx B b b'` says that b < b' are neighbours in the set B of boundaries. `Blk W t b b' s` collects the facts
of Lemma 1 for the block (b,b'] of the word W with the bit t. `extend`: over a word known below N one can
write repaired blocks on [N, P(N)), for every choice of the bits.
-/

namespace Kol.Wm
open List

/-- b and b' are successive boundaries. -/
def Nx (B : ℕ → Prop) (b b' : ℕ) : Prop := B b ∧ B b' ∧ b < b' ∧ ∀ c, b < c → c < b' → ¬ B c

lemma exists_nx {B : ℕ → Prop} {a c z : ℕ} (ha : B a) (hc : B c) (h : a ≤ z) (h' : z < c) :
    ∃ b b', Nx B b b' ∧ a ≤ b ∧ b ≤ z ∧ z < b' ∧ b' ≤ c := by
  classical
  have ex : ∃ d, z < d ∧ B d := ⟨c,h',hc⟩
  have g := Nat.findGreatest_spec (P := B) h ha
  have ge : a ≤ Nat.findGreatest B z := Nat.le_findGreatest h ha
  have le : Nat.findGreatest B z ≤ z := Nat.findGreatest_le z
  obtain ⟨f1,f2⟩ := Nat.find_spec ex
  refine ⟨_,_,⟨g,f2,by omega,fun d d1 d2 hd => ?_⟩,ge,le,f1,Nat.find_le ⟨h',hc⟩⟩
  rcases le_or_gt d z with k | k
  · have := Nat.le_findGreatest k hd; omega
  · exact Nat.find_min ex d2 ⟨k,hd⟩

lemma Nx.unique {B : ℕ → Prop} {b b' c c' z : ℕ} (h : Nx B b b') (g : Nx B c c') (h1 : b ≤ z)
    (h2 : z < b') (g1 : c ≤ z) (g2 : z < c') : b = c ∧ b' = c' := by
  obtain ⟨hb,hb',_,h⟩ := h
  obtain ⟨hc,hc',_,g⟩ := g
  constructor
  · by_contra n
    rcases Nat.lt_or_gt_of_ne n with n | n
    · exact h c n (by omega) hc
    · exact g b n (by omega) hb
  · by_contra n
    rcases Nat.lt_or_gt_of_ne n with n | n
    · exact g b' (by omega) n hb'
    · exact h c' (by omega) n hc'

/-- The facts of Lemma 1 for one block of W. -/
structure Blk (W : ℕ → Bool) (t : Bool) (b b' s : ℕ) : Prop where
  s1 : b+22 ≤ s
  s2 : s+21 ≤ b'
  same : ∀ z, b+21 ≤ z → z < s ∨ s+9 ≤ z → z+11 < b' → W z = raw W z
  noT : ∀ z, b ≤ z → z+2 < b' → ¬ (W z = W (z+1) ∧ W (z+1) = W (z+2))
  even : (PW W b').bodd = (PW W b).bodd
  begin : ∀ i < 12, W (b+i) = i.bodd
  begin2 : W (b+12) = false ∧ W (b+13) = false
  last : W (b'-1) = true ∧ W (b'-2) = true
  coin : (valsum (ws W (b+12) 9)).bodd = t
  bal : |G false false (ws W b (b'-b))| ≤ 254
  alt : ∀ z, b+12 ≤ z → z+8 ≤ b' → ∃ j, z ≤ j ∧ j < z+7 ∧ W j = W (j+1)

lemma ws_take_drop {W : ℕ → Bool} {b n i m : ℕ} (h : i+m ≤ n) : ((ws W b n).drop i).take m = ws W (b+i) m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ws_add,ws_add,append_assoc,List.drop_left' (ws_length _ _),List.take_left' (ws_length _ _)]

lemma Rep.blk {W : ℕ → Bool} {R : List Bool} {U : Bool → List Bool} {s b b' : ℕ} {t : Bool}
    (h : Rep R s U) (hb : b+R.length = b') (hR : ∀ i < R.length, raw W (b+i) = R.getD i false)
    (hW : ∀ i < R.length, W (b+i) = (U t).getD i false) : Blk W t b b' (b+s) := by
  subst hb
  have s1 := h.s1; have s2 := h.s2
  have e : ws W b R.length = U t := by
    have := eq_ws (W := W) (u := U t) (p := b) (by rw [h.len]; exact hW)
    rwa [h.len] at this
  refine ⟨by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z a c d
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ z by omega)
    rw [hW i (by omega),hR i (by omega)]; exact h.same t i (by omega) (by omega) (by omega)
  · intro z a c n
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [add_assoc,add_assoc,hW i (by omega),hW _ (by omega),hW _ (by omega)] at n
    exact h.noT t i (by rw [h.len]; omega) (by rw [h.len]; omega) n
  · rw [valsum_ws,e,Nat.bodd_add,h.even]; simp
  · intro i hi; rw [hW i (by omega)]; exact h.begin t i hi
  · rw [hW 12 (by omega),hW 13 (by omega)]; exact h.begin2 t
  · rw [show b+R.length-1 = b+(R.length-1) by omega,show b+R.length-2 = b+(R.length-2) by omega,
      hW _ (by omega),hW _ (by omega)]; exact h.last t
  · rw [← ws_take_drop (n := R.length) (by omega),e]; exact h.coin t
  · rw [Nat.add_sub_cancel_left,e]; exact h.bal t
  · intro z a c
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ z by omega)
    obtain ⟨j,j1,j2,j3⟩ := h.alt t i (by omega) (by omega)
    exact ⟨b+j,by omega,by omega,by rw [add_assoc,hW _ (by omega),hW _ (by omega)]; exact j3⟩

lemma twelve_sum : valsum twelve = 18 := by decide

/-- Section 3: the words of the next level, for all bits. The letters of the middle of a block (`lam`) and
the parity of P there up to the bit (`kap`) are known before the bits. -/
theorem extend {W : ℕ → Bool} {N : ℕ} (hN : NoTr W N) {F : ℕ → Prop} (FN : F N) (FP : F (PW W N))
    (gap : ∀ b b', Nx F b b' → N ≤ b → b' ≤ PW W N → b+128 ≤ b') :
    ∃ kap lam : ℕ → Bool, ∀ β : ℕ → Bool, ∃ W' : ℕ → Bool, (∀ z < N, W' z = W z) ∧
      ∀ b b', Nx F b b' → N ≤ b → b' ≤ PW W N → ∃ s, Blk W' (β b) b b' s ∧
        ∀ y, b+21 ≤ y → y+12 ≤ b' → W' y = lam y ∧
          (PW W' y).bodd = ((PW W' b).bodd ^^ β b ^^ kap y) := by
  classical
  have rl : ∀ b b', ∃ s U, Nx F b b' → N ≤ b → b' ≤ PW W N → Rep (ws (raw W) b (b'-b)) s U := by
    intro b b'
    by_cases h : Nx F b b' ∧ N ≤ b ∧ b' ≤ PW W N
    · obtain ⟨h,h1,h2⟩ := h
      have g := gap b b' h h1 h2
      obtain ⟨s,U,r⟩ := repair (R := ws (raw W) b (b'-b)) (by rw [ws_length]; omega)
        (by
          intro i _ hi e
          rw [ws_length] at hi
          rw [ws_getD (by omega),ws_getD (by omega),ws_getD (by omega)] at e
          exact raw_noT (b+i) e)
        (by
          intro i hi
          rw [ws_length] at hi
          obtain ⟨j,j1,j2,j3⟩ := raw_noFive hN (z := b+i) (by omega)
          obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ j by omega)
          exact ⟨m,by omega,by omega,by rw [ws_getD (by omega),ws_getD (by omega)]; exact j3⟩)
      exact ⟨s,U,fun _ _ _ => r⟩
    · exact ⟨0,fun _ => [],fun a b c => absurd ⟨a,b,c⟩ h⟩
  choose s U hU using rl
  have rg : ∀ z, ∃ b b', N ≤ z → z < PW W N → Nx F b b' ∧ N ≤ b ∧ b ≤ z ∧ z < b' ∧ b' ≤ PW W N := by
    intro z
    by_cases h : N ≤ z ∧ z < PW W N
    · obtain ⟨b,b',h⟩ := exists_nx FN FP h.1 h.2
      exact ⟨b,b',fun _ _ => h⟩
    · exact ⟨0,0,fun a b => absurd ⟨a,b⟩ h⟩
  choose l r lr using rg
  refine ⟨fun y => (valsum ((U (l y) (r y) false).drop 21 |>.take (y-l y-21))).bodd,
    fun y => (U (l y) (r y) false).getD (y-l y) false,fun β => ?_⟩
  set W' : ℕ → Bool := fun z => if z < N then W z else (U (l z) (r z) (β (l z))).getD (z-l z) false with w'
  have lo : ∀ z < N, W' z = W z := fun z hz => by simp [w',hz]
  refine ⟨W',lo,fun b b' h h1 h2 => ?_⟩
  have g := gap b b' h h1 h2
  have R := hU b b' h h1 h2
  have ln : (ws (raw W) b (b'-b)).length = b'-b := ws_length _ _
  have lre : ∀ i < b'-b, l (b+i) = b ∧ r (b+i) = b' := fun i hi => by
    obtain ⟨k,k1,k2,k3,k4⟩ := lr (b+i) (by omega) (by omega)
    exact k.unique h k2 k3 (by omega) (by omega)
  have val' : ∀ i < b'-b, W' (b+i) = (U b b' (β b)).getD i false := fun i hi => by
    obtain ⟨a,c⟩ := lre i hi
    simp [w',a,c,show ¬ b+i < N by omega]
  have B : Blk W' (β b) b b' (b+s b b') := by
    refine R.blk (by rw [ln]; omega) (fun i hi => ?_) (fun i hi => ?_)
    · rw [ln] at hi
      rw [ws_getD hi]
      exact (raw_congr (fun j hj => (lo j hj).symm) (by omega)).symm
    · rw [ln] at hi; exact val' i hi
  refine ⟨_,B,fun y y1 y2 => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ y by omega)
  obtain ⟨a,c⟩ := lre i (by omega)
  have md : ∀ m, 21 ≤ m → m < i+1 → W' (b+m) = (U b b' false).getD m false := fun m m1 m2 => by
    rw [val' m (by omega)]; exact R.mid _ _ m m1 (by rw [ln]; omega)
  refine ⟨by simp only [a,c,Nat.add_sub_cancel_left]; exact md i (by omega) (by omega),?_⟩
  simp only [a,c,Nat.add_sub_cancel_left]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 21 ≤ i by omega)
  have e1 : ws W' b 12 = twelve := by
    refine eq_ws (u := twelve) fun j hj => ?_
    have hj : j < 12 := hj
    rw [B.begin j hj]; interval_cases j <;> rfl
  have e2 : ws W' (b+21) n = ((U b b' false).drop 21).take n := by
    have L : (((U b b' false).drop 21).take n).length = n := by
      rw [length_take,length_drop,R.len,ln]; omega
    have := eq_ws (W := W') (u := ((U b b' false).drop 21).take n) (p := b+21) (fun j hj => by
      rw [L] at hj
      rw [add_assoc,md _ (by omega) (by omega)]
      simp [List.getD_eq_getElem?_getD,hj])
    rwa [L] at this
  rw [valsum_ws,show 21+n = 12+(9+n) by ring,ws_add,ws_add,valsum_append,valsum_append,e1,twelve_sum,
    show b+12+9 = b+21 by ring,e2,Nat.bodd_add,Nat.bodd_add,Nat.bodd_add,B.coin,
    show 12+(9+n)-21 = n by omega]
  simp

end Kol.Wm
