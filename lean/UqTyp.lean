import UqCol

/-!
# structure/unique-or-repeated, §2: copies of a type in a cell

* `us d X`: the type above a site of type X with digit d.
* `Nc h X Y`: the number of strings of h digits that lead from X to Y. `Nc_mul`: it is supermultiplicative.
* `copies`: the h-cell of site 0 has `Nc h X Y` sites of type X, where Y is the type of the letter above the cell.
-/

namespace Kol.Uq
open TT Dk FG
open TZ hiding lt
open DZ.Ray (R Agr cons)

/-- The type above a site of type X with digit d. -/
def us (d : Fin 3) (X : Bool × R) : Bool × R := (lt d,sp d X.1 X.2)

lemma us_inj (d : Fin 3) {X Y : Bool × R} (h : us d X = us d Y) : X = Y := by
  have h2 : sp d X.1 X.2 = sp d Y.1 Y.2 := congrArg Prod.snd h
  have a : X.1 = Y.1 := congrFun h2 0
  have b : (ad d X.1)⁻¹ X.2 = (ad d Y.1)⁻¹ Y.2 := congrArg DZ.Ray.tl h2
  rw [a] at b
  exact Prod.ext a ((ad d Y.1)⁻¹.injective b)

lemma ty_us {z : Z} (hz : NoTri z.1) : ty (up z) = us (dig z.1) (ty z) := by
  refine Prod.ext (up_letter z hz) ?_
  rw [up_eq]; rfl

open Classical in
/-- The number of strings of h digits that lead from the type X to the type Y. -/
noncomputable def Nc : ℕ → Bool × R → Bool × R → ℕ
  | 0, X, Y => if X = Y then 1 else 0
  | h+1, X, Y => ∑ d : Fin 3, Nc h (us d X) Y

lemma Nc_mul (h l : ℕ) : ∀ X Y W, Nc h X Y*Nc l Y W ≤ Nc (h+l) X W := by
  induction h with
  | zero =>
    intro X Y W
    rw [Nc,Nat.zero_add]
    split_ifs with g
    · rw [g,one_mul]
    · rw [zero_mul]; exact Nat.zero_le _
  | succ h ih =>
    intro X Y W
    rw [Nat.succ_add,Nc,Nc,Finset.sum_mul]
    exact Finset.sum_le_sum fun d _ => ih _ _ _

lemma Nc_le (h : ℕ) : ∀ X Y, Nc h X Y ≤ 3^h := by
  induction h with
  | zero => intro X Y; rw [Nc]; split_ifs <;> simp
  | succ h ih =>
    intro X Y
    rw [Nc]
    refine (Finset.sum_le_sum fun d _ => ih _ _).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,pow_succ,mul_comm]

/-- Below each site of the row above there is a site with a given digit and type, if they fit. -/
theorem down_site {z : Z} (hx : NoTri z.1) {k : ℤ} {d : Fin 3} {X : Bool × R}
    (h : ty (mv k (up z)) = us d X) :
    ∃ j, InRun z.1 j k ∧ dig (zsh j z.1) = d ∧ ty (mv j z) = X := by
  have hh := noTri_hd hx
  have h0 := isRS_hd hx
  have lk : DD z.1 k = lt d := by
    have : zsh k (DD z.1) 0 = lt d := congrArg Prod.fst h
    rwa [zsh,zero_add] at this
  have sc : rs (hd z.1) (k+1) = rs (hd z.1) k+(val (DD z.1 k) : ℤ) := rs_succ_eq hh h0 k
  obtain ⟨j,hj,e⟩ : ∃ j, InRun z.1 j k ∧ (d = 2 ↔ st (zsh j z.1) = -1) := by
    by_cases g : d = 2
    · have r : InRun z.1 (st z.1+rs (hd z.1) k+1) k := by
        refine ⟨by omega,?_⟩
        rw [sc,lk,g]; show _ < _+(_+((2:ℕ):ℤ)); push_cast; omega
      exact ⟨_,r,by rw [r.st_eq hx]; exact iff_of_true g (by ring)⟩
    · have r : InRun z.1 (st z.1+rs (hd z.1) k) k :=
        ⟨le_rfl,by have := rs_lt_succ hh h0 k; omega⟩
      exact ⟨_,r,by rw [r.st_eq hx]; exact iff_of_false g (by omega)⟩
  have hj' : NoTri (zsh j z.1) := hx.zsh j
  have dg : dig (zsh j z.1) = d := by
    have l : lt (dig (zsh j z.1)) = lt d := by
      have := DD_zero hj'
      rw [hj.DD_eq hx,zsh,zero_add,lk] at this
      exact this.symm
    by_cases g : d = 2
    · rw [g]; exact dig_eq_two_iff.2 (e.1 g)
    · exact lt_inj d _ g l.symm fun q => g (e.2 (dig_eq_two_iff.1 q))
  refine ⟨j,hj,dg,us_inj d ?_⟩
  have := ty_us (z := mv j z) hj'
  rw [show mv j z = mv j (z.1,z.2) from rfl,up_mv hx z.2 hj] at this
  rw [← h,this]
  exact congrArg (us · _) dg.symm

lemma up_X {z : Z} (hx : z.1 ∈ Xs) : (up z).1 ∈ Xs := DD_mem_Xs hx

/-- The sites below a cell of the row above are the cell one row lower. -/
lemma idx_iff {x : ℤ → Bool} {m : ℕ} (hx : x ∈ Xs) {z k : ℤ} (hk : InRun x z k) :
    (tl (m+1) x ≤ z ∧ z < th (m+1) x) ↔ (tl m (DD x) ≤ k ∧ k < th m (DD x)) := by
  refine ⟨idx_mem hx hk,fun ⟨a,b⟩ => ?_⟩
  have mo := (strictMono_rs (noTri_hd (noTri_of_mem_Xs hx)) (isRS_hd (noTri_of_mem_Xs hx))).monotone
  exact ⟨(add_le_add_right (mo a) _).trans hk.1,hk.2.trans_le (add_le_add_right (mo (by omega)) _)⟩

lemma InRun.uniq {x : ℤ → Bool} (hx : NoTri x) {z k k' : ℤ} (h : InRun x z k) (h' : InRun x z k') :
    k = k' := by
  have mo {i j : ℤ} : rs (hd x) i < rs (hd x) j ↔ i < j :=
    (strictMono_rs (noTri_hd hx) (isRS_hd hx)).lt_iff_lt
  have a := h.1.trans_lt h'.2
  have b := h'.1.trans_lt h.2
  have a : k < k'+1 := mo.1 (by omega)
  have b : k' < k+1 := mo.1 (by omega)
  omega

open Classical in
/-- The copies of the type X in the h-cell of site 0. -/
noncomputable def Cp (h : ℕ) (z : Z) (X : Bool × R) : Finset ℤ :=
  (Finset.Ico (tl h z.1) (th h z.1)).filter fun j => ty (mv j z) = X

lemma mem_Cp {h : ℕ} {z : Z} {X : Bool × R} {j : ℤ} :
    j ∈ Cp h z X ↔ (tl h z.1 ≤ j ∧ j < th h z.1) ∧ ty (mv j z) = X := by
  classical
  unfold Cp
  exact Finset.mem_filter.trans (and_congr Finset.mem_Ico Iff.rfl)

/-- **The copies in a cell are counted by strings of digits.** -/
theorem copies (h : ℕ) : ∀ (z : Z) (_ : z.1 ∈ Xs) (X : Bool × R),
    (Cp h z X).card = Nc h X (ty (up^[h] z)) := by
  classical
  induction h with
  | zero =>
    intro z _ X
    have : Cp 0 z X = if X = ty z then {0} else ∅ := by
      ext j
      rw [mem_Cp]
      show (0 ≤ j ∧ j < 1) ∧ _ ↔ _
      split_ifs with g
      · rw [Finset.mem_singleton]
        constructor
        · rintro ⟨h,_⟩; omega
        · rintro rfl; exact ⟨by omega,by rw [mv_zero,g]⟩
      · refine iff_of_false ?_ (Finset.notMem_empty _)
        rintro ⟨h,k⟩
        have : j = 0 := by omega
        rw [this,mv_zero] at k; exact g k.symm
    rw [this,Nc]
    show _ = if X = ty z then 1 else 0
    split_ifs <;> simp
  | succ h ih =>
    intro z hz X
    have nt := noTri_of_mem_Xs hz
    rw [Function.iterate_succ_apply,Nc,Finset.card_eq_sum_card_fiberwise
      (f := fun j => dig (zsh j z.1)) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ih (up z) (up_X hz) (us d X)]
    choose f hf using exists_inRun nt
    refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj,e⟩ := Finset.mem_filter.1 hj
      obtain ⟨c,t⟩ := mem_Cp.1 hj
      refine mem_Cp.2 ⟨(idx_iff hz (hf j)).1 c,?_⟩
      rw [← up_mv nt z.2 (hf j),ty_us (nt.zsh j)]
      exact congrArg₂ us e t
    · intro i hi j hj e
      have ei := (Finset.mem_filter.1 hi).2
      have ej := (Finset.mem_filter.1 hj).2
      have a := (hf i).st_eq nt
      have b := (hf j).st_eq nt
      have e : f i = f j := e
      have : st (zsh i z.1) = st (zsh j z.1) := by
        have q := (dig_eq_two_iff (x := zsh i z.1)).symm.trans
          ((iff_of_eq (congrArg (· = 2) (ei.trans ej.symm))).trans dig_eq_two_iff)
        rcases st_cases (zsh i z.1) with ⟨p,_⟩ | ⟨p,_⟩ <;>
          rcases st_cases (zsh j z.1) with ⟨r,_⟩ | ⟨r,_⟩ <;> omega
      rw [a,b,e] at this; omega
    · intro k hk
      obtain ⟨c,t⟩ := mem_Cp.1 hk
      obtain ⟨j,r,e,g⟩ := down_site nt t
      exact ⟨j,Finset.mem_filter.2 ⟨mem_Cp.2 ⟨(idx_iff hz r).2 c,g⟩,e⟩,InRun.uniq nt (hf j) r⟩

/-- M_h: the number of copies of the type of site 0 in its h-cell. -/
noncomputable def Mc (h : ℕ) (z : Z) : ℕ := (Cp h z (ty z)).card

lemma Mc_eq {z : Z} (hz : z.1 ∈ Xs) (h : ℕ) : Mc h z = Nc h (ty z) (ty (up^[h] z)) := copies h z hz _

lemma Mc_pos {z : Z} (hz : z.1 ∈ Xs) (h : ℕ) : 0 < Mc h z :=
  Finset.card_pos.2 ⟨0,mem_Cp.2 ⟨tl_nonpos_th_pos h hz,by rw [mv_zero]⟩⟩

lemma up_it_X {z : Z} (hz : z.1 ∈ Xs) (h : ℕ) : (up^[h] z).1 ∈ Xs := by
  induction h with
  | zero => exact hz
  | succ h ih => rw [Function.iterate_succ_apply']; exact up_X ih

/-- M_{h+l} ≥ M_h·M_l∘T^h. -/
theorem Mc_mul {z : Z} (hz : z.1 ∈ Xs) (h l : ℕ) : Mc h z*Mc l (up^[h] z) ≤ Mc (h+l) z := by
  rw [Mc_eq hz,Mc_eq (up_it_X hz h),Mc_eq hz,← Function.iterate_add_apply,add_comm l h]
  exact Nc_mul h l _ _ _

lemma Mc_le {z : Z} (hz : z.1 ∈ Xs) (h : ℕ) : Mc h z ≤ 3^h := (Mc_eq hz h).trans_le (Nc_le h _ _)

/-- Larger cells hold more copies. -/
lemma Mc_mono {z : Z} (hz : z.1 ∈ Xs) : Monotone fun h => Mc h z :=
  monotone_nat_of_le_succ fun h => Finset.card_le_card fun j hj => by
    obtain ⟨⟨a,b⟩,c⟩ := mem_Cp.1 hj
    have := tile_mono h hz
    exact mem_Cp.2 ⟨⟨this.1.trans a,b.trans_le this.2⟩,c⟩

end Kol.Uq
