import RgMean

/-!
# structure/decoding-group-random-elements, §6: the groups behind joint smoothing

K_n is the group of all k with (1,J(1,k)) in Λ_{n+1}; in the note's terms, the values of χ and of d at k
are both trivial. The elements J(J(r,r⁻¹),J(r⁻¹,r)), r in L_n, all lie in K_{n+2}.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-- x and y on n digits. -/
def xe (n : ℕ) : Pn n := (aa n)⁻¹*bb n
def ye (n : ℕ) : Pn n := bb n*(aa n)⁻¹
lemma xe_L : xe n ∈ Lk n := Gp.x_mem
lemma ye_L : ye n ∈ Lk n := Gp.y_mem
lemma inv_La {u : Pn n} (h : u ∈ Lk n) : (u,u⁻¹) ∈ La n := Gp.lam_inv (ss_one n) (expo n) h
lemma xy_Nk : xe n*ye n ∈ Nk n := by
  have a := mul_mem (inv_mem (inv_La (xe_L (n := n)))) (Gp.lam_swap (Gp.yx_mem (ss_one n) (expo n)))
  refine mem_Nk.2 ?_
  have e : ((xe n,(xe n)⁻¹)⁻¹*((bb n*(aa n)⁻¹,(aa n)⁻¹*bb n) : Pn n×Pn n).swap) = (1,xe n*ye n) :=
    Prod.ext (inv_mul_cancel (xe n)) (by
      show ((xe n)⁻¹)⁻¹*ye n = _
      rw [inv_inv])
  rwa [e] at a

lemma cmm {H : Type*} [Group H] {S : Subgroup H} {g w : H} (hg : g ∈ S) (hw : w ∈ S) :
    g*w*g⁻¹*w⁻¹ ∈ ⁅S,S⁆ := Subgroup.commutator_mem_commutator hg hw
lemma cml {H : Type*} [Group H] {S P : Subgroup H} (h : ∀ g ∈ S, ∀ w ∈ S, g*w*g⁻¹*w⁻¹ ∈ P) :
    ⁅S,S⁆ ≤ P := Subgroup.commutator_le.2 h

/-- The commutator group of L_n. -/
def Dk (n : ℕ) : Subgroup (Pn n) := ⁅Lk n,Lk n⁆

/-- If P is stable under conjugation and contains [x,y], then it contains the commutators of L. -/
lemma Dk_le (P : Subgroup (Pn n)) (hc : ∀ g ∈ Ga n, ∀ u ∈ P, g*u*g⁻¹ ∈ P)
    (h : (xe n)*(ye n)*(xe n)⁻¹*(ye n)⁻¹ ∈ P) : Dk n ≤ P := by
  let Q := P.subgroupOf (Ga n)
  have : Q.Normal := ⟨fun q hq g => Subgroup.mem_subgroupOf.2
    (hc g g.2 q (Subgroup.mem_subgroupOf.1 hq))⟩
  let f := QuotientGroup.mk' Q
  have k : ∀ (g h : Pn n) (hg : g ∈ Ga n) (hh : h ∈ Ga n),
      Commute (f ⟨g,hg⟩) (f ⟨h,hh⟩) ↔ g*h*g⁻¹*h⁻¹ ∈ P := fun g h hg hh => by
    have e : f (⟨g,hg⟩*⟨h,hh⟩*⟨g,hg⟩⁻¹*⟨h,hh⟩⁻¹) = 1 ↔ g*h*g⁻¹*h⁻¹ ∈ P :=
      (QuotientGroup.eq_one_iff _).trans Subgroup.mem_subgroupOf
    rw [← e,map_mul,map_mul,map_mul,map_inv,map_inv,← commutatorElement_def,
      commutatorElement_eq_one_iff_commute]
  have G : ∀ {g}, g ∈ Lk n → g ∈ Ga n := fun h => Gp.Lg_le h
  have a : ∀ g (hg : g ∈ Lk n), (∀ z (hz : z ∈ Ga n), z = xe n ∨ z = ye n →
      Commute (f ⟨z,hz⟩) (f ⟨g,G hg⟩)) := fun g hg => by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rintro z hz (rfl | rfl) <;> rcases hg with rfl | rfl
      · exact Commute.refl _
      · exact (k _ _ _ _).2 h
      · exact ((k _ _ (G xe_L) (G ye_L)).2 h).symm
      · exact Commute.refl _
    | one => intro z hz _; exact (map_one f).symm ▸ Commute.one_right _
    | mul u v hu hv iu iv =>
      intro z hz h'
      have := (iu z hz h').mul_right (iv z hz h')
      rwa [← map_mul] at this
    | inv u hu iu =>
      intro z hz h'
      have := (iu z hz h').inv_right
      rwa [← map_inv] at this
  have b : ∀ g (hg : g ∈ Lk n), ∀ w (hw : w ∈ Lk n), Commute (f ⟨g,G hg⟩) (f ⟨w,G hw⟩) :=
      fun g hg => by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact fun w hw => a w hw g _ hg
    | one => intro w hw; exact (map_one f).symm ▸ Commute.one_left _
    | mul u v hu hv iu iv =>
      intro w hw
      have := (iu w hw).mul_left (iv w hw)
      rwa [← map_mul] at this
    | inv u hu iu =>
      intro w hw
      have := (iu w hw).inv_left
      rwa [← map_inv] at this
  exact cml fun g hg w hw => (k _ _ _ _).1 (b g hg w hw)

lemma sg_Lk {g : Pn n} (hg : g ∈ Lk n) : ∀ p ∈ Ga n, p*g*p⁻¹ ∈ Lk n := fun p hp => by
  obtain ⟨q,hq⟩ := Gp.lam_onto hp
  have y : ye n = sg n*xe n*sg n := Gp.y_conj (ss_one n)
  have k := sg_sq n
  have s : ∀ g ∈ Lk n, sg n*g*sg n ∈ Lk n := fun g hg => by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact (show sg n*xe n*sg n ∈ Lk n from y ▸ ye_L)
      · have : sg n*ye n*sg n = xe n := by
          rw [y]
          calc _ = (sg n*sg n)*xe n*(sg n*sg n) := by group
            _ = _ := by rw [k]; group
        exact (show sg n*ye n*sg n ∈ Lk n from this ▸ xe_L)
    | one => rw [mul_one,k]; exact one_mem _
    | mul u v _ _ hu hv =>
      have := mul_mem hu hv
      rwa [show sg n*u*sg n*(sg n*v*sg n) = sg n*(u*v)*sg n by
        calc _ = sg n*u*(sg n*sg n)*v*sg n := by group
          _ = _ := by rw [k]; group] at this
    | inv u _ hu =>
      have := inv_mem hu
      rwa [show (sg n*u*sg n)⁻¹ = sg n*u⁻¹*sg n by rw [mul_inv_rev,mul_inv_rev,sg_inv]; group] at this
  rcases Gp.dich (ss_one n) hp with h | h
  · exact mul_mem (mul_mem h hg) (inv_mem h)
  · -- p = a·l and a = s·x
    have e : aa n = sg n*xe n := by unfold sg xe; group
    have f : p*g*p⁻¹ = sg n*(xe n*((aa n)⁻¹*p)*g*(xe n*((aa n)⁻¹*p))⁻¹)*sg n := by
      have : p = sg n*(xe n*((aa n)⁻¹*p)) := by
        rw [← mul_assoc,← e]; group
      conv_lhs => rw [this]
      rw [mul_inv_rev,sg_inv]; group
    rw [f]
    have := mul_mem (xe_L (n := n)) h
    exact s _ (mul_mem (mul_mem this hg) (inv_mem this))

lemma Dk_conj {p u : Pn n} (hp : p ∈ Ga n) (hu : u ∈ Dk n) : p*u*p⁻¹ ∈ Dk n := by
  have : Dk n ≤ (Dk n).comap (MulAut.conj p).toMonoidHom := by
    refine cml fun g hg w hw => ?_
    show p*(g*w*g⁻¹*w⁻¹)*p⁻¹ ∈ Dk n
    have := cmm (sg_Lk hg p hp) (sg_Lk hw p hp)
    rwa [show p*g*p⁻¹*(p*w*p⁻¹)*(p*g*p⁻¹)⁻¹*(p*w*p⁻¹)⁻¹ = p*(g*w*g⁻¹*w⁻¹)*p⁻¹ by group] at this
  exact this hu

lemma Dk_L : Dk n ≤ Lk n := cml fun _ hg _ hw =>
  mul_mem (mul_mem (mul_mem hg hw) (inv_mem hg)) (inv_mem hw)
/-- The commutators of L are in N. -/
lemma Dk_Nk : Dk n ≤ Nk n := Dk_le _ (fun _ hg _ hu => Nk_conj hg hu) (by
  have a := xy_Nk (n := n)
  have b := Nk_conj (inv_mem (Gp.Lg_le (xe_L (n := n)))) (inv_mem a)
  have := mul_mem a (Nk_conj (Gp.Lg_le (xe_L (n := n))) b)
  have c := mul_mem a b
  rwa [show xe n*ye n*((xe n)⁻¹*(xe n*ye n)⁻¹*(xe n)⁻¹⁻¹) = xe n*ye n*(xe n)⁻¹*(ye n)⁻¹ by group] at c)

lemma J_L {p : Pn n×Pn n} (h : p ∈ La n) : Jn n p ∈ Lk (n+1) := mem_Lg.2 ⟨p,h,rfl⟩
lemma J_G {p : Pn n×Pn n} (h : p ∈ La n) : Jn n p ∈ Ga (n+1) := Gp.Lg_le (J_L h)

/-- J(1,·) sends commutators of L_n to commutators of L_{n+1}. -/
lemma Dk_J {w : Pn n} (hw : w ∈ Dk n) : Jn n (1,w) ∈ Dk (n+1) := by
  refine Dk_le ((Dk (n+1)).comap ((Jn n).comp (MonoidHom.inr _ _))) (fun g hg u hu => ?_) ?_ hw
  · obtain ⟨p,hp⟩ := Gp.lam_onto hg
    have := Dk_conj (J_G (Gp.lam_swap hp)) hu
    show Jn n (1,g*u*g⁻¹) ∈ Dk (n+1)
    rwa [show Jn n (g,p).swap*((Jn n).comp (MonoidHom.inr _ _)) u*(Jn n (g,p).swap)⁻¹ =
      Jn n (1,g*u*g⁻¹) by
        show Jn n (p,g)*Jn n (1,u)*(Jn n (p,g))⁻¹ = _
        rw [← map_inv,← map_mul,← map_mul]
        congr 1
        exact Prod.ext (by show p*1*p⁻¹ = 1; group) rfl] at this
  · -- [x,xy] is a conjugate of [x,y]
    have a : Jn n ((xe n)⁻¹,xe n) ∈ Lk (n+1) := J_L (Gp.lam_swap (inv_La xe_L))
    have b : Jn n (1,xe n*ye n) ∈ Lk (n+1) := J_L (mem_Nk.1 xy_Nk)
    have c := cmm a b
    have d := Dk_conj (inv_mem (Gp.Lg_le a)) c
    show Jn n (1,xe n*ye n*(xe n)⁻¹*(ye n)⁻¹) ∈ Dk (n+1)
    rwa [show (Jn n ((xe n)⁻¹,xe n))⁻¹*(Jn n ((xe n)⁻¹,xe n)*Jn n (1,xe n*ye n)*
        (Jn n ((xe n)⁻¹,xe n))⁻¹*(Jn n (1,xe n*ye n))⁻¹)*
        (Jn n ((xe n)⁻¹,xe n))⁻¹⁻¹ = Jn n (1,xe n*ye n*(xe n)⁻¹*(ye n)⁻¹) by
      simp only [← map_inv,← map_mul]
      congr 1
      refine Prod.ext ?_ ?_
      · show (xe n)⁻¹⁻¹*((xe n)⁻¹*1*(xe n)⁻¹⁻¹*1⁻¹)*(xe n)⁻¹⁻¹⁻¹ = 1
        group
      · show (xe n)⁻¹*(xe n*(xe n*ye n)*(xe n)⁻¹*(xe n*ye n)⁻¹)*(xe n)⁻¹⁻¹ = _
        group] at d

lemma sg_pair (u v : Pn n) : sg (n+1)*Jn n (u,v)*sg (n+1) = Jn n (v,u) := by
  refine Equiv.ext fun z => ?_
  rw [← Fin.cons_self_tail z]
  show sg (n+1) (Jn n (u,v) (sg (n+1) _)) = _
  rw [sg_J,Jn_cons,sg_J,Jn_cons]
  cases z 0 <;> rfl
lemma Dk_J' {w : Pn n} (hw : w ∈ Dk n) : Jn n (w,1) ∈ Dk (n+1) := by
  have := Dk_conj (sg_mem (n+1)) (Dk_J hw)
  rwa [sg_inv,sg_pair] at this
lemma Dk_JJ {u v : Pn n} (hu : u ∈ Dk n) (hv : v ∈ Dk n) : Jn n (u,v) ∈ Dk (n+1) := by
  have := mul_mem (Dk_J' hu) (Dk_J hv)
  rwa [← map_mul,Prod.mk_mul_mk,mul_one,one_mul] at this

/-- **K_n.** -/
def Kk (n : ℕ) : Subgroup (Pn n) := (Nk (n+1)).comap ((Jn n).comp (MonoidHom.inr _ _))
lemma mem_Kk {k : Pn n} : k ∈ Kk n ↔ Jn n (1,k) ∈ Nk (n+1) := Iff.rfl
lemma Dk_Kk : Dk n ≤ Kk n := fun _ h => Dk_Nk (Dk_J h)
lemma Kk_Nk : Kk n ≤ Nk n := fun k h => by
  obtain ⟨p,hp,e⟩ := mem_Lg.1 (Nk_Lk (mem_Kk.1 h))
  rw [Jn_inj n e] at hp
  exact mem_Nk.2 hp

/-- The element with sections r, r⁻¹, r⁻¹, r at depth two. -/
def qd (r : Pn n) : Pn (n+2) := Jn (n+1) (Jn n (r,r⁻¹),Jn n (r⁻¹,r))

/-- Reordering inside L costs an element of the commutator group. -/
lemma comm_mem {u v : Pn n} (hu : u ∈ Lk n) (hv : v ∈ Lk n) : (u*v)⁻¹*(v*u) ∈ Dk n := by
  have := cmm (inv_mem hv) (inv_mem hu)
  rwa [show v⁻¹*u⁻¹*v⁻¹⁻¹*u⁻¹⁻¹ = (u*v)⁻¹*(v*u) by group] at this

/-- **All J(J(r,r⁻¹),J(r⁻¹,r)) are in K.** -/
theorem qd_Kk {r : Pn n} (hr : r ∈ Lk n) : qd r ∈ Kk (n+2) := by
  have X : Jn n (xe n,(xe n)⁻¹) = (xe (n+1))⁻¹*ye (n+1) := by
    show _ = ((aa (n+1))⁻¹*bb (n+1))⁻¹*(bb (n+1)*(aa (n+1))⁻¹)
    rw [← Jx,← Jy,← map_inv,← map_mul]
    congr 1
  have Y : Jn n (ye n,(ye n)⁻¹) = ye (n+1)*(xe (n+1))⁻¹ := by
    show _ = (bb (n+1)*(aa (n+1))⁻¹)*((aa (n+1))⁻¹*bb (n+1))⁻¹
    rw [← Jx,← Jy,← map_inv,← map_mul]
    congr 1
  have i : ∀ u : Pn n, Jn n (u⁻¹,u) = (Jn n (u,u⁻¹))⁻¹ := fun u => by
    rw [← map_inv]; congr 1
  have X' : Jn (n+1) (xe (n+1),(xe (n+1))⁻¹) = (xe (n+2))⁻¹*ye (n+2) := by
    show _ = ((aa (n+2))⁻¹*bb (n+2))⁻¹*(bb (n+2)*(aa (n+2))⁻¹)
    rw [← Jx,← Jy,← map_inv,← map_mul]
    congr 1
  have Y' : Jn (n+1) (ye (n+1),(ye (n+1))⁻¹) = ye (n+2)*(xe (n+2))⁻¹ := by
    show _ = (bb (n+2)*(aa (n+2))⁻¹)*((aa (n+2))⁻¹*bb (n+2))⁻¹
    rw [← Jx,← Jy,← map_inv,← map_mul]
    congr 1
  have xm := xe_L (n := n+1)
  have ym := ye_L (n := n+1)
  have xm' := xe_L (n := n+2)
  have ym' := ye_L (n := n+2)
  induction hr using Subgroup.closure_induction with
  | mem r hr =>
    refine Dk_Kk ?_
    rcases hr with rfl | rfl
    · show Jn (n+1) (Jn n (xe n,(xe n)⁻¹),Jn n ((xe n)⁻¹,xe n)) ∈ _
      rw [i,X]
      have a := Dk_J (comm_mem (inv_mem ym) xm)
      have b : ((xe (n+2))⁻¹*ye (n+2))⁻¹*(ye (n+2)*(xe (n+2))⁻¹) ∈ Dk (n+2) :=
        comm_mem (inv_mem xm') ym'
      have c := mul_mem (mul_mem b (one_mem _)) (Dk_J (comm_mem xm (inv_mem ym)))
      rw [mul_one,← X',← Y',← map_inv,← map_mul,← map_mul] at c
      convert c using 2
      refine Prod.ext ?_ ?_
      · show (xe (n+1))⁻¹*ye (n+1) = (xe (n+1))⁻¹*ye (n+1)*1
        group
      · show ((xe (n+1))⁻¹*ye (n+1))⁻¹ =
          (xe (n+1))⁻¹⁻¹*(ye (n+1))⁻¹*((xe (n+1)*(ye (n+1))⁻¹)⁻¹*((ye (n+1))⁻¹*xe (n+1)))
        group
    · show Jn (n+1) (Jn n (ye n,(ye n)⁻¹),Jn n ((ye n)⁻¹,ye n)) ∈ _
      rw [i,Y]
      have b : (ye (n+2)*(xe (n+2))⁻¹)*((xe (n+2))⁻¹*ye (n+2))⁻¹ ∈ Dk (n+2) := by
        have := Dk_conj (Gp.Lg_le (mul_mem ym' (inv_mem xm'))) (comm_mem (inv_mem xm') ym')
        rwa [show ye (n+2)*(xe (n+2))⁻¹*(((xe (n+2))⁻¹*ye (n+2))⁻¹*(ye (n+2)*(xe (n+2))⁻¹))*
          (ye (n+2)*(xe (n+2))⁻¹)⁻¹ = (ye (n+2)*(xe (n+2))⁻¹)*((xe (n+2))⁻¹*ye (n+2))⁻¹ by group] at this
      have c := mul_mem b (Dk_J (comm_mem (inv_mem ym) xm))
      rw [← X',← Y',← map_inv,← map_mul,← map_mul] at c
      convert c using 2
      refine Prod.ext ?_ ?_
      · show ye (n+1)*(xe (n+1))⁻¹ = ye (n+1)*(xe (n+1))⁻¹*1
        group
      · show (ye (n+1)*(xe (n+1))⁻¹)⁻¹ =
          (ye (n+1))⁻¹*(xe (n+1))⁻¹⁻¹*(((ye (n+1))⁻¹*xe (n+1))⁻¹*(xe (n+1)*(ye (n+1))⁻¹))
        group
  | one =>
    have : qd (1 : Pn n) = 1 := by
      unfold qd
      rw [inv_one,show ((1:Pn n),(1:Pn n)) = 1 from rfl,map_one]; exact map_one _
    rw [this]; exact one_mem _
  | mul u v hu hv iu iv =>
    have w := comm_mem (inv_mem hu) (inv_mem hv)
    have c := mul_mem (mul_mem iu iv) (Dk_Kk (Dk_JJ (Dk_J w) (Dk_J' w)))
    unfold qd at c ⊢
    rw [← map_mul,← map_mul] at c
    convert c using 2
    refine Prod.ext ?_ ?_
    · show Jn n (u*v,(u*v)⁻¹) = Jn n (u,u⁻¹)*Jn n (v,v⁻¹)*Jn n (1,_)
      rw [← map_mul,← map_mul]
      congr 1
      exact Prod.ext (mul_one _).symm (by
        show (u*v)⁻¹ = u⁻¹*v⁻¹*((u⁻¹*v⁻¹)⁻¹*(v⁻¹*u⁻¹)); group)
    · show Jn n ((u*v)⁻¹,u*v) = Jn n (u⁻¹,u)*Jn n (v⁻¹,v)*Jn n (_,1)
      rw [← map_mul,← map_mul]
      congr 1
      exact Prod.ext (by show (u*v)⁻¹ = u⁻¹*v⁻¹*((u⁻¹*v⁻¹)⁻¹*(v⁻¹*u⁻¹)); group) (mul_one _).symm
  | inv u hu iu =>
    have := inv_mem iu
    unfold qd at this ⊢
    rw [← map_inv] at this
    convert this using 2
    refine Prod.ext ?_ ?_
    · show Jn n (u⁻¹,u⁻¹⁻¹) = (Jn n (u,u⁻¹))⁻¹
      rw [← map_inv]; rfl
    · show Jn n (u⁻¹⁻¹,u⁻¹) = (Jn n (u⁻¹,u))⁻¹
      rw [← map_inv]; rfl

#print axioms qd_Kk
end Kol.Rg
