import OaPress

/-!
# relatives/odd-alphabet-complexity, §7: affine maps on four coordinates

Vectors have coordinates x, y, z, h. For parameters r, η, C, D the maps are
`step e (x,y,z,h) = (ηx+rηy+rh+[e]Dz+C, x, y, rh+[e]Dz)`, and `lin e` is the same without C.
All coefficients are nonnegative. `Par` lists what is needed of the parameters and of the first
vector α; `Par.sys` shows that they give a system `Sys`.
-/

namespace Kol.Oa
open List

@[ext] structure V4 where
  (x y z h : ℝ)

namespace V4
def Le (v w : V4) : Prop := v.x ≤ w.x ∧ v.y ≤ w.y ∧ v.z ≤ w.z ∧ v.h ≤ w.h
def add (v w : V4) : V4 := ⟨v.x+w.x,v.y+w.y,v.z+w.z,v.h+w.h⟩
def sm (k : ℝ) (v : V4) : V4 := ⟨k*v.x,k*v.y,k*v.z,k*v.h⟩
def one : V4 := ⟨1,1,1,1⟩
def nm (v : V4) : ℝ := v.x+v.y+v.z+v.h

lemma Le.trans {u v w : V4} (a : Le u v) (b : Le v w) : Le u w :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.1.trans b.2.2.1,a.2.2.2.trans b.2.2.2⟩
lemma Le.nm {u v : V4} (a : Le u v) : u.nm ≤ v.nm := by
  obtain ⟨a,b,c,d⟩ := a; unfold V4.nm; linarith
lemma nm_sm (k : ℝ) (v : V4) : (sm k v).nm = k*v.nm := by unfold sm nm; ring
end V4
open V4

section
variable (r η C D : ℝ)

def ei (e : Bool) : ℝ := if e then 1 else 0
def step (e : Bool) (v : V4) : V4 :=
  ⟨η*v.x+r*η*v.y+r*v.h+ei e*D*v.z+C,v.x,v.y,r*v.h+ei e*D*v.z⟩
def lin (e : Bool) (v : V4) : V4 :=
  ⟨η*v.x+r*η*v.y+r*v.h+ei e*D*v.z,v.x,v.y,r*v.h+ei e*D*v.z⟩
/-- The maps of a word, the newest letter first. -/
def act : List Bool → V4 → V4
  | [],v => v
  | e::u,v => step r η C D e (act u v)
def lac : List Bool → V4 → V4
  | [],v => v
  | e::u,v => lin r η D e (lac u v)
end

variable {r η C D : ℝ} {α : V4} {b L t g c' : ℝ}

lemma ei_nn (e) : 0 ≤ ei e := by unfold ei; split_ifs <;> norm_num

lemma act_app (v u : List Bool) (V : V4) : act r η C D (v++u) V = act r η C D v (act r η C D u V) := by
  induction v with
  | nil => rfl
  | cons e v ih => rw [cons_append,act,act,ih]

/-- The hypotheses on the parameters and on the first vector. -/
structure Par (r η C D : ℝ) (α : V4) (b L t g c' : ℝ) : Prop where
  r1 : 1 ≤ r
  η0 : 0 < η
  C0 : 0 ≤ C
  D0 : 0 < D
  t1 : 1 ≤ t
  t2 : t ≤ 2
  g0 : 0 ≤ g
  g1 : g ≤ 2
  cmp : t+C ≤ η*t+r*η*t+r*g
  pα : Le ⟨t,t,t,g⟩ α
  b1 : 1 ≤ b
  L1 : 1 < L
  c0 : 0 < c'
  gL : ∀ e u, L*(act r η C D u α).x ≤ (act r η C D (e::u) α).x
  gb : ∀ e u, (act r η C D (e::u) α).x ≤ b*(act r η C D u α).x
  xy : ∀ u, (act r η C D u α).y ≤ (act r η C D u α).x ∧ (act r η C D u α).x ≤ b*(act r η C D u α).y
  yz : ∀ u, (act r η C D u α).z ≤ (act r η C D u α).y ∧ (act r η C D u α).y ≤ b*(act r η C D u α).z
  hx : ∀ u, 0 ≤ (act r η C D u α).h ∧ (act r η C D u α).h ≤ (act r η C D u α).x
  hl : ∀ u, Le (sm (c'*(act r η C D u α).x) α) (act r η C D u α)

namespace Par
variable (P : Par r η C D α b L t g c')
include P

lemma lin_mono (e) {v w : V4} (a : Le v w) : Le (lin r η D e v) (lin r η D e w) := by
  obtain ⟨a,b,c,d⟩ := a
  have r0 : 0 ≤ r := by linarith [P.r1]
  have h0 := P.η0.le
  have k : 0 ≤ ei e*D := mul_nonneg (ei_nn e) P.D0.le
  have a1 := mul_le_mul_of_nonneg_left a h0
  have a2 := mul_le_mul_of_nonneg_left b (mul_nonneg r0 h0)
  have a3 := mul_le_mul_of_nonneg_left c k
  have a4 := mul_le_mul_of_nonneg_left d r0
  exact ⟨by change _+_+_+_ ≤ _+_+_+_; linarith,a,b,by change _+_ ≤ _+_; linarith⟩
lemma step_mono (e) {v w : V4} (a : Le v w) : Le (step r η C D e v) (step r η C D e w) := by
  obtain ⟨a,b,c,d⟩ := P.lin_mono e a
  exact ⟨add_le_add_left a C,b,c,d⟩
lemma act_mono (u) {v w : V4} (a : Le v w) : Le (act r η C D u v) (act r η C D u w) := by
  induction u with
  | nil => exact a
  | cons e u ih => exact P.step_mono e ih

omit P in
lemma lac_sm (k : ℝ) (u) (v : V4) : lac r η D u (sm k v) = sm k (lac r η D u v) := by
  induction u with
  | nil => rfl
  | cons e u ih => rw [lac,ih,lac]; ext <;> simp only [lin,sm]; ring; ring

lemma lac_le (u) (v : V4) : Le (lac r η D u v) (act r η C D u v) := by
  induction u with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | cons e u ih =>
    refine (P.lin_mono e ih).trans ⟨?_,le_rfl,le_rfl,le_rfl⟩
    exact le_add_of_nonneg_right P.C0

/-- The constant terms are absorbed by the vector (t,t,t,g). -/
lemma act_le (u) (v : V4) : Le (add (act r η C D u v) ⟨t,t,t,g⟩) (lac r η D u (add v ⟨t,t,t,g⟩)) := by
  induction u with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | cons e u ih =>
    refine Le.trans ?_ (P.lin_mono e ih)
    have k : 0 ≤ ei e*D*t := mul_nonneg (mul_nonneg (ei_nn e) P.D0.le) (by linarith [P.t1])
    have r1 := P.r1; have g0 := P.g0; have c := P.cmp
    refine ⟨?_,le_rfl,le_rfl,?_⟩
    · simp only [act,step,add,lin]; linarith
    · simp only [act,step,add,lin]; nlinarith

lemma act_sm {k : ℝ} (hk : 1 ≤ k) (u) (v : V4) : Le (act r η C D u (sm k v)) (sm k (act r η C D u v)) := by
  induction u with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | cons e u ih =>
    refine (P.step_mono e ih).trans ⟨?_,le_rfl,le_rfl,?_⟩
    · simp only [act,step,sm]
      have := mul_le_mul_of_nonneg_right hk P.C0
      linarith
    · simp only [act,step,sm]; linarith

lemma act_α (u) : Le (act r η C D u α) (sm 2 (lac r η D u α)) := by
  rw [← lac_sm]
  have p : Le (add α ⟨t,t,t,g⟩) (sm 2 α) := by
    obtain ⟨a,b,c,d⟩ := P.pα
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [add,sm] at * <;> linarith
  have t0 := P.t1; have g0 := P.g0
  have q : Le (act r η C D u α) (add (act r η C D u α) ⟨t,t,t,g⟩) := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [add] <;> linarith
  refine (q.trans (P.act_le u α)).trans ?_
  clear q
  induction u with
  | nil => exact p
  | cons e u ih => exact P.lin_mono e ih

lemma act_one (u) : Le (act r η C D u one) (sm 3 (lac r η D u one)) := by
  rw [← lac_sm]
  have t0 := P.t1; have g0 := P.g0; have t2 := P.t2; have g2 := P.g1
  have p : Le (add one ⟨t,t,t,g⟩) (sm 3 one) := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [add,sm,one] <;> linarith
  have q : Le (act r η C D u one) (add (act r η C D u one) ⟨t,t,t,g⟩) := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [add] <;> linarith
  refine (q.trans (P.act_le u one)).trans ?_
  clear q
  induction u with
  | nil => exact p
  | cons e u ih => exact P.lin_mono e ih

lemma lac_mono (u) {v w : V4} (a : Le v w) : Le (lac r η D u v) (lac r η D u w) := by
  induction u with
  | nil => exact a
  | cons e u ih => exact P.lin_mono e ih

/-- Half of the vector (t,t,t,g) stays below the image of (1,1,1,1). -/
lemma one_low (u) : Le ⟨t/2,t/2,t/2,g/2⟩ (act r η C D u one) := by
  have t0 := P.t1; have g0 := P.g0; have t2 := P.t2; have g2 := P.g1
  induction u with
  | nil => refine ⟨?_,?_,?_,?_⟩ <;> simp only [act,one] <;> linarith
  | cons e u ih =>
    refine Le.trans ?_ (P.step_mono e ih)
    have k : 0 ≤ ei e*D*(t/2) := mul_nonneg (mul_nonneg (ei_nn e) P.D0.le) (by linarith)
    have r1 := P.r1; have c := P.cmp; have C0 := P.C0
    refine ⟨?_,le_rfl,le_rfl,?_⟩
    · simp only [step]; linarith
    · simp only [step]; nlinarith

lemma sys : ∃ c c1, Sys (fun u => (act r η C D u α).nm) (fun u => (act r η C D u one).nm)
    (fun u => (act r η C D u α).x) c α.nm c1 L b := by
  obtain ⟨p1,p2,p3,p4⟩ := P.pα
  simp only at p1 p2 p3 p4
  have t0 := P.t1; have g0 := P.g0
  have b1 := P.b1; have b0 : 0 < b := by linarith
  have D0 := P.D0; have c0 := P.c0; have L1 := P.L1
  have K1 : α.x ≤ α.nm ∧ α.y ≤ α.nm ∧ α.z ≤ α.nm ∧ α.h ≤ α.nm ∧ 1 ≤ α.nm := by
    unfold nm; refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  have nn (u) : 0 ≤ (act r η C D u α).x ∧ 0 ≤ (act r η C D u α).y ∧ 0 ≤ (act r η C D u α).z := by
    have h := P.hx u; have a := P.xy u; have c := P.yz u
    have x0 := h.1.trans h.2
    have y0 : 0 ≤ (act r η C D u α).y := by
      by_contra n
      have := mul_neg_of_pos_of_neg b0 (not_le.1 n); linarith [a.2]
    have z0 : 0 ≤ (act r η C D u α).z := by
      by_contra n
      have := mul_neg_of_pos_of_neg b0 (not_le.1 n); linarith [c.2]
    exact ⟨x0,y0,z0⟩
  have Zp (u : List Bool) : L^u.length ≤ (act r η C D u α).x := by
    induction u with
    | nil => simp only [length_nil,pow_zero,act]; linarith
    | cons e u ih =>
      refine le_trans ?_ (P.gL e u)
      rw [length_cons,pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left ih (by linarith)
  have Q1 (u) : 1 ≤ (act r η C D u one).nm := by
    have := (P.one_low u).nm
    refine le_trans ?_ this
    unfold nm; simp only; linarith
  have RZ (u) : (act r η C D u α).nm ≤ 4*(act r η C D u α).x := by
    have h := P.hx u; have a := P.xy u; have c := P.yz u
    unfold nm; linarith
  have n1 (u) {k : ℝ} (hk : 0 ≤ k) (V : V4) (hV : Le (sm k one) V) :
      k/3*(act r η C D u one).nm ≤ (act r η C D u V).nm := by
    have a := (P.act_one u).nm
    rw [nm_sm] at a
    have c := ((P.lac_mono u hV).trans (P.lac_le u V)).nm
    rw [lac_sm,nm_sm] at c
    have := mul_le_mul_of_nonneg_left a hk
    linarith
  have co (V : V4) (hh : 0 ≤ V.h) (hx : 0 ≤ V.x) (hy : 0 ≤ V.y) (hz : 0 ≤ V.z) :
      Le V (sm V.nm one) := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [sm,one,nm] <;> linarith
  have o0 (u) : 0 ≤ (act r η C D u one).x ∧ 0 ≤ (act r η C D u one).y ∧
      0 ≤ (act r η C D u one).z ∧ 0 ≤ (act r η C D u one).h := by
    obtain ⟨a,b,c,d⟩ := P.one_low u
    simp only at a b c d
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  set k := min 1 (min (1/b) (D/b^2)) with k0
  have kp : 0 < k := by positivity
  have k1 : k ≤ 1 := min_le_left _ _
  have k2 : k*b ≤ 1 := by
    rw [← le_div_iff₀ b0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have k3 : k*b^2 ≤ D := by
    rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c'/8,k/3,?_⟩
  constructor
  · positivity
  · linarith [K1.2.2.2.2]
  · positivity
  · exact L1
  · intro u; exact (one_le_pow₀ L1.le).trans (Zp u)
  · exact Q1
  · intro u
    have := nn u; have := P.hx u
    simp only [nm]; linarith
  · exact RZ
  · exact P.gL
  · exact P.gb
  · intro u v
    rw [act_app]
    have a := ((P.lac_mono v (P.hl u)).trans (P.lac_le v _)).nm
    rw [lac_sm,nm_sm] at a
    have s := (P.act_α v).nm
    rw [nm_sm] at s
    have x0 := (nn u).1
    have m1 := mul_le_mul_of_nonneg_left s (mul_nonneg c0.le x0)
    have Rv : 0 ≤ (act r η C D v α).nm := by
      have := nn v; have := P.hx v
      simp only [nm]; linarith
    have m2 := mul_le_mul_of_nonneg_right (RZ u) (mul_nonneg c0.le Rv)
    change c'/8*((act r η C D u α).nm*(act r η C D v α).nm) ≤ _
    linarith
  · intro u v
    rw [act_app]
    have o := o0 u
    have a := ((P.act_mono v (co _ o.2.2.2 o.1 o.2.1 o.2.2.1)).trans (P.act_sm (Q1 u) v one)).nm
    rwa [nm_sm] at a
  · intro u v
    rw [act_app]
    have o := nn u
    have R1 : 1 ≤ (act r η C D u α).nm := by
      have := (one_le_pow₀ L1.le).trans (Zp u); have := P.hx u
      simp only [nm]; linarith
    have a := ((P.act_mono v (co _ (P.hx u).1 o.1 o.2.1 o.2.2)).trans (P.act_sm R1 v one)).nm
    rwa [nm_sm] at a
  · intro u
    have q : Le α (sm α.nm one) := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp only [sm,one,mul_one] <;> linarith [K1.1,K1.2.1,K1.2.2.1,K1.2.2.2.1]
    have a := ((P.act_mono u q).trans (P.act_sm K1.2.2.2.2 u one)).nm
    rwa [nm_sm] at a
  · intro i v
    rw [act_app]
    set w := replicate i false
    have X := Zp w
    rw [length_replicate] at X
    have Lp : 0 < L^i := pow_pos (by linarith) _
    have a := P.xy w; have c := P.yz w; have hh := P.hx w
    have G := P.gL true w
    have S : Le (sm (k*(act r η C D w α).x) one) (act r η C D (true::w) α) := by
      have x0 := (nn w).1; have y0 := (nn w).2.1; have z0 := (nn w).2.2
      have e1 : k*(act r η C D w α).x ≤ (act r η C D w α).x := mul_le_of_le_one_left x0 k1
      have e2 := mul_le_mul_of_nonneg_right k2 y0
      have e3 := mul_le_mul_of_nonneg_left a.2 kp.le
      have e4 := mul_le_mul_of_nonneg_right k3 z0
      have e5 := mul_le_mul_of_nonneg_left c.2 (mul_nonneg kp.le b0.le)
      have e6 : 0 ≤ r*(act r η C D w α).h := mul_nonneg (by linarith [P.r1]) hh.1
      have e7 := mul_le_mul_of_nonneg_right L1.le x0
      refine ⟨?_,?_,?_,?_⟩
      · simp only [sm,one]; linarith
      · simp only [sm,one,act,step]; linarith
      · simp only [sm,one,act,step]; linarith
      · simp only [sm,one,act,step,ei,ite_true]; linarith
    have q := n1 v (mul_nonneg kp.le (nn w).1) _ S
    refine le_trans ?_ q
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [Q1 v])
    have := mul_le_mul_of_nonneg_left X kp.le
    linarith

end Par
end Kol.Oa
#print axioms Kol.Oa.Par.sys
