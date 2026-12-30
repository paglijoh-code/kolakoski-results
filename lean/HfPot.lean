import KolakoskiCore.Crossing

/-!
# `structure/height-four-cost`, §1: the potentials

Strings of signs are lists of `Bool`, `true` for +1 (an odd cut). Crossing the letter a is `Kol.g a`,
which satisfies the note's recursion by `Kol.g_cons`.

* `Eqs j β H β'`: the two equations that define H = H_{j+1} and β' = b_{j+1} from β = b_j, with H of
  mean zero;
* `eqs_exist`, `eqs_unique`: they have exactly one solution, at every height;
* `Pot b H`: the sequences of the note; `pot_exists`, `pot_unique`;
* `pot_values`: the coefficients up to depth five, and `square_five`, `square_four`.
-/
namespace Kol.Hf
open Kol List

/-- The sign of a bit. -/
def sn (b : Bool) : ℚ := if b then 1 else -1

/-- d(a) = 2a-3. -/
def dl (a : Bool) : ℚ := 2*Kol.val a-3

/-- All strings of length n. -/
def al : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (al n).map (false :: ·)++(al n).map (true :: ·)

lemma mem_al : ∀ {n : ℕ} {z : List Bool}, z ∈ al n ↔ z.length = n
  | 0, z => by simp [al]
  | n+1, [] => by simp [al]
  | n+1, t::z => by cases t <;> simp [al,mem_al]

lemma al_nodup : ∀ n, (al n).Nodup
  | 0 => by simp [al]
  | n+1 => by
    rw [al,nodup_append]
    refine ⟨(al_nodup n).map (by intro a b h; simpa using h),(al_nodup n).map (by intro a b h; simpa using h),?_⟩
    intro a ha b hb e
    simp only [mem_map] at ha hb
    obtain ⟨_,_,rfl⟩ := ha
    obtain ⟨_,_,rfl⟩ := hb
    simp at e

def strs (n : ℕ) : Finset (List Bool) := (al n).toFinset

lemma mem_strs {n : ℕ} {z : List Bool} : z ∈ strs n ↔ z.length = n := by rw [strs,mem_toFinset,mem_al]

lemma sum_strs (n : ℕ) (f : List Bool → ℚ) : ∑ z ∈ strs n, f z = ((al n).map f).sum :=
  List.sum_toFinset f (al_nodup n)

lemma sum_succ (n : ℕ) (f : List Bool → ℚ) : ∑ z ∈ strs (n+1), f z =
    ∑ v ∈ strs n, f (false::v)+∑ v ∈ strs n, f (true::v) := by
  simp only [sum_strs,al,map_append,sum_append,map_map]; rfl

/-- Crossing a letter permutes the strings. -/
lemma sum_g (a : Bool) (n : ℕ) (f : List Bool → ℚ) : ∑ z ∈ strs n, f (g a z) = ∑ z ∈ strs n, f z :=
  Finset.sum_nbij' (g a) (ginv a) (fun z h => mem_strs.2 ((length_g a z).trans (mem_strs.1 h)))
    (fun z h => mem_strs.2 (by
      have := congrArg length (g_ginv a z); rw [length_g] at this; exact this.trans (mem_strs.1 h)))
    (fun z _ => ginv_g a z) (fun z _ => g_ginv a z) (fun _ _ => rfl)

lemma sum_iter (a : Bool) (n : ℕ) (f : List Bool → ℚ) : ∀ l, ∑ z ∈ strs n, f ((g a)^[l] z) = ∑ z ∈ strs n, f z
  | 0 => rfl
  | l+1 => by
    simp only [Function.iterate_succ_apply]
    exact (sum_g a n fun z => f ((g a)^[l] z)).trans (sum_iter a n f l)

/-- C_a at the string t::v. -/
def Cs (β : List Bool → ℚ) (a : Bool) : List Bool → ℚ
  | [] => 0
  | t::v => sn t*∑ l ∈ Finset.range (Kol.val a), β ((g t)^[l] v)

/-- The equations of the note for H_{j+1} and b_{j+1}. -/
structure Eqs (j : ℕ) (β H β' : List Bool → ℚ) : Prop where
  eq : ∀ z : List Bool, z.length = j+1 → ∀ a, Cs β a z+H (g a z)-H z = dl a*β' z
  mean : ∑ z ∈ strs (j+1), H z = 0

lemma sum_C (β : List Bool → ℚ) (a : Bool) (j : ℕ) : ∑ z ∈ strs (j+1), Cs β a z = 0 := by
  rw [sum_succ]
  simp only [Cs,← Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := strs j)]
  simp only [sum_iter]
  simp [sn]

/-- A function whose value is the mean of the two values after a crossing is constant. -/
lemma harmonic {n : ℕ} {f : List Bool → ℚ} (h : ∀ z ∈ strs n, f (g false z)+f (g true z) = 2*f z) :
    ∀ y ∈ strs n, ∀ z ∈ strs n, f y = f z := by
  have e : ∑ z ∈ strs n, ((f (g false z)-f z)^2+(f (g true z)-f z)^2) = 0 := by
    have h1 := sum_g false n fun z => f z^2
    have h2 := sum_g true n fun z => f z^2
    have h3 : ∑ z ∈ strs n, ((f (g false z)-f z)^2+(f (g true z)-f z)^2) =
        ∑ z ∈ strs n, (f (g false z)^2+f (g true z)^2-2*f z^2) :=
      Finset.sum_congr rfl fun z hz => by linear_combination (-2*f z)*h z hz
    rw [h3,Finset.sum_sub_distrib,Finset.sum_add_distrib,h1,h2,← Finset.mul_sum]; ring
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => by positivity).1 e
  have key : ∀ c : Bool, ∀ z ∈ strs n, f (g c z) = f z := by
    intro c z hz
    have := h0 z hz
    have h1 := sq_nonneg (f (g false z)-f z)
    have h2 := sq_nonneg (f (g true z)-f z)
    cases c
    · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith))
    · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith))
  have conn : ∀ y z, gConn y z → (y ∈ strs n ↔ z ∈ strs n) ∧ (y ∈ strs n → f y = f z) := by
    intro y z hc
    induction hc with
    | rel y z hr =>
      obtain ⟨c,rfl⟩ := hr
      exact ⟨by simp only [mem_strs,length_g],fun hy => (key c y hy).symm⟩
    | refl y => exact ⟨Iff.rfl,fun _ => rfl⟩
    | symm y z _ ih => exact ⟨ih.1.symm,fun hz => (ih.2 (ih.1.2 hz)).symm⟩
    | trans x y z _ _ h1 h2 => exact ⟨h1.1.trans h2.1,fun hx => (h1.2 hx).trans (h2.2 (h1.1.1 hx))⟩
  intro y hy z hz
  exact (conn y z (gConn_all y z ((mem_strs.1 hy).trans (mem_strs.1 hz).symm))).2 hy

lemma zero_of {n : ℕ} {f : List Bool → ℚ} (h : ∀ z ∈ strs n, f (g false z)+f (g true z) = 2*f z)
    (h0 : ∑ z ∈ strs n, f z = 0) : ∀ z ∈ strs n, f z = 0 := by
  intro z hz
  have := Finset.sum_congr rfl fun y hy => harmonic h y hy z hz
  rw [h0,Finset.sum_const,nsmul_eq_mul] at this
  have hc : ((strs n).card:ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨z,hz⟩).ne'
  exact (mul_eq_zero.1 this.symm).resolve_left hc

lemma dl_f : dl false = -1 := by norm_num [dl,Kol.val]
lemma dl_t : dl true = 1 := by norm_num [dl,Kol.val]

/-- The equations have at most one solution. -/
theorem eqs_unique {j : ℕ} {β γ H H' β' γ' : List Bool → ℚ} (hb : ∀ v : List Bool, v.length = j → β v = γ v)
    (h : Eqs j β H β') (h' : Eqs j γ H' γ') : ∀ z : List Bool, z.length = j+1 → H z = H' z ∧ β' z = γ' z := by
  have hC : ∀ z : List Bool, z.length = j+1 → ∀ a, Cs β a z = Cs γ a z := by
    intro z hz a
    obtain ⟨t,v,rfl⟩ := exists_cons_of_length_eq_add_one hz
    rw [Cs,Cs]; congr 1
    refine Finset.sum_congr rfl fun l _ => hb _ ?_
    have : ∀ l, ((g t)^[l] v).length = v.length := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply',length_g,ih]
    rw [this]; simpa using hz
  have e : ∀ z ∈ strs (j+1), H z-H' z = 0 := by
    apply zero_of
    · intro z hz
      have hz := mem_strs.1 hz
      have := h.eq z hz false; have := h.eq z hz true
      have := h'.eq z hz false; have := h'.eq z hz true
      rw [hC z hz] at *
      simp only [dl_f,dl_t] at *
      linarith
    · rw [Finset.sum_sub_distrib,h.mean,h'.mean,sub_zero]
  intro z hz
  have e1 := e z (mem_strs.2 hz)
  have e2 := e (g true z) (mem_strs.2 (by rw [length_g,hz]))
  have h1 := h.eq z hz true
  have h2 := h'.eq z hz true
  rw [hC z hz] at h1
  rw [dl_t] at h1 h2
  exact ⟨by linarith,by linarith⟩

/-- The equations have a solution. -/
theorem eqs_exist (j : ℕ) (β : List Bool → ℚ) : ∃ H β', Eqs j β H β' := by
  classical
  let ex (f : ↥(strs (j+1)) → ℚ) (z : List Bool) : ℚ := if h : z ∈ strs (j+1) then f ⟨z,h⟩ else 0
  have exv (f : ↥(strs (j+1)) → ℚ) (z : ↥(strs (j+1))) : ex f z = f z := dite_eq_left z.2
  have ex_add (f f' : ↥(strs (j+1)) → ℚ) (z : List Bool) : ex (f+f') z = ex f z+ex f' z := by
    by_cases h : z ∈ strs (j+1) <;> simp [ex,h]
  have ex_smul (c : ℚ) (f : ↥(strs (j+1)) → ℚ) (z : List Bool) : ex (c • f) z = c*ex f z := by
    by_cases h : z ∈ strs (j+1) <;> simp [ex,h]
  let T : (↥(strs (j+1)) → ℚ) →ₗ[ℚ] (↥(strs (j+1)) → ℚ) :=
    { toFun := fun f z => ex f (g false z)+ex f (g true z)-2*ex f z+∑ y ∈ strs (j+1), ex f y
      map_add' := fun f f' => by
        funext z; simp only [ex_add,Finset.sum_add_distrib,Pi.add_apply]; ring
      map_smul' := fun c f => by
        funext z; simp only [ex_smul,← Finset.mul_sum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have hT (f : ↥(strs (j+1)) → ℚ) (z : ↥(strs (j+1))) : T f z = ex f (g false z)+ex f (g true z)-2*ex f z+∑ y ∈ strs (j+1), ex f y := rfl
  have hsum (f : ↥(strs (j+1)) → ℚ) (c : List Bool → ℚ) (hc : ∑ z ∈ strs (j+1), c z = 0) (h : ∀ z : ↥(strs (j+1)), T f z = c z) :
      ∑ y ∈ strs (j+1), ex f y = 0 := by
    have e : ∑ z ∈ strs (j+1), (ex f (g false z)+ex f (g true z)-2*ex f z+∑ y ∈ strs (j+1), ex f y) = 0 :=
      (Finset.sum_congr rfl fun z hz => h ⟨z,hz⟩).trans hc
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_g,sum_g,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul] at e
    have hc : ((strs (j+1)).card:ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨replicate (j+1) false,mem_strs.2 (by simp)⟩).ne'
    exact (mul_eq_zero.1 (by linarith)).resolve_left hc
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun f hf => ?_
    have h0 := hsum f (fun _ => 0) (by simp) (fun z => by rw [hf]; rfl)
    have := zero_of (f := ex f) (fun z hz => by
      have := congrFun hf ⟨z,hz⟩; rw [hT,h0] at this; simp only [Pi.zero_apply] at this; linarith) h0
    funext z
    exact (exv f z).symm.trans (this z z.2)
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective.1 inj) fun z => -(Cs β false z+Cs β true z)
  have h0 := hsum f (fun z => -(Cs β false z+Cs β true z))
    (by rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,sum_C,sum_C]; simp) (fun z => congrFun hf z)
  refine ⟨ex f,fun z => Cs β true z+ex f (g true z)-ex f z,fun z hz a => ?_,h0⟩
  have := congrFun hf ⟨z,mem_strs.2 hz⟩
  rw [hT,h0] at this
  cases a
  · rw [dl_f]; linarith
  · rw [dl_t]; ring

/-- The sequences b_j and H_j of the note. (H_0 plays no role.) -/
structure Pot (b H : ℕ → List Bool → ℚ) : Prop where
  zero : b 0 [] = 1
  step : ∀ j, Eqs j (b j) (H (j+1)) (b (j+1))

theorem pot_exists : ∃ b H, Pot b H := by
  choose F B h using eqs_exist
  let r : ℕ → (List Bool → ℚ) × (List Bool → ℚ) :=
    fun n => Nat.rec (fun _ => 1,fun _ => 0) (fun j p => (B j p.1,F j p.1)) n
  exact ⟨fun j => (r j).1,fun j => (r j).2,rfl,fun j => h j (r j).1⟩

/-- Agreement with any other solution of the first equations, height by height. -/
theorem pot_unique {b H b' H' : ℕ → List Bool → ℚ} (h : Pot b H) (h0 : b' 0 [] = 1) (n : ℕ)
    (h' : ∀ j < n, Eqs j (b' j) (H' (j+1)) (b' (j+1))) : ∀ j ≤ n, ∀ z : List Bool, z.length = j →
      b j z = b' j z ∧ (1 ≤ j → H j z = H' j z)
  | 0, _, z, hz => by
    obtain rfl := length_eq_zero_iff.1 hz
    exact ⟨h.zero.trans h0.symm,by omega⟩
  | j+1, hj, z, hz => by
    have := eqs_unique (fun v hv => (pot_unique h h0 n h' j (by omega) v hv).1) (h.step j) (h' j hj) z hz
    exact ⟨this.2,fun _ => this.1⟩

/-! ### The coefficients -/

/-- The coefficients of H_5 in units pq/56. -/
def h5 : Bool → Bool → Bool → ℚ
  | true, true, true => -5
  | true, true, false => 44
  | true, false, true => 6
  | true, false, false => -25
  | false, true, true => -1
  | false, true, false => -47
  | false, false, true => -11
  | false, false, false => 13

def bE : ℕ → List Bool → ℚ
  | 0, [] => 1
  | 1, [t] => sn t/2
  | 2, [t,r] => -(sn t*sn r)/2
  | 3, [t,r,w] => (if t then 3/4 else 1/4)*sn r*sn w
  | 4, [t,r,w,p] => if r then 0 else sn t*sn w*sn p/2
  | 5, [t,r,w,p,q] => (let A (t r w : Bool) : ℚ := if w then 0 else sn t*sn r
      let U : ℚ := if t then sn r else if r then 1 else -sn w
      A t r w-(if (w == t) then 0 else sn t*sn r*U))*sn p*sn q/2+
      (h5 (!t) r w*(if t then -1 else sn r*sn w)-h5 t r w)*sn p*sn q/56
  | _, _ => 0

def HE : ℕ → List Bool → ℚ
  | 1, [t] => 3*sn t/4
  | 2, [t,r] => sn t*sn r/4
  | 3, [t,r,w] => (if t then -1/4 else 1/2)*sn r*sn w
  | 4, [t,r,w,p] => (if t then (if r then 1/4 else 0) else (if r then -3/4 else -1/2))*sn w*sn p
  | 5, [t,r,w,p,q] => h5 t r w*sn p*sn q/56
  | _, _ => 0

lemma eqs_of {j : ℕ} {β H β' : List Bool → ℚ}
    (h : (∀ z ∈ al (j+1), ∀ a, Cs β a z+H (g a z)-H z = dl a*β' z) ∧ ((al (j+1)).map H).sum = 0) :
    Eqs j β H β' := ⟨fun z hz => h.1 z (mem_al.2 hz),(sum_strs _ _).trans h.2⟩

theorem explicit : ∀ j < 5, Eqs j (bE j) (HE (j+1)) (bE (j+1)) := by
  intro j hj
  apply eqs_of
  interval_cases j <;> decide +kernel

/-- The coefficients of the note, up to depth five. -/
theorem pot_values {b H : ℕ → List Bool → ℚ} (h : Pot b H) : ∀ j ≤ 5, ∀ z : List Bool, z.length = j →
    b j z = bE j z ∧ (1 ≤ j → H j z = HE j z) := pot_unique h rfl 5 explicit

/-- The two exits compared: G_j(z). -/
def G (H : ℕ → List Bool → ℚ) (j : ℕ) (z : List Bool) : ℚ := H (j+1) (g true z)-H (j+1) (g false z)

/-- The last row of the table: 28·G_4/(pq). -/
theorem last_row {b H : ℕ → List Bool → ℚ} (h : Pot b H) (t r w p q : Bool) :
    28*G H 4 [t,r,w,p,q] = (match t, r, w with
      | true, true, true => 6 | true, true, false => 17 | true, false, true => 5 | true, false, false => -30
      | false, true, true => 10 | false, true, false => -25 | false, false, true => 19
      | false, false, false => -10)*(sn p*sn q) := by
  rw [G,((pot_values h 5 le_rfl _ (by rw [length_g]; rfl)).2 (by simp)),
    ((pot_values h 5 le_rfl _ (by rw [length_g]; rfl)).2 (by simp))]
  revert t r w p q; decide +kernel

theorem square_five {b H : ℕ → List Bool → ℚ} (h : Pot b H) (t r w p q : Bool) :
    784*(G H 4 [t,r,w,p,q])^2 = 304.5+8*sn t-42*sn r-174*sn w-108*(sn t*sn r)-108*(sn t*sn w)
      -20.5*(sn r*sn w)+176*(sn t*sn r*sn w) := by
  rw [show (784:ℚ)*(G H 4 [t,r,w,p,q])^2 = (28*G H 4 [t,r,w,p,q])^2 by ring,last_row h]
  cases t <;> cases r <;> cases w <;> cases p <;> cases q <;> norm_num [sn]

theorem square_four {b H : ℕ → List Bool → ℚ} (h : Pot b H) (t r w p : Bool) :
    8*(b 4 [t,r,w,p])^2 = 1-sn r := by
  rw [(pot_values h 4 (by norm_num) _ rfl).1]
  cases t <;> cases r <;> cases w <;> cases p <;> norm_num [sn,bE]

end Kol.Hf
