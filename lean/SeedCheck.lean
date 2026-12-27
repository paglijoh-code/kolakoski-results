import KolakoskiCore.DekkingField
import KolakoskiCore.MarkedRepPatch

/-! The finite tests in three-seed-returns. First bit first, false for even. -/
namespace Kol.Seeds
open Kol.Dek

abbrev Word := List Bool

def back : ℕ → Bool → Word → Word
  | 0, _, w => w
  | _+1, _, [] => []
  | n+1, c, b::u => (!b) :: (if c then back n (!b) (back n (!b) u) else back n (!b) u)

lemma undo (n : ℕ) (c : Bool) (w : Word) : back n c (cr n c w) = w := by
  induction n generalizing c w with
  | zero => rfl
  | succ n ih => cases w <;> cases c <;> simp [back, ih]

def children (n : ℕ) : Word → List Word
  | [] => []
  | b::u => [u, back n (!b) u, cr n b u]

lemma actual (x n : ℕ) (hx : 1 ≤ x) :
    children n (phs (n+1) x) = [phs n (P x), phs n (P x - 1), phs n (P x + 1)] := by
  have h := cr_phs n (P x - 1)
  rw [Nat.sub_add_cancel (hx.trans (le_P x)), MR.k_P_pred hx] at h
  have hb : (x - 1).bodd = !x.bodd := by
    cases x with
    | zero => omega
    | succ x => simp [Nat.bodd_succ]
  rw [hb] at h
  have hr := cr_phs n (P x)
  rw [k_P] at hr
  rw [phs_succ, children, hr, ← h, undo]

abbrev Pool := Std.HashSet Word

def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => (words n).flatMap fun u => [false::u, true::u]

lemma covers (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b u ih =>
    rw [List.length_cons, words, List.mem_flatMap]
    exact ⟨u, ih, by cases b <;> simp⟩

def targets (n : ℕ) (both : Bool) : List Word :=
  let d := [phs n 9, phs n 8, false :: phs (n-1) 11, true :: phs (n-1) 11]
  if both then d ++ d.map (List.map Bool.not) else d

def start (n : ℕ) (both : Bool) : Pool :=
  Std.HashSet.ofList ((words n).filter fun w => !(targets n both).contains w)

def extend (w : Word) := [w ++ [false], w ++ [true]]


/-- Cache entries carry their own correctness proof, erased at runtime. -/
def act (rev : Bool) (n : ℕ) (c : Bool) (w : Word) := if rev then back n c w else cr n c w

abbrev Key := Bool × ℕ × Bool × Word
abbrev Cache := Std.DHashMap Key (fun k => {v : Word // v = act k.1 k.2.1 k.2.2.1 k.2.2.2})

def cached (rev : Bool) (n : ℕ) (c : Bool) (w : Word) (m : Cache) :
    {v : Word // v = act rev n c w} × Cache :=
  match m.get? (rev,n,c,w) with
  | some v => (v,m)
  | none =>
    let out : {v : Word // v = act rev n c w} × Cache :=
      match n, w with
      | 0, u => (⟨u, by cases rev <;> rfl⟩,m)
      | _+1, [] => (⟨[], by cases rev <;> rfl⟩,m)
      | j+1, b::u =>
        let d := if rev then !b else b
        let (v,m₁) := cached rev j d u m
        if hc : c then
          let (z,m₂) := cached rev j d v.val m₁
          (⟨(!b)::z.val, by rw [z.property, v.property]; cases rev <;> simp [act,d,hc,back]⟩,m₂)
        else
          (⟨(!b)::v.val, by rw [v.property]; cases rev <;> simp [act,d,hc,back]⟩,m₁)
    (out.1, out.2.insert (rev,n,c,w) out.1)
termination_by structural n

def fast (n : ℕ) (a : Pool) (w : Word) (m : Cache) :
    {v : Bool // v = (children n w).all (fun q => a.contains q)} × Cache :=
  match w with
  | [] => (⟨true,rfl⟩,m)
  | b::u =>
    if hu : a.contains u then
      let (l,m₁) := cached true n (!b) u m
      let (r,m₂) := cached false n b u m₁
      (⟨a.contains l.val && a.contains r.val, by
          rw [l.property,r.property]; simp [children,act,hu]⟩,m₂)
    else (⟨false,by simp [children,hu]⟩,m)

def select (n : ℕ) (a : Pool) (ws : List Word) (m : Cache) (acc : List Word) :
    {v : List Word // v = acc.reverse ++ ws.filter (fun w =>
      (children n w).all (fun q => a.contains q))} :=
  match ws with
  | [] => ⟨acc.reverse, by simp⟩
  | w::rest =>
    let (test,m') := fast n a w m
    if ht : test.val then
      let out := select n a rest m' (w::acc)
      ⟨out.val, by rw [out.property]; simp [← test.property, ht]⟩
    else
      let out := select n a rest m' acc
      ⟨out.val, by rw [out.property]; simp [← test.property, ht]⟩

def step (n : ℕ) (a : Pool) : Pool :=
  Std.HashSet.ofList (select n a (a.toList.flatMap extend) ∅ []).val

def pool (n : ℕ) (both : Bool) : ℕ → Pool
  | 0 => start n both
  | j+1 => step (n+j) (pool n both j)

lemma survives (n : ℕ) (a : Pool) (u : Word) (b : Bool) (hu : u ∈ a)
    (hc : ∀ v ∈ children n (u ++ [b]), v ∈ a) : u ++ [b] ∈ step n a := by
  unfold step
  rw [(select n a (a.toList.flatMap extend) ∅ []).property]
  simp only [List.reverse_nil, List.nil_append, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_filter, List.mem_flatMap]
  exact ⟨⟨u, by simpa using hu, by cases b <;> simp [extend]⟩, by simpa using hc⟩

#print axioms actual

def counts (n : ℕ) (both : Bool) (depth : ℕ) : List ℕ × Bool :=
  go n depth (start n both)
where
  go (w : ℕ) : ℕ → Pool → List ℕ × Bool
    | 0, a => ([a.size], a.isEmpty)
    | j+1, a =>
      let r := go (w+1) j (step w a)
      (a.size :: r.1, r.2)

def relaxed (n : ℕ) : ℕ × Bool :=
  let a := start n true
  (a.size, a.toList.all fun u => (extend u).any fun w =>
    (children n w).all (fun v => a.contains v))

theorem independent : relaxed 7 = (120,true) ∧ relaxed 8 = (248,true) := by native_decide
theorem reflected : counts 8 true 9 = ([248,458,792,1232,1580,1532,964,330,36,0],true) := by
  native_decide
#print axioms independent
#print axioms reflected
theorem forward : counts 9 false 14 =
    ([508,996,1920,3609,6528,11158,17513,24261,27957,24500,14315,4648,610,28,0],true) := by
  native_decide
#print axioms forward
end Kol.Seeds
