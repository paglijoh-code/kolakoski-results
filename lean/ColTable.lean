import ColSupply
import ColNative
namespace Kol.Columns

lemma bound (w : Word) : code w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [code,pow_succ] <;> omega

lemma uniqueCode {u v : Word} (l : u.length = v.length) (e : code u = code v) : u = v := by
  induction u generalizing v with
  | nil => simpa using l.symm
  | cons b w ih =>
    cases v with
    | nil => simp at l
    | cons c s =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      cases b <;> cases c <;> simp [code] at e <;> first | omega | rw [ih l (by omega)]

lemma entry {n i : ℕ} (f : Fin n → ℕ) (l : i < n) :
    (Array.ofFn f)[i]? = some (f ⟨i,l⟩) := by
  rw [Array.getElem?_eq_getElem (by simpa using l),Array.getElem_ofFn]

lemma tab_ok (w : Word) (c : Bool) :
    (tab w.length)[2*code w + c.toNat]? = some (code (Bf [c] w)) := by
  generalize hn : List.length w = n
  induction n generalizing w c with
  | zero => simp at hn; subst w; cases c <;> rfl
  | succ n ih =>
    cases w with
    | nil => simp at hn
    | cons b w =>
    simp only [List.length_cons,Nat.succ.injEq] at hn
    subst n
    have r := bound (b::w)
    rw [List.length_cons] at r
    have l : 2*code (b::w)+c.toNat < 2^(w.length+2) := by
      rw [pow_succ]; cases c <;> simp <;> omega
    rw [tab,entry _ l]
    have u : (tab w.length)[2*code (Bf [b] w) + b.toNat]? =
        some (code (Bf [b] (Bf [b] w))) := by
      exact ih _ _ (Bf_length _ _)
    have j : (2*code (b::w)+c.toNat)/2 = code (b::w) := by cases c <;> simp; omega
    have k : code (b::w)%2 = b.toNat := by cases b <;> simp [code]
    have t : (2*code (b::w)+c.toNat)%2 = c.toNat := by cases c <;> simp
    simp only [crossAt,j,k,t]
    simp only [code,ih w b rfl,Option.getD_some,u,Bf_cons]
    have z : Bf [b,b] w = Bf [b] (Bf [b] w) := Bf_append [b] [b] w
    cases c <;> cases b <;> simp [E,val,z]


#print axioms tab_ok
end Kol.Columns
