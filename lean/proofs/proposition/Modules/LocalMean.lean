import Frequency
namespace Averages
abbrev Stream := ℕ → Bool
def window (x : Stream) (i j : ℕ) := x (i+j)
def Local (m : ℕ) (P : Stream → ℝ) :=
  ∀ x y : Stream, (∀ j < m, x j=y j) → P x=P y
def Bounded (P : Stream → ℝ) := ∀ x, 0 ≤ P x ∧ P x ≤ 1
def HasRate (f : V) := ∃ l, (0 ≤ l ∧ l ≤ 1) ∧ Exact f l
def test (a b c : Bool) : Stream := fun i => if i=0 then a else if i=1 then b else c

theorem short {x : Stream} (h : Rule x) (P : Stream → ℝ) (hb : Bounded P)
    (hl : Local 3 P) : HasRate (fun i => P (window x i)) := by
  let z a b c := P (test a b c)
  have each (a b c : Bool) := (triplet h a b c).mul (z a b c)
  have r := (each false false false).add (each false false true)
  have r := (r.add (each false true false)).add (each false true true)
  have r := (r.add (each true false false)).add (each true false true)
  have r := (r.add (each true true false)).add (each true true true)
  have eq (i : ℕ) : P (window x i) =
      z (x i) (x (i+1)) (x (i+2)) := by
    apply hl
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with e|e|e <;> subst j <;> rfl
  have finish {f : V} {l : ℝ} (a : Exact f l) (b : 0 ≤ l ∧ l ≤ 1)
      (e : ∀ i, f i=P (window x i)) : HasRate (fun i => P (window x i)) :=
    ⟨l,b,(funext e : f = fun i => P (window x i)) ▸ a⟩
  apply finish r
  · have u (a b c : Bool) : 0 ≤ z a b c ∧ z a b c ≤ 1 := hb _
    norm_num [rate,sign]
    constructor <;> linarith [u false false false,u false false true,u false true false,
      u false true true,u true false false,u true false true,u true true false,u true true true]
  · intro i
    rw [eq]
    unfold occurs
    cases x i <;> cases x (i+1) <;> cases x (i+2) <;> simp

def parent (i : ℕ) := (2*i+1)/3
def readAt (r : ℕ) (y : Stream) (j : ℕ) :=
  let z := y (parent (r+j) - parent r)
  if (r+j)%3=2 then !z else z

theorem read_eq {x : Stream} (h : Rule x) (i r : ℕ) :
    window x (3*i+r) = readAt r (window x (2*i+parent r)) := by
  funext j
  have le : parent r ≤ parent (r+j) := by unfold parent;omega
  simp only [window,readAt,Nat.add_assoc,Nat.add_sub_of_le le]
  let t := (r+j)/3
  rcases (show r+j=3*t ∨ r+j=3*t+1 ∨ r+j=3*t+2 by unfold t;omega) with e|e|e
  · rw [ite_eq_right (by omega),show 3*i+(r+j)=3*(i+t) by omega,(h _).1]
    unfold parent; congr 1;omega
  · rw [ite_eq_right (by omega),show 3*i+(r+j)=3*(i+t)+1 by omega,(h _).2.1]
    unfold parent; congr 1;omega
  · rw [ite_eq_left (by omega),show 3*i+(r+j)=3*(i+t)+2 by omega,(h _).2.2]
    unfold parent; rw [show 2*(i+t)+1=2*i+(2*(r+j)+1)/3 by omega]
end Averages
