import LocalMean
namespace Averages
open Finset Filter
open scoped Topology
theorem arbitrary {x : Stream} (h : Rule x) (m : ℕ) (P : Stream → ℝ)
    (hb : Bounded P) (hl : Local m P) : HasRate (fun i => P (window x i)) := by
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    by_cases small : m ≤ 3
    · exact short h P hb fun a b e => hl a b (fun j hj => e j (by omega))
    have branch (r : ℕ) (hr : r < 3) : HasRate (fun i => P (window x (3*i+r))) := by
      let R := fun y => P (readAt r y)
      have dep : Local (m-1) R := by
        intro y z e
        apply hl
        intro j hj
        have b : parent (r+j)-parent r < m-1 := by unfold parent;omega
        simp only [readAt,e _ b]
      obtain ⟨l,b,g⟩ := ih (m-1) (by omega) R (fun y => hb _) dep
      refine ⟨l,b,?_⟩
      have eq (i : ℕ) : P (window x (3*i+r)) = R (window x (2*i+parent r)) := by
        rw [read_eq h]
      simp only [eq]
      exact fun d hd => (g d hd).stride (parent r)
    obtain ⟨a,ha,ga⟩ := branch 0 (by decide)
    obtain ⟨b,hb',gb⟩ := branch 1 (by decide)
    obtain ⟨c,hc,gc⟩ := branch 2 (by decide)
    let l := (a+b+c)/3
    have bd : 0 ≤ l ∧ l ≤ 1 := by unfold l; constructor <;> linarith
    refine ⟨l,bd,?_⟩
    intro d hd
    apply assemble hd.le _ _ _ (ga d hd) (gb d hd) (gc d hd)
    · intro i; apply abs_le.mpr;constructor <;> linarith [hb (window x i)]
    · unfold l;ring
    · linarith

theorem factors {x : Stream} (h : Rule x) (m : ℕ) (w : Fin m → Bool) :
    ∃ l : ℝ, Tendsto
      (fun n : ℕ => (((range n).filter (fun i =>
        i+m ≤ n ∧ ∀ j : Fin m, x (i+j.val) = w j)).card : ℝ) / n)
      atTop (𝓝 l) := by
  let P : Stream → ℝ := fun y => if ∀ j : Fin m, y j.val = w j then 1 else 0
  have hb : Bounded P := by intro y; unfold P; split <;> simp
  have hl : Local m P := by
    intro y z e
    have iff : (∀ j : Fin m, y j.val=w j) ↔ (∀ j : Fin m, z j.val=w j) := by
      apply forall_congr'
      intro j; rw [e _ j.isLt]
    simp only [P,iff]
  obtain ⟨l,bl,g⟩ := arbitrary h m P hb hl
  have u (i : ℕ) : |P (window x i)-l| ≤ 2 := by
    apply abs_le.mpr;constructor <;> linarith [hb (window x i)]
  have eq (n : ℕ) : total (fun i => P (window x i)) (n-(m-1)) =
      (((range n).filter (fun i => i+m ≤ n ∧ ∀ j : Fin m, x (i+j.val)=w j)).card : ℝ) := by
    have sets : (range (n-(m-1))).filter (fun i => ∀ j : Fin m, x (i+j.val)=w j) =
        (range n).filter (fun i => i+m ≤ n ∧ ∀ j : Fin m, x (i+j.val)=w j) := by
      ext i
      simp only [mem_filter,mem_range]
      rw [show i < n-(m-1) ↔ i < n ∧ i+m ≤ n by omega,and_assoc]
    rw [← sets]
    unfold total P window
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact ⟨l,by simpa only [eq] using limitCut g u (m-1)⟩
end Averages
