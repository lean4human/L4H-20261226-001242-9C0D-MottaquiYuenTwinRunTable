import Mask
import Criteria
namespace Wheel
abbrev Layer := ℕ × List ℕ
def layers : List Layer → ℕ
  | [] => 0
  | (p,l) :: t => tiled (bits l) (25 - p.log2) p ||| layers t

def valid (cap : ℕ) (s : List Layer) :=
  s.all fun z => decide (1 < z.1 ∧ z.1 ≤ cap) && z.2.all (bad z.1)

theorem excluded {cap j : ℕ} (lo : cap < 30*j+29) (s : List Layer)
    (check : valid cap s = true) (mark : (layers s).testBit j = true) : ¬ Hit j := by
  induction s with
  | nil => simp [layers] at mark
  | cons z t ih =>
    obtain ⟨p,l⟩ := z
    rw [layers,Nat.testBit_or,Bool.or_eq_true] at mark
    change ((decide (1 < p ∧ p ≤ cap) && l.all (bad p)) && valid cap t) = true at check
    simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    rcases mark with m|m
    · obtain ⟨i,b,c⟩ := tiled_mem _ _ _ _ m
      have h := List.all_eq_true.mp check.1.2 i ((bits_mem _ _).mp b)
      exact impossible check.1.1.1 (by have := check.1.1.2;omega) ((bad_period c).trans h)
    · exact ih check.2 m

def small (n : ℕ) (a : List (ℕ × ℕ)) :=
  a.all fun z => decide (1 < z.2 ∧ z.2 < 30*z.1+29 ∧ z.1 < n) && bad z.2 z.1

def rejects (l : List (ℕ × ℕ)) := bits (l.map Prod.fst)
theorem reject_sound {n j : ℕ} (a : List (ℕ × ℕ)) (ok : small n a = true)
    (m : (rejects a).testBit j = true) : ¬ Hit j := by
  obtain ⟨⟨i,p⟩,h,e⟩ := List.mem_map.mp ((bits_mem _ _).mp m)
  change i = j at e
  subst i
  have b := List.all_eq_true.mp ok _ h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at b
  exact impossible b.1.1 b.1.2.1 b.2
end Wheel
