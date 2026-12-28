import Runs
namespace Mottaqui
def family (u : ℕ) :=
  (30*u-1).Prime ∧ (450*u^2-30*u+1).Prime ∧ (300*u^2-20*u+1).Prime ∧
  (30*u+1).Prime ∧ (450*u^2+30*u+1).Prime ∧ (300*u^2+20*u+1).Prime

lemma six (u : ℕ) (hu : 0 < u) : mkTwins (30*u-1) ↔ family u := by
  have a : 30*u-1+2 = 30*u+1 := by omega
  have b : (30*u-1)^2+1 = 2*(450*u^2-30*u+1) := by
    have j : 30*u-1+1 = 30*u := by omega
    have k : 450*u^2-30*u+30*u = 450*u^2 := Nat.sub_add_cancel (by nlinarith)
    nlinarith
  have c : (30*u-1)^2+2 = 3*(300*u^2-20*u+1) := by
    have j : 30*u-1+1 = 30*u := by omega
    have k : 300*u^2-20*u+20*u = 300*u^2 := Nat.sub_add_cancel (by nlinarith)
    nlinarith
  have d : (30*u+1)^2+1 = 2*(450*u^2+30*u+1) := by ring
  have e : (30*u+1)^2+2 = 3*(300*u^2+20*u+1) := by ring
  unfold mkTwins family
  rw [a,run,run]
  unfold half succR
  rw [b,c,d,e]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  simp [show 0 < 30*u-1 by omega,show 5 ≤ 30*u-1 by omega,show 5 ≤ 30*u+1 by omega,and_assoc]

end Mottaqui
