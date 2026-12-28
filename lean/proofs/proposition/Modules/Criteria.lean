import Twins
namespace Wheel
open Mottaqui

def vals (j : ℕ) :=
  [30*j+29,30*j+31,450*j^2+870*j+421,450*j^2+930*j+481,
   300*j^2+580*j+281,300*j^2+620*j+321]

def Hit (j : ℕ) := mkTwins (30*j+29)
lemma criterion {j : ℕ} (h : Hit j) : ∀ p ∈ vals j, p.Prime := by
  have e : 30*(j+1)-1 = 30*j+29 := by omega
  have u := (six (j+1) (by omega)).mp (e.symm ▸ (show mkTwins (30*j+29) from h))
  unfold family at u
  rw [e,show 30*(j+1)+1 = 30*j+31 by ring,
    show 450*(j+1)^2-30*(j+1)+1 = 450*j^2+870*j+421 by
      rw [show 450*(j+1)^2 = 450*j^2+870*j+420+30*(j+1) by ring,Nat.add_sub_cancel],
    show 300*(j+1)^2-20*(j+1)+1 = 300*j^2+580*j+281 by
      rw [show 300*(j+1)^2 = 300*j^2+580*j+280+20*(j+1) by ring,Nat.add_sub_cancel],
    show 450*(j+1)^2+30*(j+1)+1 = 450*j^2+930*j+481 by ring,
    show 300*(j+1)^2+20*(j+1)+1 = 300*j^2+620*j+321 by ring] at u
  simp only [vals,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true]
  tauto

def bad (q j : ℕ) := (vals j).any (fun p => p % q == 0)
lemma impossible {q j : ℕ} (g : 1 < q) (l : q < 30*j+29) (a : bad q j = true) :
    ¬ Hit j := by
  intro h
  obtain ⟨p,b,e⟩ := List.any_eq_true.mp a
  have d := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp e)
  have hp := criterion h p b
  have u := (Nat.dvd_prime hp).mp d
  simp [vals] at b
  omega

lemma bad_period {q i j : ℕ} (a : j % q = i % q) : bad q j = bad q i := by
  simp only [bad,vals,List.any_cons,List.any_nil]
  have mul (x y z : ℕ) : (x*j^2+y*j+z)%q = (x*i^2+y*i+z)%q := by
    exact (((Nat.ModEq.refl x).mul ((show Nat.ModEq q j i from a).pow 2)).add
      ((Nat.ModEq.refl y).mul a)).add_right z
  have linear (z : ℕ) : (30*j+z)%q = (30*i+z)%q :=
    ((Nat.ModEq.refl 30).mul (show Nat.ModEq q j i from a)).add_right z
  simp only [linear,mul]
end Wheel
