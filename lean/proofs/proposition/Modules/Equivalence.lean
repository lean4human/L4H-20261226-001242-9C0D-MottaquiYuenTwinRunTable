import Target
import Twins
open Mottaqui

-- Formalization of Mottaqui Karim's third comment on OEIS A401114.
theorem residue : ∀ r : ℕ, mkTwins r → r % 30 = 29 ∧ 30 ∣ r + 1 := by
  intro r h
  obtain ⟨_,a,b⟩ := h
  have aux (n : ℕ) (g : mkRun n) :
      n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 2 ∧ n % 5 ≠ 3 ∧ (n % 5 = 0 → n = 5) := by
    have p := primeSquare g.1
    have l := large g
    obtain ⟨t,ht⟩ := p.odd_of_ne_two (by omega)
    have e : n^2+1 = 2*(2*t^2+2*t+1) := by rw [ht];ring
    have m : 5 < 2*t^2+2*t+1 := by nlinarith
    have v := g.2.1
    rw [e] at v
    have q := (factors (by decide) (by omega) v).2
    have nd : ¬5 ∣ n^2+1 := by
      rw [e]
      intro d
      have k := (show Nat.Prime 5 by decide).dvd_mul.mp d
      rcases (Nat.dvd_prime q).mp (k.resolve_left (by decide)) with w|w <;> omega
    have nt : ¬3 ∣ n := fun d => by
      rcases (Nat.dvd_prime p).mp d with u|u <;> omega
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod] at nd
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · intro f; rw [f] at nd; exact nd rfl
    · intro f; rw [f] at nd; exact nd rfl
    · intro f
      have d : 5 ∣ n := by omega
      rcases (Nat.dvd_prime p).mp d with u|u <;> omega
  have x := aux r a
  have y := aux (r+2) b
  have z : r % 5 = 4 := by omega
  have u : r % 3 = 2 := by omega
  have table : ∀ i : Fin 30, i.val % 2 = 1 → i.val % 3 = 2 → i.val % 5 = 4 →
      i.val = 29 := by decide +kernel
  have w := table ⟨r%30,Nat.mod_lt _ (by decide)⟩
  dsimp at w
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30),Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)] at w
  have rr := w x.1 u z
  exact ⟨rr,by omega⟩
