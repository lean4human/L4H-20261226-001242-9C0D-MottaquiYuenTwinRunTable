import Target
import Mathlib

-- Mottaqui Karim, OEIS A398403, second comment.
namespace Mottaqui

theorem primeSquare {r : ℕ} (h : mkSemiprime (r^2)) : r.Prime := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have l := ha.dvd_of_dvd_pow (show a ∣ r^2 by rw [e]; exact dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := l
  have eb : b = a*k^2 := by
    apply Nat.eq_of_mul_eq_mul_left ha.pos
    rw [← e,hk]; ring
  have h : a ∣ b := ⟨_,eb⟩
  have ab := (Nat.dvd_prime hb).mp h |>.resolve_left ha.ne_one
  rw [← ab] at e
  have : r = a := by nlinarith
  exact this.symm ▸ ha

theorem notPrime {n : ℕ} (h : mkSemiprime n) : ¬ n.Prime := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  intro g
  have h := (Nat.dvd_prime g).mp (dvd_mul_right a b) |>.resolve_left ha.ne_one
  nlinarith [ha.two_le,hb.two_le]

theorem large {r : ℕ} (h : mkRun r) : 5 ≤ r := by
  have hr := (primeSquare h.1).two_le
  by_contra! g
  interval_cases r
  · exact notPrime h.2.1 (by decide)
  · exact notPrime h.2.2 (by decide)
  · exact notPrime h.2.1 (by decide)

theorem factors {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (h : mkSemiprime (x*y)) :
    x.Prime ∧ y.Prime := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have aux (u v : ℕ) (hu : 1 < u) (hv : 1 < v) (l : a ∣ u) (he : u*v = a*b) :
      u.Prime ∧ v.Prime := by
    obtain ⟨w,hw⟩ := l
    rw [hw,mul_assoc] at he
    have g := Nat.eq_of_mul_eq_mul_left ha.pos he
    have d : v ∣ b := by rw [← g]; exact dvd_mul_left _ _
    have vb := (Nat.dvd_prime hb).mp d |>.resolve_left (by omega)
    rw [vb] at g
    have wa : w = 1 := Nat.eq_of_mul_eq_mul_right hb.pos (by simpa using g)
    rw [hw,wa,mul_one,vb]
    exact ⟨ha,hb⟩
  rcases ha.dvd_mul.mp (show a ∣ x*y by rw [e]; exact dvd_mul_right _ _) with l|l
  · exact aux x y hx hy l e
  · exact (aux y x hy hx l ((mul_comm _ _).trans e)).symm

theorem third {p : ℕ} (h : mkRun p) : 3 ∣ p^2+2 := by
  have hp := primeSquare h.1
  have ne : ¬3 ∣ p := fun d => by
    have e := (Nat.dvd_prime hp).mp d |>.resolve_left (by decide)
    have := large h; omega
  have e : p%3 = 1 ∨ p%3 = 2 := by omega
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
  rcases e with e|e <;> rw [e]
end Mottaqui
