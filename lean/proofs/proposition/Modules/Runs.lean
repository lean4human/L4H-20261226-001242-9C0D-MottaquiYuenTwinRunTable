import Middle
namespace Mottaqui

lemma prime_cofactor {a b : ℕ} (ha : a.Prime) (h : mkSemiprime (a*b)) : b.Prime := by
  have g : 1 < b := by
    have t := notPrime h
    by_contra! l
    interval_cases b
    · obtain ⟨x,y,hx,hy,e⟩ := h
      have := Nat.mul_pos hx.pos hy.pos
      omega
    · simp at t; contradiction
  exact (factors ha.one_lt g h).2

def half (r : ℕ) := (r^2+1)/2
def succR (r : ℕ) := (r^2+2)/3

lemma run (r : ℕ) : mkRun r ↔ r.Prime ∧ (half r).Prime ∧ (succR r).Prime ∧ 5 ≤ r := by
  have aux (hr : r.Prime) (l : 5 ≤ r) : 2 * half r = r^2+1 ∧ 3 * succR r = r^2+2 := by
    obtain ⟨t,ht⟩ := hr.odd_of_ne_two (by omega)
    have g : ¬ 3 ∣ r := fun d => by
      rcases (Nat.dvd_prime hr).mp d with h|h <;> omega
    have u : r%3 = 1 ∨ r%3 = 2 := by omega
    have v : (r^2+2)%3 = 0 := by
      rw [Nat.add_mod,Nat.pow_mod];rcases u with e|e <;> rw [e]
    have h : r^2+1 = 2*(2*t^2+2*t+1) := by rw [ht];ring
    unfold half succR
    omega
  constructor
  · intro h
    have hr := primeSquare h.1
    obtain ⟨a,b⟩ := aux hr (large h)
    exact ⟨hr,prime_cofactor Nat.prime_two (a.symm ▸ h.2.1),
      prime_cofactor Nat.prime_three (b.symm ▸ h.2.2),large h⟩
  · rintro ⟨hr,hp,hq,l⟩
    obtain ⟨a,b⟩ := aux hr l
    exact ⟨⟨r,r,hr,hr,pow_two r⟩,⟨2,_,Nat.prime_two,hp,a.symm⟩,⟨3,_,Nat.prime_three,hq,b.symm⟩⟩

end Mottaqui
