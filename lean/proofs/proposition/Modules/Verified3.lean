import Verified2
namespace OrbitCert
lemma prime109 : Nat.Prime 109 := by norm_num
lemma prime53 : Nat.Prime 53 := by norm_num
lemma prime146917 : Nat.Prime 146917 := by
  apply certificate 146917 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 146917-1 = 2^2 * 3^2 * 7^1 * 11^1 * 53^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime53 h
    subst q
    decide +kernel
lemma prime256223249 : Nat.Prime 256223249 := by
  apply certificate 256223249 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 256223249-1 = 2^4 * 109^1 * 146917^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime109 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime146917 h
    subst q
    decide +kernel
lemma prime3163 : Nat.Prime 3163 := by norm_num
lemma prime12653 : Nat.Prime 12653 := by
  apply certificate 12653 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 12653-1 = 2^2 * 3163^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3163 h
    subst q
    decide +kernel
lemma prime32825176664058001 : Nat.Prime 32825176664058001 := by
  apply certificate 32825176664058001 14 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 32825176664058001-1 = 2^4 * 3^4 * 5^3 * 109^1 * 146917^1 * 12653^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime109 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime146917 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime12653 h
    subst q
    decide +kernel
lemma prime21883451109372001 : Nat.Prime 21883451109372001 := by
  apply certificate 21883451109372001 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 21883451109372001-1 = 2^5 * 3^3 * 5^3 * 109^1 * 146917^1 * 12653^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime109 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime146917 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime12653 h
    subst q
    decide +kernel
lemma prime256223251 : Nat.Prime 256223251 := by
  apply certificate 256223251 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 256223251-1 = 2^1 * 3^4 * 5^3 * 12653^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime12653 h
    subst q
    decide +kernel
lemma prime367 : Nat.Prime 367 := by norm_num
lemma prime59 : Nat.Prime 59 := by norm_num
lemma prime10267 : Nat.Prime 10267 := by
  apply certificate 10267 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 10267-1 = 2^1 * 3^1 * 29^1 * 59^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime59 h
    subst q
    decide +kernel
lemma prime32825177176504501 : Nat.Prime 32825177176504501 := by
  apply certificate 32825177176504501 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 32825177176504501-1 = 2^2 * 3^4 * 5^3 * 17^1 * 367^1 * 10267^1 * 12653^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime367 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime10267 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime12653 h
    subst q
    decide +kernel
lemma prime21883451451003001 : Nat.Prime 21883451451003001 := by
  apply certificate 21883451451003001 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 21883451451003001-1 = 2^3 * 3^3 * 5^3 * 17^1 * 367^1 * 10267^1 * 12653^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime367 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime10267 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime12653 h
    subst q
    decide +kernel
lemma prime14951 : Nat.Prime 14951 := by
  apply certificate 14951 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 14951-1 = 2^1 * 5^2 * 13^1 * 23^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
lemma prime388727 : Nat.Prime 388727 := by
  apply certificate 388727 5 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 388727-1 = 2^1 * 13^1 * 14951^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime14951 h
    subst q
    decide +kernel
lemma prime133722089 : Nat.Prime 133722089 := by
  apply certificate 133722089 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 133722089-1 = 2^3 * 43^1 * 388727^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime388727 h
    subst q
    decide +kernel
lemma prime267444179 : Nat.Prime 267444179 := by
  apply certificate 267444179 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 267444179-1 = 2^1 * 133722089^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime133722089 h
    subst q
    decide +kernel
lemma prime67 : Nat.Prime 67 := by norm_num
lemma prime165089 : Nat.Prime 165089 := by
  apply certificate 165089 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 165089-1 = 2^5 * 7^1 * 11^1 * 67^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime67 h
    subst q
    decide +kernel
lemma prime35763194440492021 : Nat.Prime 35763194440492021 := by
  apply certificate 35763194440492021 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 35763194440492021-1 = 2^2 * 3^4 * 5^1 * 165089^1 * 133722089^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime165089 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime133722089 h
    subst q
    decide +kernel
lemma prime23842129626994681 : Nat.Prime 23842129626994681 := by
  apply certificate 23842129626994681 22 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 23842129626994681-1 = 2^3 * 3^3 * 5^1 * 165089^1 * 133722089^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime165089 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime133722089 h
    subst q
    decide +kernel
lemma prime267444181 : Nat.Prime 267444181 := by
  apply certificate 267444181 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 267444181-1 = 2^2 * 3^4 * 5^1 * 165089^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime165089 h
    subst q
    decide +kernel
lemma prime433 : Nat.Prime 433 := by norm_num
lemma prime308827 : Nat.Prime 308827 := by
  apply certificate 308827 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 308827-1 = 2^1 * 3^3 * 7^1 * 19^1 * 43^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
lemma prime35763194975380381 : Nat.Prime 35763194975380381 := by
  apply certificate 35763194975380381 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 35763194975380381-1 = 2^2 * 3^4 * 5^1 * 433^1 * 165089^1 * 308827^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime433 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime165089 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime308827 h
    subst q
    decide +kernel
lemma prime23842129983586921 : Nat.Prime 23842129983586921 := by
  apply certificate 23842129983586921 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 23842129983586921-1 = 2^3 * 3^3 * 5^1 * 433^1 * 165089^1 * 308827^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime433 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime165089 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime308827 h
    subst q
    decide +kernel
lemma prime4597 : Nat.Prime 4597 := by norm_num
lemma prime4241 : Nat.Prime 4241 := by norm_num
lemma prime272942279 : Nat.Prime 272942279 := by
  apply certificate 272942279 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 272942279-1 = 2^1 * 7^1 * 4597^1 * 4241^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4597 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4241 h
    subst q
    decide +kernel
lemma prime58321 : Nat.Prime 58321 := by
  apply certificate 58321 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 58321-1 = 2^4 * 3^6 * 5^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
lemma prime37248743832856921 : Nat.Prime 37248743832856921 := by
  apply certificate 37248743832856921 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 37248743832856921-1 = 2^3 * 3^2 * 5^1 * 7^1 * 13^1 * 4241^1 * 4597^1 * 58321^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4241 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4597 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime58321 h
    subst q
    decide +kernel
lemma prime24832495888571281 : Nat.Prime 24832495888571281 := by
  apply certificate 24832495888571281 23 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 24832495888571281-1 = 2^4 * 3^1 * 5^1 * 7^1 * 13^1 * 4241^1 * 4597^1 * 58321^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4241 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4597 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime58321 h
    subst q
    decide +kernel
lemma prime272942281 : Nat.Prime 272942281 := by
  apply certificate 272942281 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 272942281-1 = 2^3 * 3^2 * 5^1 * 13^1 * 58321^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime58321 h
    subst q
    decide +kernel
lemma prime136471141 : Nat.Prime 136471141 := by
  apply certificate 136471141 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 136471141-1 = 2^2 * 3^2 * 5^1 * 13^1 * 58321^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime58321 h
    subst q
    decide +kernel
lemma prime37248744378741481 : Nat.Prime 37248744378741481 := by
  apply certificate 37248744378741481 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 37248744378741481-1 = 2^3 * 3^2 * 5^1 * 13^1 * 58321^1 * 136471141^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime58321 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime136471141 h
    subst q
    decide +kernel
lemma prime24832496252494321 : Nat.Prime 24832496252494321 := by
  apply certificate 24832496252494321 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 24832496252494321-1 = 2^4 * 3^1 * 5^1 * 13^1 * 58321^1 * 136471141^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime58321 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime136471141 h
    subst q
    decide +kernel
lemma prime701 : Nat.Prime 701 := by norm_num
lemma prime471073 : Nat.Prime 471073 := by
  apply certificate 471073 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 471073-1 = 2^5 * 3^1 * 7^1 * 701^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime701 h
    subst q
    decide +kernel
lemma prime1884293 : Nat.Prime 1884293 := by
  apply certificate 1884293 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1884293-1 = 2^2 * 471073^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime471073 h
    subst q
    decide +kernel
lemma prime275106779 : Nat.Prime 275106779 := by
  apply certificate 275106779 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 275106779-1 = 2^1 * 73^1 * 1884293^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1884293 h
    subst q
    decide +kernel
lemma prime13063 : Nat.Prime 13063 := by
  apply certificate 13063 5 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 13063-1 = 2^1 * 3^1 * 7^1 * 311^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime311 h
    subst q
    decide +kernel
lemma prime37841869925877421 : Nat.Prime 37841869925877421 := by
  apply certificate 37841869925877421 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 37841869925877421-1 = 2^2 * 3^4 * 5^1 * 13^1 * 73^1 * 13063^1 * 1884293^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13063 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1884293 h
    subst q
    decide +kernel
lemma prime25227913283918281 : Nat.Prime 25227913283918281 := by
  apply certificate 25227913283918281 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 25227913283918281-1 = 2^3 * 3^3 * 5^1 * 13^1 * 73^1 * 13063^1 * 1884293^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13063 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1884293 h
    subst q
    decide +kernel
lemma prime275106781 : Nat.Prime 275106781 := by
  apply certificate 275106781 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 275106781-1 = 2^2 * 3^4 * 5^1 * 13^1 * 13063^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13063 h
    subst q
    decide +kernel
lemma prime167 : Nat.Prime 167 := by norm_num
lemma prime37 : Nat.Prime 37 := by norm_num
lemma prime15541 : Nat.Prime 15541 := by
  apply certificate 15541 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 15541-1 = 2^2 * 3^1 * 5^1 * 7^1 * 37^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime37 h
    subst q
    decide +kernel
lemma prime37841870476090981 : Nat.Prime 37841870476090981 := by
  apply certificate 37841870476090981 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 37841870476090981-1 = 2^2 * 3^4 * 5^1 * 13^1 * 53^1 * 167^1 * 13063^1 * 15541^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime53 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime167 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13063 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime15541 h
    subst q
    decide +kernel
lemma prime25227913650727321 : Nat.Prime 25227913650727321 := by
  apply certificate 25227913650727321 22 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 25227913650727321-1 = 2^3 * 3^3 * 5^1 * 13^1 * 53^1 * 167^1 * 13063^1 * 15541^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime53 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime167 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13063 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime15541 h
    subst q
    decide +kernel
lemma prime2111 : Nat.Prime 2111 := by norm_num
lemma prime5081 : Nat.Prime 5081 := by norm_num
lemma prime300327749 : Nat.Prime 300327749 := by
  apply certificate 300327749 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 300327749-1 = 2^2 * 7^1 * 2111^1 * 5081^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2111 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5081 h
    subst q
    decide +kernel
lemma prime1483 : Nat.Prime 1483 := by norm_num
lemma prime14831 : Nat.Prime 14831 := by
  apply certificate 14831 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 14831-1 = 2^1 * 5^1 * 1483^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1483 h
    subst q
    decide +kernel
lemma prime45098378409703501 : Nat.Prime 45098378409703501 := by
  apply certificate 45098378409703501 10 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 45098378409703501-1 = 2^2 * 3^4 * 5^3 * 7^1 * 2111^1 * 5081^1 * 14831^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2111 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5081 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime14831 h
    subst q
    decide +kernel
lemma prime30065585606469001 : Nat.Prime 30065585606469001 := by
  apply certificate 30065585606469001 22 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 30065585606469001-1 = 2^3 * 3^3 * 5^3 * 7^1 * 2111^1 * 5081^1 * 14831^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2111 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5081 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime14831 h
    subst q
    decide +kernel
lemma prime300327751 : Nat.Prime 300327751 := by
  apply certificate 300327751 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 300327751-1 = 2^1 * 3^4 * 5^3 * 14831^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime14831 h
    subst q
    decide +kernel
lemma prime25229 : Nat.Prime 25229 := by
  apply certificate 25229 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 25229-1 = 2^2 * 7^1 * 17^1 * 53^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime53 h
    subst q
    decide +kernel
lemma prime201833 : Nat.Prime 201833 := by
  apply certificate 201833 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 201833-1 = 2^3 * 25229^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime25229 h
    subst q
    decide +kernel
lemma prime1210999 : Nat.Prime 1210999 := by
  apply certificate 1210999 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1210999-1 = 2^1 * 3^1 * 201833^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime201833 h
    subst q
    decide +kernel
lemma prime45098379010359001 : Nat.Prime 45098379010359001 := by
  apply certificate 45098379010359001 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 45098379010359001-1 = 2^3 * 3^4 * 5^3 * 31^1 * 14831^1 * 1210999^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime31 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime14831 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1210999 h
    subst q
    decide +kernel
lemma prime30065586006906001 : Nat.Prime 30065586006906001 := by
  apply certificate 30065586006906001 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 30065586006906001-1 = 2^4 * 3^3 * 5^3 * 31^1 * 14831^1 * 1210999^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime31 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime14831 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1210999 h
    subst q
    decide +kernel
end OrbitCert
