import Verified1
namespace OrbitCert
lemma prime31 : Nat.Prime 31 := by norm_num
lemma prime79 : Nat.Prime 79 := by norm_num
lemma prime12641 : Nat.Prime 12641 := by
  apply certificate 12641 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 12641-1 = 2^5 * 5^1 * 79^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
lemma prime1618049 : Nat.Prime 1618049 := by
  apply certificate 1618049 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1618049-1 = 2^7 * 12641^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime12641 h
    subst q
    decide +kernel
lemma prime100319039 : Nat.Prime 100319039 := by
  apply certificate 100319039 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 100319039-1 = 2^1 * 31^1 * 1618049^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime31 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1618049 h
    subst q
    decide +kernel
lemma prime5031954792941761 : Nat.Prime 5031954792941761 := by
  apply certificate 5031954792941761 21 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 5031954792941761-1 = 2^6 * 3^3 * 5^1 * 17^1 * 31^1 * 683^1 * 1618049^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime31 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1618049 h
    subst q
    decide +kernel
lemma prime3354636528627841 : Nat.Prime 3354636528627841 := by
  apply certificate 3354636528627841 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 3354636528627841-1 = 2^7 * 3^2 * 5^1 * 17^1 * 31^1 * 683^1 * 1618049^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime31 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1618049 h
    subst q
    decide +kernel
lemma prime100319041 : Nat.Prime 100319041 := by
  apply certificate 100319041 23 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 100319041-1 = 2^6 * 3^3 * 5^1 * 17^1 * 683^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
lemma prime557 : Nat.Prime 557 := by norm_num
lemma prime479 : Nat.Prime 479 := by norm_num
lemma prime90053 : Nat.Prime 90053 := by
  apply certificate 90053 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 90053-1 = 2^2 * 47^1 * 479^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime479 h
    subst q
    decide +kernel
lemma prime5031954993579841 : Nat.Prime 5031954993579841 := by
  apply certificate 5031954993579841 21 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 5031954993579841-1 = 2^6 * 3^3 * 5^1 * 17^1 * 557^1 * 683^1 * 90053^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime557 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime90053 h
    subst q
    decide +kernel
lemma prime3354636662386561 : Nat.Prime 3354636662386561 := by
  apply certificate 3354636662386561 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 3354636662386561-1 = 2^7 * 3^2 * 5^1 * 17^1 * 557^1 * 683^1 * 90053^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime557 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime90053 h
    subst q
    decide +kernel
lemma prime71 : Nat.Prime 71 := by norm_num
lemma prime2531 : Nat.Prime 2531 := by norm_num
lemma prime118243259 : Nat.Prime 118243259 := by
  apply certificate 118243259 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 118243259-1 = 2^1 * 7^1 * 47^1 * 71^1 * 2531^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime71 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2531 h
    subst q
    decide +kernel
lemma prime101 : Nat.Prime 101 := by norm_num
lemma prime271 : Nat.Prime 271 := by norm_num
lemma prime218969 : Nat.Prime 218969 := by
  apply certificate 218969 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 218969-1 = 2^3 * 101^1 * 271^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime101 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime271 h
    subst q
    decide +kernel
lemma prime6990734149470541 : Nat.Prime 6990734149470541 := by
  apply certificate 6990734149470541 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 6990734149470541-1 = 2^2 * 3^3 * 5^1 * 7^1 * 47^1 * 71^1 * 2531^1 * 218969^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime71 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2531 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime218969 h
    subst q
    decide +kernel
lemma prime4660489432980361 : Nat.Prime 4660489432980361 := by
  apply certificate 4660489432980361 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 4660489432980361-1 = 2^3 * 3^2 * 5^1 * 7^1 * 47^1 * 71^1 * 2531^1 * 218969^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime71 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2531 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime218969 h
    subst q
    decide +kernel
lemma prime118243261 : Nat.Prime 118243261 := by
  apply certificate 118243261 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 118243261-1 = 2^2 * 3^3 * 5^1 * 218969^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime218969 h
    subst q
    decide +kernel
lemma prime313 : Nat.Prime 313 := by norm_num
lemma prime6990734385957061 : Nat.Prime 6990734385957061 := by
  apply certificate 6990734385957061 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 6990734385957061-1 = 2^2 * 3^3 * 5^1 * 17^1 * 41^1 * 271^1 * 313^1 * 218969^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime271 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime313 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime218969 h
    subst q
    decide +kernel
lemma prime4660489590638041 : Nat.Prime 4660489590638041 := by
  apply certificate 4660489590638041 23 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 4660489590638041-1 = 2^3 * 3^2 * 5^1 * 17^1 * 41^1 * 271^1 * 313^1 * 218969^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime271 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime313 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime218969 h
    subst q
    decide +kernel
lemma prime13 : Nat.Prime 13 := by norm_num
lemma prime43 : Nat.Prime 43 := by norm_num
lemma prime197 : Nat.Prime 197 := by norm_num
lemma prime110321 : Nat.Prime 110321 := by
  apply certificate 110321 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 110321-1 = 2^4 * 5^1 * 7^1 * 197^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime197 h
    subst q
    decide +kernel
lemma prime123338879 : Nat.Prime 123338879 := by
  apply certificate 123338879 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 123338879-1 = 2^1 * 13^1 * 43^1 * 110321^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime110321 h
    subst q
    decide +kernel
lemma prime7606239536488321 : Nat.Prime 7606239536488321 := by
  apply certificate 7606239536488321 34 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 7606239536488321-1 = 2^7 * 3^2 * 5^1 * 7^2 * 13^1 * 19^1 * 23^1 * 43^1 * 110321^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h|h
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime110321 h
    subst q
    decide +kernel
lemma prime5070826357658881 : Nat.Prime 5070826357658881 := by
  apply certificate 5070826357658881 29 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 5070826357658881-1 = 2^8 * 3^1 * 5^1 * 7^2 * 13^1 * 19^1 * 23^1 * 43^1 * 110321^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h|h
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime110321 h
    subst q
    decide +kernel
lemma prime123338881 : Nat.Prime 123338881 := by
  apply certificate 123338881 44 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 123338881-1 = 2^7 * 3^2 * 5^1 * 7^2 * 19^1 * 23^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
lemma prime61669441 : Nat.Prime 61669441 := by
  apply certificate 61669441 37 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 61669441-1 = 2^6 * 3^2 * 5^1 * 7^2 * 19^1 * 23^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
lemma prime7606239783166081 : Nat.Prime 7606239783166081 := by
  apply certificate 7606239783166081 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 7606239783166081-1 = 2^7 * 3^2 * 5^1 * 7^2 * 19^1 * 23^1 * 61669441^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61669441 h
    subst q
    decide +kernel
lemma prime5070826522110721 : Nat.Prime 5070826522110721 := by
  apply certificate 5070826522110721 31 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 5070826522110721-1 = 2^8 * 3^1 * 5^1 * 7^2 * 19^1 * 23^1 * 61669441^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61669441 h
    subst q
    decide +kernel
lemma prime199 : Nat.Prime 199 := by norm_num
lemma prime761 : Nat.Prime 761 := by norm_num
lemma prime1817269 : Nat.Prime 1817269 := by
  apply certificate 1817269 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1817269-1 = 2^2 * 3^1 * 199^1 * 761^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime199 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime761 h
    subst q
    decide +kernel
lemma prime149016059 : Nat.Prime 149016059 := by
  apply certificate 149016059 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 149016059-1 = 2^1 * 41^1 * 1817269^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1817269 h
    subst q
    decide +kernel
lemma prime1873 : Nat.Prime 1873 := by norm_num
lemma prime827867 : Nat.Prime 827867 := by
  apply certificate 827867 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 827867-1 = 2^1 * 13^1 * 17^1 * 1873^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1873 h
    subst q
    decide +kernel
lemma prime11102892919945741 : Nat.Prime 11102892919945741 := by
  apply certificate 11102892919945741 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 11102892919945741-1 = 2^2 * 3^2 * 5^1 * 41^1 * 1817269^1 * 827867^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1817269 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime827867 h
    subst q
    decide +kernel
lemma prime7401928613297161 : Nat.Prime 7401928613297161 := by
  apply certificate 7401928613297161 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 7401928613297161-1 = 2^3 * 3^1 * 5^1 * 41^1 * 1817269^1 * 827867^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1817269 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime827867 h
    subst q
    decide +kernel
lemma prime149016061 : Nat.Prime 149016061 := by
  apply certificate 149016061 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 149016061-1 = 2^2 * 3^2 * 5^1 * 827867^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime827867 h
    subst q
    decide +kernel
lemma prime139 : Nat.Prime 139 := by norm_num
lemma prime859 : Nat.Prime 859 := by norm_num
lemma prime41233 : Nat.Prime 41233 := by
  apply certificate 41233 5 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 41233-1 = 2^4 * 3^1 * 859^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime859 h
    subst q
    decide +kernel
lemma prime11102893217977861 : Nat.Prime 11102893217977861 := by
  apply certificate 11102893217977861 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 11102893217977861-1 = 2^2 * 3^2 * 5^1 * 13^1 * 139^1 * 41233^1 * 827867^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime139 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41233 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime827867 h
    subst q
    decide +kernel
lemma prime7401928811985241 : Nat.Prime 7401928811985241 := by
  apply certificate 7401928811985241 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 7401928811985241-1 = 2^3 * 3^1 * 5^1 * 13^1 * 139^1 * 41233^1 * 827867^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime139 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41233 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime827867 h
    subst q
    decide +kernel
lemma prime769 : Nat.Prime 769 := by norm_num
lemma prime4153 : Nat.Prime 4153 := by norm_num
lemma prime204394049 : Nat.Prime 204394049 := by
  apply certificate 204394049 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 204394049-1 = 2^6 * 769^1 * 4153^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime769 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4153 h
    subst q
    decide +kernel
lemma prime20888463633307201 : Nat.Prime 20888463633307201 := by
  apply certificate 20888463633307201 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 20888463633307201-1 = 2^6 * 3^3 * 5^2 * 7^1 * 43^1 * 503^1 * 769^1 * 4153^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime503 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime769 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4153 h
    subst q
    decide +kernel
lemma prime13925642422204801 : Nat.Prime 13925642422204801 := by
  apply certificate 13925642422204801 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 13925642422204801-1 = 2^7 * 3^2 * 5^2 * 7^1 * 43^1 * 503^1 * 769^1 * 4153^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime503 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime769 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4153 h
    subst q
    decide +kernel
lemma prime204394051 : Nat.Prime 204394051 := by
  apply certificate 204394051 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 204394051-1 = 2^1 * 3^3 * 5^2 * 7^1 * 43^1 * 503^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime503 h
    subst q
    decide +kernel
lemma prime51098513 : Nat.Prime 51098513 := by
  apply certificate 51098513 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 51098513-1 = 2^4 * 769^1 * 4153^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime769 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4153 h
    subst q
    decide +kernel
lemma prime20888464042095301 : Nat.Prime 20888464042095301 := by
  apply certificate 20888464042095301 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 20888464042095301-1 = 2^2 * 3^3 * 5^2 * 7^1 * 43^1 * 503^1 * 51098513^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime503 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime51098513 h
    subst q
    decide +kernel
lemma prime13925642694730201 : Nat.Prime 13925642694730201 := by
  apply certificate 13925642694730201 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 13925642694730201-1 = 2^3 * 3^2 * 5^2 * 7^1 * 43^1 * 503^1 * 51098513^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime503 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime51098513 h
    subst q
    decide +kernel
end OrbitCert
