import Verified4
namespace OrbitCert
lemma prime6971 : Nat.Prime 6971 := by norm_num
lemma prime7737811 : Nat.Prime 7737811 := by
  apply certificate 7737811 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 7737811-1 = 2^1 * 3^1 * 5^1 * 37^1 * 6971^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime37 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime6971 h
    subst q
    decide +kernel
lemma prime216658709 : Nat.Prime 216658709 := by
  apply certificate 216658709 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 216658709-1 = 2^2 * 7^1 * 7737811^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7737811 h
    subst q
    decide +kernel
lemma prime433317419 : Nat.Prime 433317419 := by
  apply certificate 433317419 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 433317419-1 = 2^1 * 216658709^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime216658709 h
    subst q
    decide +kernel
lemma prime257 : Nat.Prime 257 := by norm_num
lemma prime93881992804410781 : Nat.Prime 93881992804410781 := by
  apply certificate 93881992804410781 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 93881992804410781-1 = 2^2 * 3^2 * 5^1 * 17^1 * 19^1 * 29^1 * 257^1 * 216658709^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime257 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime216658709 h
    subst q
    decide +kernel
lemma prime62587995202940521 : Nat.Prime 62587995202940521 := by
  apply certificate 62587995202940521 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 62587995202940521-1 = 2^3 * 3^1 * 5^1 * 17^1 * 19^1 * 29^1 * 257^1 * 216658709^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime257 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime216658709 h
    subst q
    decide +kernel
lemma prime433317421 : Nat.Prime 433317421 := by
  apply certificate 433317421 10 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 433317421-1 = 2^2 * 3^2 * 5^1 * 17^1 * 19^1 * 29^1 * 257^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime257 h
    subst q
    decide +kernel
lemma prime2333 : Nat.Prime 2333 := by norm_num
lemma prime787 : Nat.Prime 787 := by norm_num
lemma prime92867 : Nat.Prime 92867 := by
  apply certificate 92867 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 92867-1 = 2^1 * 59^1 * 787^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime59 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime787 h
    subst q
    decide +kernel
lemma prime93881993671045621 : Nat.Prime 93881993671045621 := by
  apply certificate 93881993671045621 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 93881993671045621-1 = 2^2 * 3^2 * 5^1 * 17^1 * 19^1 * 29^1 * 257^1 * 2333^1 * 92867^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime257 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2333 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime92867 h
    subst q
    decide +kernel
lemma prime62587995780697081 : Nat.Prime 62587995780697081 := by
  apply certificate 62587995780697081 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 62587995780697081-1 = 2^3 * 3^1 * 5^1 * 17^1 * 19^1 * 29^1 * 257^1 * 2333^1 * 92867^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime257 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2333 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime92867 h
    subst q
    decide +kernel
lemma prime643 : Nat.Prime 643 := by norm_num
lemma prime3739 : Nat.Prime 3739 := by norm_num
lemma prime115400497 : Nat.Prime 115400497 := by
  apply certificate 115400497 5 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 115400497-1 = 2^4 * 3^1 * 643^1 * 3739^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime643 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3739 h
    subst q
    decide +kernel
lemma prime461601989 : Nat.Prime 461601989 := by
  apply certificate 461601989 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 461601989-1 = 2^2 * 115400497^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime115400497 h
    subst q
    decide +kernel
lemma prime457 : Nat.Prime 457 := by norm_num
lemma prime106538198124378061 : Nat.Prime 106538198124378061 := by
  apply certificate 106538198124378061 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 106538198124378061-1 = 2^2 * 3^4 * 5^1 * 29^1 * 43^1 * 457^1 * 115400497^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime457 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime115400497 h
    subst q
    decide +kernel
lemma prime71025465416252041 : Nat.Prime 71025465416252041 := by
  apply certificate 71025465416252041 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 71025465416252041-1 = 2^3 * 3^3 * 5^1 * 29^1 * 43^1 * 457^1 * 115400497^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime457 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime115400497 h
    subst q
    decide +kernel
lemma prime461601991 : Nat.Prime 461601991 := by
  apply certificate 461601991 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 461601991-1 = 2^1 * 3^4 * 5^1 * 29^1 * 43^1 * 457^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime457 h
    subst q
    decide +kernel
lemma prime1933 : Nat.Prime 1933 := by norm_num
lemma prime289951 : Nat.Prime 289951 := by
  apply certificate 289951 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 289951-1 = 2^1 * 3^1 * 5^2 * 1933^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1933 h
    subst q
    decide +kernel
lemma prime106538199047582041 : Nat.Prime 106538199047582041 := by
  apply certificate 106538199047582041 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 106538199047582041-1 = 2^3 * 3^4 * 5^1 * 29^1 * 43^1 * 199^1 * 457^1 * 289951^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime199 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime457 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime289951 h
    subst q
    decide +kernel
lemma prime71025466031721361 : Nat.Prime 71025466031721361 := by
  apply certificate 71025466031721361 21 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 71025466031721361-1 = 2^4 * 3^3 * 5^1 * 29^1 * 43^1 * 199^1 * 457^1 * 289951^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime43 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime199 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime457 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime289951 h
    subst q
    decide +kernel
lemma prime613 : Nat.Prime 613 := by norm_num
lemma prime659 : Nat.Prime 659 := by norm_num
lemma prime20198351 : Nat.Prime 20198351 := by
  apply certificate 20198351 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 20198351-1 = 2^1 * 5^2 * 613^1 * 659^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime613 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime659 h
    subst q
    decide +kernel
lemma prime121190107 : Nat.Prime 121190107 := by
  apply certificate 121190107 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 121190107-1 = 2^1 * 3^1 * 20198351^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime20198351 h
    subst q
    decide +kernel
lemma prime484760429 : Nat.Prime 484760429 := by
  apply certificate 484760429 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 484760429-1 = 2^2 * 121190107^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime121190107 h
    subst q
    decide +kernel
lemma prime3331 : Nat.Prime 3331 := by norm_num
lemma prime117496336762132021 : Nat.Prime 117496336762132021 := by
  apply certificate 117496336762132021 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 117496336762132021-1 = 2^2 * 3^3 * 5^1 * 7^2 * 11^1 * 3331^1 * 121190107^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3331 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime121190107 h
    subst q
    decide +kernel
lemma prime78330891174754681 : Nat.Prime 78330891174754681 := by
  apply certificate 78330891174754681 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 78330891174754681-1 = 2^3 * 3^2 * 5^1 * 7^2 * 11^1 * 3331^1 * 121190107^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3331 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime121190107 h
    subst q
    decide +kernel
lemma prime484760431 : Nat.Prime 484760431 := by
  apply certificate 484760431 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 484760431-1 = 2^1 * 3^3 * 5^1 * 7^2 * 11^1 * 3331^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3331 h
    subst q
    decide +kernel
lemma prime29501 : Nat.Prime 29501 := by
  apply certificate 29501 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 29501-1 = 2^2 * 5^3 * 59^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime59 h
    subst q
    decide +kernel
lemma prime117496337731652881 : Nat.Prime 117496337731652881 := by
  apply certificate 117496337731652881 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 117496337731652881-1 = 2^4 * 3^3 * 5^1 * 7^2 * 11^1 * 13^1 * 79^1 * 3331^1 * 29501^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3331 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29501 h
    subst q
    decide +kernel
lemma prime78330891821101921 : Nat.Prime 78330891821101921 := by
  apply certificate 78330891821101921 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 78330891821101921-1 = 2^5 * 3^2 * 5^1 * 7^2 * 11^1 * 13^1 * 79^1 * 3331^1 * 29501^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3331 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29501 h
    subst q
    decide +kernel
lemma prime307 : Nat.Prime 307 := by norm_num
lemma prime521416169 : Nat.Prime 521416169 := by
  apply certificate 521416169 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 521416169-1 = 2^3 * 7^1 * 13^1 * 307^1 * 2333^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime307 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2333 h
    subst q
    decide +kernel
lemma prime135937410647318281 : Nat.Prime 135937410647318281 := by
  apply certificate 135937410647318281 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 135937410647318281-1 = 2^3 * 3^3 * 5^1 * 7^1 * 11^1 * 13^1 * 307^1 * 419^2 * 2333^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime307 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime419 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2333 h
    subst q
    decide +kernel
lemma prime90624940431545521 : Nat.Prime 90624940431545521 := by
  apply certificate 90624940431545521 31 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 90624940431545521-1 = 2^4 * 3^2 * 5^1 * 7^1 * 11^1 * 13^1 * 307^1 * 419^2 * 2333^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime307 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime419 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2333 h
    subst q
    decide +kernel
lemma prime521416171 : Nat.Prime 521416171 := by
  apply certificate 521416171 12 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 521416171-1 = 2^1 * 3^3 * 5^1 * 11^1 * 419^2 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime419 h
    subst q
    decide +kernel
lemma prime6679 : Nat.Prime 6679 := by norm_num
lemma prime135937411690150621 : Nat.Prime 135937411690150621 := by
  apply certificate 135937411690150621 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 135937411690150621-1 = 2^2 * 3^3 * 5^1 * 11^1 * 29^1 * 419^2 * 673^1 * 6679^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime419 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime673 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime6679 h
    subst q
    decide +kernel
lemma prime90624941126767081 : Nat.Prime 90624941126767081 := by
  apply certificate 90624941126767081 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 90624941126767081-1 = 2^3 * 3^2 * 5^1 * 11^1 * 29^1 * 419^2 * 673^1 * 6679^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime419 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime673 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime6679 h
    subst q
    decide +kernel
lemma prime743 : Nat.Prime 743 := by norm_num
lemma prime89 : Nat.Prime 89 := by norm_num
lemma prime90247 : Nat.Prime 90247 := by
  apply certificate 90247 5 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 90247-1 = 2^1 * 3^1 * 13^2 * 89^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime89 h
    subst q
    decide +kernel
lemma prime536428169 : Nat.Prime 536428169 := by
  apply certificate 536428169 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 536428169-1 = 2^3 * 743^1 * 90247^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime743 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime90247 h
    subst q
    decide +kernel
lemma prime83 : Nat.Prime 83 := by norm_num
lemma prime143877590248346281 : Nat.Prime 143877590248346281 := by
  apply certificate 143877590248346281 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 143877590248346281-1 = 2^3 * 3^4 * 5^1 * 79^1 * 83^1 * 101^1 * 743^1 * 90247^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime83 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime101 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime743 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime90247 h
    subst q
    decide +kernel
lemma prime95918393498897521 : Nat.Prime 95918393498897521 := by
  apply certificate 95918393498897521 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 95918393498897521-1 = 2^4 * 3^3 * 5^1 * 79^1 * 83^1 * 101^1 * 743^1 * 90247^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime83 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime101 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime743 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime90247 h
    subst q
    decide +kernel
lemma prime536428171 : Nat.Prime 536428171 := by
  apply certificate 536428171 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 536428171-1 = 2^1 * 3^4 * 5^1 * 79^1 * 83^1 * 101^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime83 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime101 h
    subst q
    decide +kernel
lemma prime181 : Nat.Prime 181 := by norm_num
lemma prime832963 : Nat.Prime 832963 := by
  apply certificate 832963 12 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 832963-1 = 2^1 * 3^1 * 13^1 * 59^1 * 181^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime59 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime181 h
    subst q
    decide +kernel
lemma prime143877591321202621 : Nat.Prime 143877591321202621 := by
  apply certificate 143877591321202621 10 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 143877591321202621-1 = 2^2 * 3^4 * 5^1 * 7^1 * 23^1 * 79^1 * 83^1 * 101^1 * 832963^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime83 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime101 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime832963 h
    subst q
    decide +kernel
lemma prime95918394214135081 : Nat.Prime 95918394214135081 := by
  apply certificate 95918394214135081 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 95918394214135081-1 = 2^3 * 3^3 * 5^1 * 7^1 * 23^1 * 79^1 * 83^1 * 101^1 * 832963^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime83 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime101 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime832963 h
    subst q
    decide +kernel
end OrbitCert
