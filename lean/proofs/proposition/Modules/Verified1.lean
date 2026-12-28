import Lucas
namespace OrbitCert
lemma prime2 : Nat.Prime 2 := by norm_num
lemma prime3 : Nat.Prime 3 := by norm_num
lemma prime7 : Nat.Prime 7 := by norm_num
lemma prime47 : Nat.Prime 47 := by norm_num
lemma prime503 : Nat.Prime 503 := by norm_num
lemma prime661949 : Nat.Prime 661949 := by
  apply certificate 661949 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 661949-1 = 2^2 * 7^1 * 47^1 * 503^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime503 h
    subst q
    decide +kernel
lemma prime5 : Nat.Prime 5 := by norm_num
lemma prime1471 : Nat.Prime 1471 := by norm_num
lemma prime219088239301 : Nat.Prime 219088239301 := by
  apply certificate 219088239301 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 219088239301-1 = 2^2 * 3^2 * 5^2 * 7^1 * 47^1 * 503^1 * 1471^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime503 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1471 h
    subst q
    decide +kernel
lemma prime146058826201 : Nat.Prime 146058826201 := by
  apply certificate 146058826201 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 146058826201-1 = 2^3 * 3^1 * 5^2 * 7^1 * 47^1 * 503^1 * 1471^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime503 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1471 h
    subst q
    decide +kernel
lemma prime661951 : Nat.Prime 661951 := by
  apply certificate 661951 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 661951-1 = 2^1 * 3^2 * 5^2 * 1471^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1471 h
    subst q
    decide +kernel
lemma prime5171 : Nat.Prime 5171 := by norm_num
lemma prime10343 : Nat.Prime 10343 := by
  apply certificate 10343 5 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 10343-1 = 2^1 * 5171^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5171 h
    subst q
    decide +kernel
lemma prime219089563201 : Nat.Prime 219089563201 := by
  apply certificate 219089563201 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 219089563201-1 = 2^6 * 3^2 * 5^2 * 1471^1 * 10343^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1471 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime10343 h
    subst q
    decide +kernel
lemma prime146059708801 : Nat.Prime 146059708801 := by
  apply certificate 146059708801 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 146059708801-1 = 2^7 * 3^1 * 5^2 * 1471^1 * 10343^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1471 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime10343 h
    subst q
    decide +kernel
lemma prime41 : Nat.Prime 41 := by norm_num
lemma prime5351 : Nat.Prime 5351 := by norm_num
lemma prime6142949 : Nat.Prime 6142949 := by
  apply certificate 6142949 10 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 6142949-1 = 2^2 * 7^1 * 41^1 * 5351^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5351 h
    subst q
    decide +kernel
lemma prime11 : Nat.Prime 11 := by norm_num
lemma prime17 : Nat.Prime 17 := by norm_num
lemma prime73 : Nat.Prime 73 := by norm_num
lemma prime18867911208301 : Nat.Prime 18867911208301 := by
  apply certificate 18867911208301 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 18867911208301-1 = 2^2 * 3^2 * 5^2 * 7^1 * 11^1 * 17^1 * 41^1 * 73^1 * 5351^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5351 h
    subst q
    decide +kernel
lemma prime12578607472201 : Nat.Prime 12578607472201 := by
  apply certificate 12578607472201 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 12578607472201-1 = 2^3 * 3^1 * 5^2 * 7^1 * 11^1 * 17^1 * 41^1 * 73^1 * 5351^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5351 h
    subst q
    decide +kernel
lemma prime6142951 : Nat.Prime 6142951 := by
  apply certificate 6142951 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 6142951-1 = 2^1 * 3^2 * 5^2 * 11^1 * 17^1 * 73^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
lemma prime61 : Nat.Prime 61 := by norm_num
lemma prime1049 : Nat.Prime 1049 := by norm_num
lemma prime767869 : Nat.Prime 767869 := by
  apply certificate 767869 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 767869-1 = 2^2 * 3^1 * 61^1 * 1049^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1049 h
    subst q
    decide +kernel
lemma prime18867923494201 : Nat.Prime 18867923494201 := by
  apply certificate 18867923494201 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 18867923494201-1 = 2^3 * 3^2 * 5^2 * 11^1 * 17^1 * 73^1 * 767869^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime767869 h
    subst q
    decide +kernel
lemma prime12578615662801 : Nat.Prime 12578615662801 := by
  apply certificate 12578615662801 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 12578615662801-1 = 2^4 * 3^1 * 5^2 * 11^1 * 17^1 * 73^1 * 767869^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime767869 h
    subst q
    decide +kernel
lemma prime311 : Nat.Prime 311 := by norm_num
lemma prime37321 : Nat.Prime 37321 := by
  apply certificate 37321 23 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 37321-1 = 2^3 * 3^1 * 5^1 * 311^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime311 h
    subst q
    decide +kernel
lemma prime597137 : Nat.Prime 597137 := by
  apply certificate 597137 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 597137-1 = 2^4 * 37321^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime37321 h
    subst q
    decide +kernel
lemma prime8359919 : Nat.Prime 8359919 := by
  apply certificate 8359919 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 8359919-1 = 2^1 * 7^1 * 597137^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime597137 h
    subst q
    decide +kernel
lemma prime683 : Nat.Prime 683 := by norm_num
lemma prime34944122843281 : Nat.Prime 34944122843281 := by
  apply certificate 34944122843281 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 34944122843281-1 = 2^4 * 3^2 * 5^1 * 7^1 * 17^1 * 683^1 * 597137^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime597137 h
    subst q
    decide +kernel
lemma prime23296081895521 : Nat.Prime 23296081895521 := by
  apply certificate 23296081895521 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 23296081895521-1 = 2^5 * 3^1 * 5^1 * 7^1 * 17^1 * 683^1 * 597137^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime597137 h
    subst q
    decide +kernel
lemma prime8359921 : Nat.Prime 8359921 := by
  apply certificate 8359921 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 8359921-1 = 2^4 * 3^2 * 5^1 * 17^1 * 683^1 by decide] at hd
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
lemma prime641 : Nat.Prime 641 := by norm_num
lemma prime6521 : Nat.Prime 6521 := by norm_num
lemma prime34944139563121 : Nat.Prime 34944139563121 := by
  apply certificate 34944139563121 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 34944139563121-1 = 2^4 * 3^2 * 5^1 * 17^1 * 641^1 * 683^1 * 6521^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime641 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime6521 h
    subst q
    decide +kernel
lemma prime23296093042081 : Nat.Prime 23296093042081 := by
  apply certificate 23296093042081 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 23296093042081-1 = 2^5 * 3^1 * 5^1 * 17^1 * 641^1 * 683^1 * 6521^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime641 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime683 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime6521 h
    subst q
    decide +kernel
lemma prime23 : Nat.Prime 23 := by norm_num
lemma prime347 : Nat.Prime 347 := by norm_num
lemma prime79811 : Nat.Prime 79811 := by
  apply certificate 79811 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 79811-1 = 2^1 * 5^1 * 23^1 * 347^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime347 h
    subst q
    decide +kernel
lemma prime159623 : Nat.Prime 159623 := by
  apply certificate 159623 5 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 159623-1 = 2^1 * 79811^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79811 h
    subst q
    decide +kernel
lemma prime23304959 : Nat.Prime 23304959 := by
  apply certificate 23304959 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 23304959-1 = 2^1 * 73^1 * 159623^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime159623 h
    subst q
    decide +kernel
lemma prime271560556995841 : Nat.Prime 271560556995841 := by
  apply certificate 271560556995841 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 271560556995841-1 = 2^8 * 3^2 * 5^1 * 7^1 * 17^2 * 73^1 * 159623^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime159623 h
    subst q
    decide +kernel
lemma prime181040371330561 : Nat.Prime 181040371330561 := by
  apply certificate 181040371330561 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 181040371330561-1 = 2^9 * 3^1 * 5^1 * 7^1 * 17^2 * 73^1 * 159623^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime159623 h
    subst q
    decide +kernel
lemma prime23304961 : Nat.Prime 23304961 := by
  apply certificate 23304961 31 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 23304961-1 = 2^8 * 3^2 * 5^1 * 7^1 * 17^2 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
lemma prime11652481 : Nat.Prime 11652481 := by
  apply certificate 11652481 59 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 11652481-1 = 2^7 * 3^2 * 5^1 * 7^1 * 17^2 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
lemma prime271560603605761 : Nat.Prime 271560603605761 := by
  apply certificate 271560603605761 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 271560603605761-1 = 2^8 * 3^2 * 5^1 * 7^1 * 17^2 * 11652481^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11652481 h
    subst q
    decide +kernel
lemma prime181040402403841 : Nat.Prime 181040402403841 := by
  apply certificate 181040402403841 39 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 181040402403841-1 = 2^9 * 3^1 * 5^1 * 7^1 * 17^2 * 11652481^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11652481 h
    subst q
    decide +kernel
lemma prime19 : Nat.Prime 19 := by norm_num
lemma prime29 : Nat.Prime 29 := by norm_num
lemma prime97 : Nat.Prime 97 := by norm_num
lemma prime90017 : Nat.Prime 90017 := by
  apply certificate 90017 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 90017-1 = 2^5 * 29^1 * 97^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime97 h
    subst q
    decide +kernel
lemma prime1800341 : Nat.Prime 1800341 := by
  apply certificate 1800341 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1800341-1 = 2^2 * 5^1 * 90017^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime90017 h
    subst q
    decide +kernel
lemma prime68412959 : Nat.Prime 68412959 := by
  apply certificate 68412959 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 68412959-1 = 2^1 * 19^1 * 1800341^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1800341 h
    subst q
    decide +kernel
lemma prime617 : Nat.Prime 617 := by norm_num
lemma prime2340166479567841 : Nat.Prime 2340166479567841 := by
  apply certificate 2340166479567841 23 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 2340166479567841-1 = 2^5 * 3^2 * 5^1 * 7^1 * 11^1 * 19^1 * 617^1 * 1800341^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime617 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1800341 h
    subst q
    decide +kernel
lemma prime1560110986378561 : Nat.Prime 1560110986378561 := by
  apply certificate 1560110986378561 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1560110986378561-1 = 2^6 * 3^1 * 5^1 * 7^1 * 11^1 * 19^1 * 617^1 * 1800341^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime617 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1800341 h
    subst q
    decide +kernel
lemma prime68412961 : Nat.Prime 68412961 := by
  apply certificate 68412961 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 68412961-1 = 2^5 * 3^2 * 5^1 * 7^1 * 11^1 * 617^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime617 h
    subst q
    decide +kernel
lemma prime34206481 : Nat.Prime 34206481 := by
  apply certificate 34206481 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 34206481-1 = 2^4 * 3^2 * 5^1 * 7^1 * 11^1 * 617^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime617 h
    subst q
    decide +kernel
lemma prime2340166616393761 : Nat.Prime 2340166616393761 := by
  apply certificate 2340166616393761 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 2340166616393761-1 = 2^5 * 3^2 * 5^1 * 7^1 * 11^1 * 617^1 * 34206481^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime617 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime34206481 h
    subst q
    decide +kernel
lemma prime1560111077595841 : Nat.Prime 1560111077595841 := by
  apply certificate 1560111077595841 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1560111077595841-1 = 2^6 * 3^1 * 5^1 * 7^1 * 11^1 * 617^1 * 34206481^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime617 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime34206481 h
    subst q
    decide +kernel
end OrbitCert
