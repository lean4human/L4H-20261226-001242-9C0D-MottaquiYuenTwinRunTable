import Verified3
namespace OrbitCert
lemma prime8101 : Nat.Prime 8101 := by norm_num
lemma prime9539 : Nat.Prime 9539 := by norm_num
lemma prime19079 : Nat.Prime 19079 := by
  apply certificate 19079 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 19079-1 = 2^1 * 9539^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime9539 h
    subst q
    decide +kernel
lemma prime309117959 : Nat.Prime 309117959 := by
  apply certificate 309117959 13 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 309117959-1 = 2^1 * 8101^1 * 19079^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime8101 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19079 h
    subst q
    decide +kernel
lemma prime1021 : Nat.Prime 1021 := by norm_num
lemma prime47776956288162841 : Nat.Prime 47776956288162841 := by
  apply certificate 47776956288162841 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 47776956288162841-1 = 2^3 * 3^2 * 5^1 * 29^2 * 1021^1 * 8101^1 * 19079^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1021 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime8101 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19079 h
    subst q
    decide +kernel
lemma prime31851304192108561 : Nat.Prime 31851304192108561 := by
  apply certificate 31851304192108561 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 31851304192108561-1 = 2^4 * 3^1 * 5^1 * 29^2 * 1021^1 * 8101^1 * 19079^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1021 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime8101 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19079 h
    subst q
    decide +kernel
lemma prime309117961 : Nat.Prime 309117961 := by
  apply certificate 309117961 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 309117961-1 = 2^3 * 3^2 * 5^1 * 29^2 * 1021^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1021 h
    subst q
    decide +kernel
lemma prime10141 : Nat.Prime 10141 := by
  apply certificate 10141 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 10141-1 = 2^2 * 3^1 * 5^1 * 13^2 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
lemma prime127 : Nat.Prime 127 := by norm_num
lemma prime15241 : Nat.Prime 15241 := by
  apply certificate 15241 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 15241-1 = 2^3 * 3^1 * 5^1 * 127^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime127 h
    subst q
    decide +kernel
lemma prime47776956906398761 : Nat.Prime 47776956906398761 := by
  apply certificate 47776956906398761 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 47776956906398761-1 = 2^3 * 3^2 * 5^1 * 29^2 * 1021^1 * 10141^1 * 15241^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1021 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime10141 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime15241 h
    subst q
    decide +kernel
lemma prime31851304604265841 : Nat.Prime 31851304604265841 := by
  apply certificate 31851304604265841 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 31851304604265841-1 = 2^4 * 3^1 * 5^1 * 29^2 * 1021^1 * 10141^1 * 15241^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1021 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime10141 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime15241 h
    subst q
    decide +kernel
lemma prime113 : Nat.Prime 113 := by norm_num
lemma prime239 : Nat.Prime 239 := by norm_num
lemma prime449 : Nat.Prime 449 := by norm_num
lemma prime315279719 : Nat.Prime 315279719 := by
  apply certificate 315279719 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 315279719-1 = 2^1 * 13^1 * 113^1 * 239^1 * 449^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime113 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime239 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime449 h
    subst q
    decide +kernel
lemma prime293 : Nat.Prime 293 := by norm_num
lemma prime49700650606359481 : Nat.Prime 49700650606359481 := by
  apply certificate 49700650606359481 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 49700650606359481-1 = 2^3 * 3^2 * 5^1 * 7^2 * 13^1 * 61^1 * 113^1 * 239^1 * 293^1 * 449^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h|h|h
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime113 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime239 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime293 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime449 h
    subst q
    decide +kernel
lemma prime33133767070906321 : Nat.Prime 33133767070906321 := by
  apply certificate 33133767070906321 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 33133767070906321-1 = 2^4 * 3^1 * 5^1 * 7^2 * 13^1 * 61^1 * 113^1 * 239^1 * 293^1 * 449^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h|h|h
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime113 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime239 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime293 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime449 h
    subst q
    decide +kernel
lemma prime315279721 : Nat.Prime 315279721 := by
  apply certificate 315279721 29 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 315279721-1 = 2^3 * 3^2 * 5^1 * 7^2 * 61^1 * 293^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime293 h
    subst q
    decide +kernel
lemma prime7607 : Nat.Prime 7607 := by norm_num
lemma prime49700651236918921 : Nat.Prime 49700651236918921 := by
  apply certificate 49700651236918921 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 49700651236918921-1 = 2^3 * 3^2 * 5^1 * 7^2 * 17^1 * 23^1 * 53^1 * 61^1 * 293^1 * 7607^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h|h|h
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime53 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime293 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7607 h
    subst q
    decide +kernel
lemma prime33133767491279281 : Nat.Prime 33133767491279281 := by
  apply certificate 33133767491279281 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 33133767491279281-1 = 2^4 * 3^1 * 5^1 * 7^2 * 17^1 * 23^1 * 53^1 * 61^1 * 293^1 * 7607^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h|h|h|h|h|h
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime53 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime293 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7607 h
    subst q
    decide +kernel
lemma prime1297 : Nat.Prime 1297 := by norm_num
lemma prime863803 : Nat.Prime 863803 := by
  apply certificate 863803 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 863803-1 = 2^1 * 3^2 * 37^1 * 1297^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime37 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1297 h
    subst q
    decide +kernel
lemma prime324789929 : Nat.Prime 324789929 := by
  apply certificate 324789929 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 324789929-1 = 2^3 * 47^1 * 863803^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime863803 h
    subst q
    decide +kernel
lemma prime212281 : Nat.Prime 212281 := by
  apply certificate 212281 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 212281-1 = 2^3 * 3^1 * 5^1 * 29^1 * 61^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime29 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61 h
    subst q
    decide +kernel
lemma prime52744248989912521 : Nat.Prime 52744248989912521 := by
  apply certificate 52744248989912521 14 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 52744248989912521-1 = 2^3 * 3^2 * 5^1 * 17^1 * 47^1 * 863803^1 * 212281^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime863803 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime212281 h
    subst q
    decide +kernel
lemma prime35162832659941681 : Nat.Prime 35162832659941681 := by
  apply certificate 35162832659941681 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 35162832659941681-1 = 2^4 * 3^1 * 5^1 * 17^1 * 47^1 * 863803^1 * 212281^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime863803 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime212281 h
    subst q
    decide +kernel
lemma prime324789931 : Nat.Prime 324789931 := by
  apply certificate 324789931 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 324789931-1 = 2^1 * 3^2 * 5^1 * 17^1 * 212281^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime212281 h
    subst q
    decide +kernel
lemma prime81197483 : Nat.Prime 81197483 := by
  apply certificate 81197483 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 81197483-1 = 2^1 * 47^1 * 863803^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime863803 h
    subst q
    decide +kernel
lemma prime52744249639492381 : Nat.Prime 52744249639492381 := by
  apply certificate 52744249639492381 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 52744249639492381-1 = 2^2 * 3^2 * 5^1 * 17^1 * 212281^1 * 81197483^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime212281 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime81197483 h
    subst q
    decide +kernel
lemma prime35162833092994921 : Nat.Prime 35162833092994921 := by
  apply certificate 35162833092994921 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 35162833092994921-1 = 2^3 * 3^1 * 5^1 * 17^1 * 212281^1 * 81197483^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime212281 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime81197483 h
    subst q
    decide +kernel
lemma prime1033 : Nat.Prime 1033 := by norm_num
lemma prime419 : Nat.Prime 419 := by norm_num
lemma prime80449 : Nat.Prime 80449 := by
  apply certificate 80449 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 80449-1 = 2^6 * 3^1 * 419^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime419 h
    subst q
    decide +kernel
lemma prime332415269 : Nat.Prime 332415269 := by
  apply certificate 332415269 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 332415269-1 = 2^2 * 1033^1 * 80449^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1033 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime80449 h
    subst q
    decide +kernel
lemma prime467 : Nat.Prime 467 := by norm_num
lemma prime719 : Nat.Prime 719 := by norm_num
lemma prime55249955532171181 : Nat.Prime 55249955532171181 := by
  apply certificate 55249955532171181 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 55249955532171181-1 = 2^2 * 3^2 * 5^1 * 11^1 * 467^1 * 719^1 * 1033^1 * 80449^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime467 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime719 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1033 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime80449 h
    subst q
    decide +kernel
lemma prime36833303688114121 : Nat.Prime 36833303688114121 := by
  apply certificate 36833303688114121 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 36833303688114121-1 = 2^3 * 3^1 * 5^1 * 11^1 * 467^1 * 719^1 * 1033^1 * 80449^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime467 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime719 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1033 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime80449 h
    subst q
    decide +kernel
lemma prime332415271 : Nat.Prime 332415271 := by
  apply certificate 332415271 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 332415271-1 = 2^1 * 3^2 * 5^1 * 11^1 * 467^1 * 719^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime467 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime719 h
    subst q
    decide +kernel
lemma prime673 : Nat.Prime 673 := by norm_num
lemma prime47111 : Nat.Prime 47111 := by
  apply certificate 47111 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 47111-1 = 2^1 * 5^1 * 7^1 * 673^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime673 h
    subst q
    decide +kernel
lemma prime5935987 : Nat.Prime 5935987 := by
  apply certificate 5935987 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 5935987-1 = 2^1 * 3^2 * 7^1 * 47111^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47111 h
    subst q
    decide +kernel
lemma prime55249956197001721 : Nat.Prime 55249956197001721 := by
  apply certificate 55249956197001721 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 55249956197001721-1 = 2^3 * 3^2 * 5^1 * 7^1 * 11^1 * 467^1 * 719^1 * 5935987^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime467 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime719 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5935987 h
    subst q
    decide +kernel
lemma prime36833304131334481 : Nat.Prime 36833304131334481 := by
  apply certificate 36833304131334481 19 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 36833304131334481-1 = 2^4 * 3^1 * 5^1 * 7^1 * 11^1 * 467^1 * 719^1 * 5935987^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime467 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime719 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5935987 h
    subst q
    decide +kernel
lemma prime1783 : Nat.Prime 1783 := by norm_num
lemma prime171169 : Nat.Prime 171169 := by
  apply certificate 171169 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 171169-1 = 2^5 * 3^1 * 1783^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1783 h
    subst q
    decide +kernel
lemma prime383760899 : Nat.Prime 383760899 := by
  apply certificate 383760899 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 383760899-1 = 2^1 * 19^1 * 59^1 * 171169^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime59 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime171169 h
    subst q
    decide +kernel
lemma prime426401 : Nat.Prime 426401 := by
  apply certificate 426401 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 426401-1 = 2^5 * 5^2 * 13^1 * 41^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
lemma prime73636213800644101 : Nat.Prime 73636213800644101 := by
  apply certificate 73636213800644101 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 73636213800644101-1 = 2^2 * 3^2 * 5^2 * 19^1 * 59^1 * 171169^1 * 426401^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime59 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime171169 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime426401 h
    subst q
    decide +kernel
lemma prime49090809200429401 : Nat.Prime 49090809200429401 := by
  apply certificate 49090809200429401 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 49090809200429401-1 = 2^3 * 3^1 * 5^2 * 19^1 * 59^1 * 171169^1 * 426401^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime59 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime171169 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime426401 h
    subst q
    decide +kernel
lemma prime383760901 : Nat.Prime 383760901 := by
  apply certificate 383760901 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 383760901-1 = 2^2 * 3^2 * 5^2 * 426401^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime426401 h
    subst q
    decide +kernel
lemma prime103 : Nat.Prime 103 := by norm_num
lemma prime6491 : Nat.Prime 6491 := by norm_num
lemma prime73636214568165901 : Nat.Prime 73636214568165901 := by
  apply certificate 73636214568165901 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 73636214568165901-1 = 2^2 * 3^2 * 5^2 * 7^1 * 41^1 * 103^1 * 6491^1 * 426401^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime103 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime6491 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime426401 h
    subst q
    decide +kernel
lemma prime49090809712110601 : Nat.Prime 49090809712110601 := by
  apply certificate 49090809712110601 23 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 49090809712110601-1 = 2^3 * 3^1 * 5^2 * 7^1 * 41^1 * 103^1 * 6491^1 * 426401^1 by decide] at hd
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
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime103 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime6491 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime426401 h
    subst q
    decide +kernel
end OrbitCert
