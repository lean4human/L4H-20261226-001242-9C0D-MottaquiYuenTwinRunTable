import Residues
namespace Wheel
def gap68x0 : List (ℕ × ℕ) := [(17826411, 9880307), (17829956, 9007), (17835837, 22196971), (17835871, 122022353), (17836211, 16229), (17837665, 10537753), (17838261, 36809), (17838853, 405269), (17840558, 18517), (17841075, 6169781), (17842129, 9677), (17847610, 18701), (17856584, 8513), (17860380, 3), (17860666, 21381433), (17864987, 1397717), (17866311, 11279), (17867518, 541309)]
lemma gap68x0ok : Safe 17825792 (localBits 17825792 gap68x0) := safe_small gap68x0 (by decide +kernel) (by decide +kernel)
theorem range68 : Range 17825792 55147 := check_range (safe_merge gap68x0ok (safe_merge (okAt 17825792) (shift_list 17825792))) (by decide +kernel)
end Wheel
