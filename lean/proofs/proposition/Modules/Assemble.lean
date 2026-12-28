import Window
namespace Wheel
lemma stitch {b w v : ℕ} (l : Range b w) (r : Range (b+w) v) : Range b (w+v) := by
  intro i e g
  by_cases h : i < w
  · exact l i h g
  have eq : b+w+(i-w) = b+i := by omega
  have z := r (i-w) (by omega)
  rw [eq] at z
  exact z g

lemma finish (a : Range 0 17880939) : ∀ r : ℕ, r ≤ 536428169 → (mkTwins r ↔ r ∈ mkValues) := by
  intro r l
  refine ⟨?_,Table.positive r⟩
  intro h
  have e := (residue r h).1
  have u : 30*(0+r/30)+29 = r := by omega
  have t : Hit (0+r/30) := by unfold Hit;rw [u];exact h
  have v := a _ (by omega : r/30 < 17880939) t
  rwa [u] at v
end Wheel
