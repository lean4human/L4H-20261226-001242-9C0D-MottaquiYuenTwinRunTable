import Screen
import Equivalence
import Positive
namespace Wheel

def Free (a : ℕ) := ∀ i, a.testBit i = true → Hit i → 30*i+29 ∈ mkValues

theorem merge {a b : ℕ} (h : Free a) (g : Free b) : Free (a ||| b) := by
  intro i e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (h i) (g i)

def span (n : ℕ) := bit n - 1
theorem span_hit (n i : ℕ) : (span n).testBit i = true ↔ i < n := by
  simp [span,bit,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

def trim (b a : ℕ) := a >>> b <<< b
def high := trim 200
lemma trimmed {b a i : ℕ} (e : (trim b a).testBit i = true) :
    b ≤ i ∧ a.testBit i = true := by
  rw [trim,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at e
  exact ⟨e.1,by simpa only [Nat.add_sub_of_le e.1] using e.2⟩
theorem layers_free (s : List Layer) (h : valid 6000 s = true) : Free (high (layers s)) := by
  intro i e t
  have z := @trimmed 200 (layers s) i e
  have l : 6000 < 30*i+29 := by have := z.1; omega
  exact (excluded l s h z.2 t).elim
theorem small_free (s : List (ℕ × ℕ)) (h : small 17880939 s = true) : Free (rejects s) :=
  fun _ e t => (reject_sound s h e t).elim

def listed := bits (mkValues.map (fun r => r/30))
lemma listed_free : Free listed := by
  intro i h _
  obtain ⟨r,g,e⟩ := List.mem_map.mp ((bits_mem _ _).mp h)
  have a : ∀ t ∈ mkValues, 30*(t/30)+29 = t := by
    simp [mkValues]
  exact (show 30*i+29 = r by rw [← e];exact a _ g).symm ▸ g

theorem conclude {a : ℕ} (ok : Free a)
    (check : (a &&& span 17880939) = span 17880939) : ∀ r : ℕ, r ≤ 536428169 → (mkTwins r ↔ r ∈ mkValues) := by
  intro r b
  refine ⟨?_,Table.positive r⟩
  intro h
  have e := (residue r h).1
  have u : 30*(r/30)+29 = r := by omega
  have v := (span_hit 17880939 (r/30)).mpr (by omega)
  have w := congrArg (fun z : ℕ => z.testBit (r/30)) check
  simp only [Nat.testBit_and,v,Bool.and_true] at w
  have t : Hit (r/30) := by unfold Hit;rw [u];exact h
  simpa only [u] using ok _ w t
end Wheel
