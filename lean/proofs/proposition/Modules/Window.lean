import Combine
namespace Wheel
def seg (b k : ℕ) : List Layer → ℕ
  | [] => 0
  | (p,l)::t =>
    let r := bits (l.map (fun i => (i+p-b%p)%p))
    tiled r (k-p.log2) p ||| seg b k t

theorem seg_ok {b k i : ℕ} (s : List Layer) (h : valid 6000 s = true)
    (m : (seg b k s).testBit i = true) (lo : 200 ≤ b+i) : ¬Hit (b+i) := by
  induction s with
  | nil => simp [seg] at m
  | cons z t ih =>
    obtain ⟨p,l⟩ := z
    rw [seg,Nat.testBit_or,Bool.or_eq_true] at m
    change ((decide (1 < p ∧ p ≤ 6000) && l.all (bad p)) && valid 6000 t) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases m with m|m
    · obtain ⟨j,a,d⟩ := tiled_mem _ _ _ _ m
      obtain ⟨u,c,rfl⟩ := List.mem_map.mp ((bits_mem _ _).mp a)
      have v := List.all_eq_true.mp h.1.2 u c
      have eq : (b+i)%p = u%p := by
        have z : b%p < p := Nat.mod_lt _ (by have := h.1.1.1; omega)
        rw [Nat.add_mod,d,Nat.mod_mod,Nat.add_mod_mod,
          Nat.add_sub_of_le (show b%p ≤ u+p by omega),Nat.add_mod_right]
      exact impossible h.1.1.1 (by have := h.1.1.2; omega) ((bad_period eq).trans v)
    · exact ih h.2 m

def Safe (b a : ℕ) := ∀ i, a.testBit i = true → Hit (b+i) → 30*(b+i)+29 ∈ mkValues

lemma safe_seg {b k : ℕ} (s : List Layer) (h : valid 6000 s = true) :
    Safe b (trim (200-b) (seg b k s)) := by
  intro i e t
  have v := trimmed e
  exact (seg_ok s h v.2 (by have := v.1;omega) t).elim

lemma safe_merge {b a c : ℕ} (u : Safe b a) (v : Safe b c) : Safe b (a ||| c) := by
  intro i e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (u i) (v i)

def localBits (b : ℕ) (l : List (ℕ × ℕ)) := bits (l.map fun z => z.1-b)
lemma safe_small {b : ℕ} (l : List (ℕ × ℕ)) (a : small 17880939 l = true)
    (g : (l.all fun z => decide (b ≤ z.1)) = true) : Safe b (localBits b l) := by
  intro i m h
  obtain ⟨⟨j,p⟩,v,rfl⟩ := List.mem_map.mp ((bits_mem _ _).mp m)
  have e : b ≤ j := of_decide_eq_true (List.all_eq_true.mp g _ v)
  have u : (rejects l).testBit j = true :=
    (bits_mem _ _).mpr (List.mem_map.mpr ⟨(j,p),v,rfl⟩)
  exact (reject_sound l a u (by simpa [Nat.add_sub_of_le e] using h)).elim

lemma shift_list (b : ℕ) : Safe b (listed >>> b) := by
  intro i e
  rw [Nat.testBit_shiftRight] at e
  exact listed_free _ e

def Range (b w : ℕ) := ∀ i < w, Hit (b+i) → 30*(b+i)+29 ∈ mkValues
lemma check_range {b w a : ℕ} (ok : Safe b a) (check : a &&& span w = span w) : Range b w := by
  intro i hi
  have v := (span_hit w i).mpr hi
  have e := congrArg (fun z : ℕ => z.testBit i) check
  simp only [Nat.testBit_and,v,Bool.and_true] at e
  exact ok i e
end Wheel
