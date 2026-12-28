import Mathlib
namespace Wheel

def bit (i : ℕ) : ℕ := 1 <<< i
def bits : List ℕ → ℕ
  | [] => 0
  | i :: l => bit i ||| bits l

def tiled (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => a
  | k+1, p =>
    let b := tiled a k p
    b ||| (b <<< (p <<< k))

lemma bit_mem (i j : ℕ) : (bit i).testBit j = true ↔ i = j := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]

lemma bits_mem (l : List ℕ) (j : ℕ) :
    (bits l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons i l ih => rw [bits,Nat.testBit_or,Bool.or_eq_true,bit_mem,ih,List.mem_cons,eq_comm (a:=i) (b:=j)]

lemma tiled_mem (a k p j : ℕ) (h : (tiled a k p).testBit j = true) :
    ∃ i, a.testBit i = true ∧ j % p = i % p := by
  induction k generalizing j with
  | zero => exact ⟨j,h,rfl⟩
  | succ k ih =>
    rw [tiled] at h
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨l,h⟩
    · exact ih _ h
    obtain ⟨i,b,c⟩ := ih _ h
    refine ⟨i,b,?_⟩
    rw [← c]
    have e : j = (j - (p <<< k)) + p * 2^k := by rw [← Nat.shiftLeft_eq]; omega
    conv => lhs; rw [e]
    simp [Nat.add_mod]

def stripe (p : ℕ) (l : List ℕ) := tiled (bits l) 22 p

lemma stripe_mem (p j : ℕ) (l : List ℕ) (h : (stripe p l).testBit j = true) :
    ∃ i ∈ l, j % p = i % p := by
  obtain ⟨i,b,c⟩ := tiled_mem _ _ _ _ h
  exact ⟨i,(bits_mem l i).mp b,c⟩
end Wheel
