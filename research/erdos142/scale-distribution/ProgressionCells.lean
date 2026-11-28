import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# Distribution of a progression-free set among arithmetic progressions

At a scale where L times the smaller Roth number nearly equals the size
of the set, every union of a few disjoint arithmetic progressions has
nearly its ambient proportion of the points. The declarations count the
pieces with multiplicity, so they also apply before checking disjointness.
-/

namespace Erdos142.ProgressionCells
open Finset

/-- Indices occupied by the set along one arithmetic progression. -/
def occupied (A : Finset ℕ) (a d len : ℕ) : Finset ℕ :=
  (range len).filter fun i => a + d * i ∈ A

theorem occupied_le (A : Finset ℕ) (hf : ThreeAPFree (A : Set ℕ))
    (a d len : ℕ) (hd : 0 < d) : (occupied A a d len).card ≤ rothNumberNat len := by
  have hfree : ThreeAPFree (occupied A a d len : Set ℕ) := by
    intro x hx y hy z hz hxyz
    have h (i : ℕ) (hi : i ∈ occupied A a d len) : a + d * i ∈ A := (mem_filter.mp hi).2
    have he : a + d*x + (a + d*z) = a + d*y + (a + d*y) := by
      calc _ = a+a + d*(x+z) := by ring
           _ = a+a + d*(y+y) := by rw [hxyz]
           _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (hf (h x hx) (h y hy) (h z hz) he))
  exact ThreeAPFree.le_rothNumberNat _ hfree (fun _ hi => mem_range.mp (mem_filter.mp hi).1) rfl

theorem roth_mul_le (j m : ℕ) : rothNumberNat (j*m) ≤ j * rothNumberNat m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)

theorem occupied_block_bound (A : Finset ℕ) (hf : ThreeAPFree (A : Set ℕ))
    (a d len m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    m * (occupied A a d len).card ≤ (len + m) * rothNumberNat m := by
  have hlen : len ≤ (len/m+1)*m := by
    have h1 := Nat.mod_lt len hm
    have h2 := Nat.mod_add_div len m
    rw [Nat.succ_mul, Nat.mul_comm (len/m)]
    omega
  have hcard := (occupied_le A hf a d len hd).trans
    ((rothNumberNat.monotone hlen).trans (roth_mul_le (len/m+1) m))
  calc
    _ ≤ m * ((len/m+1) * rothNumberNat m) := Nat.mul_le_mul_left m hcard
    _ = ((len/m)*m + m) * rothNumberNat m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self len m) _)

/-- One inequality for an arbitrary subcollection, which can be chosen after the set is given. -/
theorem cells_bound {ι : Type*} (T : Finset ι) (a d len : ι → ℕ) (m : ℕ) (hm : 0 < m)
    (A : Finset ℕ) (hf : ThreeAPFree (A : Set ℕ)) (hd : ∀ i ∈ T, 0 < d i) :
    m * (∑ i ∈ T, (occupied A (a i) (d i) (len i)).card) ≤
      ((∑ i ∈ T, len i) + T.card*m) * rothNumberNat m := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ T, (len i + m)*rothNumberNat m := Finset.sum_le_sum fun i hi =>
      occupied_block_bound A hf _ _ _ _ (hd i hi) hm
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_add_distrib]; simp

/-- If L R(m) ≤ (1+ε)|A|, each subcollection obeys a normalized mass bound.
The length sum is its ambient size when the progressions are disjoint. -/
theorem cells_proportion {ι : Type*} (T : Finset ι) (a d len : ι → ℕ)
    {m N L : ℕ} (hm : 0 < m) (hN : 0 < N) (hL : 0 < L) (hcover : N ≤ L*m)
    (A : Finset ℕ) (hf : ThreeAPFree (A : Set ℕ)) (hA : 0 < A.card)
    (hd : ∀ i ∈ T, 0 < d i) {ε : ℝ} (he : 0 ≤ ε)
    (hgood : (L : ℝ) * rothNumberNat m ≤ (1+ε)*A.card) :
    ((∑ i ∈ T, (occupied A (a i) (d i) (len i)).card : ℕ) : ℝ) / A.card ≤
      (1+ε) * (((∑ i ∈ T, len i : ℕ) : ℝ) / N + T.card / (L : ℝ)) := by
  let x : ℝ := ((∑ i ∈ T, (occupied A (a i) (d i) (len i)).card : ℕ) : ℝ)
  let s : ℝ := ((∑ i ∈ T, len i : ℕ) : ℝ)
  have base : m * x ≤ (s + T.card*(m : ℝ)) * rothNumberNat m := by
    dsimp [x,s]; exact_mod_cast cells_bound T a d len m hm A hf hd
  change x / A.card ≤ (1+ε)*(s/N+T.card/(L:ℝ))
  have sm : 0 ≤ s := by dsimp [s]; positivity
  have hbound : x / A.card ≤ (1+ε) * (s / ((L:ℝ)*m) + T.card/(L:ℝ)) := by
    have step := calc
      (L : ℝ)*(m*x) ≤ L*((s+T.card*m)*rothNumberNat m) :=
        mul_le_mul_of_nonneg_left base (by positivity)
      _ = (s+T.card*m)*(L*rothNumberNat m) := by ring
      _ ≤ (s+T.card*m)*((1+ε)*A.card) := mul_le_mul_of_nonneg_left hgood (by positivity)
    have mpos : (0:ℝ) < m := by exact_mod_cast hm
    have Lpos : (0:ℝ) < L := by exact_mod_cast hL
    have Apos : (0:ℝ) < A.card := by exact_mod_cast hA
    field_simp
    nlinarith only [step]
  apply hbound.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply add_le_add_left
  apply div_le_div_of_nonneg_left sm (by exact_mod_cast hN)
  exact_mod_cast hcover

end Erdos142.ProgressionCells

#print axioms Erdos142.ProgressionCells.occupied_block_bound
#print axioms Erdos142.ProgressionCells.cells_proportion
