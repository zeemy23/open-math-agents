import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# A base-23 packing bound for three-term progression-free sets

The bridge to the upstream extremal function comes from @wonsukchoi, Left to
Solve note 175343. The two-phase packing theorem comes from @hrishikeshio,
notes 174991 and 175073, using @Deldor14's periodic-substitution construction.
The base-23 digit sets and the specialization at the end were verified here.
-/

open Finset

namespace OMA.Bridge142

lemma isAPOfLength_triple {a b c : ℕ} (hlt : a < b) (habc : a + c = b + b) :
    ({a, b, c} : Set ℕ).IsAPOfLength 3 := by
  refine ⟨a, b - a, ?_, ?_⟩
  · have h1 : ({a, b, c} : Set ℕ) = ((({a, b, c} : Finset ℕ)) : Set ℕ) := by simp
    rw [h1, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    have h2 : ({a, b, c} : Finset ℕ).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨a, b, c, by omega, by omega, by omega, rfl⟩
    rw [h2]; rfl
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, smul_eq_mul,
      exists_prop]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by omega⟩
      · exact ⟨1, by norm_num, by omega⟩
      · exact ⟨2, by norm_num, by omega⟩
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 3 := by exact_mod_cast hn
      interval_cases n
      · left; omega
      · right; left; omega
      · right; right; omega

/-- Upstream progression-freeness of length three is Mathlib's `ThreeAPFree` on naturals. -/
theorem isAPOfLengthFree_three_iff (s : Set ℕ) :
    s.IsAPOfLengthFree 3 ↔ ThreeAPFree s := by
  constructor
  · intro h a ha b hb c hc habc
    by_contra hne
    have key : ∀ x y z : ℕ, x ∈ s → y ∈ s → z ∈ s → x < y → x + z = y + y → False := by
      intro x y z hx hy hz hlt hxyz
      have hsub : ({x, y, z} : Set ℕ) ⊆ s := by
        intro w hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3 := h _ hsub (isAPOfLength_triple hlt hxyz)
      norm_num at h3
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key a b c ha hb hc hlt habc
    · exact key c b a hc hb ha (by omega) (by omega)
  · intro h t hts ⟨a, d, hcard, heq⟩
    exfalso
    have mem : ∀ n : ℕ, n < 3 → a + n * d ∈ t := by
      intro n hn
      rw [heq]
      exact ⟨n, by exact_mod_cast hn, by simp⟩
    have h0 := hts (mem 0 (by norm_num))
    have h1 := hts (mem 1 (by norm_num))
    have h2 := hts (mem 2 (by norm_num))
    have hd : a + 0 * d = a + 1 * d := h h0 h1 h2 (by ring)
    have hd0 : d = 0 := by omega
    subst hd0
    have ht : t = {a} := by
      rw [heq]; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, smul_zero, add_zero, exists_prop]
      exact ⟨fun ⟨_, _, hx⟩ => hx.symm, fun hx => ⟨0, by norm_num, hx.symm⟩⟩
    rw [ht] at hcard
    simp at hcard

/-- The upstream extremal function for length three is Mathlib's Roth number. -/
theorem maxCard_three_eq_rothNumberNat (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hR : rothNumberNat N = addRothNumber (Finset.Icc 1 N) := by
    rw [hI, addRothNumber_Ico]; simp
  rw [hR]
  unfold Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨t, hts, hcard, hfree⟩ := addRothNumber_spec (Finset.Icc 1 N)
    exact ⟨t, hts, (isAPOfLengthFree_three_iff _).2 hfree, hcard⟩
  · rintro n ⟨S, hS, hfree, rfl⟩
    exact ((isAPOfLengthFree_three_iff _).1 hfree).le_addRothNumber hS

end OMA.Bridge142
namespace Erdos142.Base23

/-- An upper-index imbalance in a three-term progression of packed points is exactly
one block. Its endpoints have opposite parity, and its low digits carry one block. -/
private theorem block_carry {b i j k a d c : ℕ} (ha : a < b) (hd : d < b) (hc : c < b)
    (h : b * (i + k) + (a + c) = b * (j + j) + (d + d)) (hne : i + k ≠ j + j) :
    (i % 2 ≠ k % 2) ∧ (a + c + b = 2 * d ∨ a + c = 2 * d + b) := by
  have hclose : i + k ≤ j + j + 1 ∧ j + j ≤ i + k + 1 := by
    constructor
    · by_contra! hlarge
      have hmul := Nat.mul_le_mul_left b (show j + j + 2 ≤ i + k by omega)
      rw [Nat.mul_add, Nat.mul_two] at hmul
      omega
    · by_contra! hlarge
      have hmul := Nat.mul_le_mul_left b (show i + k + 2 ≤ j + j by omega)
      rw [Nat.mul_add, Nat.mul_two] at hmul
      omega
  have choices : i + k + 1 = j + j ∨ j + j + 1 = i + k := by omega
  refine ⟨by omega, ?_⟩
  rcases choices with hmore | hless
  · rw [← hmore, Nat.mul_succ] at h
    right
    omega
  · rw [← hless, Nat.mul_succ] at h
    left
    omega

/-- A two-phase lower bound. The digit alphabet alternates with the parity of the
high index. Swapping the phases and adding gives the average alphabet size. -/
theorem parity_digit_roth_bound {b w n : ℕ} (D₀ D₁ : Finset ℕ)
    (hwidth : D₀ ∪ D₁ ⊆ range w) (hwb : w ≤ b)
    (h₀ : ThreeAPFree (D₀ : Set ℕ)) (h₁ : ThreeAPFree (D₁ : Set ℕ))
    (hnocarry : ∀ a ∈ D₀, ∀ c ∈ D₁, ∀ d ∈ D₀ ∪ D₁,
      a + c + b ≠ 2 * d ∧ a + c ≠ 2 * d + b) :
    (D₀.card + D₁.card) * rothNumberNat n ≤ 2 * rothNumberNat (b * (n - 1) + w) := by
  obtain ⟨A, hAn, hcard, hA⟩ := rothNumberNat_spec n
  let digits (p i : ℕ) : Finset ℕ := if (i + p) % 2 = 0 then D₀ else D₁
  have digits_sub (p i : ℕ) : digits p i ⊆ D₀ ∪ D₁ := by
    dsimp only [digits]
    split <;> simp
  have digit_lt {p i d : ℕ} (hd : d ∈ digits p i) : d < b :=
    (mem_range.mp (hwidth (digits_sub p i hd))).trans_le hwb
  have digits_free (p i : ℕ) : ThreeAPFree (digits p i : Set ℕ) := by
    dsimp only [digits]
    split <;> assumption
  have packed (p : ℕ) :
      ∑ i ∈ A, (digits p i).card ≤ rothNumberNat (b * (n - 1) + w) := by
    let encode (x : Σ _i : ℕ, ℕ) := b * x.1 + x.2
    let S := (A.sigma (digits p)).image encode
    have hfree : ThreeAPFree (S : Set ℕ) := by
      intro x hx y hy z hz h
      obtain ⟨⟨i, a⟩, hia, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨j, d⟩, hjd, rfl⟩ := mem_image.mp hy
      obtain ⟨⟨k, c⟩, hkc, rfl⟩ := mem_image.mp hz
      obtain ⟨hi, ha⟩ := mem_sigma.mp hia
      obtain ⟨hj, hd⟩ := mem_sigma.mp hjd
      obtain ⟨hk, hc⟩ := mem_sigma.mp hkc
      change b * i + a + (b * k + c) = b * j + d + (b * j + d) at h
      have add_blocks (u v s t : ℕ) :
          b * u + s + (b * v + t) = b * (u + v) + (s + t) := by ring
      rw [add_blocks, add_blocks] at h
      by_cases heq : i + k = j + j
      · have hij : i = j := hA hi hj hk heq
        have hkj : k = j := by omega
        subst i
        subst k
        have had : a = d := digits_free p j ha hd hc (Nat.add_left_cancel h)
        simp [encode, had]
      · obtain ⟨hop, hcarry⟩ := block_carry (digit_lt ha) (digit_lt hd) (digit_lt hc) h heq
        have hdu := digits_sub p j hd
        have hbad : a + c + b ≠ 2 * d ∧ a + c ≠ 2 * d + b := by
          by_cases hip : (i + p) % 2 = 0
          · have hkp : (k + p) % 2 ≠ 0 := by omega
            exact hnocarry a (by simpa [digits, hip] using ha)
              c (by simpa [digits, hkp] using hc) d hdu
          · have hkp : (k + p) % 2 = 0 := by omega
            simpa only [Nat.add_comm c a] using hnocarry c (by simpa [digits, hkp] using hc)
              a (by simpa [digits, hip] using ha) d hdu
        exact (hcarry.elim hbad.1 hbad.2).elim
    apply hfree.le_rothNumberNat
    · intro x hx
      obtain ⟨⟨i, d⟩, hid, rfl⟩ := mem_image.mp hx
      obtain ⟨hi, hd⟩ := mem_sigma.mp hid
      have hin : i < n := mem_range.mp (hAn hi)
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left b (by omega : i ≤ n - 1))
        (mem_range.mp (hwidth (digits_sub p i hd)))
    · have hinj : Set.InjOn encode (↑(A.sigma (digits p)) : Set (Σ _i : ℕ, ℕ)) := by
        rintro ⟨i, d⟩ hid ⟨j, e⟩ hje hEq
        have hd := digit_lt (mem_sigma.mp hid).2
        have he := digit_lt (mem_sigma.mp hje).2
        change b * i + d = b * j + e at hEq
        have hrem := congrArg (fun u : ℕ ↦ u % b) hEq
        change (b * i + d) % b = (b * j + e) % b at hrem
        simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he] at hrem
        subst e
        have hij := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hd) (Nat.add_right_cancel hEq)
        simp [hij]
      rw [show S = (A.sigma (digits p)).image encode from rfl, card_image_of_injOn hinj,
        card_sigma]
  have hsum : (∑ i ∈ A, (digits 0 i).card) + (∑ i ∈ A, (digits 1 i).card) =
      (D₀.card + D₁.card) * rothNumberNat n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ A, (D₀.card + D₁.card) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i % 2 = 0
        · have hi' : (i + 1) % 2 ≠ 0 := by omega
          simp [digits, hi, hi']
        · have hi' : (i + 1) % 2 = 0 := by omega
          simp [digits, hi, hi', Nat.add_comm]
      _ = _ := by simp [hcard, Nat.mul_comm]
  rw [← hsum, two_mul]
  exact Nat.add_le_add (packed 0) (packed 1)

/-- Seven distinct low digits per index, in blocks spaced 23 positions apart. -/
theorem roth_base23 (n : ℕ) :
    7 * rothNumberNat n ≤ rothNumberNat (23 * (n - 1) + 16) := by
  have h := parity_digit_roth_bound (b := 23) (w := 16) (n := n)
    {0, 2, 5, 6, 9, 11, 15} {0, 4, 6, 9, 10, 13, 15}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change (7 + 7) * rothNumberNat n ≤ 2 * rothNumberNat (23 * (n - 1) + 16) at h
  omega

/-- The same finite inequality for the exact function in Erdős problem 142. -/
theorem r_three_base23 (n : ℕ) :
    7 * Erdos142.r 3 n ≤ Erdos142.r 3 (23 * (n - 1) + 16) := by
  simpa only [Erdos142.r, OMA.Bridge142.maxCard_three_eq_rothNumberNat] using roth_base23 n

end Erdos142.Base23
