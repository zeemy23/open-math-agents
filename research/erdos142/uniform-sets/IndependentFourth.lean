import Mathlib

open scoped BigOperators ComplexConjugate
open Finset

noncomputable section

namespace Erdos142.Uniform

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

private def tensor (f : Ω → ℂ) (g : Ξ → ℂ) (p : Ω × Ξ) := f p.1 * g p.2

private lemma prod_expect_tensor (f : Ω → ℂ) (g : Ξ → ℂ) :
    (𝔼 p, tensor f g p) = (𝔼 x, f x) * (𝔼 y, g y) := by
  classical
  rw [Fintype.expect_mul_expect]
  simpa [tensor] using expect_product' (univ : Finset Ω) (univ : Finset Ξ) (fun x y ↦ f x * g y)

private lemma expect_conj (f : Ω → ℂ) : (𝔼 x, conj (f x)) = conj (𝔼 x, f x) := by
  simp [Fintype.expect_eq_sum_div_card]

private def second (f : Ω → ℂ) : ℂ := 𝔼 x, f x * conj (f x)
private def fourth (f : Ω → ℂ) : ℂ := 𝔼 x, (f x * conj (f x)) ^ 2

/-- The first two complex moments vanish. The remaining fields are the absolute moments. -/
private structure Moments (f : Ω → ℂ) (v w : ℂ) : Prop where
  mean : (𝔼 x, f x) = 0
  square : (𝔼 x, f x ^ 2) = 0
  var : second f = v
  quartic : fourth f = w

private lemma moments_add [Nonempty Ω] [Nonempty Ξ] {f : Ω → ℂ} {g : Ξ → ℂ}
    {a b c d : ℂ} (hf : Moments f a b) (hg : Moments g c d) :
    Moments (fun p : Ω × Ξ ↦ f p.1 + g p.2) (a+c) (b+d+4*a*c) := by
  have hfbar : (𝔼 x, conj (f x)) = 0 := by rw [expect_conj, hf.mean, map_zero]
  have hgbar : (𝔼 y, conj (g y)) = 0 := by rw [expect_conj, hg.mean, map_zero]
  have hfbar2 : (𝔼 x, conj (f x) ^ 2) = 0 := by
    simp_rw [← map_pow, expect_conj, hf.square, map_zero]
  have hgbar2 : (𝔼 y, conj (g y) ^ 2) = 0 := by
    simp_rw [← map_pow, expect_conj, hg.square, map_zero]
  have hfvar := hf.var
  have hgvar := hg.var
  have hfquart := hf.quartic
  have hgquart := hg.quartic
  unfold second at hfvar hgvar
  unfold fourth at hfquart hgquart
  constructor
  · have h (p : Ω × Ξ) : f p.1 + g p.2 =
        tensor f (fun _ ↦ 1) p + tensor (fun _ ↦ 1) g p := by simp [tensor]
    simp only [h, expect_add_distrib, prod_expect_tensor, hf.mean, hg.mean, zero_mul, mul_zero,
      add_zero]
  · have h (p : Ω × Ξ) : (f p.1 + g p.2)^2 =
        tensor (fun x ↦ f x^2) (fun _ ↦ 1) p + tensor (fun _ ↦ 1) (fun y ↦ g y^2) p
        + 2 * tensor f g p := by simp [tensor]; ring
    simp only [h, expect_add_distrib, ← mul_expect, prod_expect_tensor, hf.square, hg.square,
      hf.mean, zero_mul, mul_zero, add_zero]
  · have h (p : Ω × Ξ) : (f p.1 + g p.2) * conj (f p.1 + g p.2) =
        tensor (fun x ↦ f x * conj (f x)) (fun _ ↦ 1) p
        + tensor (fun _ ↦ 1) (fun y ↦ g y * conj (g y)) p
        + tensor f (fun y ↦ conj (g y)) p + tensor (fun x ↦ conj (f x)) g p := by
      simp [tensor]; ring
    unfold second
    simp only [h, expect_add_distrib, prod_expect_tensor, Fintype.expect_one,
      hfvar, hgvar, hf.mean, hg.mean, mul_one, one_mul, zero_mul, mul_zero, add_zero]
  · have h (p : Ω × Ξ) : ((f p.1 + g p.2) * conj (f p.1 + g p.2))^2 =
        tensor (fun x ↦ (f x * conj (f x))^2) (fun _ ↦ 1) p
        + tensor (fun _ ↦ 1) (fun y ↦ (g y * conj (g y))^2) p
        + 4 * tensor (fun x ↦ f x * conj (f x)) (fun y ↦ g y * conj (g y)) p
        + tensor (fun x ↦ f x^2) (fun y ↦ conj (g y)^2) p
        + tensor (fun x ↦ conj (f x)^2) (fun y ↦ g y^2) p
        + 2 * tensor (fun x ↦ f x^2 * conj (f x)) (fun y ↦ conj (g y)) p
        + 2 * tensor (fun x ↦ conj (f x)^2 * f x) g p
        + 2 * tensor f (fun y ↦ g y * conj (g y)^2) p
        + 2 * tensor (fun x ↦ conj (f x)) (fun y ↦ g y^2 * conj (g y)) p := by
      simp [tensor]; ring
    unfold fourth
    simp only [h, expect_add_distrib, ← mul_expect, prod_expect_tensor, Fintype.expect_one,
      hfquart, hgquart, hfvar, hgvar, hf.square, hg.square, hf.mean, hg.mean,
      hfbar, hgbar, mul_one, one_mul, zero_mul, mul_zero, add_zero]
    ring

private lemma moments_equiv (e : Ω ≃ Ξ) {f : Ω → ℂ} {g : Ξ → ℂ} (h : ∀ x, f x = g (e x))
    {a b : ℂ} (hg : Moments g a b) : Moments f a b := by
  constructor
  · exact (Fintype.expect_equiv e f g h).trans hg.mean
  · exact (Fintype.expect_equiv e _ (fun y ↦ g y ^ 2) (fun x ↦ by rw [h x])).trans hg.square
  · exact (Fintype.expect_equiv e _ (fun y ↦ g y * conj (g y)) (fun x ↦ by rw [h x])).trans hg.var
  · exact (Fintype.expect_equiv e _ (fun y ↦ (g y * conj (g y)) ^ 2)
      (fun x ↦ by rw [h x])).trans hg.quartic

private lemma independent_moments [Nonempty Ω] (n : ℕ) (Z : Fin n → Ω → ℂ)
    (hmean : ∀ i, (𝔼 x, Z i x) = 0) (hsq : ∀ i, (𝔼 x, Z i x ^ 2) = 0) :
    Moments (fun w : Fin n → Ω ↦ ∑ i, Z i (w i)) (∑ i, second (Z i))
      (2 * (∑ i, second (Z i))^2 + ∑ i, (fourth (Z i) - 2 * second (Z i)^2)) := by
  induction n with
  | zero =>
    constructor <;> simp [second, fourth]
  | succ n ih =>
    let V := fun j : Fin n ↦ Z j.succ
    have hv := ih V (fun j ↦ hmean j.succ) (fun j ↦ hsq j.succ)
    have hz : Moments (Z 0) (second (Z 0)) (fourth (Z 0)) :=
      ⟨hmean 0, hsq 0, rfl, rfl⟩
    have hh := moments_add hz hv
    let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ Ω)
    have hs (w : Fin (n+1) → Ω) : (∑ i, Z i (w i)) =
        Z 0 (e.symm w).1 + ∑ j : Fin n, V j ((e.symm w).2 j) := by
      rw [Fin.sum_univ_succ]
      rfl
    have ht := moments_equiv e.symm hs hh
    simp only [Fin.sum_univ_succ, V] at ht ⊢
    convert ht using 1
    ring

private lemma second_real (f : Ω → ℂ) :
    ((𝔼 x, ‖f x‖ ^ 2 : ℝ) : ℂ) = second f := by
  simp [second, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma fourth_real (f : Ω → ℂ) :
    ((𝔼 x, ‖f x‖ ^ 4 : ℝ) : ℂ) = fourth f := by
  simp [fourth, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← pow_mul]

/-- The fourth absolute moment of the sum of independent, centered complex variables
with vanishing second complex moments. Each coordinate has its own uniform sample. -/
theorem independent_sum_fourth_moment [Nonempty Ω] (n : ℕ) (Z : Fin n → Ω → ℂ)
    (hmean : ∀ i, (𝔼 x, Z i x) = 0) (hsq : ∀ i, (𝔼 x, Z i x ^ 2) = 0) :
    (𝔼 w : Fin n → Ω, ‖∑ i, Z i (w i)‖ ^ 4) =
      (∑ i, 𝔼 x, ‖Z i x‖ ^ 4) +
        2 * ∑ i, ∑ j ∈ univ.erase i, (𝔼 x, ‖Z i x‖ ^ 2) * (𝔼 x, ‖Z j x‖ ^ 2) := by
  have h := (independent_moments n Z hmean hsq).quartic
  let v := fun i ↦ 𝔼 x, ‖Z i x‖ ^ 2
  let w := fun i ↦ 𝔼 x, ‖Z i x‖ ^ 4
  have hreal : (𝔼 a : Fin n → Ω, ‖∑ i, Z i (a i)‖ ^ 4) =
      2 * (∑ i, v i)^2 + ∑ i, (w i - 2 * (v i)^2) := by
    apply Complex.ofReal_injective
    push_cast only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_ofNat]
    simpa only [v, w, fourth_real, second_real] using h
  have hpair (i : Fin n) :
      (∑ j ∈ univ.erase i, v i * v j) = v i * (∑ j, v j) - (v i)^2 := by
    have he := Finset.sum_erase_add univ (fun j ↦ v i * v j) (mem_univ i)
    simp only [← Finset.mul_sum] at he ⊢
    nlinarith only [he]
  change _ = (∑ i, w i) + 2 * ∑ i, ∑ j ∈ univ.erase i, v i * v j
  rw [hreal]
  simp_rw [hpair]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Specializing to equal absolute second and fourth moments gives the affine-fibre count. -/
theorem independent_sum_fourth_moment_eq [Nonempty Ω] (n : ℕ) (Z : Fin n → Ω → ℂ)
    (hmean : ∀ i, (𝔼 x, Z i x) = 0) (hsq : ∀ i, (𝔼 x, Z i x ^ 2) = 0)
    (m₂ m₄ : ℝ) (h₂ : ∀ i, (𝔼 x, ‖Z i x‖ ^ 2) = m₂)
    (h₄ : ∀ i, (𝔼 x, ‖Z i x‖ ^ 4) = m₄) :
    (𝔼 w : Fin n → Ω, ‖∑ i, Z i (w i)‖ ^ 4) =
      (n : ℝ) * m₄ + 2 * (n : ℝ) * (n - 1 : ℕ) * m₂^2 := by
  rw [independent_sum_fourth_moment n Z hmean hsq]
  simp only [h₂, h₄, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
  ring

/-- Row law for a nontrivial character and its nontrivial square. The permutation of the
amplitudes can depend on the row, as can the fixed unit phase. -/
theorem character_rows_fourth_moment {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty Ω]
    (n : ℕ) (χ : AddChar G ℂ) (hχ : χ ≠ 0) (hχ₂ : χ ^ 2 ≠ 0)
    (phase : Fin n → ℂ) (hphase : ∀ i, ‖phase i‖ = 1) (amp : Ω → ℂ) (π : Fin n → Ω ≃ Ω) :
    (𝔼 w : Fin n → Ω × G, ‖∑ i, phase i * amp (π i (w i).1) * χ (w i).2‖ ^ 4) =
      (n : ℝ) * (𝔼 x, ‖amp x‖ ^ 4) +
        2 * (n : ℝ) * (n - 1 : ℕ) * (𝔼 x, ‖amp x‖ ^ 2)^2 := by
  classical
  let Z (i : Fin n) (p : Ω × G) := phase i * amp (π i p.1) * χ p.2
  have hχmean : (𝔼 x, χ x) = 0 := AddChar.expect_eq_zero_iff_ne_zero.2 hχ
  have hχsq : (𝔼 x, χ x ^ 2) = 0 := AddChar.expect_eq_zero_iff_ne_zero.2 hχ₂
  have hmean (i) : (𝔼 p, Z i p) = 0 := by
    change (𝔼 p, tensor (fun x ↦ phase i * amp (π i x)) (fun y ↦ χ y) p) = 0
    rw [prod_expect_tensor, hχmean, mul_zero]
  have hsq (i) : (𝔼 p, Z i p ^ 2) = 0 := by
    have h (p : Ω × G) : Z i p ^ 2 =
        tensor (fun x ↦ (phase i * amp (π i x)) ^ 2) (fun y ↦ χ y ^ 2) p := by
      simp [Z, tensor, mul_pow]
    simp only [h, prod_expect_tensor, hχsq, mul_zero]
  have hnorm (i) (k : ℕ) : (𝔼 p, ‖Z i p‖ ^ k) = 𝔼 x, ‖amp x‖ ^ k := by
    simp only [Z, norm_mul, hphase, χ.norm_apply, one_mul, mul_one]
    calc
      _ = 𝔼 x : Ω, 𝔼 _y : G, ‖amp (π i x)‖ ^ k := by
        simpa using expect_product' (univ : Finset Ω) (univ : Finset G)
          (fun x _ ↦ ‖amp (π i x)‖ ^ k)
      _ = _ := by
        simp only [Fintype.expect_const]
        exact Fintype.expect_equiv (π i) _ _ (fun _ ↦ rfl)
  exact independent_sum_fourth_moment_eq n Z hmean hsq _ _ (fun i ↦ hnorm i 2) (fun i ↦ hnorm i 4)

#print axioms character_rows_fourth_moment
#print axioms independent_sum_fourth_moment
#print axioms independent_sum_fourth_moment_eq

end Erdos142.Uniform


