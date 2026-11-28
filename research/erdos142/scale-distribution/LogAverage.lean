import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# Logarithmic averaging on intervals

The proof of the bridge between the upstream extremum and `rothNumberNat` is
from @wonsukchoi, Left to Solve note 175343. The endpoint cancellation and
continuous-scale bounds below use this identity and Mathlib's Behrend bound.
-/

open Finset

namespace Erdos142.LogAverage.Bridge

private lemma isAPOfLength_triple {a b c : ℕ} (hlt : a < b) (habc : a + c = b + b) :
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
private theorem isAPOfLengthFree_three_iff (s : Set ℕ) :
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
private theorem maxCard_three_eq_rothNumberNat (N : ℕ) :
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

end Erdos142.LogAverage.Bridge

namespace Erdos142.LogAverage

open MeasureTheory Set
open scoped Interval

private lemma on_subinterval {H : ℝ → ℝ} {T x y : ℝ}
    (hi : IntervalIntegrable H volume 0 T) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    IntervalIntegrable H volume x y := by
  apply hi.mono_set
  simpa only [uIcc_of_le hxy, uIcc_of_le (hx.trans (hxy.trans hy))] using
    (Icc_subset_Icc hx hy : Icc x y ⊆ Icc 0 T)

/-- Translation cancels the interior and leaves two intervals of width `a`. -/
theorem translated_difference_eq {H : ℝ → ℝ} {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hi : IntervalIntegrable H volume 0 T) :
    (∫ s in a..T, (H (s-a) - H s)) = (∫ s in 0..a, H s) - ∫ s in (T-a)..T, H s := by
  have hstart := on_subinterval hi (le_refl 0) (sub_nonneg.mpr haT) (sub_le_self T ha)
  have hend := on_subinterval hi ha haT (le_refl T)
  have hfirst := on_subinterval hi (le_refl 0) ha haT
  have hshift : IntervalIntegrable (fun s => H (s-a)) volume a T := by
    simpa only [zero_add, sub_add_cancel] using hstart.comp_sub_right a
  rw [intervalIntegral.integral_sub hshift hend, intervalIntegral.integral_comp_sub_right, sub_self]
  exact intervalIntegral.integral_interval_sub_interval_comm hstart hend hfirst

/-- A bounded log-density can accumulate at most the width of a shift times its range. -/
theorem translated_difference_le {H : ℝ → ℝ} {a T B U : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hi : IntervalIntegrable H volume 0 T)
    (hbounds : ∀ s ∈ Icc 0 T, -B ≤ H s ∧ H s ≤ U) :
    (∫ s in a..T, (H (s-a) - H s)) ≤ a * (U+B) := by
  rw [translated_difference_eq ha haT hi]
  have hfirst := on_subinterval hi (le_refl 0) ha haT
  have hlast := on_subinterval hi (sub_nonneg.mpr haT) (sub_le_self T ha) (le_refl T)
  have hleft := intervalIntegral.integral_mono_on ha hfirst (g := fun _ => U)
    intervalIntegrable_const (fun s hs => (hbounds s ⟨hs.1,hs.2.trans haT⟩).2)
  have hright := intervalIntegral.integral_mono_on (sub_le_self T ha) (f := fun _ => -B)
    intervalIntegrable_const hlast (fun s hs => (hbounds s ⟨(sub_nonneg.mpr haT).trans hs.1,hs.2⟩).1)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hleft hright
  linarith only [hleft, hright]

/-- The logarithmic density of a maximal three-term-progression-free subset,
with the real interval length rounded up for the numerator. -/
noncomputable def logDensity (s : ℝ) : ℝ := Real.log (r 3 ⌈Real.exp s⌉₊ / Real.exp s)

private lemma roth_pos (s : ℝ) : 0 < (rothNumberNat ⌈Real.exp s⌉₊ : ℝ) := by
  have hc : 0 < ⌈Real.exp s⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos s)
  exact lt_of_lt_of_le (by positivity) Behrend.roth_lower_bound

private lemma density_eq (s : ℝ) : logDensity s = Real.log (rothNumberNat ⌈Real.exp s⌉₊) - s := by
  unfold logDensity r
  rw [Bridge.maxCard_three_eq_rothNumberNat,
      Real.log_div (roth_pos s).ne' (Real.exp_pos s).ne', Real.log_exp]

theorem intervalIntegrable_logDensity (a b : ℝ) : IntervalIntegrable logDensity volume a b := by
  have hmono : Monotone fun s : ℝ => Real.log (rothNumberNat ⌈Real.exp s⌉₊) := by
    intro x y hxy
    apply Real.log_le_log (roth_pos x)
    exact_mod_cast rothNumberNat.monotone (Nat.ceil_mono (Real.exp_le_exp.mpr hxy))
  change IntervalIntegrable (fun s => logDensity s) volume a b
  simpa only [density_eq, Pi.sub_apply, id_eq] using hmono.intervalIntegrable.sub
    (continuous_id.intervalIntegrable a b : IntervalIntegrable (fun s : ℝ => s) volume a b)

theorem bounds_logDensity {T s : ℝ} (hs : s ∈ Icc 0 T) :
    -(4 * Real.sqrt (T + Real.log 2)) ≤ logDensity s ∧ logDensity s ≤ Real.log 2 := by
  let n := ⌈Real.exp s⌉₊
  have hN : 0 < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos s) (Nat.le_ceil _)
  have hceil : (n : ℝ) ≤ 2 * Real.exp s := by
    have hc := Nat.ceil_lt_add_one (Real.exp_pos s).le
    have he := Real.one_le_exp hs.1
    dsimp [n]
    linarith
  have hu := Real.log_le_log hN hceil
  rw [Real.log_mul (by norm_num) (Real.exp_pos s).ne', Real.log_exp] at hu
  have hlo := Real.log_le_log (Real.exp_pos s) (Nat.le_ceil (Real.exp s))
  rw [Real.log_exp] at hlo
  have hl := Real.log_le_log (by positivity : 0 < (n : ℝ) * Real.exp (-4 * Real.sqrt (Real.log n)))
    (Behrend.roth_lower_bound (N := n))
  rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  have hsqrt : Real.sqrt (Real.log n) ≤ Real.sqrt (T + Real.log 2) :=
    Real.sqrt_le_sqrt (by linarith [hs.2])
  have hR := Real.log_le_log (roth_pos s)
    (show (rothNumberNat n : ℝ) ≤ n by exact_mod_cast rothNumberNat_le n)
  rw [density_eq]
  change _ ≤ Real.log (rothNumberNat n) - s ∧ Real.log (rothNumberNat n) - s ≤ _
  change s ≤ Real.log n at hlo
  constructor <;> linarith

/-- Integrated loss for the actual upstream `r 3`, using the Behrend construction. -/
theorem roth_translated_difference_le {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
    (∫ s in a..T, (logDensity (s-a) - logDensity s)) ≤
      a * (Real.log 2 + 4 * Real.sqrt (T + Real.log 2)) :=
  translated_difference_le ha haT (intervalIntegrable_logDensity 0 T)
    (fun _ hs => bounds_logDensity hs)

private lemma roth_blocks (b n : ℕ) : rothNumberNat (b*n) ≤ b * rothNumberNat n := by
  induction b with
  | zero => simp [rothNumberNat_zero]
  | succ b ih =>
    simp only [Nat.succ_mul]
    exact (rothNumberNat_add_le (b*n) n).trans (Nat.add_le_add_right ih _)

/-- Integer dilation lets us cover the rounded larger interval by equally sized blocks. -/
theorem shift_loss_nonneg {b : ℕ} (hb : 0 < b) (s : ℝ) :
    0 ≤ logDensity (s-Real.log b) - logDensity s := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have he : (b : ℝ) * Real.exp (s - Real.log b) = Real.exp s := by
    rw [Real.exp_sub, Real.exp_log hb']
    field_simp
  have hceil : ⌈Real.exp s⌉₊ ≤ b * ⌈Real.exp (s-Real.log b)⌉₊ := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul, ← he]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hb'.le
  have hblocks := (rothNumberNat.monotone hceil).trans (roth_blocks b _)
  have hlog := Real.log_le_log (roth_pos s)
    (show (rothNumberNat ⌈Real.exp s⌉₊ : ℝ) ≤ b * (rothNumberNat ⌈Real.exp (s-Real.log b)⌉₊ : ℝ)
      by exact_mod_cast hblocks)
  rw [Real.log_mul hb'.ne' (roth_pos _).ne'] at hlog
  rw [density_eq, density_eq]
  linarith

/-- The Lebesgue measure of log-scales with loss at least `d>0` for an integer dilation `b`.
The restricted measure confines the exception to `(log b,T]`. -/
theorem measure_slow_scales {b : ℕ} (hb : 0 < b) {T d : ℝ} (hT : Real.log b ≤ T) (hd : 0 < d) :
    (volume.restrict (Ioc (Real.log b) T)).real {s | d ≤ logDensity (s-Real.log b) - logDensity s} ≤
      Real.log b * (Real.log 2 + 4 * Real.sqrt (T + Real.log 2)) / d := by
  let a : ℝ := Real.log b
  have ha : 0 ≤ a := Real.log_nonneg (by exact_mod_cast hb)
  have hshift : IntervalIntegrable (fun s => logDensity (s-a)) volume a T := by
    simpa only [zero_add, sub_add_cancel] using (intervalIntegrable_logDensity 0 (T-a)).comp_sub_right a
  have hi : IntervalIntegrable (fun s => logDensity (s-a) - logDensity s) volume a T :=
    hshift.sub (intervalIntegrable_logDensity a T)
  let μ := volume.restrict (Ioc a T)
  have hp : (0 : ℝ → ℝ) ≤ᵐ[μ] fun s => logDensity (s-a) - logDensity s :=
    Filter.Eventually.of_forall (shift_loss_nonneg hb)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hp hi.1 d
  have htotal := roth_translated_difference_le ha hT
  rw [intervalIntegral.integral_of_le hT] at htotal
  apply (le_div_iff₀ hd).2
  rw [mul_comm]
  exact hmarkov.trans htotal

end Erdos142.LogAverage

#print axioms Erdos142.LogAverage.translated_difference_eq
#print axioms Erdos142.LogAverage.translated_difference_le
#print axioms Erdos142.LogAverage.intervalIntegrable_logDensity
#print axioms Erdos142.LogAverage.bounds_logDensity
#print axioms Erdos142.LogAverage.roth_translated_difference_le
#print axioms Erdos142.LogAverage.shift_loss_nonneg
#print axioms Erdos142.LogAverage.measure_slow_scales
