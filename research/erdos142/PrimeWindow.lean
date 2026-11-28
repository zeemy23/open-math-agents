import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# The initial range of the progression-free extremal function

For k ≥ 2, let p be the least prime divisor of k. The disjoint-block
bound is attained up to p(k−1). At the next integer the maximum drops
one below that bound, and the bound remains strict up to pk−1.

The first exceptional length is the known mixed van der Waerden threshold
w₂(k;p). See Landman, Robertson and Culver, *Some New Exact van der Waerden
Numbers*, case II(ii), for k > p, and Maran, Reddy, Sharma and Tripathi,
*A Class of Mixed van der Waerden Numbers*, Corollary 2.6(i), for k = p ≥ 3.
-/

namespace Erdos142.PrimeWindow

/-- A progression of coprime step passes through zero modulo its length. -/
theorem hits_multiple {k d : ℕ} (hk : 0 < k) (hd : d.Coprime k) (a : ℕ) :
    ∃ i < k, k ∣ a + i * d := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d k).2 hd
  let z : ZMod k := -(a : ZMod k) * ↑(u⁻¹)
  refine ⟨z.val, z.val_lt, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val, ← hu]
  simp [z, mul_assoc]

/-- Up to the least-prime-factor threshold, omitting multiples of k hits all k-APs. -/
theorem free_nonmultiples {k N : ℕ} (hk : 2 ≤ k) (hN : N ≤ k.minFac * (k-1)) :
    ({x : ℕ | 1 ≤ x ∧ x ≤ N ∧ ¬k ∣ x} : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hAP
  obtain ⟨a, d, hprog⟩ := hAP
  have hterm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hprog.eq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hstart := hT (hterm 0 (by omega))
  change 1 ≤ a + 0 * d ∧ a + 0 * d ≤ N ∧ ¬ k ∣ a + 0 * d at hstart
  simp only [zero_mul, add_zero] at hstart
  have hlast := hT (hterm (k-1) (by omega))
  change 1 ≤ a + (k-1)*d ∧ a + (k-1)*d ≤ N ∧ ¬ k ∣ a + (k-1)*d at hlast
  by_cases hzero : d = 0
  · subst d
    have hsub : T ⊆ {a} := by
      rw [hprog.eq]
      rintro _ ⟨i, _, rfl⟩
      simp
    calc
      (k : ℕ∞) = T.encard := hprog.card.symm
      _ ≤ ({a} : Set ℕ).encard := Set.encard_mono hsub
      _ = 1 := by simp
  have hd : d < k.minFac := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (k-1) h
    rw [Nat.mul_comm k.minFac] at hN
    omega
  have hc : d.Coprime k := by
    by_contra h
    obtain ⟨q, hq, hqd, hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hleft := Nat.minFac_le_of_dvd hq.two_le hqk
    have hright := Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hqd
    omega
  obtain ⟨i, hi, hdiv⟩ := hits_multiple (by omega) hc a
  exact ((hT (hterm i hi)).2.2 hdiv).elim

theorem progression_hole (a : ℕ) {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p)
    {S : Finset ℕ} (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃ i < k, a+i*p ∉ S := by
  classical
  by_contra! hall
  let B := (Finset.range k).image (fun i => a+i*p)
  have hinj : Function.Injective (fun i : ℕ => a+i*p) := by
    intro i j hij
    simpa [hp.ne'] using hij
  have hAP : (B : Set ℕ).IsAPOfLength k := by
    refine ⟨a, p, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
      simp [B, Finset.card_image_of_injective _ hinj]
    · ext x
      simp [B]
  have hsub : (B : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hall i (Finset.mem_range.mp hi)
  have hbad := hf _ hsub hAP
  have hgt : (1 : ℕ∞) < k := by exact_mod_cast (show 1 < k by omega)
  exact (not_le_of_gt hgt) hbad

theorem block_hole {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (base : ℕ) :
    ∃ i < k, base + 1 + i ∉ S := by
  simpa using progression_hole (base+1) hk (show 0 < 1 by decide) hf

/-- The disjoint blocks of length k give the universal packing bound. -/
theorem block_bound {k N : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ N - N/k := by
  classical
  let D := Finset.Icc 1 N \ S
  have hmap : Finset.range (N/k) ⊆ D.image (fun x => (x-1)/k) := by
    intro j hj
    have hj' : j+1 ≤ N/k := Finset.mem_range.mp hj
    have hmax : (j+1)*k ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hj'
    obtain ⟨i, hi, hn⟩ := block_hole hk hf (j*k)
    refine Finset.mem_image.mpr ⟨j*k+1+i, ?_, ?_⟩
    · apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hn⟩
      rw [Nat.add_mul, Nat.one_mul] at hmax
      omega
    · rw [show j*k+1+i-1 = i + k*j by rw [Nat.mul_comm k]; omega]
      simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hi, show 0 < k by omega]
  have hh := (Finset.card_mono hmap).trans Finset.card_image_le
  dsimp only [D] at hh
  rw [Finset.card_range, Finset.card_sdiff_of_subset hS, Nat.card_Icc] at hh
  have hcard := Finset.card_mono hS
  rw [Nat.card_Icc] at hcard
  omega

/-- Exact finite window for the extremal function in the pinned problem. -/
theorem maxCard_prime_window {k N : ℕ} (hk : 2 ≤ k)
    (hN : N ≤ k.minFac * (k-1)) : Erdos142.r k N = N - N/k := by
  classical
  let C : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
                                    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  change sSup C = N - N/k
  have hub : ∀ v ∈ C, v ≤ N - N/k := by
    rintro v ⟨S, hS, hf, rfl⟩
    exact block_bound hk hS hf
  have hinterval : Finset.Ioc 0 N = Finset.Icc 1 N := by ext; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  let U := Finset.Ioc 0 N
  let M := U.filter (fun x => k ∣ x)
  let A := U \ M
  have hAsub : A ⊆ Finset.Icc 1 N := by
    rw [← hinterval]
    exact Finset.sdiff_subset
  have hAf : (A : Set ℕ).IsAPOfLengthFree k := by
    have hsub : (A : Set ℕ) ⊆ {x : ℕ | 1 ≤ x ∧ x ≤ N ∧ ¬ k ∣ x} := by
      intro x hx
      have hh := Finset.mem_sdiff.mp hx
      have hI := Finset.mem_Ioc.mp hh.1
      exact ⟨hI.1, hI.2, fun h => hh.2 (Finset.mem_filter.mpr ⟨hh.1,h⟩)⟩
    exact fun T hT hAP => free_nonmultiples hk hN T (hT.trans hsub) hAP
  have hcard : A.card = N - N/k := by
    change (U \ M).card = _
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [U, Nat.card_Ioc, Nat.Ioc_filter_dvd_card_eq_div]
  have hmem : N-N/k ∈ C := ⟨A, hAsub, hAf, hcard⟩
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hub) (le_csSup ⟨_,hub⟩ hmem)


/-- If p divides k, the arithmetic progression of step p forces p deletions. -/
theorem first_break_upper {k p N : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (hpk : p ∣ k)
    (hN : p*(k-1)+1 ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ N-p := by
  classical
  obtain ⟨m, km⟩ := hpk
  have hm : 0 < m := by by_contra! h; simp_all
  obtain ⟨i, hi, hmiss⟩ := progression_hole 1 hk (by omega : 0 < p) hf
  let q := i/m
  let t := (i%m)*p
  have hsplit : i*p = q*k+t := by
    calc
      i*p = (i%m + m*(i/m))*p := congrArg (fun n => n*p) (Nat.mod_add_div i m).symm
      _ = q*k+t := by dsimp [q,t]; rw [km]; ring
  have hrem := Nat.mod_lt i hm
  have ht : t+p ≤ k := by
    have := Nat.mul_le_mul_right p (Nat.succ_le_iff.mpr hrem)
    dsimp [t]
    rw [km]
    nlinarith only [this]
  have hq : q < p := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [km] using hi)
  let shift := k-p+1
  have hshift : shift + p = k+1 := by dsimp [shift]; omega
  let base (j : ℕ) := j*k + (if j < q then 0 else shift)
  choose v hv hvm using fun j : ℕ => block_hole hk hf (base j)
  let f (j : ℕ) := base j + 1 + v j
  have hsteps (j : ℕ) : base j + k ≤ base (j+1) := by
    simp only [base, Nat.add_mul, Nat.one_mul]
    split_ifs <;> omega
  have hinc : StrictMono f := strictMono_nat_of_lt_succ fun j => by
    have := hsteps j
    have := hv j
    dsimp only [f]
    omega
  let D := Finset.Icc 1 N \ S
  let I := Finset.range (p-1)
  let H := I.image f
  have hxN : 1+i*p ≤ N := by
    have h := Nat.mul_le_mul_right p (show i ≤ k-1 by omega)
    rw [Nat.mul_comm (k-1)] at h
    omega
  have hx : 1+i*p ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hxN⟩,hmiss⟩
  have hlimit : (p-1)*k+shift = p*(k-1)+1 := by
    have h1 : p-1+1 = p := by omega
    have h2 : k-1+1 = k := by omega
    have e1 := congrArg (fun n => n*k) h1
    have e2 := congrArg (fun n => p*n) h2
    nlinarith only [hshift, e1, e2]
  have hsubset : H ⊆ D.erase (1+i*p) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hj' : j < p-1 := Finset.mem_range.mp hj
    have hprod := Nat.mul_le_mul_right k (show j+1 ≤ p-1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hprod
    have hlast : f j ≤ N := by
      have := hv j
      dsimp [f,base]
      split_ifs <;> omega
    have hex : f j ≠ 1+i*p := by
      by_cases hjq : j < q
      · have he := Nat.mul_le_mul_right k (show j+1 ≤ q by omega)
        rw [Nat.add_mul, Nat.one_mul] at he
        have := hv j
        dsimp [f,base]
        rw [if_pos hjq]
        omega
      · have he := Nat.mul_le_mul_right k (show q ≤ j by omega)
        dsimp [f,base]
        rw [if_neg hjq]
        omega
    exact Finset.mem_erase.mpr ⟨hex, Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, hlast⟩, hvm j⟩⟩
  have hh := Finset.card_mono hsubset
  dsimp only [H, I] at hh
  rw [Finset.card_image_of_injective _ hinc.injective, Finset.card_range,
    Finset.card_erase_of_mem hx] at hh
  have hposD := Finset.card_pos.mpr (show D.Nonempty from ⟨_,hx⟩)
  dsimp only [D] at hh hposD
  rw [Finset.card_sdiff_of_subset hS, Nat.card_Icc] at hh hposD
  omega

theorem r_mono_right {k a b : ℕ} (hab : a ≤ b) : Erdos142.r k a ≤ Erdos142.r k b := by
  classical
  let C (n : ℕ) : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 n)
                                              (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hbound : BddAbove (C b) := by
    refine ⟨b, ?_⟩
    rintro v ⟨S, hS, _, rfl⟩
    simpa [Nat.card_Icc] using Finset.card_mono hS
  change sSup (C a) ≤ sSup (C b)
  apply csSup_le'
  rintro v ⟨S, hS, hf, rfl⟩
  exact le_csSup hbound ⟨S, fun x hx => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hS hx)).1, (Finset.mem_Icc.mp (hS hx)).2.trans hab⟩, hf, rfl⟩

theorem maxCard_first_break {k : ℕ} (hk : 2 ≤ k) :
    Erdos142.r k (k.minFac*(k-1)+1) = k.minFac*(k-1)+1-k.minFac := by
  let p := k.minFac
  have hp := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have hpk := Nat.minFac_dvd k
  have hp_le := Nat.le_of_dvd (by omega : 0 < k) hpk
  have h0 : p*(k-1) / k = p-1 := by
    apply Nat.div_eq_of_lt_le
    · have e1 : p-1+1 = p := by dsimp [p]; omega
      have e2 : k-1+1 = k := by omega
      have h1 := congrArg (fun x => x*k) e1
      have h2 := congrArg (fun x => p*x) e2
      change p ≤ k at hp_le
      nlinarith
    · have e2 : k-1+1 = k := by omega
      have h2 := congrArg (fun x => p*x) e2
      change 2 ≤ p at hp
      nlinarith [show p-1+1 = p by omega]
  have hprev := maxCard_prime_window (N := p*(k-1)) hk le_rfl
  rw [h0] at hprev
  change Erdos142.r k (p*(k-1)+1) = p*(k-1)+1-p
  apply le_antisymm
  · apply csSup_le'
    rintro v ⟨S, hS, hf, rfl⟩
    exact first_break_upper hk hp hpk le_rfl hS hf
  · have := r_mono_right (k := k) (a := p*(k-1)) (b := p*(k-1)+1) (by omega)
    change 2 ≤ p at hp
    omega

/-- The first deficit persists until the next multiple of k. -/
theorem maxCard_lt_block_bound {k N : ℕ} (hk : 2 ≤ k)
    (hlo : k.minFac*(k-1)+1 ≤ N) (hhi : N < k.minFac*k) :
    Erdos142.r k N < N - N/k := by
  let p := k.minFac
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hdiv : N/k < p := (Nat.div_lt_iff_lt_mul (by omega)).2 hhi
  have hle : p ≤ N := by
    have he := Nat.mul_le_mul_left p (show 1 ≤ k-1 by omega)
    change p*(k-1)+1 ≤ N at hlo
    simpa only [Nat.mul_one] using he.trans (show p*(k-1) ≤ N by omega)
  have hr : Erdos142.r k N ≤ N-p := by
    apply csSup_le'
    rintro v ⟨S, hS, hf, rfl⟩
    exact first_break_upper hk hp hpk hlo hS hf
  omega

end Erdos142.PrimeWindow
