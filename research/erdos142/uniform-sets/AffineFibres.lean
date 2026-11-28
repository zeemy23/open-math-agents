import Mathlib

/-!
# Progression avoidance under affine copies on fibres

The common difference must first vanish under projection onto the base.
On a single fibre an affine automorphism preserves arithmetic progressions.
-/

namespace Erdos142.AffineFibres

variable {H G : Type*} [AddCommGroup H] [AddCommGroup G]

/-- All progressions of length k in S have zero common difference. -/
def Free {T : Type*} [AddCommGroup T] (k : ℕ) (S : Set T) : Prop :=
  ∀ x d : T, (∀ i : ℕ, i < k → x + i • d ∈ S) → d = 0

/-- The fibre over x in E is an affine image of B. -/
def fibres (E : Set H) (B : Set G) (φ : H → G ≃+ G) (b : H → G) :
    Set (H × G) := {p | p.1 ∈ E ∧ (φ p.1).symm (p.2 - b p.1) ∈ B}

theorem free_affine_fibres (k : ℕ) (E : Set H) (B : Set G)
    (φ : H → G ≃+ G) (b : H → G) (hE : Free k E) (hB : Free k B) :
    Free k (fibres E B φ b) := by
  rintro ⟨x, y⟩ ⟨d, e⟩ hp
  have hbase : d = 0 := hE x d (fun i hi => (hp i hi).1)
  subst d
  have hfibre : (φ x).symm e = 0 := by
    apply hB ((φ x).symm (y - b x))
    intro i hi
    have hm := (hp i hi).2
    change (φ (x + i • (0 : H))).symm (y + i • e - b (x + i • (0 : H))) ∈ B at hm
    simpa [map_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hm
  have he : e = 0 := by
    apply (φ x).symm.injective
    simpa using hfibre
  simp [he]

end Erdos142.AffineFibres

#print axioms Erdos142.AffineFibres.free_affine_fibres
