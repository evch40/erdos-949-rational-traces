module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Subfield

/-!
# A dyadic alternative for sum-free subsets of the reals

In the first branch both summands are allowed to be equal. In the second
branch, for a single small subfield H, each affine coset x + H has at least
one direction d such that continuum many z work at every dyadic depth and
with both signs at once. No regularity of the continuum is assumed. The
disjunction does not claim that the first branch holds for all S.
-/

open Cardinal Set
open scoped Pointwise

namespace E949

/-- If the avoidance conclusion fails, each coset of a single small subfield
contains a direction supporting continuum many two-sided dyadic segments.
The starting points work simultaneously at every depth. -/
public theorem avoidance_or_dyadic_cover (S : Set ℝ)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    (∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ) ∨
      ∃ H : Subfield ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H,
        #({z : ℝ | ∀ n k : ℕ, k ≤ 2 ^ n →
          z + (k : ℝ) / 2 ^ n * (x + h) ∈ S ∧
          -(z + (k : ℝ) / 2 ^ n * (x + h)) ∈ S} : Set ℝ) = 𝔠 := by
  sorry

end E949
