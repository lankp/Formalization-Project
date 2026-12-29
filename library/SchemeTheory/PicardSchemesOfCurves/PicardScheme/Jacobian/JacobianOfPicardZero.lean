/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/JacobianOfPicardZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.WeilCohomology.FurtherProperties.RationalPointsCurveJacobian
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.JacobianParametrization

public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Jacobian of a curve over an algebraically closed field, from a representation of `Pic⁰`

Let `X` be a proper smooth geometrically irreducible curve over an algebraically closed field
`K` with a rational point `σ`, and let `A` be a smooth group scheme over `K` representing the
degree-zero rigidified Picard functor `Pic⁰_{X/K,σ}`. Then `A` is an abelian variety and its
rational points parametrize the degree-zero Picard classes of `X`, compatibly with
multiplication by every integer. This is the input
`DCAG.WeilCohomology.JacobianParametrization` of the curve case of [Stacks, Tag 0FH7].

## Implementation notes

The representation of `Pic⁰_{X/K,σ}` (Stacks Tags 0B9Z and 0BA0 (3)) is the hypothesis `e`; it
is what [Stacks, Tag 0B9Q] produces from the open subfunctor of [Stacks, Tag 0B9X]. Properness
and connectedness of `A` are not assumed: they follow because the Abel morphism from the proper
connected scheme `X^g` hits every rational point of `A`, by Riemann-Roch.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
* [Stacks Project, Tag 0B9Z](https://stacks.math.columbia.edu/tag/0B9Z)
* [Stacks Project, Tag 0FH7](https://stacks.math.columbia.edu/tag/0FH7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.RigidifiedPicard

-- The Stacks 0682, 0695 and 068A instances (pseudo-coherent and perfect morphisms) reach this file
-- through the derived direct image of a proper flat family; they are not needed here and are
-- erased so that instance search over `f` resolves as it does without them.
attribute [-instance] AlgebraicGeometry.locallyOfFinitePresentation_of_pseudoCoherent
  AlgebraicGeometry.pseudoCoherent_of_flat_of_locallyOfFinitePresentation
  AlgebraicGeometry.perfect_of_flat_of_locallyOfFinitePresentation

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
  [IsProper f] [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]
  (hdimX : topologicalKrullDim X ≤ 1)
  (hdim : ∀ s : Spec (.of K), topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
  {A : Grp (Over (Spec (.of K)))} (e : CategoryTheory.yonedaGrp.obj A ≅ functorZero f hdim σ hσ)

omit [IsAlgClosed K] [IsProper f] [SmoothOfRelativeDimension 1 f] in
/-- A smooth geometrically irreducible morphism to the spectrum of a field is geometrically
integral, being geometrically reduced. -/
theorem geometricallyIntegral_of_smooth : GeometricallyIntegral f :=
  have := geometricallyReduced_of_smooth f
  GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f

end DCAG.RigidifiedPicard
