/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelPairOpenExtensionQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentationUnconditional
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.KernelPairOpenExtensionTransition
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.AffineRelationRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.BigSitePullbackSquare
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# The quotients of extended kernel-pair relations, and their transition morphisms

For an extended kernel-pair relation `E` (`AlgebraicGeometry.Space.OpenKernelPairExtension`),
the glued relation `R ⇉ V` is an étale equivalence relation, so by Stacks 02WW its quotient
sheaf `V/R` is an algebraic space with a surjective étale chart `V ⟶ V/R` whose kernel pair is
`R`. A transition `E ⟶ E'` induces a morphism `V/R ⟶ V'/R'` of quotients, and the square formed
by it, the two charts and `v : V ⟶ V'` is cartesian (Stacks 07S3, from the cartesian square
Stacks 07SV); when `v` is affine, so is `V/R ⟶ V'/R'` (Stacks 03WG).

These are the stages `X_i = V_i/R_i` and the transition morphisms `X_i ⟶ X_{i'}` of the proof
of absolute Noetherian approximation, Stacks 07SU.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 07S3](https://stacks.math.columbia.edu/tag/07S3)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Groupoids

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "F" => BigFppfOver.toScheme B S hS

end AlgebraicGeometry.Space

end
