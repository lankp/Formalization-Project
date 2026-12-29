/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleSurjectiveThickening/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.CohomologyOfSchemes.AmpleClosedImmersion.Converse
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.ClauseThree.GenericStalkInput
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.FromAmple
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Covering
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Preliminaries.SheavesOfModules.InvertibleBridge.Basic
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.NormInvertible.Basic
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import SchemeTheory.CohomologyOfSchemes.NilpotentThickeningLift.Lift
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample

/-!
# Stacks Tag 09MS

Let `i : Z ⟶ X` be a closed immersion of Noetherian schemes inducing a homeomorphism of
underlying topological spaces, and let `L` be an invertible `𝒪_X`-module. [Stacks, Tag 09MS]
asserts

> `i^* L` is ample on `Z`, if and only if `L` is ample on `X`.

A closed immersion inducing a homeomorphism is a **surjective** closed immersion, and conversely,
so the intermediate statements here are written with `Surjective i`.

## Main results

* `DCAG.AmpleSurjectiveThickening.affineOfSurjectiveClosedImmersion`:
  `DCAG.AmpleClosedImmersion.AffineOfSurjectiveClosedImmersion`, from [Stacks, Tag 01YQ].
* `DCAG.AmpleSurjectiveThickening.isAmple_of_isAmple_modulePullback` and
  `isAmple_modulePullback_iff`: the converse, and the biconditional, through
  `DCAG.AmpleClosedImmersion.SectionsLiftAfterPower`.

## The route

[Stacks, Tag 01YQ] — a Noetherian scheme receiving a finite surjective morphism from an affine
scheme is affine — is
`DCAG.AlgebraicGeometry.AffineFromFiniteSurjective.isAffine_of_isFinite_surjective`, and
`DCAG.AmpleClosedImmersion.affineOfSurjectiveClosedImmersion_of_chevalley` turns it into
`DCAG.AmpleClosedImmersion.AffineOfSurjectiveClosedImmersion`.

The vanishing of `H¹(X, 𝓘 ⊗ L^{⊗ m})` makes `Γ(X, L^{⊗ m}) ⟶ Γ(Z, (i^* L)^{⊗ m})` surjective
through the long exact sequence of `0 → 𝓘 ⊗ L^{⊗ m} → L^{⊗ m} → i_* (i^* L)^{⊗ m} → 0`
(`DCAG.Cohomology.AmpleH1.epi_globalSections_map_unit_app`), and a section lifting `t` has
`i^{-1}(X_{t'}) = Z_t` by [Stacks, Tag 0H78].

## Which ampleness predicate

`DCAG.Ample.IsAmple`, the [Stacks, Tag 01PS] predicate of
`DCAG.AmpleClosedImmersion.isAmple_modulePullback_of_surjective_isClosedImmersion` and
`DCAG.AmpleClosedImmersion.isAmple_modulePullback_iff`. It agrees with
`AlgebraicGeometry.Scheme.Modules.IsAmple` by `DCAG.AmpleBridge.isAmple_iff_isAmple`. The module
`i^* L` is written as `(modulePullback i.toLRSHom.toShHom).obj L`.

## References

* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
* [Stacks Project, Tag 01YQ](https://stacks.math.columbia.edu/tag/01YQ)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory

universe u

namespace DCAG.AmpleSurjectiveThickening

/-- **A locally Noetherian scheme receiving a surjective closed immersion from an affine scheme is
affine.** This is [Stacks, Tag 01YQ]
(`DCAG.AlgebraicGeometry.AffineFromFiniteSurjective.isAffine_of_isFinite_surjective`) through
`DCAG.AmpleClosedImmersion.affineOfSurjectiveClosedImmersion_of_chevalley`: a closed immersion
is finite, and quasi-compactness of the target follows from surjectivity. -/
theorem affineOfSurjectiveClosedImmersion :
    DCAG.AmpleClosedImmersion.AffineOfSurjectiveClosedImmersion.{u} :=
  DCAG.AmpleClosedImmersion.affineOfSurjectiveClosedImmersion_of_chevalley
    fun _ _ j hfin hsurj hB hA => by
      have := hfin
      have := hsurj
      have := hB
      have := hA
      exact DCAG.AlgebraicGeometry.AffineFromFiniteSurjective.isAffine_of_isFinite_surjective j

variable {Z X : Scheme.{u}} (i : Z ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- **`i^* L` ample `⟹` `L` ample, through `DCAG.AmpleClosedImmersion.SectionsLiftAfterPower`.**
For a surjective closed immersion onto a locally Noetherian scheme. -/
theorem isAmple_of_isAmple_modulePullback [IsClosedImmersion i] [Surjective i]
    [IsLocallyNoetherian X]
    (hlift : DCAG.AmpleClosedImmersion.SectionsLiftAfterPower i L)
    (h : IsAmple Z ((modulePullback i.toLRSHom.toShHom).obj L)) :
    IsAmple X L :=
  DCAG.AmpleClosedImmersion.isAmple_of_isAmple_modulePullback i L
    affineOfSurjectiveClosedImmersion hlift h

end DCAG.AmpleSurjectiveThickening

end
