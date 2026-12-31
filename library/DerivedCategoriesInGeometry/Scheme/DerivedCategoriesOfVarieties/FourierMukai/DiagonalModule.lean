/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/DiagonalModule.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.SheavesOnSpaces.LocalCohomology.CoherentPushforwardCriterion.ClosedImmersionStalkVanishing
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# The structure sheaf of the diagonal

Let `X` be a scheme over `S` with diagonal `Δ : X ⟶ X ×_S X`. If `X` is separated over `S`, then
`Δ` is a closed immersion, and `Δ_*𝒪_X = RΔ_*𝒪_X` [Stacks, Tag 0FYV].

## Main definitions

* `AlgebraicGeometry.diagonalModule`: the module `Δ_*𝒪_X`.
* `AlgebraicGeometry.diagonalKernelIsoDiagonalModule`: `RΔ_*𝒪_X ≅ (Δ_*𝒪_X)[0]`.

## References

* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

-- The priority selects the standard derived categories over the locally small ones.
attribute [local instance 100000] HasDerivedCategory.standard

/-! ### The structure sheaf of the diagonal -/

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The structure sheaf of the diagonal: the `𝒪_{X ×_S X}`-module `Δ_*𝒪_X` [Stacks, Tag 0FYV]. -/
@[stacks 0FYV "the `𝒪_{X ×_S X}`-module `𝒪_Δ = Δ_{X/S,*}𝒪_X`"]
def diagonalModule : (Limits.pullback f f).Modules :=
  (Scheme.Modules.pushforward (Limits.pullback.diagonal f)).obj
    (SheafOfModules.unit X.ringCatSheaf)

-- That the diagonal of a separated morphism is a closed immersion is a field of Mathlib's class.
add_to_stacks 0FYV "the diagonal `Δ : X ⟶ X ×_S X` of a separated morphism is a closed immersion"
  AlgebraicGeometry.IsSeparated.isClosedImmersion_diagonal

/-! ### The ordinary and the derived direct image agree -/

/-- For `f` separated, `RΔ_*𝒪_X` is `Δ_*𝒪_X` in degree zero [Stacks, Tag 0FYV]. -/
@[stacks 0FYV "`Δ_*𝒪_X = RΔ_*𝒪_X` for `f` separated"]
def diagonalKernelIsoDiagonalModule [IsSeparated f] :
    diagonalKernel f ≅
      (DerivedCategory.singleFunctor (Limits.pullback f f).Modules 0).obj (diagonalModule f) :=
  (DCAG.ClosedImmersion.derivedPushforwardIsoMapDerivedCategory
      (Limits.pullback.diagonal f).toLRSHom.toShHom).app _ ≪≫
    ((modulePushforward
      (Limits.pullback.diagonal f).toLRSHom.toShHom).mapDerivedCategorySingleFunctor 0).app
        (SheafOfModules.unit X.ringCatSheaf)

end AlgebraicGeometry
