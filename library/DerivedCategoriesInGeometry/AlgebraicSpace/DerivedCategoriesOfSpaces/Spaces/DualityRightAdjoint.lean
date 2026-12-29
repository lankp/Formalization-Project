/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityRightAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectSums
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsTriangulatedSubcategory
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# The right adjoint of derived pushforward on algebraic spaces: the functors and Brown's step

Let `X`, `Y` be algebraic spaces over a scheme `S` contained in a big fppf site `B`. This file
sets up the shape in which [Stacks, Tag 0E55] is stated and proved: for an exact functor
`R : D(𝒪_X) ⥤ D(𝒪_Y)` sending `D_QCoh(𝒪_X)` into `D_QCoh(𝒪_Y)` (the case of interest is
`R = Rf_*`), its restriction `D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, Brown representability for that
restriction, and its right adjoint `a` together with the adjunction.

## Main definitions

* `AlgebraicGeometry.Space.QuasicoherentDerivedCategoryOfModel` — `D_QCoh(𝒪_Z)` of
  [Stacks, Tag 071X] in an arbitrary model of `D(𝒪_Z)`. In the standard model it is
  `AlgebraicGeometry.Space.QuasicoherentDerivedCategory` at the module universe of the structure
  rings, by definition.

## Main results

* `AlgebraicGeometry.Space.quasicoherentDerivedProperty_isTriangulated`,
  `AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategoryOfModel`,
  `AlgebraicGeometry.Space.locallySmall_quasicoherentDerivedCategoryOfModel` — `D_QCoh(𝒪_Z)` is a
  triangulated subcategory with direct sums ([Stacks, Tag 08F3]) and `u`-small morphism types, in
  every model.

## Implementation notes

*The model.* Every statement is made over arbitrary `[HasDerivedCategory]` instances for the two
module categories. The module universe is the universe `u` of the structure rings, which is the
source's: its `𝒪_X`-modules are sheaves of sets of the same universe as `𝒪_X`, and it is the
universe at which direct sums of quasi-coherent modules are quasi-coherent unconditionally
(`AlgebraicGeometry.Space.isQuasicoherentOnSite_sigma_of_iff_isCartesianOnAffineCharts` with
`AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_isCartesianOnAffineCharts`).

*The functor is a parameter.* No derived direct image is fixed here: Brown's step and the right
adjoint are stated for any exact `R` preserving quasi-coherent cohomology, so they apply verbatim
to the derived direct image of a quasi-compact quasi-separated morphism, whose restriction is
literally `ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Rf_*) _`.

*The adjoint.* `twistedInverseImage R hR` is `Functor.rightAdjoint` of the restriction, under a
`Functor.IsLeftAdjoint` instance; any right adjoint is uniquely isomorphic to it, compatibly with
the adjunctions.

## References

* [Stacks Project, Tag 0E55](https://stacks.math.columbia.edu/tag/0E55)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
* [Stacks Project, Tag 08F3](https://stacks.math.columbia.edu/tag/08F3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] isGrothendieckAbelian_modules

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The predicate "every cohomology sheaf is quasi-coherent" on `D(𝒪_Z)`, for an algebraic space
`Z`, in an arbitrary model of `D(𝒪_Z)`. -/
abbrev quasicoherentDerivedProperty (Z : AlgebraicSpaces B S hS)
    [HasDerivedCategory.{w} (Modules.{u, u} B S hS Z.1 Z.2)] :
    ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
  DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)))

/-- `D_QCoh(𝒪_Z)` ([Stacks, Tag 071X]) in an arbitrary model of `D(𝒪_Z)`: the full subcategory of
objects all of whose cohomology sheaves are quasi-coherent. In the standard model this is
`AlgebraicGeometry.Space.QuasicoherentDerivedCategory` at the module universe `u`. -/
abbrev QuasicoherentDerivedCategoryOfModel (Z : AlgebraicSpaces B S hS)
    [HasDerivedCategory.{w} (Modules.{u, u} B S hS Z.1 Z.2)] :=
  (quasicoherentDerivedProperty Z).FullSubcategory

/-! ### The triangulated structure on `D_QCoh` -/

section Triangulated

variable (Z : AlgebraicSpaces B S hS) [HasDerivedCategory.{w} (Modules.{u, u} B S hS Z.1 Z.2)]

omit [HasDerivedCategory.{w} (Modules.{u, u} B S hS Z.1 Z.2)] in
/-- Quasi-coherence of `𝒪_Z`-modules satisfies the five-term closure condition of a weak Serre
class ([Stacks, Tag 03M1] and [Stacks, Tag 0754]), at the module universe `u`. -/
theorem isWeakSerre_isQuasicoherentOnSite :
    WeakSerre.IsWeakSerre (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))) :=
  have := quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS Z.1 Z.2
  WeakSerre.isWeakSerre_of_isWeakSerreClass _

/-- `D_QCoh(𝒪_Z)` is a triangulated subcategory of `D(𝒪_Z)`, in every model. -/
instance quasicoherentDerivedProperty_isTriangulated :
    (quasicoherentDerivedProperty Z).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite Z)

/-- `D_QCoh(𝒪_Z)` is strictly full in `D(𝒪_Z)`, in every model. -/
instance quasicoherentDerivedProperty_isClosedUnderIsomorphisms :
    (quasicoherentDerivedProperty Z).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (isWeakSerre_isQuasicoherentOnSite Z)

/-- `D_QCoh(𝒪_Z)` is closed under direct sums indexed by `Type u` in `D(𝒪_Z)`, in every model:
cohomology commutes with direct sums and a direct sum of quasi-coherent modules is quasi-coherent
([Stacks, Tag 08F3]). -/
instance quasicoherentDerivedProperty_isClosedUnderCoproducts (I : Type u) :
    (quasicoherentDerivedProperty Z).IsClosedUnderColimitsOfShape (Discrete I) :=
  DCAG.Duality.derivedCategoryB_isClosedUnderCoproducts _ _
    (isWeakSerre_isQuasicoherentOnSite Z)
    (fun M hM => isQuasicoherentOnSite_sigma_of_iff_isCartesianOnAffineCharts B S hS Z.1 Z.2
      (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS Z.1 Z.2) M hM)

/-- **[Stacks, Tag 08F3] in every model.** `D_QCoh(𝒪_Z)` has direct sums indexed by `Type u`. -/
instance hasCoproducts_quasicoherentDerivedCategoryOfModel :
    HasCoproducts.{u} (QuasicoherentDerivedCategoryOfModel Z) := fun I =>
  haveI : HasCoproducts.{u} (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  inferInstanceAs (HasColimitsOfShape (Discrete I) (quasicoherentDerivedProperty Z).FullSubcategory)

/-- `D_QCoh(𝒪_Z)` has `u`-small morphism types, in every model. -/
instance locallySmall_quasicoherentDerivedCategoryOfModel :
    LocallySmall.{u} (QuasicoherentDerivedCategoryOfModel Z) :=
  haveI : LocallySmall.{u} (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
    DCAG.ModulesOnACategory.CartesianSubcategory.locallySmall_derivedCategory _
  inferInstanceAs (LocallySmall.{u} (quasicoherentDerivedProperty Z).FullSubcategory)

end Triangulated

variable {X Y : AlgebraicSpaces B S hS}
  [HasDerivedCategory.{w} (Modules.{u, u} B S hS X.1 X.2)]
  [HasDerivedCategory.{w'} (Modules.{u, u} B S hS Y.1 Y.2)]
  (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))

/-- The hypothesis that `R : D(𝒪_X) ⥤ D(𝒪_Y)` sends `D_QCoh(𝒪_X)` into `D_QCoh(𝒪_Y)`. For the
derived direct image of a quasi-compact and quasi-separated morphism this is
[Stacks, Tag 08FA], part (1). -/
abbrev PreservesQuasicoherentDerived : Prop :=
  ∀ K : QuasicoherentDerivedCategoryOfModel X,
    quasicoherentDerivedProperty Y (R.obj K.obj)

end AlgebraicGeometry.Space

end
