/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedPullbackMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.Categories.Monoidal.ReseatFunctor
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackMonoidal
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration

/-!
# Derived pullback on `D_QCoh` is monoidal

For a morphism of schemes `f : X ⟶ Y`, the derived pullback `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` and its
restriction `Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)` ([Stacks, Tag 08DW], part (1)) are strong monoidal
for the derived tensor products.

## Main definitions

* `DCAG.Duality.derivedPullbackDerivedMonoidal`: `Lf^*` is monoidal for
  `AlgebraicGeometry.Scheme.Modules.derivedMonoidal`.
* `DCAG.Duality.derivedPullbackCanonicalMonoidal`: `Lf^*` is monoidal for
  `AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal`.
* `DCAG.Duality.quasiCoherentDerivedPullbackMonoidal`: the restriction of `Lf^*` to `D_QCoh` is
  monoidal for `DCAG.Duality.quasiCoherentDerivedMonoidal`.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
-/

-- `D(R)` for a sheaf of rings and `D(𝒪_X)` in the locally small models, which are not global
-- instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **`Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` is a strong monoidal functor** for the derived tensor products
([Stacks, Tag 079U]). -/
@[instance_reducible]
def derivedPullbackDerivedMonoidal :
    @Functor.Monoidal _ _ (Scheme.Modules.derivedMonoidal Y) _ _
      (Scheme.Modules.derivedMonoidal X) (derivedPullback f) :=
  DCAG.Cohomology.DerivedPullbackMonoidal.derivedPullbackMonoidal f.toLRSHom.toShHom

/-- `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` is a strong monoidal functor for the monoidal structures
`canonicalDerivedMonoidal`. -/
@[instance_reducible]
def derivedPullbackCanonicalMonoidal :
    @Functor.Monoidal _ _ (Scheme.Modules.canonicalDerivedMonoidal Y) _ _
      (Scheme.Modules.canonicalDerivedMonoidal X) (derivedPullback f) :=
  @Functor.monoidalReseat _ _ (Scheme.Modules.derivedMonoidal Y) _ _ _ _
    (Scheme.Modules.derivedMonoidal X) _ _ (derivedPullback f) (derivedPullbackDerivedMonoidal f)
    _ _ _ _

/-- The restriction of `Lf^*` to `D_QCoh` is a strong monoidal functor for the monoidal structures
induced by `canonicalDerivedMonoidal`. -/
@[instance_reducible]
def quasiCoherentDerivedPullbackSubcategoryMonoidal :
    letI := Scheme.Modules.canonicalDerivedMonoidal Y
    letI := Scheme.Modules.canonicalDerivedMonoidal X
    letI := quasiCoherent_isMonoidal Y
    letI := quasiCoherent_isMonoidal X
    (quasiCoherentDerivedPullback' f).Monoidal :=
  letI := Scheme.Modules.canonicalDerivedMonoidal Y
  letI := Scheme.Modules.canonicalDerivedMonoidal X
  letI := quasiCoherent_isMonoidal Y
  letI := quasiCoherent_isMonoidal X
  letI := derivedPullbackCanonicalMonoidal f
  ObjectProperty.liftMonoidal _ _ _

/-- **`Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)` is a strong monoidal functor** for the monoidal structures
`quasiCoherentDerivedMonoidal`. -/
@[instance_reducible]
def quasiCoherentDerivedPullbackMonoidal :
    @Functor.Monoidal _ _ (quasiCoherentDerivedMonoidal Y) _ _ (quasiCoherentDerivedMonoidal X)
      (quasiCoherentDerivedPullback' f) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal Y
  letI := Scheme.Modules.canonicalDerivedMonoidal X
  letI := quasiCoherent_isMonoidal Y
  letI := quasiCoherent_isMonoidal X
  @Functor.monoidalReseat _ _ (ObjectProperty.fullMonoidalSubcategory _) _ _ _ _
    (ObjectProperty.fullMonoidalSubcategory _) _ _ (quasiCoherentDerivedPullback' f)
    (quasiCoherentDerivedPullbackSubcategoryMonoidal f) _ _ _ _

end DCAG.Duality
