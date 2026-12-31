/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/LeftDualCoevaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalLifting

/-!
# Morphisms from the unit of `D(O)` as morphisms between complexes

Let `(C, O)` be a ringed site, let `ℳ` and `𝒩` be K-flat complexes of `O`-modules, and let `η : 𝟙 ⟶
Q(ℳ) ⊗^L Q(𝒩)` be a morphism out of the monoidal unit of `D(O)`, for instance the coevaluation of an
exact pairing. The unit is the structure sheaf in degree zero, and the derived tensor product of
K-flat complexes is the total tensor product. So `η` is a morphism `Q(O[0]) ⟶ Q(Tot(ℳ ⊗ 𝒩))` between
the images of two complexes. Since `O[0]` is strictly perfect, this morphism is locally given by a
map of complexes, by `SheafOfModules.exists_coveringSieve_Q_map`.

## Main definitions

* `AlgebraicGeometry.RingedSite.coevaluationUnitHom`: `η` as a morphism `Q(O[0]) ⟶ Q(Tot(ℳ ⊗ 𝒩))`.

## References

* [Stacks Project, Tag 0FPV](https://stacks.math.columbia.edu/tag/0FPV)
* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 08FR](https://stacks.math.columbia.edu/tag/08FR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u d

namespace AlgebraicGeometry.RingedSite

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction along an arrow of the site preserves finite limits; it is exact. -/
local instance overMapPreservesFiniteLimits {U V : X.C} (g : V ⟶ U) :
    PreservesFiniteLimits
      (SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits g

/-- Restriction along an arrow of the site preserves finite colimits; it is exact. -/
local instance overMapPreservesFiniteColimits {U V : X.C} (g : V ⟶ U) :
    PreservesFiniteColimits
      (SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g

section AnyDerivedCategory

variable [HasDerivedCategory.{d}
  (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- **A morphism of `D(O)` out of the monoidal unit, read as a morphism between the images of two
complexes.** For K-flat `ℳ` and `𝒩`, the identifications of the monoidal unit of `D(O)` with
`Q(O[0])` and of `Q(ℳ) ⊗^L Q(𝒩)` with `Q(Tot(ℳ ⊗ 𝒩))` turn `η : 𝟙 ⟶ Q(ℳ) ⊗^L Q(𝒩)` into a morphism
`Q(O[0]) ⟶ Q(Tot(ℳ ⊗ 𝒩))`. -/
def coevaluationUnitHom
    (Mc Nc : DCAG.SheafOfModules.DerivedMonoidal.Complexes X.O)
    (hM : DCAG.SheafOfModules.DerivedMonoidal.KFlat X.O Mc)
    (hN : DCAG.SheafOfModules.DerivedMonoidal.KFlat X.O Nc)
    (η : letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.O
      𝟙_ (DCAG.SheafOfModules.DerivedMonoidal.DerivedModules X.O) ⟶
        DerivedCategory.Q.obj Mc ⊗ DerivedCategory.Q.obj Nc) :
    DerivedCategory.Q.obj (structureSheafComplex X) ⟶
      DerivedCategory.Q.obj
        ((Mc ⊗ Nc : DCAG.SheafOfModules.DerivedMonoidal.Complexes X.O)) :=
  letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.O
  (DCAG.SheafOfModules.DerivedMonoidal.symmetricMonoidalDerived X.O).unitIso.inv ≫ η ≫
    ((DCAG.SheafOfModules.DerivedMonoidal.symmetricMonoidalDerived X.O).comparison
      Mc Nc hM hN).hom

end AnyDerivedCategory

end AlgebraicGeometry.RingedSite

end
