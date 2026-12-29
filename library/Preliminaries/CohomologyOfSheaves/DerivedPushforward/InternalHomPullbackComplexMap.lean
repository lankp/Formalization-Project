/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackComplexMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorMonoidalLift

/-!
# The cochain-level comparison of internal Hom complexes along a morphism of ringed spaces

Let `h : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces.  This file builds the canonical map

`h^*𝓗om^•_{𝒪_Y}(E, F) ⟶ 𝓗om^•_{𝒪_X}(h^*E, h^*F)`

of complexes of `𝒪_X`-modules, for cochain complexes `E`, `F` of `𝒪_Y`-modules.  It is the
abstract transpose construction that Tag 08I3 is built from —
`DCAG.Cohomology.DerivedInternalHomPullback.Transpose.homComparison` — instantiated at the
*monoidal closed structure on `Comp(Mod(𝒪))`* rather than at the derived categories, with the
monoidality comparison of Tag 01CD on total tensor complexes
(`DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexNatIso`) in place of the
monoidality comparison of Tag 079U.

## Nothing here is tagged

The map built here is a step of the *proof* of Tag 0GM7, not a clause of any published statement:
the published map is the derived one, `derivedPullbackSheafHomMap` of
`…DerivedPushforward.InternalHomPullbackMap`, which already carries `@[stacks 08I3]`.  So no
declaration below carries a tag.

## Relation to the Tag 0A8Z spelling

This comparison runs between the monoidal-closed internal homs `(ihom E).obj F`, not between the
internal Hom complexes `AlgebraicGeometry.RingedSite.sheafHomComplex` of Tag 0A8Z (see the
implementation notes below). The same recipe at the Tag 0A8Z complexes, `Transpose.homComparison`
at `sheafHomComplexBifunctor` with `AlgebraicGeometry.RingedSite.curryHomEquivPair` on both sides,
is `DCAG.Cohomology.DerivedInternalHomPullback.pullbackHomComplexMap` of
`Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackHomComplexMap`.
The map built here is the one at the monoidal-closed internal hom, the spelling its own
monoidality input is stated at.

## Implementation notes

*The instance seating, and the clash it avoids.*  Complexes of `𝒪`-modules carry several monoidal
and several closed structures, so neither is a global instance; the recipe for seating them is the
one in `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.TensorHomAdjunction`, and the
implementation notes there record why each instance of a ringed-space section has to be *applied
by name with its site written out* rather than synthesized: over `Opens X` the universe of the
site and the universe of the sections of `𝒪_X` coincide, and instance search then has to solve
`max ?u ?v =?= u` with both unknown.

Both monoidal structures here are taken from the `sheafTensor` development
(`SheafOfModules.monoidalCategorySheafTensor` on modules,
`DCAG.Cohomology.MonoidalComplexesOfModules.cochainComplexMonoidalCategory` on complexes).
The `Strict` structure `DCAG.SheafOfModules.Strict.monoidalCategoryCochainComplex` on complexes
is a different monoidal structure on the same category: seated next to `sheafTensor` on modules,
`CochainComplex.monoidalClosed` and the braiding `β_` land at the wrong structure.

*Why `tensorHomEquivComplex` is built from `ihom.adjunction` and the braiding.*  The abstract
transpose construction asks for a bijection `(A ⟶ hom(B, C)) ≃ (T(A, B) ⟶ C)` with the tensor
factor `B` on the *right*, whereas Mathlib's `ihom.adjunction B : tensorLeft B ⊣ ihom B` puts it
on the left.  The two are traded by the braiding, which is where the symmetry of `⊗_{𝒪_Z}` enters.

*The total tensor complex is the monoidal product on the nose — and the internal hom is NOT the
internal Hom complex of Tag 0A8Z.*  On the tensor side,
`(totalComplexPair (sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (K, L) = K ⊗ L` holds by `rfl`
(`totalComplexPair_obj_eq_tensorObj`), and `((Tensor.tensorComplex Z.sheaf).obj K).obj L` equals
`(totalComplexPair (sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (K, L)` by `rfl` as well, which is
what lets the comparison be stated at the uncurried pair functor that `pullbackTensorComplexNatIso`
is given at.

On the Hom side the corresponding statement is **false**.
`(MonoidalClosed.internalHom.obj (op K)).obj L = sheafHomComplex Z.sheaf K L` holds by `rfl`
only because `DCAG.Cohomology.SheafHomComplexCurrying.sheafHomComplex` is an
*abbreviation for `(ihom K).obj L`* — the very internal hom on the left.  It is **not** the
internal Hom complex `AlgebraicGeometry.RingedSite.sheafHomComplex` of Tag 0A8Z, which is a
different complex: `ihom` is a degreewise sheafification of a presheaf Hom, while the internal Hom
sheaf of Tag 03EM is already a sheaf.  Giving `pullbackSheafHomComplexMap h E F` the Tag 0A8Z type
`(pullbackComplex h).obj (RingedSite.sheafHomComplex (ringedSite Y.sheaf) E F).obj ⟶ …` is a
**type mismatch**, machine-checked.  So the comparison built here does *not* reach the Hom
complexes Tag 08DM is stated at: `DCAG.SheafOfModules.strictlyPerfectHomComparison` is stated at
`RingedSite.sheafHomComplex`, and the two developments are joined by no isomorphism of complexes —
`AlgebraicGeometry.RingedSite.ihomIsoInternalHomSheaf` identifies the two internal homs of single
sheaves of modules only, as the implementation notes of
`Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCurryingOnARingedSpace` record.

## References

* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
* [Stacks Project, Tag 0GM7](https://stacks.math.columbia.edu/tag/0GM7)
* [Stacks Project, Tag 0A8M](https://stacks.math.columbia.edu/tag/0A8M)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
* [Stacks Project, Tag 0C6I](https://stacks.math.columbia.edu/tag/0C6I)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped CategoryTheory.Prod DCAG.Topology.SheafTensorAdditiveOnOpens
open DCAG.Cohomology.DerivedPullbackTensor
namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

-- The pullback/pushforward development and the tensor-product development name the structure
-- sheaf of a ringed space differently, by `structureSheafRing` and by
-- `DCAG.SheafOfModules.Tensor.ringSheaf`; the two are the same sheaf of rings by `rfl`, and
-- every statement here mixes them, the degreewise pullback being named at one spelling and the
-- total tensor complex at the other.
attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

/-! ### The monoidal closed structure on `Comp(Mod(𝒪_Z))` -/

section Seating

variable (Z : RingedSpace.{u, u})

attribute [local instance] DCAG.Cohomology.DerivedPullbackTensor.monoidalModules
  DCAG.Cohomology.DerivedPullbackTensor.symmetricModules
  DCAG.Cohomology.DerivedPullbackTensor.monoidalPreadditiveModules
  DCAG.Cohomology.DerivedPullbackTensor.monoidalClosedModules

/-- `- ⊗_{𝒪_Z} 𝒢` commutes with colimits, named for the same reason. -/
local instance preservesColimitTensorRightSpace {T : Type*} [Category T]
    (F : T ⥤ AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)
    (N : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :
    PreservesColimit F (CategoryTheory.MonoidalCategory.tensorRight N) :=
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
    (J := Opens.grothendieckTopology Z.carrier) Z.sheaf F N

attribute [local instance] DCAG.Cohomology.DerivedPullbackTensor.hasTensorModules

/-- The left-bracketed triple graded tensor products are good. -/
local instance hasGoodTensor₁₂TensorSpace :
    ∀ A B D : GradedObject ℤ (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z),
      GradedObject.HasGoodTensor₁₂Tensor A B D := fun _ _ _ => inferInstance

/-- The right-bracketed triple graded tensor products are good. -/
local instance hasGoodTensorTensor₂₃Space :
    ∀ A B D : GradedObject ℤ (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z),
      GradedObject.HasGoodTensorTensor₂₃ A B D := fun _ _ _ => inferInstance

/-- A morphism out of a fourfold graded tensor product is determined on the summands. -/
local instance hasTensor₄ObjExtSpace :
    ∀ A B D E : GradedObject ℤ
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z),
      GradedObject.HasTensor₄ObjExt A B D E := fun _ _ _ _ => inferInstance

/-- The total complexes of the tensor double complexes exist. -/
local instance hasMapBifunctorSpace :
    ∀ K L : CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ,
      HomologicalComplex.HasMapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} Z.sheaf) (ComplexShape.up ℤ) :=
  fun _ _ => inferInstance

/-- The monoidal structure on `Comp(Mod(𝒪_Z))` whose tensor product is the total tensor complex.
Applied by name with its site written out, for the reason in the implementation notes; taking it
from the `Strict` development instead is the clash recorded there. -/
local instance monoidalComplexSpace :
    MonoidalCategory (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :=
  DCAG.Cohomology.MonoidalComplexesOfModules.cochainComplexMonoidalCategory
    (J := Opens.grothendieckTopology Z.carrier) Z.sheaf

/-- `Comp(Mod(𝒪_Z))` is monoidal closed, with internal hom the internal Hom complex of
Tag 0A8Z. -/
local instance monoidalClosedComplexSpace :
    MonoidalClosed (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :=
  CochainComplex.monoidalClosed
    (A := AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)

/-- The total tensor complex is symmetric, by the Koszul symmetry. -/
local instance symmetricComplexSpace :
    SymmetricCategory (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :=
  CochainComplex.symmetricCategory
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)

end Seating

end DCAG.Cohomology.DerivedInternalHomPullback

end
