/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Ext.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction

/-!
# The unit of an adjunction on derived categories

An adjunction `P ⊣ Q` of exact functors induces an adjunction on derived categories. Its unit is
invertible at every object at whose cohomology the unit of `P ⊣ Q` is invertible.

## Main results

* `Dualizing.PowerTorsionBaseChange.mapDerivedAdjunction_unit_isIso`: the criterion for the unit.

## References

* [Stacks Project, Tag 05EH](https://stacks.math.columbia.edu/tag/05EH)
* [Stacks Project, Tag 05E9](https://stacks.math.columbia.edu/tag/05E9)
* [Stacks Project, Tag 0AM0](https://stacks.math.columbia.edu/tag/0AM0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped ChangeOfRings

universe w u₁ u₂ v u

namespace Dualizing.PowerTorsionBaseChange

attribute [local instance] HasDerivedCategory.standard

section FlatBaseChange

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {E : Type*} [Category E] [Abelian E] [HasDerivedCategory E]

variable {P : C ⥤ E} {Q : E ⥤ C} [P.Additive] [Q.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

omit [HasDerivedCategory C] [HasDerivedCategory E] in
/-- Let `P ⊣ Q` be an adjunction of exact functors with invertible unit at `Hⁱ(K)`. Then the unit at
the complex `K` is an isomorphism on cohomology in degree `i`. -/
lemma homologyMap_unit_isIso (adj : P ⊣ Q) (K : CochainComplex C ℤ) (i : ℤ)
    (hi : IsIso (adj.unit.app
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).obj K))) :
    IsIso ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).map
      ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K)) := by
  let S := K.sc i
  have : PreservesFiniteLimits (P ⋙ Q) := comp_preservesFiniteLimits P Q
  have : PreservesFiniteColimits (P ⋙ Q) := comp_preservesFiniteColimits P Q
  change IsIso (ShortComplex.homologyMap ((K.sc i).mapNatTrans adj.unit))
  rw [ShortComplex.homologyMap_mapNatTrans]
  have : IsIso ((S.mapHomologyIso (𝟭 C)).hom) := inferInstance
  have : IsIso (adj.unit.app S.homology) := hi
  have : IsIso ((S.mapHomologyIso (P ⋙ Q)).inv) := inferInstance
  infer_instance

/-- If the unit of an adjunction of exact functors is invertible at the cohomology of a complex `K`,
then the unit of the adjunction of derived categories is invertible at `K`. -/
lemma mapDerivedAdjunction_unit_app_isIso (adj : P ⊣ Q) (K : CochainComplex C ℤ)
    (hη : ∀ i, IsIso (adj.unit.app
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).obj K))) :
    IsIso (adj.mapDerivedCategory.unit.app (DerivedCategory.Q.obj K)) := by
  let η := (adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K
  have hq : HomologicalComplex.quasiIso C (ComplexShape.up ℤ) η := by
    rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact homologyMap_unit_isIso adj K i (hη i)
  have hηQ : IsIso (DerivedCategory.Q.map η) :=
    (Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))) η hq
  rw [Adjunction.mapDerivedCategory, Adjunction.localization_unit_app]
  infer_instance

/-- If the unit of an adjunction of exact functors is invertible at the cohomology of an object of
the derived category, then the unit of the adjunction of derived categories is invertible at this
object. -/
lemma mapDerivedAdjunction_unit_isIso (adj : P ⊣ Q) (X : DerivedCategory C)
    (hη : ∀ i, IsIso (adj.unit.app ((DerivedCategory.homologyFunctor C i).obj X))) :
    IsIso (adj.mapDerivedCategory.unit.app X) :=
  let e := DerivedCategory.Q.objObjPreimageIso X
  (NatTrans.isIso_app_iff_of_iso _ e).mp (mapDerivedAdjunction_unit_app_isIso adj _ fun i ↦
    (NatTrans.isIso_app_iff_of_iso _ (((DerivedCategory.homologyFunctorFactors C i).app _).symm ≪≫
      (DerivedCategory.homologyFunctor C i).mapIso e)).mpr (hη i))

end FlatBaseChange

end Dualizing.PowerTorsionBaseChange
