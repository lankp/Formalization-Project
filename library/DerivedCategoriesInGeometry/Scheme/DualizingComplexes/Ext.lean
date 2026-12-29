/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Ext.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction

/-!
# Ext from a power-torsion module is unchanged by flat base change

Let `A → B` be a flat ring map and let `I ⊆ A` be a finitely generated ideal such that
`A/I → B/IB` is an isomorphism. Then, for every object `K` of `D(A)` whose cohomology modules
are `I`-power torsion and every object `X` of `D(A)`, derived extension of scalars induces a
bijection `Hom_{D(A)}(K, X) ≃ Hom_{D(B)}(K ⊗ᴸ_A B, X ⊗ᴸ_A B)`. Taking `K` and `X` to be
modules placed in degree zero and their shifts gives the isomorphism
`Ext^i_A(M, N) ≅ Ext^i_B(M ⊗_A B, N ⊗_A B)` for `M` an `I`-power torsion module.

The proof runs through the coreflection of `D(A)` onto the objects with `I`-power-torsion
cohomology, which is built by iterating, over a finite generating set `f₁, …, f_r` of `I`, the
fibre of the localization map `X ⟶ X[1/f_j]`. Three things make the argument work: an object of
`D(A)` has `I`-power-torsion cohomology exactly when all its localizations `X[1/f_j]` vanish;
a morphism from such an object into an `f`-local object vanishes; and `- ⊗_A B` carries
`f`-local modules to `f`-local modules, since it preserves invertibility of multiplication by
`f`. Consequently the coreflection `Y ⟶ X` stays a coreflection after applying
`- ⊗ᴸ_A B` viewed in `D(A)`, while on `Y` itself the unit `Y ⟶ (Y ⊗ᴸ_A B)_A` is already an
isomorphism because `Y` is `I`-power torsion — this last point is where flatness and the
isomorphism `A/I ≅ B/IB` enter, through Stacks 05E9.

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

/-! ### Natural transformations out of the identity on derived categories

The degreewise unit of an exact endofunctor, the unit it induces on the derived category, the
comparison between the two, the transport of invertibility along an isomorphism, and the
vanishing criteria are *not* declared here. They are the repository's canonical declarations in
`DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection`. The four names
that consumers
already address through this namespace are re-exported below, so that
`Dualizing.PowerTorsionBaseChange.derivedUnit` and `Dualizing.Coreflection.derivedUnit` are one
constant rather than two; the remaining ones are used here under their canonical names.

A second copy of each here would be content-identical but a distinct constant, and the results
proved here would then not compose with the other consumers of the coreflection. -/

export Dualizing.Coreflection (complexUnit derivedUnit derivedUnit_app_Q isIso_app_of_iso)

/-! ### Derived extension and restriction of scalars along a flat map -/

section FlatBaseChange

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {E : Type*} [Category E] [Abelian E] [HasDerivedCategory E]

/-- The unit of an adjunction is invertible at an object as soon as it is invertible at an
isomorphic one. -/
lemma adjunction_unit_isIso_of_iso {C' E' : Type*} [Category C'] [Category E']
    {P : C' ⥤ E'} {Q : E' ⥤ C'} (adj : P ⊣ Q) {M N : C'}
    (e : M ≅ N) (hη : IsIso (adj.unit.app N)) : IsIso (adj.unit.app M) :=
  isIso_app_of_iso adj.unit e hη

variable {P : C ⥤ E} {Q : E ⥤ C} [P.Additive] [Q.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

omit [HasDerivedCategory C] [HasDerivedCategory E] in
/-- The unit of an adjunction of exact functors, read degreewise on complexes, is a
quasi-isomorphism in each degree where the unit inverts the cohomology. -/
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

/-- The unit of the derived adjunction is invertible on the image of `Q` at a complex whose
cohomology the unit already inverts. -/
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

/-- The unit of the derived adjunction is invertible at an object whose cohomology the unit
already inverts. -/
lemma mapDerivedAdjunction_unit_isIso (adj : P ⊣ Q) (X : DerivedCategory C)
    (hη : ∀ i, IsIso (adj.unit.app ((DerivedCategory.homologyFunctor C i).obj X))) :
    IsIso (adj.mapDerivedCategory.unit.app X) := by
  let K := DerivedCategory.Q.objPreimage X
  let e := DerivedCategory.Q.objObjPreimageIso X
  have hηK : ∀ i, IsIso (adj.unit.app
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).obj K)) := by
    intro i
    have h1 : IsIso (adj.unit.app ((DerivedCategory.homologyFunctor C i).obj
        (DerivedCategory.Q.obj K))) :=
      adjunction_unit_isIso_of_iso adj ((DerivedCategory.homologyFunctor C i).mapIso e) (hη i)
    exact adjunction_unit_isIso_of_iso adj
      ((DerivedCategory.homologyFunctorFactors C i).app K).symm h1
  exact adjunction_unit_isIso_of_iso adj.mapDerivedCategory e.symm
    (mapDerivedAdjunction_unit_app_isIso adj K hηK)

end FlatBaseChange

end Dualizing.PowerTorsionBaseChange
