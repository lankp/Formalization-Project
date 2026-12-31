/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherentRelative/StrictlyPerfectRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StructureSheafSpelling
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of a strictly perfect complex along an open immersion

The restriction along an open immersion of schemes is exact and takes the structure sheaf to the
structure sheaf.  So it preserves strictly perfect complexes and strictly perfect approximations.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect_restrictFunctor`: the restriction of a
  strictly perfect complex is strictly perfect.
* `AlgebraicGeometry.Scheme.Modules.exists_approximation_restrictFunctor`: the restriction of a
  complex with a strictly perfect approximation has one.

## Implementation notes

`DCAG.StrictlyPerfect.OXMod X.toRingedSpace` and `AlgebraicGeometry.Scheme.Modules X` are equal by
definition, but instance search does not see this.  The instances on the restriction functor are
therefore given as terms.

## References

* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

open StrictlyPerfect

/-- The restriction of a strictly perfect complex along an open immersion of schemes is strictly
perfect. -/
theorem isStrictlyPerfect_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {E : CochainComplex (OXMod.{u, u} Y.toRingedSpace) ℤ} (hE : IsStrictlyPerfect E) :
    IsStrictlyPerfect (X := X.toRingedSpace)
      (((restrictFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) :=
  @isStrictlyPerfect_map Y.toRingedSpace X.toRingedSpace (restrictFunctor f)
    (additive_restrictFunctor f) (restrictUnitIso f) E hE

/-- The restriction along an open immersion preserves isomorphisms on cohomology in a given degree.
-/
theorem isIso_homologyMap_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {P Q : CochainComplex (OXMod.{u, u} Y.toRingedSpace) ℤ} (β : P ⟶ Q) (j : ℤ)
    (h : IsIso (HomologicalComplex.homologyMap β j)) :
    IsIso (HomologicalComplex.homologyMap
      (((restrictFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).map β) j) :=
  @isIso_homologyMap_mapHomologicalComplex _ _ _ _ _ _ (restrictFunctor f)
    (additive_restrictFunctor f) (restrictFunctor_preservesFiniteLimits f)
    (inferInstance : PreservesFiniteColimits (restrictFunctor f)) P Q β j h

/-- The restriction along an open immersion preserves epimorphisms on cohomology in a given degree.
-/
theorem epi_homologyMap_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {P Q : CochainComplex (OXMod.{u, u} Y.toRingedSpace) ℤ} (β : P ⟶ Q) (j : ℤ)
    (h : Epi (HomologicalComplex.homologyMap β j)) :
    Epi (HomologicalComplex.homologyMap
      (((restrictFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).map β) j) :=
  @epi_homologyMap_mapHomologicalComplex _ _ _ _ _ _ (restrictFunctor f)
    (additive_restrictFunctor f) (restrictFunctor_preservesFiniteLimits f)
    (inferInstance : PreservesFiniteColimits (restrictFunctor f)) P Q β j h

/-- Let `f : X ⟶ Y` be an open immersion and `P ⟶ A` a morphism from a strictly perfect complex on
`Y` that is an isomorphism on cohomology above degree `m` and an epimorphism in degree `m`.  Then a
complex `B` isomorphic to the restriction of `A` to `X` has such an approximation. -/
theorem exists_approximation_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {A : CochainComplex (OXMod.{u, u} Y.toRingedSpace) ℤ}
    {B : CochainComplex (OXMod.{u, u} X.toRingedSpace) ℤ}
    (e : ((restrictFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ≅ B) (m : ℤ)
    {P : CochainComplex (OXMod.{u, u} Y.toRingedSpace) ℤ} (hP : IsStrictlyPerfect P) (α : P ⟶ A)
    (hα : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hα₀ : Epi (HomologicalComplex.homologyMap α m)) :
    ∃ Q : CochainComplex (OXMod.{u, u} X.toRingedSpace) ℤ, IsStrictlyPerfect Q ∧
      ∃ β : Q ⟶ B, (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j)) ∧
        Epi (HomologicalComplex.homologyMap β m) :=
  ⟨((restrictFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    isStrictlyPerfect_restrictFunctor f hP,
    ((restrictFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫ e.hom,
    fun j hj => isIso_homologyMap_comp _ _ j
      (isIso_homologyMap_restrictFunctor f α j (hα j hj)) (isIso_homologyMap_of_iso e j),
    epi_homologyMap_comp _ _ m
      (epi_homologyMap_restrictFunctor f α m hα₀) (epi_homologyMap_of_iso e m)⟩

end AlgebraicGeometry.Scheme.Modules

end
