/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BrownRepresentability
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# Cartesian objects in the derived category of modules on a category

Let `C` be a category viewed as a site with the chaotic topology and let `O` be a sheaf of rings
on `C`, that is a functor `O : Cᵒᵖ ⥤ RingCat`. An object `K` of `D(O)` is *cartesian* when for
every morphism `U → V` of `C` the canonical map `RΓ(V, K) ⊗^L_{O(V)} O(U) ⟶ RΓ(U, K)` is an
isomorphism in `D(O(U))`. The cartesian objects form the full subcategory `QC(O) ⊆ D(O)`.

Tag 0H0R expresses this condition relative to a datum
`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.BaseChangeData O`, which records, for every
restriction homomorphism `O(V) → O(U)`, the derived base change `- ⊗^L_{O(V)} O(U)`
characterized as the left adjoint of derived restriction of scalars, together with its
functoriality isomorphism. This file supplies that datum, so that the cartesian condition and the
subcategory `QC(O)` depend on `O` alone.

## Implementation notes

Derived base change along a ring homomorphism is the total left derived functor of extension of
scalars, which `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars` builds from
K-flat resolutions, and `derivedExtensionScalarsAdjunction` exhibits as the left adjoint of
derived restriction of scalars. Both are available for homomorphisms of *commutative* rings only,
extension of scalars along a homomorphism of general rings being absent from the ambient library.
Accordingly `canonicalBaseChangeData` carries the hypothesis that every section ring `O(U)` is
commutative, which is the standing convention of the source;
`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.BaseChangeData O` itself is used verbatim,
with `O : Cᵒᵖ ⥤ RingCat` as there.

The functoriality isomorphism is not constructed by hand: derived base change along `a ≫ b` and
the composite of the derived base changes along `a` and `b` are left adjoints of derived
restriction along `a ≫ b` and of the composite of the derived restrictions, and those two right
adjoints are isomorphic because restriction of scalars along a composite of ring homomorphisms is
the composite of the restrictions. Conjugating that isomorphism of right adjoints
(`CategoryTheory.conjugateIsoEquiv`) produces the isomorphism of left adjoints. Transporting the
isomorphism of restriction functors from module categories to derived categories uses that an
exact functor's descent to derived categories is a localization lift, so two such descents with
isomorphic sources are isomorphic.

### Universes

The module universe of every object named below is the one fixed by
`Preliminaries.CohomologyOnSites.ModulesOnACategory.BrownRepresentability`:
`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.DMod O` is the derived category of
`PresheafOfModules.{max u v r w} O`, and
`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.RGamma O U` lands in
`DerivedCategory (ModuleCat.{max u v r w} (O.obj U))`. So with the structure sheaf taken at
`RingCat.{0}` and the modules at `w = 0`, the coefficient module universe is `max u v`, the
maximum of the two site universes. This is why the explicit `ModuleCat.{max u v}` and
`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.*.{0}` annotations appear: they name the
universes the dependency determines, and none of them is a choice made in this file.

## References

* [Stacks Project, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
* [Stacks Project, Tag 0H0R](https://stacks.math.columbia.edu/tag/0H0R)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open DCAG.DerivedCategoryComparisons (mapDerivedCategoryIsoOfNatIso mapDerivedCategoryCompIso
  mapDerivedCategoryCompIso_inv_app_Q)

universe r u v w

namespace DCAG.ModulesOnACategory.CartesianObjects

attribute [local instance] HasDerivedCategory.standard

section Generalities

/-- The commutative ring structure on a ring object whose multiplication is commutative. It is an
`abbrev` so that instance search sees through it when it is introduced by `letI`, and its
underlying ring structure is the given one. -/
abbrev commRingOfComm (R : RingCat.{r}) (hR : ∀ x y : R, x * y = y * x) : CommRing R :=
  { (inferInstance : Ring R) with mul_comm := hR }

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})

/-- Derived restriction of scalars along a composite is the composite of derived restrictions:
restriction of scalars along `(O.map b) ∘ (O.map a)` is restriction along `O.map b` followed by
restriction along `O.map a`, and that isomorphism descends to the derived categories. -/
def dRestrictCompIso {U V W : Cᵒᵖ} (a : W ⟶ V) (b : V ⟶ U) :
    DCAG.ModulesOnACategory.QuasiCoherentEquivalence.DRestrict.{w} O b ⋙
      DCAG.ModulesOnACategory.QuasiCoherentEquivalence.DRestrict.{w} O a ≅
      DCAG.ModulesOnACategory.QuasiCoherentEquivalence.DRestrict.{w} O (a ≫ b) :=
  (mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{max u v r w} (O.map b).hom)
      (ModuleCat.restrictScalars.{max u v r w} (O.map a).hom)).symm ≪≫
    (mapDerivedCategoryIsoOfNatIso _ _
      (ModuleCat.restrictScalarsComp'.{max u v r w} (O.map a).hom (O.map b).hom
        (O.map (a ≫ b)).hom (by rw [O.map_comp]; rfl))).symm

end Generalities

end DCAG.ModulesOnACategory.CartesianObjects

end
