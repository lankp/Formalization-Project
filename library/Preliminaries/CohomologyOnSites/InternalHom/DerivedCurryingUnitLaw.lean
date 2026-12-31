/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingUnitLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingUnitLaw
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The derived currying isomorphism for `K = O[0]`

Let `X` be a ringed site. The isomorphisms `RSheafHom(O[0], Z) ≅ Z` and `Tot(O[0] ⊗ L) ≅ L` are
compatible with the isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)`.

## Main results

* `AlgebraicGeometry.RingedSite.derivedStructureSheafHomIso_inv_comp_derivedCurryIso'`: this
  compatibility, for a K-flat complex `L` and a K-injective complex `I`.

## References

* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The composition `u ≫ (v ≫ p) ≫ q` for a retraction `v` of `u`. -/
private lemma inv_hom_comp_assoc {D : Type*} [Category* D] {a b c e : D}
    (u : a ⟶ b) (v : b ⟶ a) (huv : u ≫ v = 𝟙 a) (p : a ⟶ c) (q : c ⟶ e) :
    u ≫ (v ≫ p) ≫ q = p ≫ q := by
  rw [← Category.assoc u, ← Category.assoc, huv, Category.id_comp]

variable (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- For a K-flat complex `L` and a K-injective complex `I`, the composition
`SheafHom(L, I) ≅ RSheafHom(O[0], RSheafHom(L, I)) ≅ RSheafHom(O[0] ⊗ᴸ L, I)` and
`RSheafHom(O[0] ⊗ᴸ L, I) ≅ SheafHom(Tot(O[0] ⊗ L), I)` is induced by `Tot(O[0] ⊗ L) ≅ L`. -/
theorem derivedStructureSheafHomIso_inv_comp_derivedCurryIso'
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) [I.IsKInjective] :
    (derivedStructureSheafHomIso X
          (DerivedCategory.Q.obj (sheafHomComplex X L I).obj)).inv ≫
        ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map
            (derivedSheafHomComparison X L I).inv ≫
          (derivedCurryIso X (derivedStructureSheaf X) (DerivedCategory.Q.obj L)
              (DerivedCategory.Q.obj I)).hom ≫
            (tensorHomRepresentativeIso X (structureSheafComplex X) L I hL).hom =
      DerivedCategory.Q.map (homMap X (structureSheafComplexTensorLeftIso X L).hom (𝟙 I)) := by
  have := isKInjective_sheafHomComplex_of_isKFlat X L I hL
  have hiterhom : (iteratedHomRepresentativeIso X (structureSheafComplex X) L I hL).hom =
      ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map
          (derivedSheafHomComparison X L I).hom ≫
        (derivedSheafHomComparison X (structureSheafComplex X)
          (sheafHomComplex X L I).obj).hom := rfl
  have hcurry : structureSheafHomEvaluation X (sheafHomComplex X L I).obj ≫
      homMap X (structureSheafComplexTensorLeftIso X L).hom (𝟙 I) =
        (sheafHomTensorCurryIso X (structureSheafComplex X) L I).hom := by
    rw [← structureSheafHomIso_inv_comp_sheafHomTensorCurryIso' X L I, ← Category.assoc,
      show structureSheafHomEvaluation X (sheafHomComplex X L I).obj =
        (structureSheafHomIso X (sheafHomComplex X L I).obj).hom from rfl,
      Iso.hom_inv_id, Category.id_comp]
  refine (Iso.inv_comp_eq _).2 ?_
  rw [derivedCurryIso_comparison X (structureSheafComplex X) L I hL, hiterhom]
  refine Eq.trans (inv_hom_comp_assoc _ _
    ((derivedSheafHomComparison X L I).inv_hom_id_map
      ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X)))) _ _) ?_
  rw [derivedStructureSheafHomIso_model X (sheafHomComplex X L I).obj, Category.assoc,
    ← CategoryTheory.Functor.map_comp, hcurry]

end AlgebraicGeometry.RingedSite

end
