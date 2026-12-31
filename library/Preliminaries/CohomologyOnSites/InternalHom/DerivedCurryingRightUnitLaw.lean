/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingRightUnitLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CurryingRightUnitLaw
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingNaturality

/-!
# The derived currying isomorphism for the structure sheaf in the second variable

Let `X` be a ringed site, let `A` be a complex of `O`-modules and let `I` be a K-injective complex.
Under `RSheafHom(O, I) ≅ I` the isomorphism `RSheafHom(A, RSheafHom(O, I)) ≅ RSheafHom(A ⊗ᴸ O, I)`
is the class of the morphism of internal Hom complexes that `Tot(A ⊗ O) ≅ A` induces.

## Main results

* `AlgebraicGeometry.RingedSite.homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso'`: this
  description.

## References

* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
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

/-! ### Two identities in an arbitrary category -/

/-- If `A.hom = c.hom ≫ q.hom` for isomorphisms `A`, `c` and `q`, then
`A.inv ≫ c.hom = q.inv`. -/
private lemma inv_comp_eq_inv_of_hom_eq {D : Type*} [Category D] {a b m : D}
    (A : a ≅ b) (c : a ≅ m) (q : m ≅ b) (h : A.hom = c.hom ≫ q.hom) :
    A.inv ≫ c.hom = q.inv := by
  rw [Iso.inv_comp_eq, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For a functor `G`, `G.map f ≫ (G.map g ≫ h) ≫ k = G.map (f ≫ g) ≫ h ≫ k`. -/
private lemma map_comp_paste {D E : Type*} [Category D] [Category E] (G : D ⥤ E)
    {a b c : D} {p q : E} (f : a ⟶ b) (g : b ⟶ c) (h : G.obj c ⟶ p) (k : p ⟶ q) :
    G.map f ≫ (G.map g ≫ h) ≫ k = G.map (f ≫ g) ≫ h ≫ k := by
  simp

variable (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-! ### The structure sheaf in the second variable -/

/-- Let `A` be a complex and `I` a K-injective complex. The composite `RSheafHom(A, I) ≅
RSheafHom(A, RSheafHom(O, I)) ≅ RSheafHom(A ⊗ᴸ O, I)` is the class of the morphism `SheafHom(A, I) ⟶
SheafHom(Tot(A ⊗ O), I)` that `Tot(A ⊗ O) ≅ A` induces. -/
theorem homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso'
    (hO : DCAG.SheafOfModules.IsKFlat X.O (structureSheafComplex X)) [I.IsKInjective] :
    (derivedSheafHomComparison X A I).inv ≫
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
            (derivedStructureSheafHomIso X (DerivedCategory.Q.obj I)).inv ≫
          (derivedCurryIso X (DerivedCategory.Q.obj A) (derivedStructureSheaf X)
              (DerivedCategory.Q.obj I)).hom ≫
            (tensorHomRepresentativeIso X A (structureSheafComplex X) I hO).hom =
      DerivedCategory.Q.map
        (homMap X (structureSheafComplexTensorRightIso X A).hom (𝟙 I)) := by
  have := isKInjective_sheafHomComplex_of_isKFlat X (structureSheafComplex X) I hO
  have hiterhom : (iteratedHomRepresentativeIso X A (structureSheafComplex X) I hO).hom =
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
          (derivedSheafHomComparison X (structureSheafComplex X) I).hom ≫
        (derivedSheafHomComparison X A
          (sheafHomComplex X (structureSheafComplex X) I).obj).hom := rfl
  have hd : (derivedStructureSheafHomIso X (DerivedCategory.Q.obj I)).inv ≫
        (derivedSheafHomComparison X (structureSheafComplex X) I).hom =
      DerivedCategory.Q.map (structureSheafHomIso X I).inv :=
    inv_comp_eq_inv_of_hom_eq _ _ (DerivedCategory.Q.mapIso (structureSheafHomIso X I))
      (derivedStructureSheafHomIso_model X I)
  have hnat := derivedSheafHomComparison_naturality X (𝟙 A) (structureSheafHomIso X I).inv
  rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at hnat
  refine (Iso.inv_comp_eq _).2 ?_
  rw [derivedCurryIso_comparison X A (structureSheafComplex X) I hO, hiterhom]
  refine Eq.trans (map_comp_paste _ _ _ _ _) ?_
  rw [hd]
  rw [reassoc_of% hnat, ← CategoryTheory.Functor.map_comp,
    homMap_structureSheafHomIso_inv_comp_sheafHomTensorCurryIso' X A I]

end AlgebraicGeometry.RingedSite

end
