/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedCoherent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.HomologicalAlgebra.DerivedCoherent.SerreClass
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import SchemeTheory.ConstructionsOfSchemes.DerivedCoherent.ExactFunctor
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Bounded above coherent complexes and quasi-coherent cohomology

Let `X` be a Noetherian scheme.  The exact inclusion of the coherent `𝒪_X`-modules into the
quasi-coherent ones induces a functor `D⁻(Coh(𝒪_X)) ⥤ D(QCoh(𝒪_X))`, which is fully faithful.  The
coherent modules are a Serre class in `QCoh(𝒪_X)`, and every epimorphism from a quasi-coherent
module onto a coherent one is still an epimorphism on some coherent submodule, so this is a case of
the full faithfulness of `D⁻(𝒜) ⥤ D(ℬ)` for such Serre subcategories
(`CategoryTheory.ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory`, [Stacks, Tags
0FCL, 0FDA]).

## Main definitions

* `AlgebraicGeometry.coherentToSerreSubcategoryEquivalence`: `Coh(𝒪_X)` is equivalent to the full
  subcategory of coherent objects of `QCoh(𝒪_X)`.
* `AlgebraicGeometry.coherentDerivedMinusInclusion`: the functor `D⁻(Coh(𝒪_X)) ⥤ D(QCoh(𝒪_X))`.

## Main results

* `AlgebraicGeometry.full_coherentDerivedMinusInclusion`,
  `AlgebraicGeometry.faithful_coherentDerivedMinusInclusion`: the functor is fully faithful.

## References

* [Stacks Project, Tag 0FCL](https://stacks.math.columbia.edu/tag/0FCL)
* [Stacks Project, Tag 0FDA](https://stacks.math.columbia.edu/tag/0FDA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-- The inclusion `Coh(𝒪_X) ⥤ QCoh(𝒪_X)`, as a functor to the full subcategory of the coherent
objects of `QCoh(𝒪_X)`. -/
def coherentToSerreSubcategory :
    SheafOfModules.CoherentModules X.ringCatSheaf ⥤ (coherentInQuasicoherent X).FullSubcategory :=
  (coherentInQuasicoherent X).lift (coherentToQuasicoherent X) fun M ↦ M.property

/-- `coherentToSerreSubcategory` is full. -/
instance full_coherentToSerreSubcategory : (coherentToSerreSubcategory X).Full where
  map_surjective f := ⟨ObjectProperty.homMk f.hom.hom, ObjectProperty.hom_ext _ rfl⟩

/-- `coherentToSerreSubcategory` is faithful. -/
instance faithful_coherentToSerreSubcategory : (coherentToSerreSubcategory X).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (congrArg (fun q ↦ q.hom.hom) h)

/-- `coherentToSerreSubcategory` is essentially surjective. -/
instance essSurj_coherentToSerreSubcategory : (coherentToSerreSubcategory X).EssSurj where
  mem_essImage Y := ⟨⟨Y.obj.obj, Y.property⟩, ⟨ObjectProperty.isoMk
    (coherentInQuasicoherent X) (ObjectProperty.isoMk
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) (Iso.refl Y.obj.obj))⟩⟩

/-- `coherentToSerreSubcategory` is an equivalence of categories. -/
instance isEquivalence_coherentToSerreSubcategory :
    (coherentToSerreSubcategory X).IsEquivalence := {}

/-- **The equivalence between `Coh(𝒪_X)` and the full subcategory of the coherent objects of
`QCoh(𝒪_X)`.** -/
def coherentToSerreSubcategoryEquivalence [IsLocallyNoetherian X] :
    SheafOfModules.CoherentModules X.ringCatSheaf ≌ (coherentInQuasicoherent X).FullSubcategory :=
  (coherentToSerreSubcategory X).asEquivalence

/-- The equivalence of `Coh(𝒪_X)` with the coherent objects of `QCoh(𝒪_X)` is additive. -/
instance additive_coherentToSerreSubcategoryEquivalence [IsLocallyNoetherian X] :
    (coherentToSerreSubcategoryEquivalence X).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The functor `D(Coh(𝒪_X)) ⥤ D(Coh ⊆ QCoh(𝒪_X))` induced on derived categories by
`AlgebraicGeometry.coherentToSerreSubcategory`. -/
def coherentDerivedToSerre [IsLocallyNoetherian X] :
    DerivedCategory (SheafOfModules.CoherentModules X.ringCatSheaf) ⥤
      DerivedCategory (coherentInQuasicoherent X).FullSubcategory :=
  (coherentToSerreSubcategoryEquivalence X).functor.mapDerivedCategory

/-- `coherentDerivedToSerre` is an equivalence of categories. -/
instance isEquivalence_coherentDerivedToSerre [IsLocallyNoetherian X] :
    (coherentDerivedToSerre X).IsEquivalence :=
  DCAG.Injectives.mapDerivedCategory_isEquivalence _

/-- `coherentDerivedToSerre` preserves and reflects the objects with cohomology in degrees `≤ n`. -/
lemma isLE_coherentDerivedToSerre_obj_iff [IsLocallyNoetherian X]
    (K : DerivedCategory (SheafOfModules.CoherentModules X.ringCatSheaf)) (n : ℤ) :
    ((coherentDerivedToSerre X).obj K).IsLE n ↔ K.IsLE n :=
  Functor.isLE_mapDerivedCategory_obj_iff (coherentToSerreSubcategoryEquivalence X) K n

/-- The inverse image under `coherentDerivedToSerre` of the bounded above objects of
`D(Coh ⊆ QCoh(𝒪_X))` consists of the bounded above objects of `D(Coh(𝒪_X))`. -/
lemma inverseImage_minus_coherentDerivedToSerre [IsLocallyNoetherian X] :
    (DerivedCategory.TStructure.t
        (C := (coherentInQuasicoherent X).FullSubcategory)).minus.inverseImage
      (coherentDerivedToSerre X) =
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.CoherentModules X.ringCatSheaf)).minus := by
  ext K
  exact exists_congr fun n ↦ isLE_coherentDerivedToSerre_obj_iff X K n

/-- The equivalence `D⁻(Coh(𝒪_X)) ≌ D⁻(Coh ⊆ QCoh(𝒪_X))` of bounded above derived categories
induced by `AlgebraicGeometry.coherentToSerreSubcategory`. -/
def coherentDerivedMinusToSerre [IsLocallyNoetherian X] :
    DerivedCategory.Minus (SheafOfModules.CoherentModules X.ringCatSheaf) ≌
      DerivedCategory.Minus (coherentInQuasicoherent X).FullSubcategory :=
  Equivalence.congrFullSubcategory (coherentDerivedToSerre X).asEquivalence
    (inverseImage_minus_coherentDerivedToSerre X)

/-- The inclusion of the coherent objects of `QCoh(𝒪_X)` into `QCoh(𝒪_X)` is left exact. -/
instance preservesFiniteLimits_coherentInQuasicoherentι [IsLocallyNoetherian X] :
    PreservesFiniteLimits (coherentInQuasicoherent X).ι :=
  ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _

/-- The inclusion of the coherent objects of `QCoh(𝒪_X)` into `QCoh(𝒪_X)` is right exact. -/
instance preservesFiniteColimits_coherentInQuasicoherentι [IsLocallyNoetherian X] :
    PreservesFiniteColimits (coherentInQuasicoherent X).ι :=
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _

/-- The inclusion of the coherent objects of `QCoh(𝒪_X)` into `QCoh(𝒪_X)` is additive. -/
instance additive_coherentInQuasicoherentι [IsLocallyNoetherian X] :
    (coherentInQuasicoherent X).ι.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- **The functor `D⁻(Coh(𝒪_X)) ⥤ D(QCoh(𝒪_X))`** induced by the inclusion `Coh(𝒪_X) ⥤ QCoh(𝒪_X)`.
See also [Stacks, Tag 0FDA]. -/
def coherentDerivedMinusInclusion [IsLocallyNoetherian X] :
    DerivedCategory.Minus (SheafOfModules.CoherentModules X.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  DerivedCategory.Minus.ι ⋙ (coherentToQuasicoherent X).mapDerivedCategory

/-- `coherentDerivedMinusInclusion` is the equivalence `D⁻(Coh(𝒪_X)) ≌ D⁻(Coh ⊆ QCoh(𝒪_X))`
followed by the derived functor of the inclusion of the coherent objects of `QCoh(𝒪_X)`. -/
def coherentDerivedMinusComparisonIso [IsLocallyNoetherian X] :
    (coherentDerivedMinusToSerre X).functor ⋙
        (DerivedCategory.Minus.ι ⋙ (coherentInQuasicoherent X).ι.mapDerivedCategory) ≅
      coherentDerivedMinusInclusion X :=
  Functor.isoWhiskerLeft DerivedCategory.Minus.ι
    (Dualizing.mapDerivedCategoryCompNatIso
      (F := (coherentToSerreSubcategoryEquivalence X).functor)
      (G := (coherentInQuasicoherent X).ι) (H := coherentToQuasicoherent X) (Iso.refl _))

/-- **The functor `D⁻(Coh(𝒪_X)) ⥤ D(QCoh(𝒪_X))` is full** for a Noetherian scheme `X`.  See also
[Stacks, Tag 0FCL]. -/
instance full_coherentDerivedMinusInclusion [IsNoetherian X] :
    (coherentDerivedMinusInclusion X).Full :=
  have := (ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory
    (coherentInQuasicoherent X) (exists_coherent_epi_comp X)).1
  Functor.Full.of_iso (coherentDerivedMinusComparisonIso X)

/-- **The functor `D⁻(Coh(𝒪_X)) ⥤ D(QCoh(𝒪_X))` is faithful** for a Noetherian scheme `X`.  See also
[Stacks, Tag 0FCL]. -/
instance faithful_coherentDerivedMinusInclusion [IsNoetherian X] :
    (coherentDerivedMinusInclusion X).Faithful :=
  have := (ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory
    (coherentInQuasicoherent X) (exists_coherent_epi_comp X)).2.1
  Functor.Faithful.of_iso (coherentDerivedMinusComparisonIso X)

end AlgebraicGeometry

end
