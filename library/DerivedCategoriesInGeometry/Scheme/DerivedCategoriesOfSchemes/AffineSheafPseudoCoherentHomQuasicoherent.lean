/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineSheafPseudoCoherentHomQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePseudoCoherentHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology

/-!
# Derived internal Hom from a pseudo-coherent object on an affine scheme

Let `R` be a commutative ring and `E` a pseudo-coherent object of `D(𝒪_{Spec R})`. The functor
`Rℋom(E, -)` maps `D⁺_QCoh(𝒪_{Spec R})` to itself.

## Main results

*
  `derivedCategoryBPlus_affineDerivedSheafHom_of_isPseudoCoherent_of_derivedCategoryBPlus`

## References

* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 08E5](https://stacks.math.columbia.edu/tag/08E5)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- An object isomorphic to one of `D⁺_QCoh(𝒪_{Spec R})` is in `D⁺_QCoh(𝒪_{Spec R})`. -/
private theorem derivedCategoryBPlus_of_iso {R : CommRingCat.{u}}
    {X Y : DerivedCategory (Spec R).Modules} (e : X ≅ Y)
    (h : DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf) X) :
    DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf) Y :=
  (DerivedCategoryB.derivedCategoryBPlus_isClosedUnderIsomorphisms _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre (Spec R))).of_iso e h

/-- For a pseudo-coherent `E` in `D(𝒪_{Spec R})` and the object `F` associated with a bounded below
`L` in `D(R)`, `Rℋom(E, F)` is in `D⁺_QCoh(𝒪_{Spec R})`. -/
theorem derivedCategoryBPlus_affineDerivedSheafHom_of_isPseudoCoherent (R : CommRingCat.{u})
    (E : DerivedCategory (Spec R).Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := (Spec R).toRingedSpace) E)
    (L : DerivedCategory (ModuleCat.{u} R))
    (hL : DerivedCategoryB.IsBoundedBelow L) :
    DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj (op E)).obj
        ((tilde.functor R).mapDerivedCategory.obj L)) := by
  obtain ⟨K, ⟨eK⟩⟩ := exists_iso_tilde_mapDerivedCategory R E
    (isQuasicoherentDerived_of_isPseudoCoherent (Spec R) E hE)
  have hK := (isPseudoCoherent_mapDerivedCategory_tilde_iff K).1
    (hE.of_iso eK.symm)
  have hL' : (DerivedCategory.TStructure.t).plus L := by
    obtain ⟨n, hn⟩ := hL
    exact ⟨n, (DerivedCategory.isGE_iff L n).2 hn⟩
  have h := derivedCategoryBPlus_affinePseudoCoherentDerivedSheafHom R K L hK hL'
  have e := ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).mapIso eK.symm.op).app
    ((tilde.functor R).mapDerivedCategory.obj L)
  exact derivedCategoryBPlus_of_iso e h

/-- For a pseudo-coherent `E` in `D(𝒪_{Spec R})` and `F` in `D⁺_QCoh(𝒪_{Spec R})`, `Rℋom(E, F)` is
in `D⁺_QCoh(𝒪_{Spec R})` ([Stacks, Tag 0A6H, (1)]). -/
theorem derivedCategoryBPlus_affineDerivedSheafHom_of_isPseudoCoherent_of_derivedCategoryBPlus
    (R : CommRingCat.{u}) (E : DerivedCategory (Spec R).Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := (Spec R).toRingedSpace) E)
    (F : DerivedCategory (Spec R).Modules)
    (hF : DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj (op E)).obj F) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := StandardModel.exists_isBoundedBelow_iso_mapDerivedCategory R F hF
  have h := derivedCategoryBPlus_affineDerivedSheafHom_of_isPseudoCoherent R E hE L hL
  have e' := ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj (op E)).mapIso e
  exact derivedCategoryBPlus_of_iso e' h

end AlgebraicGeometry

end
