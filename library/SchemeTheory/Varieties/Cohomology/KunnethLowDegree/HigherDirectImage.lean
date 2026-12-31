/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/HigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Derived.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Schemes.AffineBaseChange.StructureSheaf
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.DirectImage

/-!
# The first higher direct image along a projection of a product over a field

Let `fX : X ⟶ Spec k` be quasi-compact and quasi-separated and let `fY : Y ⟶ Spec k` be a morphism.
For the projection `π₂ : X ×_k Y ⟶ Y`, flat base change ([Stacks, Tag 02KH]) identifies `R¹π₂_* 𝒪`
with the inverse image of `R¹fX_* 𝒪_X`.

## Main definitions

* `DCAG.KunnethLowDegree.rightDerivedSndUnitIso`: the isomorphism `R¹π₂_* 𝒪 ≅ fY^* R¹fX_* 𝒪_X`.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.KunnethLowDegree

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k))
  (fY : Y ⟶ Spec (.of k))

/-- The flat base change isomorphism `R¹π₂_* 𝒪 ≅ fY^* R¹fX_* 𝒪_X` for the projection `π₂ : X ×_k Y ⟶
Y`, where `fX : X ⟶ Spec k` is quasi-compact and quasi-separated. -/
def rightDerivedSndUnitIso [QuasiCompact fX] [QuasiSeparated fX] :
    ((Scheme.Modules.pushforward (pullback.snd fX fY)).rightDerived 1).obj
        (SheafOfModules.unit (pullback fX fY).ringCatSheaf) ≅
      (Scheme.Modules.pullback fY).obj
        (((Scheme.Modules.pushforward fX).rightDerived 1).obj
          (SheafOfModules.unit X.ringCatSheaf)) :=
  haveI := flat_of_spec_field fY
  ((Scheme.Modules.pushforward (pullback.snd fX fY)).rightDerived 1).mapIso
      ((DCAG.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso (pullback.fst fX fY)).symm ≪≫
        (DCAG.ProjectiveBundleQuotients.pullbackIso (pullback.fst fX fY)).app _) ≪≫
    (DCAG.DerivedIndexing.rightDerivedIso _ 1).app _ ≪≫
    (DCAG.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeIso
      (IsPullback.of_hasPullback fX fY) (SheafOfModules.unit X.ringCatSheaf) 1).symm ≪≫
    ((DCAG.ProjectiveBundleQuotients.pullbackIso fY).app _).symm ≪≫
    (Scheme.Modules.pullback fY).mapIso
      ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward fX) 1).app
        (SheafOfModules.unit X.ringCatSheaf)).symm

end DCAG.KunnethLowDegree
