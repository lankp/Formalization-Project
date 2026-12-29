/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/HigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Derived.FlatBaseChange
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.AffineBaseSections
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.DirectImage

/-!
# The first higher direct image along a projection of a product over a field

For `fX : X ⟶ Spec k` quasi-compact and quasi-separated and `fY : Y ⟶ Spec k`, flat base change
([Stacks, Tag 02KH]) identifies `R¹π₂_* 𝒪` on `Y`, `π₂ : X ×_k Y ⟶ Y`, with the inverse image
of `R¹fX_* 𝒪_X`, a quasi-coherent module on `Spec k`.

## Main definitions

* `DCAG.KunnethLowDegree.rightDerivedSndUnitIso`.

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

/-- **`R¹π₂_* 𝒪 ≅ fY^* R¹fX_* 𝒪_X`** by flat base change. -/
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
    (DCAG.AlgebraicGeometry.HigherDirectImageQcoh.derivedPlusIsoNat _ _ 1).symm ≪≫
    (DCAG.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeIso
      (IsPullback.of_hasPullback fX fY) (SheafOfModules.unit X.ringCatSheaf) 1).symm ≪≫
    ((DCAG.ProjectiveBundleQuotients.pullbackIso fY).app _).symm ≪≫
    (Scheme.Modules.pullback fY).mapIso
      (DCAG.AlgebraicGeometry.HigherDirectImageQcoh.derivedPlusIsoNat
        (Scheme.Modules.pushforward fX) (SheafOfModules.unit X.ringCatSheaf) 1)

end DCAG.KunnethLowDegree

end
