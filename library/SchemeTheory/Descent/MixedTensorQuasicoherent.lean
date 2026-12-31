/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/MixedTensorQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationTransport
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.ModulesOnSites.Sheaf.TensorGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.TensorQuasicoherentOnSite
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedRestriction
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.MixedTensorRingULift
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# Quasi-coherence of the tensor product of modules with sections in independent universes

The tensor product of two quasi-coherent sheaves of modules on a ringed site is quasi-coherent, also
when the universes of the site, of the rings and of the sections of the two factors are unrelated.

## Main results

* `DCAG.Modules.isQuasicoherentOnSite_sheafificationTensorObjUlift`: on a ringed site whose sets of
  sections form a sheaf, the sheafification of the objectwise tensor product of two quasi-coherent
  sheaves of modules is quasi-coherent.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 06WG](https://stacks.math.columbia.edu/tag/06WG)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG (ringPresheaf)

universe so sm r m n p

namespace DCAG.Modules


variable {C : Type so} [Category.{sm} C] {J : GrothendieckTopology C}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{r}}

/-- Let `F` and `G` be quasi-coherent sheaves of modules on a ringed site whose sections lie in a
universe that contains the site and the rings. The tensor product of `F` and `G`, formed over the
universe lift of the structure sheaf, is quasi-coherent over the structure sheaf. -/
private theorem isQuasicoherentOnSite_sheafRingULiftDown_sheafTensor
    (h𝒪 : Presheaf.IsSheaf J (DCAG.ringPresheaf 𝒪))
    (hset : Presheaf.IsSheaf J (DCAG.ringPresheaf 𝒪 ⋙ forget RingCat.{r}))
    [HasSheafify J AddCommGrpCat.{max so sm r p}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max so sm r p}]
    (F G : SheafOfModules.{max so sm r p}
      (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    [F.IsQuasicoherentOnSite] [G.IsQuasicoherentOnSite] :
    ((sheafRingULiftDown.{so, sm, r, p, max so sm r p} h𝒪 hset).obj
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨ringULift.{so, sm, r, p} 𝒪, Presheaf.isSheaf_of_isSheaf_comp _ _
          (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf_ringULift.{so, sm, r, p} 𝒪 hset)⟩).obj
        ((sheafRingULiftUp.{so, sm, r, p, max so sm r p} h𝒪 hset).obj F)).obj
          ((sheafRingULiftUp.{so, sm, r, p, max so sm r p} h𝒪 hset).obj G))
      ).IsQuasicoherentOnSite := by
  have _ := SheafOfModules.isLocallyInjective_id_structure
    (R := structureSheafRingULift.{so, sm, r, p} hset)
  have _ := SheafOfModules.isLocallySurjective_id_structure
    (R := structureSheafRingULift.{so, sm, r, p} hset)
  have hF := isQuasicoherentOnSite_sheafRingULiftUp.{so, sm, r, p} h𝒪 hset F
  have hG := isQuasicoherentOnSite_sheafRingULiftUp.{so, sm, r, p} h𝒪 hset G
  exact @isQuasicoherentOnSite_sheafRingULiftDown.{so, sm, r, p} C _ J 𝒪 h𝒪 hset _
    (@DCAG.SheafOfModules.TensorLocalProperties.tensorSheaf_isQuasicoherentOnSite.{so, sm,
      max so sm r p} C _ J _ _ _ _ _ _ hF hG)

/-- On a ringed site whose sets of sections form a sheaf, the sheafification of the objectwise
tensor product of two quasi-coherent sheaves of modules is quasi-coherent. -/
theorem isQuasicoherentOnSite_sheafificationTensorObjUlift
    (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
    (hset : Presheaf.IsSheaf J (ringPresheaf 𝒪 ⋙ forget RingCat.{r}))
    [J.WEqualsLocallyBijective AddCommGrpCat.{max r m n}]
    [HasWeakSheafify J AddCommGrpCat.{max r m n}]
    (F : SheafOfModules.{m} (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (G : SheafOfModules.{n} (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (hF : F.IsQuasicoherentOnSite) (hG : G.IsQuasicoherentOnSite) :
    ((PresheafOfModules.sheafification.{max r m n}
      (𝟙 (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj)).obj
        ((PresheafOfModules.tensorObj (O := 𝒪) F.val G.val).uliftSections.{r})
      ).IsQuasicoherentOnSite := by
  have _ := SheafOfModules.isLocallyInjective_id_structure
    (R := SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)
  have _ := SheafOfModules.isLocallySurjective_id_structure
    (R := SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)
  have _ : HasSheafify J AddCommGrpCat.{max so sm r m n} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max so sm r m n, sm, so} J
  have _ : J.WEqualsLocallyBijective AddCommGrpCat.{max so sm r m n} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max so sm r m n,
      so, sm} J
  have hF' :=
    SheafOfModules.isQuasicoherentOnSite_uliftForPresentation'.{so, sm, r, m, max so sm r n} hF
  have hG' :=
    SheafOfModules.isQuasicoherentOnSite_uliftForPresentation'.{so, sm, r, n, max so sm r m} hG
  have hD := isQuasicoherentOnSite_sheafRingULiftDown_sheafTensor.{so, sm, r, max m n} h𝒪 hset
    (SheafOfModules.uliftForPresentation.{so, sm, r, m, max so sm r n} F)
    (SheafOfModules.uliftForPresentation.{so, sm, r, n, max so sm r m} G)
  have e₁ := sheafificationRingULiftDownIso.{so, sm, r, max so sm r m n, max m n} h𝒪 hset
    (tensorPresheafRingULift.{so, sm, r, 0, m, n} 𝒪 F.val G.val)
  have e₂ := (PresheafOfModules.sheafification.{max so sm r m n}
      (𝟙 (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj)).mapIso
    (tensorPresheafRingULiftDownIso.{so, sm, r, 0, m, n} 𝒪 F.val G.val ≪≫
      (PresheafOfModules.uliftSectionsCompIso.{so, sm, r, max m n, r, max so sm}
        (PresheafOfModules.tensorObj (O := 𝒪) F.val G.val)).symm)
  have e₃ := PresheafOfModules.sheafificationUliftObjIso.{so, sm, r, max r m n, max so sm r}
    (𝟙 (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj)
    ((PresheafOfModules.tensorObj (O := 𝒪) F.val G.val).uliftSections.{r})
  exact SheafOfModules.IsQuasicoherentOnSite.of_uliftForPresentation.{so, sm, r, max r m n}
    (SheafOfModules.IsQuasicoherentOnSite.of_iso ((sheafRingULiftDown h𝒪 hset).mapIso
      (SheafOfModules.Tensor.sheafTensorObjIso _ _ _) ≪≫ e₁.symm ≪≫ e₂ ≪≫ e₃) hD)

end DCAG.Modules

end
