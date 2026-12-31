/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtendScalarsShortExactFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatCoverTensorExactness

/-!
# Extension of scalars of a short exact sequence with flat quotient

## References

* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace DCAG.FlatChangeOfRings

open DCAG.SheafOfModules.Tensor (sheafTensor sheafTensorBraiding)

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

section Tensor

variable (O : Sheaf J CommRingCat.{w})
  (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))

/-- The functor `G ⊗ -` preserves zero morphisms. -/
instance preservesZeroMorphisms_sheafTensorObj' :
    ((sheafTensor.{u, v, w, w, w} O).obj G).PreservesZeroMorphisms := by
  have := DCAG.SheafOfModules.preservesFiniteColimits_sheafTensorObj O G
  infer_instance

/-- The functor `- ⊗ G` preserves zero morphisms. -/
instance preservesZeroMorphisms_sheafTensorFlipObj' :
    ((sheafTensor.{u, v, w, w, w} O).flip.obj G).PreservesZeroMorphisms := by
  have := DCAG.SheafOfModules.preservesFiniteColimits_sheafTensorFlipObj O G
  infer_instance

/-- The functor `G ⊗ -` is additive. -/
instance additive_sheafTensorObj' : ((sheafTensor.{u, v, w, w, w} O).obj G).Additive := by
  have := DCAG.SheafOfModules.preservesFiniteColimits_sheafTensorObj O G
  have : PreservesBinaryBiproducts ((sheafTensor.{u, v, w, w, w} O).obj G) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The functor `G ⊗ -` takes a short exact sequence with flat third term to a short exact sequence.
-/
theorem shortExact_map_sheafTensorObj'
    (S : ShortComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)))
    (hS : S.ShortExact)
    (hflat : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) S.X₃) :
    (S.map ((sheafTensor.{u, v, w, w, w} O).obj G)).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso
      (S.mapNatIso ((sheafTensorBraiding O).app G))).2
    (DCAG.SheafOfModules.FlatCover.shortExact_map_sheafTensorFlipObj O S hS hflat G)

end Tensor

section Extension

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O₁ O₂ : Sheaf J CommRingCat.{w}} (α : O₁ ⟶ O₂)

/-- The sheaf of rings `O₂` as a sheaf of `O₁`-modules. -/
abbrev restrictUnit' : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁) :=
  (SheafOfModules.restrictScalars (ringSheafMap α)).obj
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O₂))

/-- The extension of scalars of a presheaf of modules is `O₂ ⊗ -`, on the presheaves of groups. -/
def presheafExtendScalarsCompToPresheafIso :
    presheafExtendScalars α ⋙
        PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj ≅
      (PresheafOfModules.tensorBifunctor O₁.obj).obj (restrictUnit' α).val ⋙
        PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf O₁).obj :=
  Iso.refl _

/-- The extension of scalars of a sheaf of modules is `O₂ ⊗ -`, on the sheaves of groups. -/
def extendScalarsCompToSheafIso :
    extendScalars α ⋙ SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₂) ≅
      (sheafTensor.{u, v, w, w, w} O₁).obj (restrictUnit' α) ⋙
        SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁) :=
  Functor.isoWhiskerLeft (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O₁))
    (Functor.isoWhiskerLeft (presheafExtendScalars α)
        (PresheafOfModules.sheafificationCompToSheaf
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (presheafExtendScalarsCompToPresheafIso α)
        (presheafToSheaf J AddCommGrpCat) ≪≫
      Functor.associator _ _ _ ≪≫
      (Functor.isoWhiskerLeft
        ((PresheafOfModules.tensorBifunctor O₁.obj).obj (restrictUnit' α).val)
        (DCAG.SheafOfModules.Tensor.sheafificationCompToSheaf O₁)).symm)

/-- Extension of scalars is additive. -/
instance extendScalars_additive : (extendScalars α).Additive := by
  have tensorAdditive : ((sheafTensor.{u, v, w, w, w} O₁).obj (restrictUnit' α) ⋙
      SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁)).Additive := by
    infer_instance
  have compositeAdditive : (extendScalars α ⋙
      SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₂)).Additive :=
    Functor.additive_of_iso (extendScalarsCompToSheafIso α).symm
  exact Functor.additive_of_comp_faithful
    (extendScalars α) (SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₂))

/-- Extension of scalars takes a short exact sequence with flat third term to a short exact
sequence. -/
theorem shortExact_map_extendScalars
    (S : ShortComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁)))
    (hS : S.ShortExact)
    (hflat : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O₁) S.X₃) :
    (S.map (extendScalars α)).ShortExact := by
  have : (extendScalars α ⋙
      SheafOfModules.toSheaf.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf O₂)).Additive := by
    have := extendScalars_additive α
    infer_instance
  refine CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₂)) ?_
  refine ShortComplex.shortExact_of_iso
    (S.mapNatIso (extendScalarsCompToSheafIso α).symm) ?_
  exact (shortExact_map_sheafTensorObj' O₁ (restrictUnit' α) S hS hflat).map_of_exact
    (SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁))

end Extension

end DCAG.FlatChangeOfRings
