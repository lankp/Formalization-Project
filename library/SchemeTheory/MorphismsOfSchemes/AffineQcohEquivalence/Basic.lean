/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineQcohEquivalence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.MorphismsOfSchemes.QcohLimits.RestrictScalars
public import Preliminaries.Topology.OpensMapFinal

/-!
# Quasi-coherent modules under an affine morphism

Let `f : X ⟶ S` be a morphism of schemes. The direct image, as a functor from `𝒪_X`-modules to `f_*
𝒪_X`-modules, has a left adjoint `𝒢 ↦ f^*𝒢 ⊗_{f^* f_* 𝒪_X} 𝒪_X`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineQcohEquivalence.pullbackModules`: the left adjoint.
* `DCAG.AlgebraicGeometry.AffineQcohEquivalence.pullbackPushforwardAdjunction`: the adjunction.
* `DCAG.AlgebraicGeometry.AffineQcohEquivalence.affineQuasicoherentPushforward`: for an affine
  morphism, the direct image on quasi-coherent modules.

## Main results

* `DCAG.AlgebraicGeometry.AffineQcohEquivalence.isQuasicoherent_pullbackModules_of_presentation`:
  the left adjoint sends a module with a presentation to a quasi-coherent module.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

noncomputable section

namespace DCAG.AlgebraicGeometry.AffineQcohEquivalence

open DCAG.AlgebraicGeometry.AffineQcohPushforward

/-! ### Finality of the inverse image of opens -/

/-- The functor of preimages of opens under a continuous map is final. -/
instance final_opensMap {Y Z : TopCat.{u}} (g : Y ⟶ Z) : (Opens.map g).Final :=
  DCAG.Topology.final_opensMap g

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### The left adjoint of the direct image over `f_* 𝒪_X` -/

/-- The identity of `f_* 𝒪_X`, as a morphism of sheaves of rings to the direct image of `𝒪_X` along
the functor of preimages of opens. -/
def idPushforwardRing : pushforwardRing f.base X.ringCatSheaf ⟶
    ((Opens.map f.base).sheafPushforwardContinuous RingCat.{u} _ _).obj X.ringCatSheaf :=
  𝟙 _

/-- The direct image of presheaves of modules to presheaves of `f_* 𝒪_X`-modules is a right adjoint.
-/
instance isRightAdjoint_presheafPushforward :
    (PresheafOfModules.pushforward.{u} (idPushforwardRing f).hom).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
    (PresheafOfModules.pullbackObjIsDefined_eq_top (idPushforwardRing f).hom)

/-- The direct image of sheaves of modules to sheaves of `f_* 𝒪_X`-modules is a right adjoint. -/
instance isRightAdjoint_pushforwardModules :
    (SheafOfModules.pushforward.{u} (idPushforwardRing f)).IsRightAdjoint :=
  (SheafOfModules.PullbackConstruction.adjunction.{u} (idPushforwardRing f)).isRightAdjoint

/-- The functor `𝒢 ↦ f^*𝒢 ⊗_{f^* f_* 𝒪_X} 𝒪_X` from `f_* 𝒪_X`-modules to `𝒪_X`-modules, defined as
the left adjoint of the direct image. -/
def pullbackModules : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf) ⥤
    SheafOfModules.{u} X.ringCatSheaf :=
  SheafOfModules.pullback.{u} (idPushforwardRing f)

/-- The functor `pullbackModules f` is left adjoint to the direct image to `f_* 𝒪_X`-modules. -/
def pullbackPushforwardAdjunction :
    pullbackModules f ⊣ pushforwardModules.{u} f.base X.ringCatSheaf :=
  SheafOfModules.pullbackPushforwardAdjunction.{u} (idPushforwardRing f)

/-- The functor `pullbackModules f` preserves colimits. -/
instance preservesColimitsOfSize_pullbackModules :
    PreservesColimitsOfSize.{u, u} (pullbackModules f) :=
  (pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits

/-! ### Free modules and quasi-coherence -/

/-- The functor `pullbackModules f` sends a free module to the free module on the same set. -/
def pullbackModulesObjFreeIso (I : Type u) :
    (pullbackModules f).obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  SheafOfModules.pullbackObjFreeIso.{u} (idPushforwardRing f) I

/-- The functor `pullbackModules f` sends a free module to a quasi-coherent module. -/
theorem isQuasicoherent_pullbackModules_free (I : Type u) :
    ((pullbackModules f).obj (SheafOfModules.free.{u} I)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (pullbackModulesObjFreeIso f I).symm inferInstance

/-- The functor `pullbackModules f` sends an `f_* 𝒪_X`-module with a presentation to a
quasi-coherent module. -/
theorem isQuasicoherent_pullbackModules_of_presentation
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) (P : G.Presentation) :
    ((pullbackModules f).obj G).IsQuasicoherent :=
  QuasicoherentColimits.isQuasicoherent_of_isColimit
    (fun k ↦ by cases k <;> exact isQuasicoherent_pullbackModules_free f _)
    (isColimitOfPreserves (pullbackModules f) P.isColimit)

/-! ### The direct image on quasi-coherent modules -/

/-- For an affine morphism `f`, the direct image as a functor from quasi-coherent `𝒪_X`-modules to
quasi-coherent `f_* 𝒪_X`-modules. -/
def affineQuasicoherentPushforward [IsAffineHom f] :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent
        (pushforwardRing f.base X.ringCatSheaf)).FullSubcategory :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ pushforwardModules.{u} f.base X.ringCatSheaf)
    (fun M ↦ QcohLimits.affinePushforward_isQuasicoherent f M.obj M.property)

end DCAG.AlgebraicGeometry.AffineQcohEquivalence

end

end
