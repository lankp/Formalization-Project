/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RestrictEquivalence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineQcohRestriction.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-coherence of the left adjoint of a direct image

Let `f : X ⟶ S` be an affine morphism of schemes. The left adjoint of the direct image to `f_*
𝒪_X`-modules sends quasi-coherent modules to quasi-coherent modules.

## Main definitions

* `DCAG.AlgebraicGeometry.RestrictEquivalence.presentationOfIsoSpec`: a presentation of a
  quasi-coherent module over a quasi-coherent algebra on an affine scheme.
* `DCAG.AlgebraicGeometry.RestrictEquivalence.restrictOverIso`: the restriction of `𝒪_S`-modules to
  an open is Mathlib's.

## Main results

* `DCAG.AlgebraicGeometry.RestrictEquivalence.isQuasicoherent_restrictOver`: restriction to an open
  preserves quasi-coherence of modules over a quasi-coherent algebra.
* `DCAG.AlgebraicGeometry.RestrictEquivalence.isQuasicoherent_pullbackModules`: the left adjoint
  preserves quasi-coherence.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 0H88](https://stacks.math.columbia.edu/tag/0H88)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

noncomputable section

namespace DCAG.AlgebraicGeometry.RestrictEquivalence

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohRestriction

attribute [local instance] Topology.IsOpenEmbedding.functor_isContinuous

/-! ### A global presentation on an affine scheme -/

section Presentation

variable {T : Scheme.{u}} {B : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  (β : T.ringCatSheaf ⟶ B)

/-- Restriction of scalars along a morphism of sheaves of rings preserves zero morphisms. -/
theorem preservesZeroMorphisms_restrictScalars :
    (SheafOfModules.restrictScalars.{u} β).PreservesZeroMorphisms :=
  ⟨fun {_ _} ↦ rfl⟩

/-- If `ℬ` is quasi-coherent over `𝒪_T`, then so are the free `ℬ`-modules. -/
theorem isQuasicoherent_restrictScalars_free
    (hB : ((SheafOfModules.restrictScalars.{u} β).obj (SheafOfModules.unit B)).IsQuasicoherent)
    (I : Type u) : ((SheafOfModules.restrictScalars.{u} β).obj
      (SheafOfModules.free.{u} (R := B) I)).IsQuasicoherent :=
  have : HasColimitsOfSize.{u, u} AddCommGrpCat.{u} := inferInstance
  have : HasColimitsOfShape (Discrete I) AddCommGrpCat.{u} := inferInstance
  have := RestrictScalarsColimits.preservesColimitsOfShape_restrictScalars β (Discrete I)
  QuasicoherentColimits.isQuasicoherent_of_isColimit (fun _ ↦ hB)
    (isColimitOfPreserves (SheafOfModules.restrictScalars.{u} β)
      (SheafOfModules.isColimitFreeCofan I))

/-- The kernel of a morphism of `ℬ`-modules that are quasi-coherent over `𝒪_T` is quasi-coherent
over `𝒪_T`. -/
theorem isQuasicoherent_restrictScalars_kernel {M N : SheafOfModules.{u} B} (φ : M ⟶ N)
    (hM : ((SheafOfModules.restrictScalars.{u} β).obj M).IsQuasicoherent)
    (hN : ((SheafOfModules.restrictScalars.{u} β).obj N).IsQuasicoherent) :
    ((SheafOfModules.restrictScalars.{u} β).obj (kernel φ)).IsQuasicoherent := by
  have := preservesZeroMorphisms_restrictScalars β
  have hk : (kernel ((SheafOfModules.restrictScalars.{u} β).map φ)).IsQuasicoherent :=
    @QcohLimits.isQuasicoherent_kernel T _ _ _ hM hN
  have : PreservesLimit (parallelPair φ 0) (SheafOfModules.restrictScalars.{u} β) :=
    ((QcohOverAlgebra.preservesFiniteLimits_restrictScalars β).preservesFiniteLimits
      WalkingParallelPair).preservesLimit
  exact (SheafOfModules.isQuasicoherent T.ringCatSheaf).prop_of_iso
    (PreservesKernel.iso (SheafOfModules.restrictScalars.{u} β) φ).symm hk

/-- A presentation of a module over a quasi-coherent algebra on an affine scheme, if the module is
quasi-coherent over the structure sheaf. -/
@[ega "II 1.4.3" "direction"]
def presentationOfIsoSpec {R : CommRingCat.{u}} (e : T ≅ Spec R)
    (hB : ((SheafOfModules.restrictScalars.{u} β).obj (SheafOfModules.unit B)).IsQuasicoherent)
    (N : SheafOfModules.{u} B)
    (hN : ((SheafOfModules.restrictScalars.{u} β).obj N).IsQuasicoherent) :
    N.Presentation :=
  let gen := QcohOverAlgebra.generatingSectionsOfRestrictScalars β
    (AffinePushforward.nonempty_presentation_of_isoSpec e
      ((SheafOfModules.restrictScalars.{u} β).obj N)).some.generators
  have := isQuasicoherent_restrictScalars_kernel β gen.π
    (isQuasicoherent_restrictScalars_free β hB gen.I) hN
  { generators := gen
    relations := QcohOverAlgebra.generatingSectionsOfRestrictScalars β
      (AffinePushforward.nonempty_presentation_of_isoSpec e
        ((SheafOfModules.restrictScalars.{u} β).obj (kernel gen.π))).some.generators }

end Presentation

/-! ### Restriction to an open preserves quasi-coherence over an algebra -/

section Restriction

variable {S : Scheme.{u}} (V : S.Opens)
  {A : Sheaf (Opens.grothendieckTopology S) RingCat.{u}} (α : S.ringCatSheaf ⟶ A)

/-- The restriction of a morphism of sheaves of rings `𝒪_S ⟶ 𝒜` to an open `V` of `S`. -/
abbrev restrictRingHom : (V : S.Opens).toScheme.ringCatSheaf ⟶ restrictRing V A :=
  ((opensImageFunctor V).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology (V : S.Opens)) (Opens.grothendieckTopology S)).map α

/-- The restriction of `𝒪_S`-modules to an open is naturally isomorphic to Mathlib's. -/
def restrictOverIso :
    restrictOver V S.ringCatSheaf ≅ Scheme.Modules.restrictFunctor V.ι :=
  SheafOfModules.pushforwardCongr (by
    ext : 3
    simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
    rfl)

/-- Restriction to an open preserves quasi-coherence of `𝒪_S`-modules. -/
theorem isQuasicoherent_restrictOver_structureSheaf (M : S.Modules) (hM : M.IsQuasicoherent) :
    ((restrictOver V S.ringCatSheaf).obj M).IsQuasicoherent :=
  have := hM
  (SheafOfModules.isQuasicoherent (V : S.Opens).toScheme.ringCatSheaf).prop_of_iso
    ((restrictOverIso V).app M).symm (Scheme.Modules.isQuasicoherent_restrictFunctor V.ι M)

/-- Let `𝒜` be a sheaf of `𝒪_S`-algebras that is quasi-coherent over `𝒪_S`. The restriction to an
open of an `𝒜`-module that is quasi-coherent over `𝒪_S` is a quasi-coherent module. -/
theorem isQuasicoherent_restrictOver
    (hA : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)).IsQuasicoherent)
    (G : SheafOfModules.{u} A)
    (hG : ((SheafOfModules.restrictScalars.{u} α).obj G).IsQuasicoherent) :
    ((restrictOver V A).obj G).IsQuasicoherent :=
  (QcohLimits.isQuasicoherent_restrictScalars_iff (restrictRingHom V α)
      (isQuasicoherent_restrictOver_structureSheaf V _ hA) _).mp
    (isQuasicoherent_restrictOver_structureSheaf V _ hG)

end Restriction

/-! ### The left adjoint of the direct image -/

section Main

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] (V : S.Opens)

/-- For an affine morphism `f`, the restriction to `V` of an `f_* 𝒪_X`-module that is quasi-coherent
over `𝒪_S` is quasi-coherent over `(f|_U)_* 𝒪_U`. -/
theorem isQuasicoherent_pushforward_restrictCompareRing
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))
    (hG : ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj G).IsQuasicoherent) :
    ((SheafOfModules.pushforward.{u} (restrictCompareRing f V)).obj G).IsQuasicoherent := by
  have key : ∀ (B : Sheaf (Opens.grothendieckTopology (V : S.Opens)) RingCat.{u})
      (hB : restrictRing V (pushforwardRing f.base X.ringCatSheaf) = B),
      ((SheafOfModules.pushforward.{u} (eqToHom hB.symm)).obj G).IsQuasicoherent := by
    rintro B rfl
    exact isQuasicoherent_restrictOver V f.toRingCatSheafHom
      (isQuasicoherent_restrictScalars_pushforwardRing f) G hG
  rw [restrictCompareRing_eq_eqToHom]
  exact key _ (restrictPushforwardRing_eq f V)

/-- For an affine morphism `f : X ⟶ S`, the functor `𝒢 ↦ f^*𝒢 ⊗_{f^* f_* 𝒪_X} 𝒪_X` sends
quasi-coherent `f_* 𝒪_X`-modules to quasi-coherent `𝒪_X`-modules. -/
theorem isQuasicoherent_pullbackModules
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) (hG : G.IsQuasicoherent) :
    ((AffineQcohEquivalence.pullbackModules f).obj G).IsQuasicoherent := by
  have hqcG : ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj G).IsQuasicoherent :=
    have := hG
    QcohOverAlgebra.isQuasicoherent_restrictScalars_pushforwardModules f G
  refine AffinePushforward.isQuasicoherent_of_presentations _
    (fun W : S.affineOpens ↦ f ⁻¹ᵁ (W : S.Opens)) (IsOpenCover.mk ?_) fun W ↦ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top S, Scheme.Hom.preimage_top]
  · obtain ⟨W, hW⟩ := W
    have hU : IsAffineOpen (f ⁻¹ᵁ W) := IsAffineHom.isAffine_preimage W hW
    have : IsAffine (f ⁻¹ᵁ W).toScheme := hU
    have : IsAffine (W : S.Opens).toScheme := hW
    have hNres : ((SheafOfModules.restrictScalars (resPreimage f W).toRingCatSheafHom).obj
        ((SheafOfModules.pushforward.{u} (restrictCompareRing f W)).obj G)).IsQuasicoherent :=
      have := isQuasicoherent_pushforward_restrictCompareRing f W G hqcG
      QcohOverAlgebra.isQuasicoherent_restrictScalars_pushforwardModules (resPreimage f W) _
    have h2 := AffineQcohEquivalence.isQuasicoherent_pullbackModules_of_presentation
      (resPreimage f W) _ (presentationOfIsoSpec (resPreimage f W).toRingCatSheafHom hW.isoSpec
        (isQuasicoherent_restrictScalars_pushforwardRing (resPreimage f W)) _ hNres)
    have h4 := (SheafOfModules.isQuasicoherent (f ⁻¹ᵁ W).toScheme.ringCatSheaf).prop_of_iso
      ((restrictOverIso (f ⁻¹ᵁ W)).app _)
      ((SheafOfModules.isQuasicoherent (f ⁻¹ᵁ W).toScheme.ringCatSheaf).prop_of_iso
        ((leftSquare f W).app G) h2)
    exact (AffinePushforward.nonempty_presentation_of_isoSpec hU.isoSpec _).some

end Main

end DCAG.AlgebraicGeometry.RestrictEquivalence

end
