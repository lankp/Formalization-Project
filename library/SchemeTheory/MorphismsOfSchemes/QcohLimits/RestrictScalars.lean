/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohLimits/RestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QcohOverAlgebra.Basic
public import SchemeTheory.Schemes.QcohLimits.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-coherence over a quasi-coherent algebra

Let `S` be a scheme and `A` a sheaf of `𝒪_S`-algebras that is quasi-coherent as an `𝒪_S`-module. An
`A`-module is quasi-coherent if and only if it is quasi-coherent as an `𝒪_S`-module.

## Main definitions

* `DCAG.AlgebraicGeometry.QcohLimits.overScheme`: restriction of `A`-modules to an open of `S`, as
  modules on the open subscheme.

## Main results

* `DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_restrictScalars_iff`: the statement for `A`.
* `DCAG.AlgebraicGeometry.QcohLimits.affine_isQuasicoherent_restrictScalars_iff`: the case `A = f_*
  𝒪_X` of an affine morphism.
* `DCAG.AlgebraicGeometry.QcohLimits.affinePushforward_isQuasicoherent`: for an affine morphism `f :
  X ⟶ S`, the direct image of a quasi-coherent module is quasi-coherent over `f_* 𝒪_X`.

## References

* [Stacks Project, Tag 0H88](https://stacks.math.columbia.edu/tag/0H88)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

noncomputable section

namespace DCAG.AlgebraicGeometry.QcohLimits

variable {S : Scheme.{u}}
  {A : Sheaf (Opens.grothendieckTopology S.toPresheafedSpace.carrier) RingCat.{u}}
  (α : S.ringCatSheaf ⟶ A)

/-! ### From `A`-modules on the slice over an open to modules on the open subscheme -/

/-- For an open `W` of `S`, the functor from modules over the restriction of `A` to `W` to
`𝒪_W`-modules. -/
def overScheme (W : S.Opens) : SheafOfModules.{u} (A.over W) ⥤ W.toScheme.Modules :=
  SheafOfModules.restrictScalars.{u} (QcohOverAlgebra.overHom α W) ⋙
    (Scheme.Modules.overEquiv W).functor

/-- The functor `overScheme` preserves colimits. -/
instance preservesColimitsOfSize_overScheme (W : S.Opens) :
    PreservesColimitsOfSize.{u, u} (overScheme α W) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u}
    (SheafOfModules.restrictScalars.{u} (QcohOverAlgebra.overHom α W) ⋙
      (Scheme.Modules.overEquiv W).functor))

/-- The functor `overScheme` preserves finite limits. -/
instance preservesFiniteLimits_overScheme (W : S.Opens) :
    PreservesFiniteLimits (overScheme α W) :=
  inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.restrictScalars.{u} (QcohOverAlgebra.overHom α W) ⋙
      (Scheme.Modules.overEquiv W).functor))

/-- The functor `overScheme` preserves zero morphisms. -/
instance preservesZeroMorphisms_overScheme (W : S.Opens) :
    (overScheme α W).PreservesZeroMorphisms :=
  inferInstanceAs ((SheafOfModules.restrictScalars.{u} (QcohOverAlgebra.overHom α W) ⋙
    (Scheme.Modules.overEquiv W).functor).PreservesZeroMorphisms)

/-- The value of `overScheme` at the restriction of an `A`-module `G` is the restriction of `G` as
an `𝒪_S`-module. -/
def overSchemeObjIso (G : SheafOfModules.{u} A) (W : S.Opens) :
    (overScheme α W).obj (SheafOfModules.over G W) ≅
      (Scheme.Modules.restrictFunctor W.ι).obj
        ((SheafOfModules.restrictScalars.{u} α).obj G) :=
  (Scheme.Modules.overFunctorEquiv W).app ((SheafOfModules.restrictScalars.{u} α).obj G)

/-- The value of `overScheme` at the free module of rank one is the restriction of `A` as an
`𝒪_S`-module. -/
def overSchemeUnitIso (W : S.Opens) :
    (overScheme α W).obj (SheafOfModules.unit (A.over W)) ≅
      (Scheme.Modules.restrictFunctor W.ι).obj
        ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)) :=
  (Scheme.Modules.overEquiv W).functor.mapIso
      (eqToIso (QcohOverAlgebra.restrictScalars_over_unit α W)) ≪≫
    (Scheme.Modules.overFunctorEquiv W).app
      ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A))

/-- A presentation of the `𝒪_W`-module of a module over the restriction of `𝒪_S` to `W` gives a
presentation of that module. -/
def presentationOfOverEquiv {W : S.Opens} (P : SheafOfModules.{u} (S.ringCatSheaf.over W))
    (Q : ((Scheme.Modules.overEquiv W).functor.obj P).Presentation) : P.Presentation :=
  AffinePushforward.presentationOfIso ((Scheme.Modules.overEquiv W).unitIso.app P).symm
    (@SheafOfModules.Presentation.map.{u, u, u, u, u} _ _ _ _ _ _ _ _ _ _ _ _ _ Q
      (Scheme.Modules.overEquiv W).inverse
      (inferInstance : PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv W).inverse)
      (AffinePushforward.overInverseUnitIso W))

/-- If `A` is quasi-coherent over `𝒪_S`, the values of `overScheme` at the free modules are
quasi-coherent. -/
theorem isQuasicoherent_overScheme_free
    (hA : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)).IsQuasicoherent)
    (W : S.Opens) (I : Type u) :
    ((overScheme α W).obj (SheafOfModules.free.{u} (R := A.over W) I)).IsQuasicoherent := by
  have _hA := hA
  have hunit : ((overScheme α W).obj (SheafOfModules.unit (A.over W))).IsQuasicoherent := by
    refine (SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso
      (overSchemeUnitIso α W).symm ?_
    exact Scheme.Modules.isQuasicoherent_restrictFunctor W.ι _
  have _hsmall : PreservesColimitsOfSize.{0, 0} (overScheme α W) :=
    preservesSmallestColimits_of_preservesColimits.{u, u} _
  exact QuasicoherentColimits.isQuasicoherent_of_isColimit (fun _ ↦ hunit)
    (isColimitOfPreserves (overScheme α W) (SheafOfModules.isColimitFreeCofan I))

/-- Let `A` be quasi-coherent over `𝒪_S`. An `A`-module that is quasi-coherent over `𝒪_S` has a
presentation on every affine open. -/
def presentationOverAffine
    (hA : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)).IsQuasicoherent)
    (G : SheafOfModules.{u} A)
    (hG : ((SheafOfModules.restrictScalars.{u} α).obj G).IsQuasicoherent)
    {W : S.Opens} (hW : IsAffineOpen W) : (SheafOfModules.over G W).Presentation := by
  have _hG := hG
  have _hsmall : PreservesColimitsOfSize.{0, 0} (overScheme α W) :=
    preservesSmallestColimits_of_preservesColimits.{u, u} _
  have hGW : ((overScheme α W).obj (SheafOfModules.over G W)).IsQuasicoherent := by
    refine (SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso
      (overSchemeObjIso α G W).symm ?_
    exact Scheme.Modules.isQuasicoherent_restrictFunctor W.ι _
  set gen := QcohOverAlgebra.generatingSectionsOfRestrictScalars (QcohOverAlgebra.overHom α W)
    (presentationOfOverEquiv
      ((SheafOfModules.restrictScalars.{u} (QcohOverAlgebra.overHom α W)).obj
        (SheafOfModules.over G W))
      (AffinePushforward.nonempty_presentation_of_isoSpec hW.isoSpec
        ((overScheme α W).obj (SheafOfModules.over G W))).some).generators with hgen
  have hker : ((overScheme α W).obj (kernel gen.π)).IsQuasicoherent := by
    have h1 := isQuasicoherent_overScheme_free α hA W gen.I
    have h2 := hGW
    have hk : (kernel ((overScheme α W).map gen.π)).IsQuasicoherent := inferInstance
    exact (SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso
      (asIso (kernelComparison gen.π (overScheme α W))).symm hk
  exact { generators := gen
          relations := QcohOverAlgebra.generatingSectionsOfRestrictScalars
            (QcohOverAlgebra.overHom α W)
            (presentationOfOverEquiv
              ((SheafOfModules.restrictScalars.{u} (QcohOverAlgebra.overHom α W)).obj
                (kernel gen.π))
              (AffinePushforward.nonempty_presentation_of_isoSpec hW.isoSpec
                ((overScheme α W).obj (kernel gen.π))).some).generators }

/-! ### Quasi-coherent direct images -/

/-- Let `A` be quasi-coherent over `𝒪_S`. An `A`-module that is quasi-coherent as an `𝒪_S`-module is
quasi-coherent as an `A`-module. -/
theorem isQuasicoherent_of_isQuasicoherent_restrictScalars
    (hA : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)).IsQuasicoherent)
    (G : SheafOfModules.{u} A)
    (hG : ((SheafOfModules.restrictScalars.{u} α).obj G).IsQuasicoherent) :
    G.IsQuasicoherent := by
  refine SheafOfModules.QuasicoherentData.isQuasicoherent (M := G) ?_
  exact
    { I := S.affineOpens
      X := fun V ↦ (V : S.Opens)
      coversTop := (Opens.coversTop_iff _ _).mpr (IsOpenCover.mk (iSup_affineOpens_eq_top S))
      presentation := fun V ↦ presentationOverAffine α hA G hG V.2 }

/-- **Stacks 0H88.** Let `A` be a sheaf of `𝒪_S`-algebras that is quasi-coherent as an `𝒪_S`-module.
An `A`-module is quasi-coherent as an `𝒪_S`-module if and only if it is quasi-coherent as an
`A`-module. -/
@[stacks 0H88, ega "I 9.6.1"]
theorem isQuasicoherent_restrictScalars_iff
    (hA : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)).IsQuasicoherent)
    (G : SheafOfModules.{u} A) :
    ((SheafOfModules.restrictScalars.{u} α).obj G).IsQuasicoherent ↔ G.IsQuasicoherent :=
  ⟨fun h ↦ isQuasicoherent_of_isQuasicoherent_restrictScalars α hA G h,
    fun h ↦ have := h; QcohOverAlgebra.isQuasicoherent_restrictScalars α hA G⟩

/-! ### The equivalence with modules over the direct image -/

variable {X S : Scheme.{u}}

/-- For an affine morphism `f : X ⟶ S`, an `f_* 𝒪_X`-module that is quasi-coherent as an
`𝒪_S`-module is quasi-coherent as an `f_* 𝒪_X`-module. -/
theorem isQuasicoherent_of_restrictScalars_pushforwardRing (f : X ⟶ S) [IsAffineHom f]
    (G : SheafOfModules.{u} (AffineQcohPushforward.pushforwardRing f.base X.ringCatSheaf))
    (hG : ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj G).IsQuasicoherent) :
    G.IsQuasicoherent :=
  isQuasicoherent_of_isQuasicoherent_restrictScalars
    (A := AffineQcohPushforward.pushforwardRing f.base X.ringCatSheaf) f.toRingCatSheafHom
    (AffineQcohPushforward.isQuasicoherent_restrictScalars_pushforwardRing f) G hG

/-- For an affine morphism `f : X ⟶ S`, the direct image of a quasi-coherent module is
quasi-coherent as an `f_* 𝒪_X`-module. -/
theorem affinePushforward_isQuasicoherent (f : X ⟶ S) [IsAffineHom f] (M : X.Modules)
    (hM : M.IsQuasicoherent) :
    ((AffineQcohPushforward.pushforwardModules.{u} f.base X.ringCatSheaf).obj
      M).IsQuasicoherent :=
  have := hM
  isQuasicoherent_of_restrictScalars_pushforwardRing f _
    (AffineQcohPushforward.isQuasicoherent_restrictScalars_pushforward f M)

/-- **Stacks 01SB, on quasi-coherence.** For an affine morphism `f : X ⟶ S`, an `f_* 𝒪_X`-module is
quasi-coherent as an `𝒪_S`-module if and only if it is quasi-coherent as an `f_* 𝒪_X`-module. -/
@[stacks 01SB "quasi-coherence under scalar restriction", ega "II 1.4.3" "special case"]
theorem affine_isQuasicoherent_restrictScalars_iff (f : X ⟶ S) [IsAffineHom f]
    (G : SheafOfModules.{u} (AffineQcohPushforward.pushforwardRing f.base X.ringCatSheaf)) :
    ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj G).IsQuasicoherent ↔
      G.IsQuasicoherent :=
  ⟨fun h ↦ isQuasicoherent_of_restrictScalars_pushforwardRing f G h,
    fun h ↦ have := h
      QcohOverAlgebra.isQuasicoherent_restrictScalars_pushforwardModules f G⟩

end DCAG.AlgebraicGeometry.QcohLimits

end

end
