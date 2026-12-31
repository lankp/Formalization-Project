/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymAlgebraQcohPieces/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SitesAndSheaves.SheafSymmetricAlgebra.SheafifyRestrict

/-!
# Restriction along an open immersion and sheafification

The restriction of presheaves of modules along an open immersion of schemes commutes with
sheafification.

## Main definitions

* `DCAG.AlgebraicGeometry.ImmersionRestrict.presheafRestrict`: the restriction of presheaves of
  modules.
* `DCAG.AlgebraicGeometry.ImmersionRestrict.restrictSheafificationIso`: the isomorphism
  `(P|_Y)^# ≅ (P^#)|_Y`.

## Main results

* `DCAG.AlgebraicGeometry.ImmersionRestrict.isQuasicoherent_restrict_ι_of_fromSpec`: for an affine
  open `V` of `X`, a sheaf of modules is quasi-coherent on `V` if its restriction along
  `Spec Γ(X, V) ⟶ X` is.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.ImmersionRestrict

universe u

variable {Y X : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

/-- The morphism `𝒪_Y ⟶ 𝒪_X|_Y` of presheaves of rings of an open immersion `f : Y ⟶ X`. -/
def opensComparison : Y.presheaf ⟶ f.opensFunctor.op ⋙ X.presheaf where
  app W := (f.appIso W.unop).inv

/-- The morphism `𝒪_Y ⟶ 𝒪_X|_Y` of sheaves of rings of an open immersion `f : Y ⟶ X`. -/
def ringComparison : Y.ringCatSheaf ⟶
    (f.opensFunctor.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj X.ringCatSheaf :=
  ⟨Functor.whiskerRight (opensComparison f) (forget₂ CommRingCat RingCat)⟩

/-- The restriction of presheaves of modules along an open immersion. -/
def presheafRestrict :
    PresheafOfModules.{u} X.ringCatSheaf.obj ⥤ PresheafOfModules.{u} Y.ringCatSheaf.obj :=
  PresheafOfModules.pushforward (ringComparison f).hom

variable {P Q : PresheafOfModules.{u} X.ringCatSheaf.obj} (v : P ⟶ Q)

/-- The restriction along an open immersion of a locally surjective morphism is locally surjective.
-/
instance isLocallySurjective_presheafRestrict_map
    [PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X) v] :
    PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology Y) ((presheafRestrict f).map v) :=
  Presheaf.isLocallySurjective_whisker _ (Opens.grothendieckTopology X) f.opensFunctor
    ((PresheafOfModules.toPresheaf _).map v)

/-- The restriction along an open immersion of a locally injective morphism is locally injective. -/
instance isLocallyInjective_presheafRestrict_map
    [PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X) v] :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology Y) ((presheafRestrict f).map v) :=
  Presheaf.isLocallyInjective_whisker _ (Opens.grothendieckTopology X) f.opensFunctor
    ((PresheafOfModules.toPresheaf _).map v)

/-- The sheafification of the restriction of `P` along an open immersion is the restriction of the
sheafification of `P`. -/
def restrictSheafificationIso (P : PresheafOfModules.{u} X.ringCatSheaf.obj) :
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj ((presheafRestrict f).obj P) ≅
      (Scheme.Modules.restrictFunctor f).obj
        ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P) :=
  DCAG.PresheafOfModules.sheafificationIsoOfIsLocallyBijective (𝟙 Y.ringCatSheaf.obj)
    ((Scheme.Modules.restrictFunctor f).obj
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P))
    ((presheafRestrict f).map (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) P))
    (isLocallyInjective_presheafRestrict_map f
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) P))
    (isLocallySurjective_presheafRestrict_map f
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) P))

/-- For an affine open `V` of `X`, a sheaf of modules on `X` has a quasi-coherent restriction to `V`
if its restriction along `Spec Γ(X, V) ⟶ X` is quasi-coherent. -/
theorem isQuasicoherent_restrict_ι_of_fromSpec {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (M : X.Modules) (h : (M.restrict hV.fromSpec).IsQuasicoherent) :
    (M.restrict V.ι).IsQuasicoherent := by
  have := h
  have h2 : ((M.restrict hV.fromSpec).restrict hV.isoSpec.hom).IsQuasicoherent := inferInstance
  have iso : (M.restrict hV.fromSpec).restrict hV.isoSpec.hom ≅ M.restrict V.ι :=
    ((Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hV.isoSpec_hom_fromSpec).app M
  exact (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso iso h2

end DCAG.AlgebraicGeometry.ImmersionRestrict
