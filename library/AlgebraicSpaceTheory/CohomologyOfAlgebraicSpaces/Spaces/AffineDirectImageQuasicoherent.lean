/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDirectImageQuasicoherent.lean,
AffineDirectImageQuasicoherentUnconditional.lean, AffinePushforwardQuasicoherentUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartQuasicoherentGlueing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardTriangle

/-!
# The direct image along an affine morphism is quasi-coherent

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces over `S` and `F` a quasi-coherent
`𝒪_X`-module.  Then `f_*F` is quasi-coherent.

Quasi-coherence of a module on `Y` is that of its restrictions to the étale charts of `Y` ([Stacks,
Tag 03LZ]), and the restriction of `f_*F` to a chart is the direct image along the base change of
`f` ([Stacks, Tag 03LX]).  Over a scheme `f` is represented by an affine morphism of schemes
([Stacks, Tag 03WG]).

## Main results

* `modulePushforwardInvIsoModulePullback`: the direct image along the inverse of an isomorphism is
  the inverse image along the isomorphism.
* `isQuasicoherentOnSite_modulePushforward_of_isAffineHom`: `f_*F` is quasi-coherent.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02KG, 03GA, 03LU, 03LX, 03LZ, 03WG, 07U8
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The direct image along the inverse of an isomorphism -/

/-- For an isomorphism `e : X ≅ Y` of algebraic spaces the functors `(e⁻¹)_*` and `e^*` from
`𝒪_Y`-modules to `𝒪_X`-modules agree. -/
def modulePushforwardInvIsoModulePullback {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y) :
    modulePushforward B S hS e.inv ≅ modulePullback B S hS e.hom :=
  Adjunction.rightAdjointUniq (modulePullbackAdjunction B S hS e.inv)
    ((modulePushforwardCoherence B S hS).modulePullbackEquivalence e.symm).toAdjunction

/-- The direct image along the inverse of an isomorphism preserves quasi-coherence. -/
theorem isQuasicoherentOnSite_modulePushforward_of_isIso {X Y : AlgebraicSpaces B S hS}
    (e : X ≅ Y) (F : Modules.{u, u} B S hS Y.1 Y.2) (hF : F.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS e.inv).obj F).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((modulePushforwardInvIsoModulePullback B S hS e).app F).symm
    (isQuasicoherentOnSite_modulePullback_of_isEtale B S hS e.hom
      (isEtale_of_isIso B S hS e.hom.hom) F hF)

/-! ### The direct image along an affine morphism -/

/-- The direct image of a quasi-coherent module along an affine morphism to the algebraic space of a
scheme is quasi-coherent. -/
private theorem isQuasicoherentOnSite_modulePushforward_schemeSpace (V : BigFppfOver B S hS)
    {X : AlgebraicSpaces B S hS} (f : X ⟶ schemeSpace V) (hf : IsAffineHom B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite := by
  obtain ⟨hrel, hprop⟩ := presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS
    X.property (schemeSpace V).property hf
  obtain ⟨T', g, fst, hsq⟩ := hrel (a := V) (𝟙 (schemeSpace V).obj)
  have hgaff : _root_.AlgebraicGeometry.IsAffineHom
      (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left) :=
    hprop.2 (𝟙 (schemeSpace V).obj) fst g hsq
  have hfst : IsIso fst := hsq.isIso_fst_of_isIso (IsIso.id _)
  have hemb : IsIso (ObjectProperty.homMk fst : schemeSpace T' ⟶ X) :=
    (ObjectProperty.isIso_hom_iff _).1 hfst
  have hw : fst ≫ f.hom = yoneda.map g := hsq.w.trans (Category.comp_id _)
  have hcomp : (ObjectProperty.homMk fst : schemeSpace T' ⟶ X) ≫ f = schemeSpaceMap g :=
    ObjectProperty.hom_ext _ hw
  have hk : inv (ObjectProperty.homMk fst : schemeSpace T' ⟶ X) ≫ schemeSpaceMap g = f := by
    rw [← hcomp, IsIso.inv_hom_id_assoc]
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso (modulePushforwardTriangleApp B S hS hk F)
    (isQuasicoherentOnSite_modulePushforward_representedSpaceMap B S hS g _
      (isQuasicoherentOnSite_modulePushforward_of_isIso B S hS
        (asIso (ObjectProperty.homMk fst : schemeSpace T' ⟶ X)) F hF))

/-- Let `f : X ⟶ Y` be an affine morphism of algebraic spaces over `S` and `F` a quasi-coherent
`𝒪_X`-module.  Then the direct image `f_*F` is quasi-coherent. -/
@[stacks 07U8 "quasi-coherence of the direct image"]
theorem isQuasicoherentOnSite_modulePushforward_of_isAffineHom
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite := by
  rw [isQuasicoherentOnSite_iff_forall_chartModuleRestriction]
  intro U
  let c : schemeSpace ((SmallEtale.toOver B S hS Y.1).obj U) ⟶ Y :=
    chartToSpace B S hS Y U
  have hc : IsEtale B S hS c.hom := isEtale_chartToSpace B S hS Y U
  let X' := AlgebraicSpaces.fiberProduct B S hS c f
  let f' : X' ⟶ schemeSpace ((SmallEtale.toOver B S hS Y.1).obj U) :=
    ObjectProperty.homMk (pullback.fst c.hom f.hom)
  let i : X' ⟶ X := ObjectProperty.homMk (pullback.snd c.hom f.hom)
  have sq : IsPullback i f' f c := (AlgebraicSpaces.isPullback_fiberProduct B S hS c f).flip
  have hiEt : IsEtale B S hS i.hom := isEtale_of_isPullback B S hS f' i c f sq.flip hc
  have hf' : IsAffineHom B S hS f'.hom :=
    isAffineHom_of_isPullback ((IsPullback.of_hasPullback c.hom f.hom).flip) hf
  have h1 : ((modulePushforward B S hS f').obj
      ((etaleModulePullback B S hS i hiEt).obj F)).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_modulePushforward_schemeSpace B S hS _ f' hf' _
      (isQuasicoherentOnSite_etaleModulePullback B S hS i hiEt F hF)
  have h2 : ((etaleModulePullback B S hS c hc).obj
      ((modulePushforward B S hS f).obj F)).IsQuasicoherentOnSite :=
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((modulePushforwardEtaleBaseChangeIso B S hS i f' f c sq hc).app F) h1
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((modulePullbackIsoEtaleModulePullback B S hS c hc).app
      ((modulePushforward B S hS f).obj F)).symm h2

/-- The direct image along an affine morphism of algebraic spaces preserves quasi-coherence. -/
theorem pushforwardPreservesQuasicoherence_of_isAffineHom {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom) :
    PushforwardPreservesQuasicoherence B S hS f :=
  isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS f hf

end AlgebraicGeometry.Space

end
