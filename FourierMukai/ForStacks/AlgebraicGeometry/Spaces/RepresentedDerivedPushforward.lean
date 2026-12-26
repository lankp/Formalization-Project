/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.RepresentedDerivedTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedTfae
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentDerivedSquare
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDecent

/-!
# The derived direct image of a scheme and of the algebraic space it represents

Let `g : T' ⟶ T` be a quasi-compact and quasi-separated morphism of schemes of the big fppf site,
`h_g : h_{T'} ⟶ h_T` the morphism of algebraic spaces it represents, and
`ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` the derived associated-module functor from the Zariski site of `T` to
the small étale site of `h_T`. On the complexes with quasi-coherent cohomology,
`ε^* ∘ Rg_* ≅ R(h_g)_* ∘ ε^*`, by [Stacks, Tag 08GH].

## Main definitions

* `AlgebraicGeometry.Space.representedDerivedAssociatedModulePushforwardIso`:
  `ε^*(Rg_*E) ≅ R(h_g)_*(ε^*E)`, naturally in `E ∈ D_qc(T')`.

## References

* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T' T : BigFppfOver B S hS}
  (g : T' ⟶ T)

/-- **`Lε^* ∘ Rg_* ≅ R(h_g)_* ∘ Lε^*` on the complexes with quasi-coherent cohomology**, with `Rg_*`
the derived direct image of the Zariski ringed topoi, for `h_g` quasi-compact and quasi-separated.
It follows from AxiomMath's `representedZariskiQuasicoherentDerivedPushforwardSquareIso`
([Stacks, Tag 08GH]) and from the equivalence `D_qc(T) ≌ D_qc(h_T)` of [Stacks, Tag 071Q]. -/
def representedZariskiDerivedPullbackPushforwardIso
    (hfqc : IsQuasiCompact B S hS (representedSpaceMap B S hS g).hom)
    (hfqs : IsQuasiSeparated B S hS (representedSpaceMap B S hS g).hom) :
    (ObjectProperty.ι _ : Stacks.Duality.quasiCoherentDerivedCategory
          (representedSchemeRepresentedZariskiRingedToposHom B S hS T') ⥤ _) ⋙
        Stacks.Cohomology.DerivedPushforward.derivedPushforward
          (X := (representedSchemeRepresentedZariskiRingedToposHom B S hS T').zariskiRingedTopos)
          (Y := (representedSchemeRepresentedZariskiRingedToposHom B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom ⋙
        representedZariskiDerivedPullback B S hS T ≅
      ObjectProperty.ι _ ⋙ representedZariskiDerivedPullback B S hS T' ⋙
        derivedModulePushforward B S hS (representedSpaceMap B S hS g) :=
  let E' := representedZariskiQuasicoherentDerivedEquivalence B S hS T'
  let E := representedZariskiQuasicoherentDerivedEquivalence B S hS T
  let R := quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hfqc hfqs
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (representedZariskiQuasicoherentDerivedPushforwardSquareIso g hfqc hfqs) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (E'.functor ⋙ R ⋙ E.inverse)
      (representedZariskiQuasicoherentDerivedPullbackCompιIso T).symm ≪≫
    Functor.isoWhiskerLeft E'.functor (Functor.isoWhiskerLeft R
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
        Functor.leftUnitor _) ≪≫
      quasicoherentDerivedPushforwardCompιIso B S hS (representedSpaceMap B S hS g) hfqc hfqs) ≪≫
    Functor.isoWhiskerRight (representedZariskiQuasicoherentDerivedPullbackCompιIso T')
      (derivedModulePushforward B S hS (representedSpaceMap B S hS g))

/-- **`ε^*(Rg_*E) ≅ R(h_g)_*(ε^*E)`**, naturally in `E ∈ D_qc(T')`, for a quasi-compact and
quasi-separated morphism `g : T' ⟶ T` of schemes of the site: the derived direct image on the
Zariski sites corresponds to the one on the small étale sites of the represented spaces
([Stacks, Tag 08GH]). -/
def representedDerivedAssociatedModulePushforwardIso
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map g)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map g)] :
    (ObjectProperty.ι _ : Stacks.Duality.quasiCoherentDerivedCategory
          ((BigFppfOver.toScheme B S hS).obj T') ⥤ _) ⋙
        Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom ⋙
        representedDerivedAssociatedModule B S hS T ≅
      ObjectProperty.ι _ ⋙ representedDerivedAssociatedModule B S hS T' ⋙
        derivedModulePushforward B S hS (representedSpaceMap B S hS g) :=
  Functor.isoWhiskerLeft _
      (Functor.isoWhiskerLeft _ (representedZariskiDerivedPullbackIsoAssociatedModule T).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Hom.zariskiDerivedPushforwardIso
          ((BigFppfOver.toScheme B S hS).map g)).symm
          (representedZariskiDerivedPullback B S hS T)) ≪≫
    representedZariskiDerivedPullbackPushforwardIso g
      (isQuasiCompact_yoneda_map_of_quasiCompact B S hS g inferInstance)
      ((isQuasiSeparated_yoneda_map_iff B S hS g).2 inferInstance) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (representedZariskiDerivedPullbackIsoAssociatedModule T') _)

end AlgebraicGeometry.Space
