/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedDerivedPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Morphisms.PseudoCoherent.RepresentedDerivedPullbackComparisonConstruction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition

/-!
# Fourier–Mukai functors of schemes and of the algebraic spaces they represent

Let `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` be the derived associated-module functor from the Zariski site of a
scheme `T` to the small étale site of the algebraic space `h_T` it represents. For a span
`T₁ ←p− W −q→ T₂` of schemes of the big fppf site, with `q` quasi-compact and quasi-separated, and
`K ∈ D_qc(W)`, the functor `Rq_*(Lp^*(-) ⊗^L K)` on `D_qc(T₁)` corresponds under `ε^*` to the
functor `R(h_q)_*(L(h_p)^*(-) ⊗^L ε^*K)`.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensor`: the functor `Lp^*(-) ⊗^L K` from
  `D_qc(X)` to `D_qc(Y)`.
* `AlgebraicGeometry.Space.representedDerivedAssociatedModuleSpanIso`:
  `ε^*(Rq_*(Lp^*M ⊗^L K)) ≅ R(h_q)_*(L(h_p)^*(ε^*M) ⊗^L ε^*K)`, naturally in `M ∈ D_qc(T₁)`.

## References

* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- `Lp^*(-) ⊗^L K : D_qc(X) ⥤ D_qc(Y)`, for a morphism of schemes `p : Y ⟶ X` and
`K ∈ D_qc(Y)` ([Stacks, Tag 08DW], [Stacks, Tag 08DX]). -/
def quasicoherentDerivedPullbackTensor {X Y : Scheme.{u}} (p : Y ⟶ X)
    (K : DerivedCategory Y.Modules) (hK : DCAG.Duality.derivedQuasiCoherent Y K) :
    DCAG.Duality.quasiCoherentDerivedCategory X ⥤
      DCAG.Duality.quasiCoherentDerivedCategory Y :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPullback p.toLRSHom.toShHom ⋙
    (derivedTensorProductFunctor Y.toRingedSpace.sheaf).flip.obj K)
    fun M ↦ isQCohAll_dtenR (isQCohAll_dpull p M.property) hK

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T₁ T₂ W : BigFppfOver B S hS}
  (p : W ⟶ T₁) (q : W ⟶ T₂)

/-- **`ε^*(Rq_*(Lp^*M ⊗^L K)) ≅ R(h_q)_*(L(h_p)^*(ε^*M) ⊗^L ε^*K)`**, naturally in `M ∈ D_qc(T₁)`,
for morphisms of schemes `p : W ⟶ T₁` and `q : W ⟶ T₂` of the site, with `q` quasi-compact and
quasi-separated, and `K ∈ D_qc(W)`. The functor `ε^*` commutes with the derived pullbacks
(AxiomMath's `representedDerivedPullbackComparisonIso`), with the derived tensor products
(`representedDerivedAssociatedModuleTensorIso`) and with the derived direct images
(`representedDerivedAssociatedModulePushforwardIso`). -/
def representedDerivedAssociatedModuleSpanIso
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map q)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map q)]
    (K : DerivedCategory ((BigFppfOver.toScheme B S hS).obj W).Modules)
    (hK : DCAG.Duality.derivedQuasiCoherent ((BigFppfOver.toScheme B S hS).obj W) K) :
    (DCAG.Duality.derivedQuasiCoherent ((BigFppfOver.toScheme B S hS).obj T₁)).ι ⋙
        (derivedPullback ((BigFppfOver.toScheme B S hS).map p).toLRSHom.toShHom ⋙
          (derivedTensorProductFunctor
            ((BigFppfOver.toScheme B S hS).obj W).toRingedSpace.sheaf).flip.obj K ⋙
          derivedPushforward ((BigFppfOver.toScheme B S hS).map q).toLRSHom.toShHom) ⋙
        representedDerivedAssociatedModule B S hS T₂ ≅
      (DCAG.Duality.derivedQuasiCoherent ((BigFppfOver.toScheme B S hS).obj T₁)).ι ⋙
        representedDerivedAssociatedModule B S hS T₁ ⋙
        (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS p) ⋙
          (smallEtaleDerivedTensor B S hS (representedSpace W)).flip.obj
            ((representedDerivedAssociatedModule B S hS W).obj K) ⋙
          smallEtaleDerivedModulePushforward B S hS (representedSpaceMap B S hS q)) :=
  Functor.isoWhiskerLeft
      (quasicoherentDerivedPullbackTensor ((BigFppfOver.toScheme B S hS).map p) K hK)
      (representedDerivedAssociatedModulePushforwardIso q) ≪≫
    Functor.isoWhiskerLeft
      ((DCAG.Duality.derivedQuasiCoherent ((BigFppfOver.toScheme B S hS).obj T₁)).ι ⋙
        derivedPullback ((BigFppfOver.toScheme B S hS).map p).toLRSHom.toShHom)
      (Functor.isoWhiskerRight (representedDerivedAssociatedModuleTensorIso W K)
        (smallEtaleDerivedModulePushforward B S hS (representedSpaceMap B S hS q))) ≪≫
    Functor.isoWhiskerLeft
      (DCAG.Duality.derivedQuasiCoherent ((BigFppfOver.toScheme B S hS).obj T₁)).ι
      (Functor.isoWhiskerRight (representedDerivedPullbackComparisonIso p).symm
        ((smallEtaleDerivedTensor B S hS (representedSpace W)).flip.obj
            ((representedDerivedAssociatedModule B S hS W).obj K) ⋙
          smallEtaleDerivedModulePushforward B S hS (representedSpaceMap B S hS q)))

end AlgebraicGeometry.Space
