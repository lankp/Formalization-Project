/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/TargetLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleLocalization

/-!
# The localization of the relative dualizing module

Let `A → B` be a quasi-finite homomorphism of Noetherian rings and `g ∈ B`. The relative dualizing
module of `B_g` over `A` is the localization of the one of `B` at `g`.

## Main definitions

* `DCAG.Discriminant.localizedModule_dualizingModule_equiv`: localizing the relative dualizing
  module away from an element of the target gives the relative dualizing module of the localized
  target.

## References

* [Stacks Project, Tag 0BT2](https://stacks.math.columbia.edu/tag/0BT2)
-/

@[expose] public section

namespace DCAG.Discriminant

universe u v w x y z t q s

open Topology
open scoped TensorProduct

attribute [local instance] algebraDualModule

/-- Localizing the relative dualizing module away from an element of the target gives the relative
dualizing module of the localized target. -/
@[stacks 0BT2 "part (2)"]
noncomputable def localizedModule_dualizingModule_equiv
    {A : Type u} {B : Type v} {Bg : Type w} {M : Type x}
    [CommRing A] [CommRing B] [CommRing Bg]
    [Algebra A B] [Algebra B Bg] [Algebra A Bg] [IsScalarTower A B Bg]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra.QuasiFinite A B]
    (g : B) [IsLocalization.Away g Bg]
    (F : FiniteOpenFactorization.{u, v, y} A B)
    (G : FiniteOpenFactorization.{u, w, z} A Bg)
    [AddCommGroup M] [Module B M] [Module Bg M] [IsScalarTower B Bg M]
    (localizationMap : dualizingModule F →ₗ[B] M)
    (hM : IsLocalizedModule (Submonoid.powers g) localizationMap) :
    M ≃ₗ[Bg] dualizingModule G := by
  let FLoc : FiniteOpenFactorization.{u, w, y} A Bg := locFact (Bg := Bg) g F
  let locMap := targetLocalizationMap (Bg := Bg) g F
  letI : IsLocalizedModule (Submonoid.powers g) locMap :=
    targetLocalizationMap_isLocalized g F
  let eLocB := IsLocalizedModule.linearEquiv
    (Submonoid.powers g) localizationMap locMap
  let e₁ := LinearEquiv.extendScalarsOfIsLocalization
    (Submonoid.powers g) Bg eLocB
  exact (e₁.trans (dualizingTensorLocalizationEquiv (Bg := Bg) g F)).trans
    (dualizingModuleEquiv FLoc G)

end DCAG.Discriminant
