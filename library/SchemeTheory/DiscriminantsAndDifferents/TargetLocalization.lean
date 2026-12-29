/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/TargetLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Noetherian.Basic
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleLocalization

/-!
# Localizing the relative dualizing module in the target

Let `A → B` be a quasi-finite map of Noetherian rings and `g` an element of `B`. The relative
dualizing module of the localization `B_g` over `A` is the localization of the relative
dualizing module of `B` over `A` away from `g`. This file constructs that identification for an
arbitrary model of the localized module, computes it on pure tensors, and shows that it does not
depend on either of the two finite-open factorizations involved.

## Main definitions

* `DCAG.Discriminant.localizedModule_dualizingModule_equiv` identifies a localization of the
  relative dualizing module away from `g` with the relative dualizing module of `B_g`.

## Main results

* `DCAG.Discriminant.localizedModule_dualizingModule_equiv_natural` and
  `DCAG.Discriminant.localizedModule_dualizingModule_equiv_natural_in_source` are its
  naturality in the factorization of `B_g`, and in both factorizations at once.

## Implementation notes

The localized module is taken as an abstract `IsLocalizedModule` over the powers of `g`, so the
statements apply to any model of it; the identification is obtained by comparing that model with
the concrete scalar extension `B_g ⊗[B] ω` of `DCAG.Discriminant.targetLocalizationMap`.

Because a map out of a localized module is determined by its composite with the localization
map, both naturality statements are reduced to an identity between maps out of the relative
dualizing module itself, and then to pure tensors.

## References

* [Stacks Project, Tag 0BT2](https://stacks.math.columbia.edu/tag/0BT2)
-/

@[expose] public section

namespace DCAG.Discriminant

universe u v w x y z t q s

open Topology
open scoped TensorProduct

attribute [local instance] algebraDualModule

/-- **Stacks Project, Tag 0BT2, part (2).** Localizing the relative dualizing module away from
an element of the target gives the relative dualizing module of the localized target. -/
@[stacks 0BT2 "part (2)"]
public noncomputable def localizedModule_dualizingModule_equiv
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
