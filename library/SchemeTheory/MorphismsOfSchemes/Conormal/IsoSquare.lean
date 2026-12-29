/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/IsoSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import SchemeTheory.MorphismsOfSchemes.ConormalOpenFactorizations.Basic
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf

/-!
# The ideal sheaf and the conormal sheaf are invariant under isomorphisms

Let
```
Z₁ --j₁--→ X₁
|          |
a          b
↓          ↓
Z₂ --j₂--→ X₂
```
be a commuting square of ringed spaces in which `a` and `b` are **isomorphisms**. This file
transports the ideal sheaf and the conormal sheaf across such a square:

* `DCAG.ClosedImmersion.idealSheafIsoOfSquare` is `ℐ_{j₁} ≅ b^* ℐ_{j₂}`,
* `DCAG.ClosedImmersion.conormalSheafIsoOfSquare` is `𝒞_{j₁} ≅ a^* 𝒞_{j₂}`,
* `DCAG.ClosedImmersion.ambientPushforwardConormalIsoOfSquare` is
  `b_* ((j₁)_* 𝒞_{j₁}) ≅ (j₂)_* 𝒞_{j₂}`,

the last being the form in which the sections of a pushforward conormal sheaf over an open of
`X₁` become sections over the corresponding open of `X₂`.

This is the **second** of the two comparisons that the module docstring of
`SchemeTheory.MorphismsOfSchemes.Conormal.AffineModel` names as missing between the affine model of
[Stacks Project, Tag 01R3] part (2) and that tag's statement: "transport of the whole computation
along the isomorphisms `V ≅ Spec Γ(X, V)` and `j ⁻¹ᵁ V ≅ Spec (Γ(X, V) ⧸ I)`". It is proved here
for ringed spaces, which is where `DCAG.ClosedImmersion.idealSheaf` and
`DCAG.ClosedImmersion.conormalSheaf` live. **Nothing here carries a `01R3` attribute**: a
transport statement is not that tag's statement, and the scheme-level glue that would turn this
into Tag 01R3 part (2) — identifying `V.toScheme` with `Spec Γ(X, V)` as *ringed spaces* and the
sections of a restriction with sections over an open — is not in this file.

## Main definitions

* `RingedSpaceModuleAdjunction.modulePushforwardEquivalenceOfIso`: pushforward along an
  isomorphism of ringed spaces is an equivalence on sheaves of modules.
* `RingedSpaceModuleAdjunction.modulePullbackIsoPushforwardInv`: `b^* ≅ (b⁻¹)_*` for an
  isomorphism `b`.
* `DCAG.ClosedImmersion.pullbackIdealSheafCompIso` is `b^* ℐ_{j ≫ b} ≅ ℐ_j`, for `b` an
  isomorphism.
* `DCAG.ClosedImmersion.idealSheafCompIsoOfIso` is `ℐ_{a ≫ j} ≅ ℐ_j`, for `a` an isomorphism.

## Main results

* `RingedSpaceModuleAdjunction.isIso_structureSheafModuleHom_of_iso`: the structure-sheaf
  map of an isomorphism of ringed spaces is an isomorphism.
* Every bundled isomorphism below is pinned: `pullbackIdealSheafCompIso_hom_comp_ι`,
  `idealSheafCompIsoOfIso_hom_comp_ι`, `idealSheafIsoOfSquare_hom_comp_pullback_ι`,
  `pushforwardIdealSheafIsoOfSquare_hom_comp_ι`,
  `conormalSheafIsoOfSquare_hom_comp_pullback_ι`,
  `pushforwardConormalSheafIsoOfSquare_hom_comp_unit` and
  `ambientPushforwardConormalIsoOfSquare_hom`. A bundled isomorphism whose type does not mention
  its characterisation asserts nothing by itself.

## Implementation notes

The whole file rests on two observations.

The first is that for sheaves of modules on ringed spaces **pushforward is multiplicative on the
nose**: `RingedSpaceModuleAdjunction.modulePushforwardComp` and
`RingedSpaceModuleAdjunction.modulePushforwardId` have identity components, and
`RingedSpaceModuleAdjunction.structureSheafModuleHom_comp` is `rfl`. So pushforward along
an isomorphism is visibly an equivalence, and a pullback along an isomorphism is therefore a
pushforward along its inverse, hence exact, with invertible unit and counit. None of this needs a
description of the sections of a pullback.

The second is that the conjugation identity the open-immersion case turns on
(`DCAG.ClosedImmersion.modulePullback_structureSheafModuleHom_comp_counit`) holds for every
morphism of ringed spaces: both sides are transposes under `b^* ⊣ b_*` of the structure-sheaf map
of `j ≫ b`. Combined with
`RingedSpaceModuleAdjunction.isIso_modulePullbackUnitToUnit` — which is also already
available for every morphism — it identifies the two ideal sheaves as the kernels of one
morphism read in two vocabularies.

The ambient leg of the square is handled by that conjugation; the source leg is handled by
`CategoryTheory.Limits.kernelCompMono`, since `structureSheafModuleHom (a ≫ j₂)` is by `rfl`
`structureSheafModuleHom j₂` followed by the pushforward of the invertible
`structureSheafModuleHom a`.

Instance search cannot find `IsIso` of the counit of `b^* ⊣ b_*` on its own — an adjunction is
not a class, so `CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful` is unreachable from
the goal. The unit and counit are therefore packaged as named isomorphisms, exactly as
`AlgebraicGeometry.RingedSpace.modulePullbackPushforwardCounitOfRestrictIso` does for the
open-immersion case.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open AlgebraicGeometry AlgebraicGeometry.RingedSpace

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}}

/-! ### Pushforward and pullback along an isomorphism -/

/-- Pushforward of sheaves of modules preserves zero morphisms: it does not change the underlying
maps on sections, only the opens they are indexed by. This is
`RingedSpaceModuleAdjunction.modulePushforward_map_zero` as an instance. -/
instance modulePushforward_preservesZeroMorphisms (f : X ⟶ Y) :
    (modulePushforward f).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- **Pushforward along an isomorphism of ringed spaces is an equivalence** on sheaves of
modules, with inverse the pushforward along the inverse isomorphism.

Nothing is needed beyond multiplicativity of pushforward: the two composites are the
pushforwards along `b ≫ b⁻¹` and `b⁻¹ ≫ b`, and
`RingedSpaceModuleAdjunction.modulePushforwardComp` and
`RingedSpaceModuleAdjunction.modulePushforwardId` have identity components, so the two
unit and counit isomorphisms are assembled from `CategoryTheory.eqToIso` alone. -/
def modulePushforwardEquivalenceOfIso (b : X ≅ Y) :
    SheafOfModules.{u} (structureSheafRing X) ≌ SheafOfModules.{u} (structureSheafRing Y) :=
  .mk (modulePushforward b.hom) (modulePushforward b.inv)
    ((modulePushforwardId X).symm ≪≫ eqToIso (congrArg modulePushforward b.hom_inv_id.symm) ≪≫
      (modulePushforwardComp b.hom b.inv).symm)
    (modulePushforwardComp b.inv b.hom ≪≫
      eqToIso (congrArg modulePushforward b.inv_hom_id) ≪≫ modulePushforwardId Y)

/-- The functor of `RingedSpaceModuleAdjunction.modulePushforwardEquivalenceOfIso` is the
pushforward along `b`. -/
@[simp]
theorem modulePushforwardEquivalenceOfIso_functor (b : X ≅ Y) :
    (modulePushforwardEquivalenceOfIso b).functor = modulePushforward b.hom :=
  rfl

/-- The inverse of `RingedSpaceModuleAdjunction.modulePushforwardEquivalenceOfIso` is the
pushforward along `b⁻¹`. -/
@[simp]
theorem modulePushforwardEquivalenceOfIso_inverse (b : X ≅ Y) :
    (modulePushforwardEquivalenceOfIso b).inverse = modulePushforward b.inv :=
  rfl

/-- Pushforward along an isomorphism of ringed spaces is an equivalence, as an instance. -/
instance isEquivalence_modulePushforward_hom (b : X ≅ Y) :
    (modulePushforward b.hom).IsEquivalence :=
  (modulePushforwardEquivalenceOfIso b).isEquivalence_functor

/-- Pushforward along the inverse of an isomorphism of ringed spaces is an equivalence, as an
instance. -/
instance isEquivalence_modulePushforward_inv (b : X ≅ Y) :
    (modulePushforward b.inv).IsEquivalence :=
  (modulePushforwardEquivalenceOfIso b).isEquivalence_inverse

/-- **Pullback along an isomorphism is pushforward along its inverse**, `b^* ≅ (b⁻¹)_*`.

Both are left adjoint to `b_*`: the first by
`RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction`, the second because
`RingedSpaceModuleAdjunction.modulePushforwardEquivalenceOfIso` exhibits `b_*` and
`(b⁻¹)_*` as inverse equivalences. Pinned by
`RingedSpaceModuleAdjunction.unit_modulePullbackIsoPushforwardInv_hom_app`. -/
def modulePullbackIsoPushforwardInv (b : X ≅ Y) :
    modulePullback b.hom ≅ modulePushforward b.inv :=
  (modulePullbackPushforwardAdjunction b.hom).leftAdjointUniq
    (modulePushforwardEquivalenceOfIso b).symm.toAdjunction

/-- **Pullback along an isomorphism of ringed spaces is an equivalence**, being isomorphic to the
pushforward along the inverse isomorphism. This is what makes it exact. -/
instance isEquivalence_modulePullback_of_iso (b : X ≅ Y) :
    (modulePullback b.hom).IsEquivalence :=
  Functor.isEquivalence_of_iso (modulePullbackIsoPushforwardInv b).symm

/-- Pullback along an isomorphism of ringed spaces preserves zero morphisms, being isomorphic to
a pushforward. -/
instance modulePullback_preservesZeroMorphisms_of_iso (b : X ≅ Y) :
    (modulePullback b.hom).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (modulePullbackIsoPushforwardInv b).symm

/-! ### The structure-sheaf map of an isomorphism -/

/-- **The structure-sheaf map is the unit followed by the pushforward of its own transpose.**
This is `RingedSpaceModuleAdjunction.homEquiv_modulePullbackUnitToUnit` written out
through `CategoryTheory.Adjunction.homEquiv_unit`. -/
theorem structureSheafModuleHom_eq_unit_comp (f : X ⟶ Y) :
    structureSheafModuleHom f =
      (modulePullbackPushforwardAdjunction f).unit.app
          (SheafOfModules.unit (structureSheafRing Y)) ≫
        (modulePushforward f).map (modulePullbackUnitToUnit f) :=
  (homEquiv_modulePullbackUnitToUnit f).symm.trans (Adjunction.homEquiv_unit ..)

/-- **The structure-sheaf map of an isomorphism of ringed spaces is an isomorphism.** By
`RingedSpaceModuleAdjunction.structureSheafModuleHom_eq_unit_comp` it is the unit of
`b^* ⊣ b_*` at `𝒪_Y` followed by the pushforward of `b^* 𝒪_Y ⟶ 𝒪_X`; the latter is an
isomorphism for every morphism by
`RingedSpaceModuleAdjunction.isIso_modulePullbackUnitToUnit`, and the former because
`b^*` is an equivalence. -/
instance isIso_structureSheafModuleHom_of_iso (b : X ≅ Y) :
    IsIso (structureSheafModuleHom b.hom) := by
  rw [structureSheafModuleHom_eq_unit_comp]
  infer_instance

end RingedSpaceModuleAdjunction

end
