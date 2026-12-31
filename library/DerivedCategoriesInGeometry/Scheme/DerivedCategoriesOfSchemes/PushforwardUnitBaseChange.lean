/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/PushforwardUnitBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Schemes.AffineBaseChange.StructureSheaf
import Preliminaries.Tags.StacksAttribute

/-!
# Base change of the direct image of the structure sheaf along an affine morphism

For a cartesian square of schemes

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `g` affine, `g'` is affine and `f^*(g_*𝒪_{S'}) ≅ g'_*𝒪_{X'}`: the base change isomorphism
`f^*g_* ≅ g'_*f'^*` for affine morphisms ([Stacks, Tag 02KG]) at the structure sheaf of `S'`.

## Main definitions

* `AlgebraicGeometry.pullbackPushforwardUnitIso`: the isomorphism `f^*(g_*𝒪_{S'}) ≅ g'_*𝒪_{X'}`.

## Main results

* `AlgebraicGeometry.isQuasicoherent_pushforward_unitObj`: the direct image of the structure sheaf
  along an affine morphism is quasi-coherent.
* `AlgebraicGeometry.isAffineHom_of_isPullback_right`: `g'` is affine.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.AffineBaseChange

universe u

namespace AlgebraicGeometry

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The structure sheaf of a scheme is quasi-coherent. -/
instance isQuasicoherent_unitObj (Z : Scheme.{u}) : (unitObj Z).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit Z

/-- The direct image of the structure sheaf along an affine morphism is quasi-coherent. -/
instance isQuasicoherent_pushforward_unitObj (h : S' ⟶ S) [IsAffineHom h] :
    ((Scheme.Modules.pushforward h).obj (unitObj S')).IsQuasicoherent :=
  inferInstance

/-- In a cartesian square of schemes, the base change `g'` of an affine morphism `g` is affine. -/
theorem isAffineHom_of_isPullback_right (hsq : IsPullback g' f' f g) [IsAffineHom g] :
    IsAffineHom g' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip inferInstance

/-- **Base change of `g_*𝒪_{S'}`.**  For a cartesian square of schemes with `g` affine,
`f^*(g_*𝒪_{S'}) ≅ g'_*𝒪_{X'}` ([Stacks, Tag 02KG] at the structure sheaf).  See also [EGA, II,
1.5.5]. -/
def pullbackPushforwardUnitIso (hsq : IsPullback g' f' f g) [IsAffineHom g] :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward g).obj (unitObj S')) ≅
      (Scheme.Modules.pushforward g').obj (unitObj X') :=
  haveI : IsIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
      hsq.flip.w).app (unitObj S')) :=
    DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
      hsq.flip (unitObj S')
  asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
      hsq.flip.w).app (unitObj S')) ≪≫
    (Scheme.Modules.pushforward g').mapIso (pullbackUnitIso f')

/-- The isomorphism `f^*(g_*𝒪_{S'}) ≅ g'_*𝒪_{X'}` is the base change map at `𝒪_{S'}` followed by
`g'_*` of the isomorphism `(f')^*𝒪_{S'} ≅ 𝒪_{X'}`. -/
theorem pullbackPushforwardUnitIso_hom (hsq : IsPullback g' f' f g) [IsAffineHom g] :
    (pullbackPushforwardUnitIso hsq).hom =
      (DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
          hsq.flip.w).app (unitObj S') ≫
        (Scheme.Modules.pushforward g').map (pullbackUnitIso f').hom :=
  rfl

end AlgebraicGeometry

end
