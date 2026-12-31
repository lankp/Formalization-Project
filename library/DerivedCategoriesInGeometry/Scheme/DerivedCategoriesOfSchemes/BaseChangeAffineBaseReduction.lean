/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeAffineBaseReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeLocalization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ReflectsIsomorphismsQuasicoherent
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
import Preliminaries.Tags.StacksAttribute

/-!
# Derived base change over affine bases and direct image along the base

For a cartesian square of schemes

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `f` quasi-compact and quasi-separated and `S`, `S'` affine, and `K` a complex on `X` with
quasi-coherent cohomology, both sides of the derived base change map `Lg^*Rf_*K ⟶ Rf'_*L(g')^*K` of
[Stacks, Tag 08HY] have quasi-coherent cohomology.  Since `g` is affine, the map is invertible as
soon as its image under `Rg_*` is.

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_derivedPullback_derivedPushforward`,
  `AlgebraicGeometry.isQuasicoherent_homology_derivedPushforward_derivedPullback`: the two sides of
  the base change map have quasi-coherent cohomology.
* `AlgebraicGeometry.isIso_derivedBaseChangeMap_of_isIso_derivedPushforward_map`: the base change
  map is invertible if `Rg_*` of it is.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08I8](https://stacks.math.columbia.edu/tag/08I8)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {X' X S' S : Scheme.{u}}

/-- `Lg^*(Rf_*K)` has quasi-coherent cohomology if `K` has and `f` is quasi-compact and
quasi-separated with affine target ([Stacks, Tag 08D5] and [Stacks, Tag 08DW]). -/
theorem isQuasicoherent_homology_derivedPullback_derivedPushforward
    (f : X ⟶ S) (g : S' ⟶ S) [IsAffine S] [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj K).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing S'.toRingedSpace)) i).obj
      ((derivedPullback g.toLRSHom.toShHom).obj
        ((derivedPushforward f.toLRSHom.toShHom).obj K))).IsQuasicoherent :=
  DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel g _
    (fun j ↦ isQuasicoherent_homologyFunctor_derivedPushforward f K hK j) i

/-- `Rf'_*(L(g')^*K)` has quasi-coherent cohomology if `K` has and `f'` is quasi-compact and
quasi-separated with affine target ([Stacks, Tag 08DW] and [Stacks, Tag 08D5]). -/
theorem isQuasicoherent_homology_derivedPushforward_derivedPullback
    (g' : X' ⟶ X) (f' : X' ⟶ S') [IsAffine S'] [QuasiCompact f'] [QuasiSeparated f']
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj K).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing S'.toRingedSpace)) i).obj
      ((derivedPushforward f'.toLRSHom.toShHom).obj
        ((derivedPullback g'.toLRSHom.toShHom).obj K))).IsQuasicoherent :=
  isQuasicoherent_homologyFunctor_derivedPushforward f' _
    (fun j ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel g' K hK j) i

/-- **Derived base change over affine bases can be tested after `Rg_*`.**  For a cartesian square
of schemes with `f` quasi-compact and quasi-separated and `S`, `S'` affine, and `K` on `X` with
quasi-coherent cohomology, the derived base change map of [Stacks, Tag 08HY] is invertible if its
image under `Rg_*` is.  See also [Stacks, Tag 08I8] and [Stacks, Tag 08IB]. -/
theorem isIso_derivedBaseChangeMap_of_isIso_derivedPushforward_map
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [IsAffine S] [IsAffine S'] (hsq : IsPullback g' f' f g)
    (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj K).IsQuasicoherent)
    (h : IsIso ((derivedPushforward g.toLRSHom.toShHom).map
      (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq K))) :
    IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g'.toLRSHom.toShHom
      f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq K) := by
  have := hqc
  have := hqs
  have : QuasiCompact f' := MorphismProperty.of_isPullback (P := @QuasiCompact) hsq hqc
  have : QuasiSeparated f' := MorphismProperty.of_isPullback (P := @QuasiSeparated) hsq hqs
  have : IsAffineHom g := isAffineHom_of_isAffine g
  exact DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isIso_of_isIso_derivedPushforward g
    (isQuasicoherent_homology_derivedPullback_derivedPushforward f g K hK)
    (isQuasicoherent_homology_derivedPushforward_derivedPullback g' f' K hK) _ h

end AlgebraicGeometry

end
