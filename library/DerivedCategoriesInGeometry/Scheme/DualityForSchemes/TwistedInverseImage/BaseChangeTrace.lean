/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BaseChangeTrace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChange
public import Preliminaries.Categories.Monoidal.ComparisonMapBaseChange

/-!
# Trace maps, units and the comparison map under Tor independent base change

For a cartesian square of quasi-compact and quasi-separated schemes

```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```

with `f` and `g` Tor independent, the base change map `β : Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*` of
derived direct image and the base change map `α : L(g')^* ∘ a ⟶ a' ∘ Lg^*` of the twisted inverse
images ([Stacks, Tag 0AA6]) are compatible with the counits (trace maps) and the units of
`Rf_* ⊣ a` and `Rf'_* ⊣ a'`.

## Main results

* `DCAG.Duality.map_trace_eq_baseChange_comp_trace_of_torIndependent` — [Stacks, Tag 0B6J].
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.Duality

variable {X' X Y' Y : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace Y'] [QuasiSeparatedSpace Y'] [CompactSpace Y]
  [QuasiSeparatedSpace Y] {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- `ξ` of a Tor independent cartesian square, in the shape of
`DCAG.CategoryTheory.BaseChange.rightAdjointSquare`, is invertible ([Stacks, Tag 0A9K]). -/
theorem isIso_rightAdjointSquare_of_torIndependent (sq : IsPullback g' f' f g)
    (hTor : TorIndependent f g) :
    IsIso (DCAG.CategoryTheory.BaseChange.rightAdjointSquare
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
        (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g))
        (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g'))
        (quasiCoherentDerivedPullbackCompIso f' g)
        (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
        (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (twistedInverseImageAdjunction f'
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))) := by
  rw [← twistedInverseImagePushforwardBaseChange_eq_rightAdjointSquare]
  exact isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hTor

/-- **[Stacks, Tag 0B6J] (trace map and base change).** For a cartesian square of
quasi-compact and quasi-separated schemes with `f` and `g` Tor independent, the maps
`1 ⋆ Tr_f : Lg^* ∘ Rf_* ∘ a ⟶ Lg^*` and `Tr_{f'} ⋆ 1 : Rf'_* ∘ a' ∘ Lg^* ⟶ Lg^*` agree via the
base change maps `β : Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*` and `α : L(g')^* ∘ a ⟶ a' ∘ Lg^*`
(Equation 48.5.0.1): `Lg^*(Tr_{f,K}) = Tr_{f',Lg^*K} ∘ Rf'_*(α_K) ∘ β_{a(K)}` for every `K`. -/
@[stacks 0B6J]
theorem map_trace_eq_baseChange_comp_trace_of_torIndependent (sq : IsPullback g' f' f g)
    (hTor : TorIndependent f g) (K : quasiCoherentDerivedCategory Y) :
    haveI := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hTor
    (quasiCoherentDerivedPullback g (isQuasicoherent_homology_derivedPullback' g)).map
        ((twistedInverseImageAdjunction f
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).counit.app K) =
      (quasiCoherentDerivedBaseChange g' f' f g
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
          (isQuasicoherent_homology_derivedPullback' g)
          (isQuasicoherent_homology_derivedPullback' g') sq.w).app
          ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K) ≫
        (quasiCoherentDerivedPushforward f'
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f')).map
          ((twistedInverseImageBaseChangeMap g' f' f g
            (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
            (isQuasicoherent_homology_derivedPushforward_of_qcqs g) sq).app K) ≫
          (twistedInverseImageAdjunction f'
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f')).counit.app
            ((quasiCoherentDerivedPullback g
              (isQuasicoherent_homology_derivedPullback' g)).obj K) := by
  have := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hTor
  have := isIso_rightAdjointSquare_of_torIndependent sq hTor
  rw [quasiCoherentDerivedBaseChange_eq_twoSquare,
    twistedInverseImageBaseChangeMap_eq_rightAdjointBaseChange sq]
  exact DCAG.CategoryTheory.BaseChange.map_counit_eq_twoSquare_comp_map_rightAdjointBaseChange
    _ _ _ _ _ _ _ _ K

end DCAG.Duality

end
