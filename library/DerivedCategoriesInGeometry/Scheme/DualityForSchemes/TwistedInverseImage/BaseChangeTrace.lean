/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BaseChangeTrace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChange

/-!
# The trace map and Tor independent base change

For a cartesian square of quasi-compact and quasi-separated schemes

```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```

with `f` and `g` Tor independent, the base change maps `β : Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*` and
`α : L(g')^* ∘ a ⟶ a' ∘ Lg^*` ([Stacks, Tag 0AA6]) are compatible with the trace maps
`Rf_* ∘ a ⟶ id` and `Rf'_* ∘ a' ⟶ id`.

## Main results

* `DCAG.Duality.map_trace_eq_baseChange_comp_trace_of_torIndependent`: the trace map is compatible
  with Tor independent base change ([Stacks, Tag 0B6J]).

## References

* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0B6J](https://stacks.math.columbia.edu/tag/0B6J)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.Duality

variable {X' X Y' Y : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace Y'] [QuasiSeparatedSpace Y'] [CompactSpace Y]
  [QuasiSeparatedSpace Y] {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The transformation `ξ` of a Tor independent cartesian square is invertible ([Stacks, Tag 0A9K]),
for `ξ` as `DCAG.CategoryTheory.BaseChange.rightAdjointSquare`. -/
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

/-- **The trace map and base change**, [Stacks, Tag 0B6J].  For a cartesian square of quasi-compact
and quasi-separated schemes with `f` and `g` Tor independent, and the base change maps
`β : Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*` and `α : L(g')^* ∘ a ⟶ a' ∘ Lg^*`, one has
`Lg^*(Tr_{f,K}) = Tr_{f',Lg^*K} ∘ Rf'_*(α_K) ∘ β_{a(K)}` for every `K`. -/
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
