/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BaseChangeRestrictionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.ProperRestriction

/-!
# The base change map along an open immersion and restriction to opens

For a cartesian square of schemes

```
U --j'--> X
|         |
f'        f
v         v
V --j---> Y
```

with `j` an open immersion, let `a`, `a'` be the right adjoints of `Rf_*`, `Rf'_*` on `D_QCoh`
([Stacks, Tag 0A9E]).  The base change map `L(j')^*a(K) ⟶ a'(Lj^*K)` ([Stacks, Tag 0AA6]) is
invertible if and only if the restriction map `(j')^*a(K) ⟶ a'(j^*K)` ([Stacks, Tag 0A9L]) is. So
it is invertible for `K ∈ D⁺_QCoh(𝒪_Y)`, `f` proper and `Y` Noetherian.

## Main results

* `DCAG.Duality.twistedInverseImageBaseChangeMap_app_eq`: the base change map at an object.
* `DCAG.Duality.isIso_twistedInverseImageBaseChangeMap_app_iff`: one map is invertible if and only
  if the other is.
* `DCAG.Duality.isIso_twistedInverseImageBaseChangeMap_app_of_isProper`: the base change map is
  invertible on `D⁺_QCoh(𝒪_Y)` for `f` proper and `Y` Noetherian.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

open OpenImmersion

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  (hpushj' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward j').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushj : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward j).obj K.obj)).IsQuasicoherent)
  [(quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
  [(quasiCoherentDerivedPushforward f' hpushf').IsLeftAdjoint]
  (sq : IsPullback j' f' f j)
  [IsIso (twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf hpushf' hpushj sq)]

/-- **The base change map `L(j')^*a(K) ⟶ a'(Lj^*K)` at an object `K`**: the unit of `Lj^* ⊣ Rj_*`,
then `ξ⁻¹`, then the counit of `L(j')^* ⊣ Rj'_*`. -/
theorem twistedInverseImageBaseChangeMap_app_eq (K : quasiCoherentDerivedCategory Y) :
    (twistedInverseImageBaseChangeMap j' f' f j hpushj' hpushf hpushf' hpushj sq).app K =
      (quasiCoherentDerivedPullback' j').map ((twistedInverseImage f hpushf).map
          ((quasiCoherentDerivedAdjunction j (isQuasicoherent_homology_derivedPullback' j)
            hpushj).unit.app K)) ≫
        (quasiCoherentDerivedPullback' j').map
          ((inv (twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf hpushf'
            hpushj sq)).app ((quasiCoherentDerivedPullback' j).obj K)) ≫
        (quasiCoherentDerivedAdjunction j' (isQuasicoherent_homology_derivedPullback' j')
            hpushj').counit.app
          ((twistedInverseImage f' hpushf').obj ((quasiCoherentDerivedPullback' j).obj K)) := by
  simp [twistedInverseImageBaseChangeMap]

variable [IsOpenImmersion j] [IsOpenImmersion j']

/-- **The base change map `L(j')^*a(K) ⟶ a'(Lj^*K)` along an open immersion is invertible if and
only if the restriction map `(j')^*a(K) ⟶ a'(j^*K)` is.** -/
theorem isIso_twistedInverseImageBaseChangeMap_app_iff (K : quasiCoherentDerivedCategory Y) :
    IsIso ((twistedInverseImageBaseChangeMap j' f' f j hpushj' hpushf hpushf' hpushj sq).app K) ↔
      IsIso ((twistedInverseImageRestrictionMap j' f' f j hpushj' hpushf hpushf' hpushj
          (isQuasicoherent_homology_derivedRestrict j)
          (isQuasicoherent_homology_derivedRestrict j') sq).app K) := by
  let adj₁ := quasiCoherentDerivedAdjunction j (isQuasicoherent_homology_derivedPullback' j) hpushj
  let adj₂ := quasiCoherentDerivedRestrictAdjunction j (isQuasicoherent_homology_derivedRestrict j)
    hpushj
  let adj₁' := quasiCoherentDerivedAdjunction j' (isQuasicoherent_homology_derivedPullback' j')
    hpushj'
  let adj₂' := quasiCoherentDerivedRestrictAdjunction j'
    (isQuasicoherent_homology_derivedRestrict j') hpushj'
  let e := adj₂.leftAdjointUniq adj₁
  let e' := adj₂'.leftAdjointUniq adj₁'
  let a := twistedInverseImage f hpushf
  have hc₂ : IsIso adj₂'.counit := isIso_liftDerivedRestrictPushforwardAdjunction_counit j' _ _ _ _
  have hc₁ : ∀ Z, IsIso (adj₁'.counit.app Z) := fun Z ↦
    IsIso.of_isIso_fac_left (Adjunction.leftAdjointUniq_hom_app_counit adj₂' adj₁' Z)
  have hη : adj₁.unit.app K = adj₂.unit.app K ≫
      (quasiCoherentDerivedPushforward j hpushj).map (e.hom.app K) :=
    (Adjunction.unit_leftAdjointUniq_hom_app adj₂ adj₁ K).symm
  rw [isIso_twistedInverseImageRestrictionMap_app_iff, twistedInverseImageBaseChangeMap_app_eq,
    isIso_comp_right_iff,
    ← NatIso.isIso_map_iff e' (a.map (adj₁.unit.app K)), hη, Functor.map_comp, Functor.map_comp]
  exact isIso_comp_right_iff _ _

/-- **The base change map `L(j')^*a(K) ⟶ a'(Lj^*K)` along an open immersion is invertible on
`D⁺_QCoh(𝒪_Y)`** for `f` proper and `Y` Noetherian ([Stacks, Tag 0A9P], part (2)). -/
theorem isIso_twistedInverseImageBaseChangeMap_app_of_isProper [IsNoetherian Y] [IsProper f]
    (K : quasiCoherentDerivedCategory Y) (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    IsIso ((twistedInverseImageBaseChangeMap j' f' f j hpushj' hpushf hpushf' hpushj sq).app K) :=
  (isIso_twistedInverseImageBaseChangeMap_app_iff j' f' f j hpushj' hpushf hpushf' hpushj sq
    K).2 (isIso_twistedInverseImageRestrictionMap_app_of_isProper j' f' f j sq K hK)

end DCAG.Duality

end
