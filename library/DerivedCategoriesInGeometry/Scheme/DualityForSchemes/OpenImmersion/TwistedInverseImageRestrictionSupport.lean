/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/TwistedInverseImageRestrictionSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestriction
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction
public import Preliminaries.DerivedCategories.LocalizingAdmissible

/-!
# Support of the twisted inverse image and the comparison of Tag 0A9L

Let `f : X ⟶ Y` be a morphism of schemes, let `j : V ⟶ Y` be an open immersion and let

```
U --j'--> X
|         |
f'        f
v         v
V --j---> Y
```

be the base change of `j` along `f`, so that `U = f^{-1}(V)`. Write `a` and `a'` for the twisted
inverse images of [Stacks, Tag 0A9E] along `f` and `f'` and write

`(0A9L) : (j')^* ∘ a ⟶ a' ∘ j^*`

for the comparison of [Stacks, Tag 0A9L], which is
`DCAG.Duality.OpenImmersion.twistedInverseImageRestrictionMap`.

[Stacks, Tag 0A9N] relates the support of the values of `a` to invertibility of (0A9L). Its
part (2) is proved here: *for every `Q` in `D_QCoh(𝒪_Y)` supported on `Y ∖ V` the image `a(Q)` is
supported on `X ∖ U` if and only if (0A9L) is an isomorphism on all `K` in `D_QCoh(𝒪_Y)`.*

The argument is the source's, read through two elementary reductions.

*Support off an open is vanishing of the restriction.* Restriction along an open immersion is
exact, so it commutes with the cohomology sheaves, and the stalk of a restricted module at a
point of the open is the stalk of the module at its image. Hence the cohomology of `E` is
supported in the complement of the image of `j` exactly when `j^*E` is a zero object —
`cohomologySupportedOn_compl_range_iff_isZero_derivedRestrict`.

*The comparison is the restricted unit, up to two invertible arrows.* The composite defining
(0A9L) is `(j')^*` of `a` of the unit of `j^* ⊣ Rj_*`, then `(j')^*` of the inverse of `ξ`, then
the counit of `(j')^* ⊣ Rj'_*`; the last two are invertible, the second by the instance argument
carried by Tag 0A9L and the third because `j'` is an open immersion. So (0A9L) is invertible on
`K` precisely when `a(K)|_U ⟶ a(Rj_*(K|_V))|_U` is — this is the "in particular" that follows the
source's displayed formula — which is `isIso_twistedInverseImageRestrictionMap_app_iff`.

With these in hand the source's proof is short. Given the support condition and `K`, complete the
unit `K ⟶ Rj_*(K|_V)` to a distinguished triangle with third vertex `Q`. Applying `j^*` to it and
using that `j^*` of the unit is invertible — the counit of `j^* ⊣ Rj_*` being invertible — gives
`j^*Q = 0`, that is, `Q` is supported on `Y ∖ V`. So `a(Q)` is supported on `X ∖ U`, i.e.
`(j')^*a(Q) = 0`; applying the triangulated functor `a ⋙ (j')^*` to the triangle, a distinguished
triangle with vanishing third vertex has invertible first map, which is the reduced form of
(0A9L) on `K`. Conversely, if `Q` is supported on `Y ∖ V` then `j^*Q = 0`, hence `a'(j^*Q) = 0`,
and invertibility of (0A9L) on `Q` transports that vanishing to `(j')^*a(Q)`.

## Main results

All in the namespace `DCAG.Duality.OpenImmersion`.

* `isIso_liftDerivedRestrictPushforwardAdjunction_counit_app_iff` — the subcategory lift costs
  nothing for the counit, the companion of
  `DCAG.Duality.OpenImmersion.isIso_liftDerivedRestrictPushforwardAdjunction_unit_app_iff`.

## Implementation notes

*Which support predicate.* `AlgebraicGeometry.CohomologySupportedOn` is stated at
`CategoryTheory.HasDerivedCategory.standard` and is therefore a statement about a different
derived category; the predicate used here is the model-free
`DCAG.Cohomology.PushforwardRestriction.CohomologySupportedOn` of
`library/Preliminaries/CohomologyOfSheaves/SupportedComplexes/PushforwardAndRestriction.lean`. It
is always written out qualified: both names are in scope under `open AlgebraicGeometry` and the
ambiguity is compile-blocking. For the same reason the statements of
`DCAG.DerivedQCoh.isZero_derivedRestrict_of_supported` and
`DCAG.DerivedQCoh.cohomologySupportedOn_compl_of_isZero_derivedRestrict`, which are this file's
two implications at the standard model, are not the ones needed here.

*The model.* Everything is at the locally small model of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, as Tag 0A9L is: that is the
model at
which `D_QCoh(𝒪_X)` has the direct sums Brown representability needs, so it is the only one at
which the right adjoint `a` of [Stacks, Tag 0A9E] exists.

*What is assumed, and why it is not a weakening.* The hypotheses are exactly those of Tag 0A9L,
which the statement mentions and so cannot avoid: preservation of quasi-coherent cohomology by
the four derived direct images and by the two restrictions (the open-immersion case of
[Stacks, Tag 08D5] and the first half of [Stacks, Tag 0A9E]); the two `IsLeftAdjoint` instances,
which are the second half of Tag 0A9E and are what gives `a` and `a'` their meaning; and
invertibility of `ξ`, which is [Stacks, Tag 0A9K] and without which the composite defining
(0A9L) — it contains `ξ⁻¹` literally — does not exist. Quasi-compactness and
quasi-separatedness of the four schemes, which the source assumes, are *not* needed for part (2)
and are not assumed: the statement here is more general.

Part (2) is registered, at the source's hypotheses, on
`DCAG.Duality.OpenImmersion.qcqs_cohomologySupportedOn_iff_isIso_restrictionMap`.

## References

* [Stacks Project, Tag 0A9N](https://stacks.math.columbia.edu/tag/0A9N)
* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
* [Stacks Project, Tag 08DA](https://stacks.math.columbia.edu/tag/08DA)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open DCAG.Cohomology.PushforwardRestriction (isZero_derived_of_homology_isZero
  isZero_sheafOfModules_of_stalk_isZero)

universe u

namespace DCAG.Duality.OpenImmersion

/-! ### Restriction on the quasi-coherent derived categories is triangulated -/

section Lift

variable {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j]
  (hresj : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((derivedRestrict j).obj K.obj)).IsQuasicoherent)
  (hpushj : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((DCAG.Duality.derivedPushforward j).obj K.obj)).IsQuasicoherent)

/-- **`j^*` on the quasi-coherent derived categories commutes with the shift.** It is the lift of
`D_QCoh(𝒪_Y) ⊆ D(𝒪_Y) --j^*--> D(𝒪_V)` through the inclusion of `D_QCoh(𝒪_V)`, so this is
`CategoryTheory.Functor.CommShift.ofComp` for that lift; it is stated rather than inferred
because the quasi-coherence hypothesis is not in the shape `∀ X, P (F.obj X)` that instance
search matches. -/
@[instance_reducible]
def quasiCoherentDerivedRestrictCommShift :
    (quasiCoherentDerivedRestrict j hresj).CommShift ℤ :=
  Functor.CommShift.ofComp
    (ObjectProperty.liftCompιIso _
      ((ObjectProperty.ι (DerivedCategoryB.derivedCategoryB
        (A := Y.Modules) (SheafOfModules.isQuasicoherent Y.ringCatSheaf))) ⋙
        derivedRestrict j) hresj) ℤ

attribute [local instance] quasiCoherentDerivedRestrictCommShift

/-- **The subcategory lift costs nothing.** For strictly full subcategories `A ⊆ D(𝒪_Y)` and
`B ⊆ D(𝒪_V)` preserved by `j^*` and `Rj_*`, the counit of the restricted adjunction is invertible
at an object of `B` exactly when the counit of `j^* ⊣ Rj_*` is invertible at the underlying
object: the inclusion `B.ι` carries one to the other, and a fully faithful functor reflects
isomorphisms. This is the counit companion of
`DCAG.Duality.OpenImmersion.isIso_liftDerivedRestrictPushforwardAdjunction_unit_app_iff`. -/
theorem isIso_liftDerivedRestrictPushforwardAdjunction_counit_app_iff
    (A : ObjectProperty (DerivedCategory Y.Modules))
    (B : ObjectProperty (DerivedCategory V.Modules))
    (hres : ∀ K : A.FullSubcategory, B ((derivedRestrict j).obj K.obj))
    (hpush : ∀ L : B.FullSubcategory,
      A ((DCAG.Duality.derivedPushforward j).obj L.obj))
    (E : B.FullSubcategory) :
    IsIso ((liftDerivedRestrictPushforwardAdjunction j A B hres hpush).counit.app E) ↔
      IsIso ((derivedRestrictPushforwardAdjunction j).counit.app E.obj) := by
  have h : B.ι.map ((liftDerivedRestrictPushforwardAdjunction j A B hres hpush).counit.app E) =
      (derivedRestrictPushforwardAdjunction j).counit.app E.obj := by
    unfold liftDerivedRestrictPushforwardAdjunction
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    simp [ObjectProperty.liftCompιIso]
  rw [← h]
  exact (isIso_iff_of_reflects_iso _ B.ι).symm

/-- **The counit of `j^* ⊣ Rj_*` on the quasi-coherent derived categories is invertible**, `j`
being an open immersion. -/
instance isIso_quasiCoherentDerivedRestrictAdjunction_counit_app
    (E : quasiCoherentDerivedCategory V) :
    IsIso ((quasiCoherentDerivedRestrictAdjunction j hresj hpushj).counit.app E) :=
  (isIso_liftDerivedRestrictPushforwardAdjunction_counit_app_iff j _ _ hresj hpushj E).2
    inferInstance

end Lift

end DCAG.Duality.OpenImmersion

end
