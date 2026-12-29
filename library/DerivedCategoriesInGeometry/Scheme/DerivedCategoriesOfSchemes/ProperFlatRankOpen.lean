/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatRankOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatFibreEulerCharacteristic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpen
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
import Preliminaries.Tags.StacksAttribute

/-!
# The open subscheme over which a proper flat family has a single locally free direct image

Let `f : X ⟶ S` be a proper morphism of finite presentation, let `ℱ` be an `𝒪_X`-module of finite
presentation, flat over `S`, and fix `i` and `r`. [Stacks, Tag 0B9S] asserts that there is an open
subscheme `U ⊆ S` such that a morphism `T ⟶ S` factors through `U` exactly when `Rf_{T,*}ℱ_T` is
isomorphic to a finite locally free module of rank `r` placed in degree `i`.

The source proof is a reduction: by cohomology and base change ([Stacks, Tag 0B91]) the object
`K = Rf_*ℱ` of `D(𝒪_S)` is perfect and its formation commutes with arbitrary base change, and then
the assertion is [Stacks, Tag 0BDK] for `K`.

This file is that reduction. The open subscheme and the universal property it needs are already
available, as `AlgebraicGeometry.Scheme.Modules.singleDegreeRankOpen` and
`AlgebraicGeometry.Scheme.Modules.factorsThrough_singleDegreeRankOpen_iff`, the latter for open
immersions `T ⟶ S` and with the exact restriction functor along `T ⟶ S` in place of the derived
pullback. What has to be supplied is the base change, which identifies that restriction of `Rf_*ℱ`
with `Rf_{T,*}ℱ_T`. Because `T ⟶ S` is an open immersion, this is not the base-change half of
[Stacks, Tag 0B91] in its full strength but [Stacks, Tag 08FE] — derived direct image commutes
with restriction to an open of the base — which this library carries unconditionally; so it is
proved here rather than assumed.

## Main definitions

* `AlgebraicGeometry.ProperFlatRankOpen.OpenImmersionBaseChangeDerivedPushforward`: the
  base-change half of [Stacks, Tag 0B91], clause (2), for an open immersion of the base and with
  restriction in place of the derived pullback.

## Main results

* `AlgebraicGeometry.ProperFlatRankOpen.openImmersionBaseChangeDerivedPushforward`: that
  base-change statement, **proved** from [Stacks, Tag 08FE].

## Implementation notes

**For which `T ⟶ S` the property is proved.** Only for open immersions. The universal property of
`AlgebraicGeometry.Scheme.Modules.singleDegreeRankOpen` is available only in that case, for the
reason its own file records: the description of `singleDegreeRankOpen` along an arbitrary morphism
needs the pointwise description of the open through the Betti numbers of the derived fibres, which
uses perfectness of the object and is not proved there. The statement below is correspondingly
restricted, and the clause string says so.

**The rank is a natural number**, where the source says "`i, r ∈ **Z**`". This follows
`AlgebraicGeometry.Scheme.Modules.singleDegreeRankOpen`, whose file notes that for a negative `r`
no open carries the object with that rank, so the open subscheme the source asserts is empty and
the statement is vacuous.

**How the base change is proved, and why no tensor machinery is involved.** Because the base
`g : T ⟶ S` is an *open immersion*, the base change needed here is not the general clause (2) of
[Stacks, Tag 0B91] — whose proof passes through cohomology and base change for a tensor product —
but the much weaker statement that forming the total direct image commutes with localization on
the base. That is [Stacks, Tag 08FE], carried unconditionally in this tree as
`DCAG.Cohomology.derivedPushforwardRestrictIso`: for a cartesian square of ringed spaces whose
two vertical edges are open immersions, `Rf_* ⋙ Rj^* ≅ Ri^* ⋙ Rg_*`, for arbitrary choices of
the four right derived functors presented by their units. Three small identifications turn that
into the statement below.

* The square is pushed to ringed spaces by `AlgebraicGeometry.isPullback_toShHom`, which applies
  because one edge is an open immersion; and `g'` is an open immersion because
  `AlgebraicGeometry.IsOpenImmersion` is stable under base change.
* Restriction along an open immersion is exact, so `Scheme.Modules.pullback` on it has a derived
  functor given by `CategoryTheory.Functor.mapDerivedCategory`, which is its own right derived
  functor (`CategoryTheory.Functor.isRightDerivedFunctor_of_inverts` at
  `mapDerivedCategoryFactorsh`); left exactness is
  `AlgebraicGeometry.pullback_preservesFiniteLimits_of_isOpenImmersion`. This is what supplies
  the two restriction edges of [Stacks, Tag 08FE], and it is also why no derived functor appears
  on the left of the conclusion: `Scheme.Modules.restrictFunctor g` is isomorphic to
  `Scheme.Modules.pullback g` by `Scheme.Modules.restrictFunctorIsoPullback`, and
  `DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryIsoOfNatIso` carries that
  isomorphism to the derived categories.
* On the other side, `CategoryTheory.Functor.mapDerivedCategorySingleFunctor` moves the exact
  restriction past the placement of `ℱ` in degree zero, which is what makes the right-hand side
  `Rf_{T,*}` of an honest module rather than of a derived pullback.

So neither the tensor form of the base change at `𝒢` in degree zero nor the
unit coherence of `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`
([Stacks, Tag 079U]) is used; for an arbitrary `g : T ⟶ S` those *are* the ingredients.

The perfectness half of [Stacks, Tag 0B91] is *not* needed and is not assumed: nothing in
`AlgebraicGeometry.Scheme.Modules.singleDegreeRankOpen` or in the universal property for open
immersions uses it.

**The derived-category model.** `HasDerivedCategory.standard` is installed at a raised priority,
for the reason recorded in
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/Pushforward.lean`: the
import closure now also carries the locally small model
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` as a global instance, and with the two at
equal priority instance search no longer resolves `HasDerivedCategory.{u + 1} X.Modules`.
[Stacks, Tag 08FE] and the derived direct image are stated in the standard model.

## References

* [Stacks Project, Tag 0B9S](https://stacks.math.columbia.edu/tag/0B9S)
* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 0BDK](https://stacks.math.columbia.edu/tag/0BDK)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic (derivedPushforwardModule)
open DCAG.SchemeCohomology (hom)
open DCAG.Cohomology.PerfectComplexTriangles (mapDerivedCategoryIsoOfNatIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.ProperFlatRankOpen

variable {X S : Scheme.{u}}

/-- **The base-change half of [Stacks, Tag 0B91], clause (2), for an open immersion of the base**:
for every cartesian square

```
X' --g'--> X
|          |
f'         f
v          v
T  --g---> S
```

with `g` an open immersion and `f` proper of finite presentation, and for every `𝒪_X`-module `ℱ`
of finite presentation, flat over `S`, the restriction of `Rf_*ℱ` along `g` is isomorphic to
`Rf'_*(g')^*ℱ`.

Restriction along an open immersion is exact, so no derived functor appears on the left; this is
the shape `AlgebraicGeometry.Scheme.Modules.factorsThrough_singleDegreeRankOpen_iff` consumes.
It is proved in `openImmersionBaseChangeDerivedPushforward` below. -/
public def OpenImmersionBaseChangeDerivedPushforward : Prop :=
  ∀ {X S X' T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) [IsOpenImmersion g] (f' : X' ⟶ T)
      (g' : X' ⟶ X), IsPullback g' f' f g → FinitePresentation f → IsProper f →
    ∀ F : X.Modules, F.IsFinitePresentation → IsFlatOver f.toLRSHom.toShHom F →
      Nonempty ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj
          (derivedPushforwardModule f F) ≅
        derivedPushforwardModule f' ((Scheme.Modules.pullback g').obj F))

/-- **The base-change half of [Stacks, Tag 0B91], clause (2), holds for an open immersion of the
base.** Over an open immersion the identification of the restriction of `Rf_*ℱ` with
`Rf_{T,*}(g')^*ℱ` is [Stacks, Tag 08FE], derived direct image commuting with restriction to an
open of the base, applied to the square pushed to ringed spaces; the finite presentation,
properness and flatness hypotheses are not used.

The restriction edges of [Stacks, Tag 08FE] are instantiated at
`CategoryTheory.Functor.mapDerivedCategory` of the exact pullback along the two open immersions,
and the resulting pullback of `ℱ` placed in degree zero is moved past the placement by
`CategoryTheory.Functor.mapDerivedCategorySingleFunctor`. -/
public theorem openImmersionBaseChangeDerivedPushforward :
    OpenImmersionBaseChangeDerivedPushforward.{u} := by
  intro X S X' T f g _ f' g' hsq _ _ F _ _
  have hg' : IsOpenImmersion g' := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hli : PreservesFiniteLimits (Scheme.Modules.pullback g') :=
    pullback_preservesFiniteLimits_of_isOpenImmersion g'
  have hlj : PreservesFiniteLimits (Scheme.Modules.pullback g) :=
    pullback_preservesFiniteLimits_of_isOpenImmersion g
  set Fi := Scheme.Modules.pullback g'
  set Fj := Scheme.Modules.pullback g
  -- The four right-derived-functor witnesses are supplied explicitly: their statements are
  -- phrased in the scheme spelling of the module categories, which instance search does not
  -- unify with the ringed-space spelling of [Stacks, Tag 08FE].
  have hiR : Fi.mapDerivedCategory.IsRightDerivedFunctor Fi.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ _ Fi.mapDerivedCategoryFactorsh
  have hjR : Fj.mapDerivedCategory.IsRightDerivedFunctor Fj.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ _ Fj.mapDerivedCategoryFactorsh
  have hfR : (schemeDerivedPushforward f).IsRightDerivedFunctor (schemeDerivedPushforwardUnit f)
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) := inferInstance
  have hf'R : (schemeDerivedPushforward f').IsRightDerivedFunctor (schemeDerivedPushforwardUnit f')
      (HomotopyCategory.quasiIso X'.Modules (ComplexShape.up ℤ)) := inferInstance
  let e : schemeDerivedPushforward f ⋙ Fj.mapDerivedCategory ≅
      Fi.mapDerivedCategory ⋙ schemeDerivedPushforward f' :=
    @DCAG.Cohomology.derivedPushforwardRestrictIso _ _ _ _
      (hom f) (hom g') (hom g) (hom f') _ _
      (isPullback_toShHom g' f' f g hsq) _ _ _ _
      (schemeDerivedPushforward f) (schemeDerivedPushforward f')
      Fi.mapDerivedCategory Fj.mapDerivedCategory
      (schemeDerivedPushforwardUnit f) (schemeDerivedPushforwardUnit f')
      Fi.mapDerivedCategoryFactorsh.inv Fj.mapDerivedCategoryFactorsh.inv
      hfR hf'R hiR hjR
  exact ⟨(mapDerivedCategoryIsoOfNatIso (Scheme.Modules.restrictFunctor g) Fj
        (Scheme.Modules.restrictFunctorIsoPullback g)).app _ ≪≫
      e.app _ ≪≫
      (schemeDerivedPushforward f').mapIso ((Fi.mapDerivedCategorySingleFunctor 0).app F)⟩

end AlgebraicGeometry.ProperFlatRankOpen

end
