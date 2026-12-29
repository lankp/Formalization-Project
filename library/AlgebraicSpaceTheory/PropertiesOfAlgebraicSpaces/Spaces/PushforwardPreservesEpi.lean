/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardPreservesEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.Topos.AbelianInverseImageExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFinite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePushforwardBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.SitesAndSheaves.Topos.PushforwardEquality
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace

/-!
# Reducing Stacks 04C2, part (1), for algebraic spaces to the case of schemes

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`.  Stacks 04C2, part (1) — Étale Cohomology Lemma 59.43.5 — says that for `f` integral
the small étale direct image `f_{small,*}` transforms surjections into surjections.  Its proof
for schemes goes through Stacks 04DR and 04DO and lives in Chapter 59.  Its transport to
algebraic spaces is the reduction, along an étale covering of `Y` by a scheme, carried out
here.

The reduction is unconditional and is in three steps:

* postcomposition along a *surjective* étale morphism `g : Y' ⟶ Y` exhibits the spaces-étale
  site of `Y'` as a cover-dense subsite of that of `Y`, so restriction along it is faithful and
  therefore **reflects** epimorphisms, by Stacks 04D9;
* therefore the restriction functor `(f ≫ ·)⁻¹` of Stacks 03LQ reflects epimorphisms on the
  small étale topoi, that being the conjugate of the former by the comparison equivalences of
  Stacks 03G1;
* Stacks 03LR, part (1) identifies `g⁻¹ ∘ f_{small,*}` with `f'_{small,*} ∘ i⁻¹` for the
  cartesian square of `f` and `g`, and `i⁻¹` preserves epimorphisms because it is a left
  adjoint.  So `f_{small,*}` preserves epimorphisms as soon as `f'_{small,*}` does.

Taking for `g` a scheme atlas of `Y` leaves exactly one input owed: part (1) of Stacks 04C2
for an integral morphism whose *target is a scheme*.  That is carried as the explicit named
hypothesis `hscheme`; it is Chapter 59 mathematics and is not available here.  Note that the
source of such a morphism is then a scheme as well, by Stacks 03ZQ, so the hypothesis asks
nothing about the source.

## Main definitions

There are no new definitions.

## Main results

* `AlgebraicGeometry.Space.isCoverDense_spacesEtalePostcomp`: for `g : Y' ⟶ Y` étale and
  surjective, spaces-étale postcomposition along `g` is cover dense for the spaces-étale
  topology of `Y`.
* `AlgebraicGeometry.Space.reflectsEpimorphisms_smallToposMorphism_inverseImage`: restriction
  along such a `g` reflects epimorphisms of sheaves of sets on the small étale topoi.
* `AlgebraicGeometry.Space.smallEtalePushforward_preservesEpimorphisms_of_etaleCover` is the
  reduction itself, with no hypothesis on `f` at all.
* `AlgebraicGeometry.Space.smallEtalePushforward_preservesEpimorphisms` is **Stacks 04C2, part
  (1), for algebraic spaces**, under the hypothesis `hscheme` that it holds when the target is
  a scheme.
* `AlgebraicGeometry.Space.smallEtaleAbelianPushforward_exact_of_scheme_case` and
  `AlgebraicGeometry.Space.smallEtaleAbelianPushforward_rightDerivedPlus_isZero_of_scheme_case`
  are the two conclusions of Stacks 0A4K with the `hepi` hypothesis of
  `StacksFrontier.AlgebraicGeometry.Spaces.AbelianPushforwardExact` discharged by that reduction,
  so that the only input they still carry is the scheme-level statement.

## Implementation notes

Cover density is produced from a *one-element* covering by
`CategoryTheory.Functor.isCoverDense_of_generate_singleton_functor_π_mem`: for an object `U` of
the spaces-étale site of `Y`, the fibre product `U ×_Y Y'` is étale over `Y'` by Stacks 03FU and
its first projection is surjective on points by Stacks 03MH, so the one-element family
`{U ×_Y Y' → U}` is a covering of `U` in the sense of Stacks 03G0, part (3).  The fibre product
is taken in the category of algebraic spaces, where `AlgebraicGeometry.AlgebraicSpaces.hasPullback`
makes `CategoryTheory.Limits.pullback` available, so no explicit presheaf-level fibre product
appears in any statement.

Cover density is the *only* new input needed for the reflection of epimorphisms: restriction
along a continuous cover-dense functor of sites is faithful, and a faithful functor reflects
epimorphisms.  That is Stacks 04D9 and it is already in the library, for arbitrary coefficients,
as `sheafPushforwardContinuous_reflectsEpimorphisms_of_isCoverDense`.  Nothing here goes through
local surjectivity, so neither `HasSheafify` nor a concrete-category structure on the
coefficients is used, and the universe `Type (u + 1)` of the sheaves of sets is the only one in
play — it is the universe of the objects of both étale sites of an algebraic space over a scheme
of universe `u`.

The passage from the spaces-étale to the small étale topoi costs nothing: the inverse image of
`AlgebraicGeometry.Space.smallToposMorphism` of an étale morphism *is* the conjugate of
spaces-étale restriction by the comparison equivalences of Stacks 03G1, which is
`AlgebraicGeometry.Space.smallToposMorphism_inverseImage_conjIso`, and an equivalence both
preserves and reflects epimorphisms.

No declaration here carries a `@[stacks]` attribute.  Everything unconditional is a step of the
reduction rather than an assertion of the source, and the two statements that *are* assertions of
the source carry `hscheme`.

## References

* [Stacks Project, Tag 04C2](https://stacks.math.columbia.edu/tag/04C2)
* [Stacks Project, Tag 0A4K](https://stacks.math.columbia.edu/tag/0A4K)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03FU](https://stacks.math.columbia.edu/tag/03FU)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 04D9](https://stacks.math.columbia.edu/tag/04D9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Cover density of postcomposition along a surjective étale morphism -/

/-- For a surjective étale morphism `g : Y' ⟶ Y` of algebraic spaces, spaces-étale
postcomposition along `g` is cover dense for the spaces-étale topology of `Y`: every object `U`
étale over `Y` is covered by an object in the image, namely by `U ×_Y Y'`.

The fibre product `U ×_Y Y'` is étale over `Y'` because `U` is étale over `Y` and étaleness is
stable under base change (Stacks 03FU), so it is an object of the spaces-étale site of `Y'`
whose postcomposition with `g` is `U ×_Y Y'` seen over `Y` through either projection.  Its first
projection to `U` is surjective on points because `g` is (Stacks 03MH), so the one-element
family it forms is a covering in the sense of Stacks 03G0, part (3). -/
theorem isCoverDense_spacesEtalePostcomp {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)
    (hg : IsEtale B S hS g.hom) (hgs : IsSurjective B S hS g.hom) :
    (spacesEtalePostcomp B S hS g hg).IsCoverDense (SpacesEtale.topology B S hS Y) := by
  refine Functor.isCoverDense_of_generate_singleton_functor_π_mem _ _ fun U => ?_
  have sq : IsPullback (pullback.fst U.1.hom g) (pullback.snd U.1.hom g) U.1.hom g :=
    IsPullback.of_hasPullback U.1.hom g
  have hsnd : IsEtale B S hS (pullback.snd U.1.hom g).hom :=
    isEtale_of_isPullback B S hS (pullback.fst U.1.hom g) (pullback.snd U.1.hom g)
      U.1.hom g sq U.2
  refine ⟨⟨Over.mk (pullback.snd U.1.hom g), hsnd⟩,
    ObjectProperty.homMk (Over.homMk (pullback.fst U.1.hom g) sq.w), ?_⟩
  have hfst : Function.Surjective
      (pointsMap B S hS (Limits.pullback U.1.hom g).1 (pullback.fst U.1.hom g).hom) :=
    surjective_pointsMap_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_hom B S hS sq).flip hgs
  rw [← PreZeroHypercover.presieve₀_singleton.{u + 1}]
  exact Precoverage.generate_mem_toGrothendieck
    ⟨_, rfl, fun x => ⟨default, (hfst x).choose, (hfst x).choose_spec⟩⟩

/-! ### Restriction along a surjective étale morphism reflects epimorphisms -/

/-- The inverse image of the morphism of small étale topoi of a surjective étale morphism
`g : Y' ⟶ Y` reflects epimorphisms of sheaves of sets.

By Stacks 03LQ that inverse image is the conjugate, by the comparison equivalences of Stacks
03G1, of spaces-étale restriction along postcomposition with `g`.  That restriction is faithful
and hence reflects epimorphisms by Stacks 04D9, already available as
`sheafPushforwardContinuous_reflectsEpimorphisms_of_isCoverDense`, its cover-density hypothesis
being `AlgebraicGeometry.Space.isCoverDense_spacesEtalePostcomp` — which is where surjectivity
of `g` enters.  An equivalence both preserves and reflects epimorphisms, so the conjugation
costs nothing. -/
theorem reflectsEpimorphisms_smallToposMorphism_inverseImage
    {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) (hg : IsEtale B S hS g.hom)
    (hgs : IsSurjective B S hS g.hom) :
    (smallToposMorphism B S hS g).inverseImage.ReflectsEpimorphisms := by
  have hdense := isCoverDense_spacesEtalePostcomp B S hS g hg hgs
  have hr := sheafPushforwardContinuous_reflectsEpimorphisms_of_isCoverDense
    (spacesEtalePostcomp B S hS g hg) (SpacesEtale.topology B S hS Y')
    (SpacesEtale.topology B S hS Y) (Type (u + 1))
  have h : ((smallEtaleToposEquiv B S hS Y).inverse ⋙
      ((spacesEtalePostcomp B S hS g hg).sheafPushforwardContinuous (Type (u + 1))
        (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS Y) ⋙
      (smallEtaleToposEquiv B S hS Y').functor)).ReflectsEpimorphisms := inferInstance
  exact Functor.ReflectsEpimorphisms.of_iso
    (smallToposMorphism_inverseImage_conjIso B S hS g hg).symm

/-! ### The reduction along an étale covering of the target -/

/-- **The reduction of Stacks 04C2, part (1) to a smaller target.** Let

```
X' --i--> X
|f'       |f
Y' --g--> Y
```

be a cartesian square of algebraic spaces over `S` with `g` étale and surjective.  If the small
étale direct image along `f'` transforms surjections of sheaves of sets into surjections, then
so does the small étale direct image along `f`.

No hypothesis on `f` is needed.  By Stacks 03LR, part (1) the composite
`f_{small,*}` followed by restriction to `Y'` is restriction to `X'` followed by `f'_{small,*}`.
Restriction to `X'` is the inverse image of a morphism of topoi, hence a left adjoint, hence
preserves epimorphisms; so the right-hand composite preserves epimorphisms, and therefore so
does the left-hand one.  Restriction to `Y'` reflects epimorphisms because `g` is surjective
étale, which cancels it. -/
theorem smallEtalePushforward_preservesEpimorphisms_of_etaleCover
    {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (sq : IsPullback i f' f g) (hg : IsEtale B S hS g.hom) (hgs : IsSurjective B S hS g.hom)
    (hf' : (smallToposMorphism B S hS f').pushforward.PreservesEpimorphisms) :
    (smallToposMorphism B S hS f).pushforward.PreservesEpimorphisms := by
  have hri := reflectsEpimorphisms_smallToposMorphism_inverseImage B S hS g hg hgs
  have hi : (smallToposMorphism B S hS i).inverseImage.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (smallToposMorphism B S hS i).adj
  have hcomp : ((smallToposMorphism B S hS i).inverseImage ⋙
      (smallToposMorphism B S hS f').pushforward).PreservesEpimorphisms := inferInstance
  have hrhs : ((smallToposMorphism B S hS f).pushforward ⋙
      (smallToposMorphism B S hS g).inverseImage).PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso
      (smallEtalePushforwardBaseChangeIso B S hS i f' f g sq hg)
  exact Functor.preservesEpimorphisms_of_preserves_of_reflects
    (smallToposMorphism B S hS f).pushforward (smallToposMorphism B S hS g).inverseImage

end AlgebraicGeometry.Space

end
