/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/CompositionOfToposHomUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Composition
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
import Preliminaries.Tags.StacksAttribute

/-!
# Composition of derived direct images for a morphism of ringed topoi, with nothing left over

Let `f : (Sh(𝒞), 𝒪_𝒞) ⟶ (Sh(𝒟), 𝒪_𝒟)` and `g : (Sh(𝒟), 𝒪_𝒟) ⟶ (Sh(ℰ), 𝒪_ℰ)` be morphisms of
ringed topoi in the sense of Stacks 01D3, part (2) — a morphism of the underlying *topoi*
together with the structure map, with no continuous functor between the underlying sites.
Stacks 0D6E asserts

`Rg_* ∘ Rf_* = R(g ∘ f)_*`

as functors `D(𝒪_𝒞) ⟶ D(𝒪_ℰ)`.

`AlgebraicGeometry.RingedToposHom.derivedPushforwardComparison_isIso` proves this under
Stacks 093Y for `f` — that degreewise `f_*` preserves K-injectivity — which is the input the
source does not have and which, for sheaves of modules, Stacks 075L records as *false* in
general.  **This file discharges that input**, so Stacks 0D6E holds for a morphism of ringed
topoi with no hypothesis beyond those that make the two categories of modules exist.

The argument is the source's and is the one
`DerivedPushforwardCompositionOnTopoi.isIso_derivedPushforwardComparison_unconditional` carries out
for a morphism of ringed *sites*: `Rf_* ⋙ Rg_*` is a right adjoint of `Lg^* ⋙ Lf^*` because each
factor is (Stacks 07A6), that composite is `L(g ∘ f)^*` (Stacks 0D6D), and `R(g ∘ f)_*` is a right
adjoint of `L(g ∘ f)^*` as well; so the two agree by uniqueness of right adjoints.  All three
inputs are now available for a `RingedToposHom` and at free universes —
`DCAG.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction`, `derivedAdjunction_counit_fac` and
`DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.derivedPullbackCompIso` — which is what
makes this file possible and is the whole of what it adds.

Uniqueness of right adjoints produces *an* isomorphism, characterized by the units of the three
adjunctions; the comparison of Stacks 0D6E is characterized instead by the universal property of
`R(g ∘ f)_*`.  Identifying the two is the abstract transposition argument
`DCAG.Cohomology.DerivedPushforwardComposition.compUnit_comp_compIso_of_adjunctions`, already
in the tree for the ringed-space analogue Stacks 0D5T, and its five inputs are supplied here.

## Implementation notes

*Why the mates input takes this shape.*  For a morphism of ringed *sites* the pullback of
sheaves of modules is Mathlib's `SheafOfModules.pullback`, an abstract left adjoint, and its
composition isomorphism is built by `CategoryTheory.Adjunction.leftAdjointCompIso`, whose
defining property is `CategoryTheory.conjugateEquiv_counit_symm` on the nose.  For a morphism of
ringed topoi the composition isomorphism is
`AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso`, built by
`CategoryTheory.Adjunction.leftAdjointUniq` out of `ofNatIsoRight` of the direct-image
compositor; its mate is already computed, as
`AlgebraicGeometry.RingedToposHom.conjugateEquiv_pullbackModulesCompIso_hom`, but for the *hom*
of the comparison, while the degreewise input wants the *inv*.  Mathlib's
`CategoryTheory.conjugateIsoEquiv` bridges the two: conjugation carries an isomorphism to an
isomorphism, with the inverse conjugated by the two adjunctions in the other order, so the
inverse of the conjugate of the hom *is* the conjugate of the inv.

*Crossing the choices of derived category.*  Everything mentioning
`DCAG.Cohomology.DerivedPushforward.derivedPushforward` runs at
`CategoryTheory.HasDerivedCategory.standard`, since that is what Stacks 0D6D, 07A6 and 0FPI fix
for a `RingedToposHom` in this tree, and the attribute is file-local so it is repeated here.  The
passage to an arbitrary `HasDerivedCategory` instance and an arbitrary presentation goes through
`quasiIso_mapHomotopyCategory_pushforward_of_isKInjective`, which mentions no derived category at
all.

*The Grothendieck abelianness hypotheses.*  `IsGrothendieckAbelian` of the modules of the source
and of the middle ringed topos is carried, because at free universes it is not synthesizable from
smallness of the site: it is what makes K-injective resolutions exist there, and it is the
hypothesis of Stacks 07A5 and of Stacks 07A6 as `PullbackAdjunction` now states it.  Nothing is
asked of the *target*: the target of a composite only receives.

*What the statement is not.*  `AlgebraicGeometry.RingedToposHom.pullbackModules` is not
`AlgebraicGeometry.RingedToposSiteHom.pullbackTopos`, so this is a different statement from
`DerivedPushforwardCompositionOnTopoi.isIso_derivedPushforwardComparison_unconditional` and not
a universe generalization of it; the implementation notes of
`library/Preliminaries/CohomologyOnSites/DerivedPullback/DerivedPullbackOfToposHom.lean`
record why the two developments are not one.

## References

* [Stacks Project, Tag 0D6E](https://stacks.math.columbia.edu/tag/0D6E)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
* [Stacks Project, Tag 0D5T](https://stacks.math.columbia.edu/tag/0D5T)
* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedToposHom
open DCAG.Cohomology.DerivedPushforward
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

namespace DCAG.Cohomology.DerivedPushforwardCompositionOfToposHom

universe v u w v' u' w' v'' u'' w'' dX dY dZ

noncomputable section

/-! ### The canonical derived pushforwards -/

section Canonical

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify Z.J AddCommGrpCat.{w''}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w''}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')] [HasSheafify Z.J (Type w'')]
  [IsGrothendieckAbelian.{w} X.Modules] [IsGrothendieckAbelian.{w'} Y.Modules]
  (f : RingedToposHom X Y) (g : RingedToposHom Y Z)

/-- The canonical comparison `f_* ⟶ Rf_*` of Stacks 07A5, at the standard derived category. -/
abbrev derivedPushforwardUnit :
    pushforwardToDerivedCategory f ⟶ DerivedCategory.Qh ⋙ derivedPushforward f :=
  (pushforwardOnHomotopy f).totalRightDerivedUnit DerivedCategory.Qh (sourceQuasiIso X)

end Canonical

end

end DCAG.Cohomology.DerivedPushforwardCompositionOfToposHom

end
