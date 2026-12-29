/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/FpqcChartFullness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackFlatReflection
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FamilyPullback
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteDatumSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.SingleMorphismHomDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FormallySmooth.EtaleCovering
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.SingleMemberFullness

/-!
# Fpqc descent of morphisms of quasi-coherent modules: fullness, localized at a represented base

Let `X` be an algebraic space over a scheme `S` of a big fppf site and let
`(f i : X i ⟶ X)` be an fpqc covering of `X` in the sense of Stacks 03MQ.  This file reduces the
*fullness* of the canonical descent functor of Stacks 04W5 for that family — the fullness half
of the full-faithfulness clause of Stacks 04W8 — to the same statement for an fpqc covering of a
*represented* algebraic space by represented algebraic spaces, that is to the fullness half of
Stacks 023T.

The represented case is stated here as
`AlgebraicGeometry.Space.QuasiCoherentDescent.ReprFpqcHomSurjective` and is taken as a
hypothesis.  For faithfulness, flatness of the members of the covering suffices and no base
enters, but fullness is not a consequence of flatness alone.  The represented case is stated for
**quasi-coherent** modules, as the descent statement of Stacks 04W8 is: fullness is a sheaf
condition on the presheaf of morphisms, and every fpqc sheaf condition in this tree is for
quasi-coherent modules.

The reduction has three steps.  Let `a : R ⟶ X` be a scheme atlas of `X`, a relatively
representable surjective étale morphism out of a represented algebraic space.

The first step is geometric:
`AlgebraicGeometry.Space.QuasiCoherentDescent.exists_represented_fpqc_refinement` turns the given
covering into an fpqc covering `(γ i)` of `R` by represented spaces, together with morphisms
`c i` to the members and commuting squares `γ i ≫ a = c i ≫ f i`.  The squares are *not*
cartesian: the members are atlases of the fibre products, chosen independently.

The second step transports the given family across those squares.  A morphism of the inverse
images along `f i`, restricted along `c i` and read through the comparison of Stacks 03LU, is a
morphism of the inverse images along `γ i` of the inverse images along `a`; the calculus of such
readings is `…factorForm`, `…restrictForm` and their composition law.  The transported family is
pairwise compatible, because a pair of morphisms
into two members over `R` has equal composites to `X` as well and the pairwise condition of the
original family can be read at an arbitrary such pair
(`…restrictForm_eq_of_isPairwiseCompatible`).  The represented case then descends it to a
morphism `ψ` of the inverse images along `a`.

The third step descends `ψ` along the atlas.  Descent of morphisms along a relatively
representable surjective étale morphism, `…exists_modulePullback_map_eq_of_dominated`, is
unconditional, and what it asks for — that `ψ` read the same along any two morphisms into `R`
with equal composites to `X` — follows from the pairwise condition of the original family after
pulling the two morphisms back along the fpqc covering `(γ i)` twice, once for each.  Finally
the inverse images of the resulting morphism of `𝒪_X`-modules are the given family, because they
agree after pullback along the fpqc base change of the atlas along each `f i`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.factorForm` and `…restrictForm` are the two
  readings of a morphism of inverse images through the comparison of Stacks 03LU at a
  factorization.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_trans`: **the comparison of
  Stacks 03LU at a two-step factorization**, which is the associativity coherence
  `AlgebraicGeometry.Space.modulePullbackCompIsoAssoc` written for factorizations.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.factorForm_comp`,
  `…restrictForm_factorForm` and `…restrictForm_comp`: **the composition law of the readings** —
  reading along `p` and then along `m` is reading along `m ≫ p` in one step.
* `…canonicalComparison_naturality_of_isPairwiseCompatible` and
  `…restrictForm_eq_of_isPairwiseCompatible`: **the pairwise condition of Stacks 04W3, read
  at an arbitrary pair of morphisms with equal composites to `X`.**  The pairwise fibre product
  is a fibre product in the algebraic spaces, so such a pair factors through it.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.exists_fpqc_leg_refinement` and
  `…exists_fpqc_pair_refinement`: an fpqc covering pulled back along one, respectively two,
  morphisms out of a test space, which is the base change of Stacks 03MR (3) and its
  composition clause.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.isPairwiseCompatible_of_square`,
  `…restrictForm_eq_of_comp_eq` and `…modulePullback_map_eq_of_square`: **the three facts about
  the family transported across the squares** — it is pairwise compatible over the new base, the
  morphism descending it reads the same along two morphisms with equal composites to `X`, and
  the morphism of `𝒪_X`-modules descending *that* has the original family as its inverse images.

## Implementation notes

Composition in `DCAG.SheafOfModules` is a projection of a structure instance, so asking the
kernel for a delta-iota step underneath a `≫` at these types does not finish.  Every unfolding
below is therefore performed by a rewrite with an explicit equation —
`AlgebraicGeometry.Space.QuasiCoherentDescent.factorForm_eq` and `…restrictForm_eq`, whose two
sides are the same term — and never by a conversion, and the two rearrangements of composites
that the composition law needs are stated in an arbitrary category
(`AlgebraicGeometry.Space.QuasiCoherentDescent.comp_conj_regroup`, and
`CategoryTheory.Functor.map_comp` itself) and applied here by instantiation only.

For the same reason a canonical comparison of Stacks 04W5 is never compared with another one
underneath a `≫`: the two proofs of its commuting square are interchangeable by proof
irrelevance, but to see that under `Iso.hom` the kernel first unfolds the comparison, which does
not finish.  The comparison is therefore rewritten in the goal by an equation *ascribed* at the
application itself, where proof irrelevance applies at once.

The step consuming the atlas,
`AlgebraicGeometry.Space.QuasiCoherentDescent.exists_modulePullback_map_eq_of_square`, is stated
with the atlas and the squares as variables: assembled in one term at the atlas that
`IsAlgebraicSpace.exists_atlas` produces, the same proof exhausts the elaborator's heartbeats.

The module universe is the universe of the structure rings, because
`AlgebraicGeometry.Space.modulePullback` exists only there.

## References

* [Stacks Project, Tag 04W8](https://stacks.math.columbia.edu/tag/04W8)
* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
* [Stacks Project, Tag 04W5](https://stacks.math.columbia.edu/tag/04W5)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03MQ](https://stacks.math.columbia.edu/tag/03MQ)
* [Stacks Project, Tag 03MR](https://stacks.math.columbia.edu/tag/03MR)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G9](https://stacks.math.columbia.edu/tag/03G9)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0419](https://stacks.math.columbia.edu/tag/0419)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

/- Instance search for pullbacks of presheaves on `BigFppfOver B S hS` times out under Lean
v4.35.0; supply the functor-category instance. -/
local instance (priority := high) {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  functorCategoryHasLimitsOfShape

local instance (priority := high) {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {Y Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Y ⟶ W) (g : Z ⟶ W) : HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit (cospan f g)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### One step taken in an arbitrary category

The composition law of the readings below has to rearrange composites of morphisms of modules.
The step is stated for an arbitrary category and applied at the modules on an algebraic space by
instantiation only. -/

section Forms

variable {A P P' Q R Z : AlgebraicSpaces B S hS} {M N : Modules.{u, u} B S hS A.1 A.2}

/-- **The comparison of Stacks 03LU at a two-step factorization.**  Comparing the inverse image
along `t` first with the one along `r` and then with the iterated one along `p`, is the same as
comparing it first with the one along `s` and then with the iterated one along `m`.

This is the associativity coherence of the comparison,
`AlgebraicGeometry.Space.modulePullbackCompIsoAssoc`, written for the factorizations rather than
for the composites. -/
theorem pullbackComparison_trans (m : P' ⟶ P) (p : P ⟶ Q) (k : Q ⟶ A) (r : P ⟶ A)
    (hr : p ≫ k = r) (s : P' ⟶ Q) (hs : m ≫ p = s) (t : P' ⟶ A) (ht : m ≫ r = t)
    (hst : s ≫ k = t) (M' : Modules.{u, u} B S hS A.1 A.2) :
    pullbackComparison B S hS m r t ht M' ≪≫
        (modulePullback B S hS m).mapIso (pullbackComparison B S hS p k r hr M') =
      pullbackComparison B S hS s k t hst M' ≪≫
        pullbackComparison B S hS m p s hs ((modulePullback B S hS k).obj M') := by
  subst hr
  subst hs
  subst ht
  rw [pullbackComparison_rfl, pullbackComparison_rfl, pullbackComparison_rfl,
    pullbackComparison]
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, eqToIso.inv, eqToHom_refl,
    Category.id_comp]
  exact ModulePullbackCompIsoAssoc.inv_app (modulePullbackCompIsoAssoc B S hS) m p k M'

/-- The comparison of Stacks 03LU at a two-step factorization, on the forward morphisms. -/
theorem pullbackComparison_trans_hom (m : P' ⟶ P) (p : P ⟶ Q) (k : Q ⟶ A) (r : P ⟶ A)
    (hr : p ≫ k = r) (s : P' ⟶ Q) (hs : m ≫ p = s) (t : P' ⟶ A) (ht : m ≫ r = t)
    (hst : s ≫ k = t) (M' : Modules.{u, u} B S hS A.1 A.2) :
    (pullbackComparison B S hS m r t ht M').hom ≫
        (modulePullback B S hS m).map (pullbackComparison B S hS p k r hr M').hom =
      (pullbackComparison B S hS s k t hst M').hom ≫
        (pullbackComparison B S hS m p s hs ((modulePullback B S hS k).obj M')).hom := by
  simpa only [Iso.trans_hom, Functor.mapIso_hom] using
    congrArg Iso.hom (pullbackComparison_trans B S hS m p k r hr s hs t ht hst M')

/-- The comparison of Stacks 03LU at a two-step factorization, on the inverse morphisms. -/
theorem pullbackComparison_trans_inv (m : P' ⟶ P) (p : P ⟶ Q) (k : Q ⟶ A) (r : P ⟶ A)
    (hr : p ≫ k = r) (s : P' ⟶ Q) (hs : m ≫ p = s) (t : P' ⟶ A) (ht : m ≫ r = t)
    (hst : s ≫ k = t) (M' : Modules.{u, u} B S hS A.1 A.2) :
    (modulePullback B S hS m).map (pullbackComparison B S hS p k r hr M').inv ≫
        (pullbackComparison B S hS m r t ht M').inv =
      (pullbackComparison B S hS m p s hs ((modulePullback B S hS k).obj M')).inv ≫
        (pullbackComparison B S hS s k t hst M').inv := by
  simpa only [Iso.trans_inv, Functor.mapIso_inv] using
    congrArg Iso.inv (pullbackComparison_trans B S hS m p k r hr s hs t ht hst M')

end Forms

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
