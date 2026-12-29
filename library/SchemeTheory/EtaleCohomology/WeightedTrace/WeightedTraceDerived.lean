/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/WeightedTrace/WeightedTraceDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.ModulesOnSites.Sheaf.EndActionLift
public import SchemeTheory.EtaleMorphismsOfSchemes.DerivedUpperShriekAdjunction
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleCohomology.Etale.SupportSections
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.LocallyClosed
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Mathlib.CategoryTheory.Action.Continuous
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Unramified.Field
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import Preliminaries.SetTheory.FiniteType
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import SchemeTheory.EtaleCohomology.StalkIsomorphismCriterion
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
public import Mathlib.FieldTheory.SeparableClosure
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.Varieties.Defs.Dimension.SpecializationTrdeg
public import Preliminaries.Topology.Separation.IsolatedPoint
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.PurelyInseparableDecomposition
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.Categories.Localization.NatTransMapDerivedCategory
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The weighted trace with coefficients in a ring, on unbounded derived categories

Let `f : X ⟶ Y` be a locally quasi-finite morphism of a big étale site, let `w` be an
integer-valued function on `X` and let `Λ` be a ring. Part (3) of Stacks 0GKH says that the
trace maps `Tr_{f, w}` of Stacks 0GKG, which live on abelian sheaves, give for every object `K`
of `D(Y_étale, Λ)` a morphism `Tr_{f, w, K} : f_! f^{-1}K ⟶ K`, functorial in `K` and compatible
with arbitrary base change. This file carries out that passage.

The route is the one the source takes. A trace map at `Λ`-coefficients is a morphism of sheaves
of `Λ`-modules whose underlying morphism of abelian sheaves has the behaviour on geometric
stalks by which Stacks 0GKG characterises the trace; that behaviour forces every naturality
square to commute, so a family of such morphisms is a natural transformation
`f_! f^{-1} ⟶ id` of functors on sheaves of `Λ`-modules; and `f_!` and `f^{-1}` are exact, so
that natural transformation descends to unbounded derived categories, where it is the derived
trace. Being a natural transformation *is* functoriality in `K`, and the base-change
compatibility at `Λ`-coefficients descends the same way.

## Main results

* `CategoryTheory.NatTrans.mapDerivedCategory_whiskerRight` and
  `CategoryTheory.NatTrans.mapDerivedCategory_whiskerLeft` — **deriving a natural transformation
  commutes with whiskering by an exact functor**, through the comparison
  `DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso` of the derived functor of a
  composite with the composite of the derived functors. These are general facts about exact
  functors between abelian categories; they are what turns the derived form of a whiskered
  sheaf-level transformation into a whiskering of the derived transformation.

## Implementation notes

**How the trace maps enter.** As in parts (1) and (2), the trace maps enter through the
behaviour on geometric stalks by which Stacks 0GKG characterises them: a morphism with that
behaviour exists and is unique by
`AlgebraicGeometry.SmallEtale.existsUnique_hasWeightedTraceStalks`, and by
`AlgebraicGeometry.SmallEtale.hasWeightedTraceStalksMod_unique` there is at most one such
morphism for each sheaf of `Λ`-modules.

**The `Λ`-linear inverse image is data.** The `Λ`-linear direct image with compact support is the
concrete `AlgebraicGeometry.SmallEtale.fShriekMod`, which is a lift of the abelian `f_!` by
`AlgebraicGeometry.SmallEtale.fShriekModForgetIso`. The `Λ`-linear inverse image is taken as data
instead: `AlgebraicGeometry.SmallEtale.modPullback` of
`StacksFrontier.AlgebraicGeometry.Etale.FShriekModuleTensor` is available only for a commutative
coefficient ring, while Stacks 0GKH part (3) asks for an arbitrary ring. So a functor on sheaves
of `Λ`-modules together with an isomorphism identifying it with `f^{-1}` on underlying abelian
sheaves is taken as input, as
`AlgebraicGeometry.SmallEtale.moduleFShriekDerivedFunctor` does for `f_!`. Its exactness is not
assumed on top of that: `AlgebraicGeometry.SmallEtale.preservesFiniteLimits_of_forgetModPullIso`
and its two companions derive the three exactness properties from the identification alone,
through the exactness of the abelian `f^{-1}`, which is proved here as
`AlgebraicGeometry.SmallEtale.preservesFiniteLimits_abPullback`. They are carried as instance
hypotheses in the sections that need them only so that the derived functors appearing in the
statements elaborate.

**The shape of the base-change statement.** The derived trace
`AlgebraicGeometry.SmallEtale.derivedWeightedTrace` is, by definition and by
`AlgebraicGeometry.SmallEtale.derivedWeightedTrace_eq`, the derived form
`NatTrans.mapDerivedCategory` of the sheaf-level trace read through two fixed comparison
isomorphisms which do not involve the cartesian square. The base-change statement is therefore
formulated for that derived form: `derivedWeightedTrace_baseChange` says that the derived forms
of the two sides of the sheaf-level base-change square agree, and
`derivedWeightedTrace_baseChange_whisker` rewrites both of them, using the whiskering lemmas
above, as the two whiskerings of the derived traces by the derived `g^{-1}`, composed with the
canonical comparisons of the derived functor of a composite with the composite of the derived
functors. The second is the base-change square in the derived category.

**How the sheaf-level base-change square is obtained.** The two comparisons attached to the
cartesian square — the base-change isomorphism `g^{-1}f_!G ≅ f'_!p^{-1}G` of Stacks 0F5J and the
comparison `p^{-1}f^{-1}F ≅ f'^{-1}g^{-1}F` of the two iterated inverse images — are available
at abelian coefficients as `AlgebraicGeometry.SmallEtale.fShriekBaseChangeNatIso` and
`AlgebraicGeometry.SmallEtale.inverseImageSquareIso`, and at `Λ`-coefficients they enter as
lifts of those, each with the identification of its underlying morphism of abelian sheaves with
its abelian counterpart, in the same sense in which `hpullF` makes the `Λ`-linear inverse image
a lift of the abelian one. From those identifications
`AlgebraicGeometry.SmallEtale.hasWeightedTraceStalksMod_baseChange` proves the `Λ`-coefficient
square from part (2) at abelian coefficients: forgetting the module structure is faithful, so it
is enough to check the square on underlying abelian sheaves, where it is part (2) applied to the
transported traces. The transport is
`AlgebraicGeometry.SmallEtale.hasWeightedTraceStalks_of_iso`, needed because the trace at
`Λ`-coefficients for the base change lives on `g^{-1}` of a sheaf of `Λ`-modules and part (2)
speaks about the abelian `g^{-1}` of the underlying abelian sheaf.

**Coefficient universes.** The `Λ`-coefficient statements of this file hold at arbitrary
coefficient universes as long as the base-change square at `Λ`-coefficients is taken as an
input, which is `AlgebraicGeometry.SmallEtale.derivedWeightedTrace_spec`. Deducing that square
from part (2) requires the abelian side to be at the coefficient universe at which Stacks 0F5J
is carried, namely `AddCommGrpCat.{u + 1}`; since
`AlgebraicGeometry.SmallEtale.forgetModuleSheaf` lands in `AddCommGrpCat.{max (u + 1) v r}`,
the sheaves of `Λ`-modules are taken at `ModuleSheaf.{u, u + 1, u}` with `Λ : Type u` there.

## References

* [Stacks Project, Tag 0GKH](https://stacks.math.columbia.edu/tag/0GKH)
* [Stacks Project, Tag 0GKG](https://stacks.math.columbia.edu/tag/0GKG)
* [Stacks Project, Tag 0F5J](https://stacks.math.columbia.edu/tag/0F5J)
* [Stacks Project, Tag 03Q1](https://stacks.math.columbia.edu/tag/03Q1)
* [Stacks Project, Tag 0F5F](https://stacks.math.columbia.edu/tag/0F5F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe w₁ w₂ w₃

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type*} [Category* C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- **Deriving a natural transformation commutes with whiskering on the right by an exact
functor.** Both sides are read through the comparison of the derived functor of a composite with
the composite of the derived functors; on the image of the localization the two composites are
the same chain of factorizations, and the one step that is not formal is the naturality of the
factorization of `H`. -/
public theorem NatTrans.mapDerivedCategory_whiskerRight
    (F G : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (η : F ⟶ G)
    (H : C₂ ⥤ C₃) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso F H).inv ≫
        NatTrans.mapDerivedCategory (Functor.whiskerRight η H) =
      Functor.whiskerRight (NatTrans.mapDerivedCategory η) H.mapDerivedCategory ≫
        (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso G H).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun P => ?_
  have key : (NatTrans.mapHomologicalComplex (Functor.whiskerRight η H)
        (ComplexShape.up ℤ)).app P =
      (H.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app P) := rfl
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app]
  rw [DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q, NatTrans.mapDerivedCategory_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_comp, key]
  rw [← CategoryTheory.Functor.map_comp_assoc H.mapDerivedCategory
      (G.mapDerivedCategoryFactors.inv.app P) (G.mapDerivedCategoryFactors.hom.app P),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    H.mapDerivedCategoryFactors_hom_naturality_assoc]

/-- **Deriving a natural transformation commutes with whiskering on the left by an exact
functor.** The companion of `CategoryTheory.NatTrans.mapDerivedCategory_whiskerRight`. The
derived transformation is met at an object outside the image of the localization, namely the
image of a complex under the derived functor of `H`; the factorization of `H` is a morphism from
there into the image of the localization, and
`CategoryTheory.NatTrans.mapDerivedCategory_app_comp` moves the transformation across it. -/
public theorem NatTrans.mapDerivedCategory_whiskerLeft
    (H : C₁ ⥤ C₂) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (F G : C₂ ⥤ C₃) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (η : F ⟶ G) :
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso H F).inv ≫
        NatTrans.mapDerivedCategory (Functor.whiskerLeft H η) =
      Functor.whiskerLeft H.mapDerivedCategory (NatTrans.mapDerivedCategory η) ≫
        (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso H G).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun P => ?_
  have key : (NatTrans.mapHomologicalComplex (Functor.whiskerLeft H η)
        (ComplexShape.up ℤ)).app P =
      (NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := rfl
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, key]
  rw [NatTrans.mapDerivedCategory_app_comp_assoc
    (Z := H.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) η
    (H.mapDerivedCategoryFactors.hom.app P)]
  simp only [Iso.inv_hom_id_app_assoc]

end CategoryTheory

namespace AlgebraicGeometry.SmallEtale

universe u v t r

/-! ### The base-change square at `Λ`-coefficients -/

section ModBaseChange

variable (B : BigEtaleSite.{u}) (Λ : Type u) [Ring Λ] {X Y X' Y' : B.Scheme}
  (p : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]
  [LocallyOfFiniteType (B.inclusion.map f')] [LocallyQuasiFinite (B.inclusion.map f')]
  (sq : IsPullback p f' f g)
/-- Sheafification of presheaves of `Λ`-modules on the small étale site at the coefficient
universe `u + 1`, for a ring in `Type u`. This is
`AlgebraicGeometry.SmallEtale.hasSheafify_moduleSheaf` with its universes written out: once the
coefficient universe has collapsed to `u + 1` the general instance's `max (u + 1) v r` no longer
determines `v` and `r`, and instance resolution reports the universe constraint as stuck, so the
specialization is recorded separately. -/
public instance hasSheafify_moduleSheaf_ofTypeU (B : BigEtaleSite.{u}) (S : B.Scheme)
    (Λ : Type u) [Ring Λ] :
    HasSheafify (SmallEtale.topology B S.obj S.property) (ModuleCat.{u + 1} Λ) :=
  hasSheafify_moduleSheaf.{u, u + 1, u} B S Λ

end ModBaseChange

end AlgebraicGeometry.SmallEtale

end
