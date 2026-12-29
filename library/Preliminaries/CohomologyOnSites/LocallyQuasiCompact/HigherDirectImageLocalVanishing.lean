/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/HigherDirectImageLocalVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.AbelianHigherDirectImageSheafification
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Logic.Small.Set
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Coverage
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Pretopology
public import Mathlib.Topology.Compactness.LocallyCompact
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.SeparatedMap
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LocallyInjective

/-!
# A higher direct image vanishes as soon as its cohomology presheaf is locally zero

Let `u : 𝒟 ⥤ 𝒞` be a continuous functor between sites and `f_* = u^s` the induced direct image of
abelian sheaves. By [Stacks, Tag 072W] the sheaf `R^p f_* F` is the *sheafification* of the
cohomology presheaf `V ↦ H^p(u V, F)`, so `R^p f_* F = 0` holds as soon as that presheaf
sheafifies to zero — and a presheaf of abelian groups sheafifies to zero exactly when each of its
sections dies on a covering sieve.

This subsumes the input used by `isZero_rightDerived_pushforward_of_cohomologyPresheafIso`, which
asks for an *isomorphism* of cohomology presheaves with one coming from the target site: such an
isomorphism forces the sheafification to vanish ([Stacks, Tag 01FW]), while nothing forces the
converse. The difference matters for the derived clause of [Stacks, Tag 0DCU]: with the
isomorphism as the input, every step of the Stacks chain for 0DCU (7b) has to be natural in the
object `Z` of the big site over `Y`, which is what forces Leray's theorem, the comparison map
`DCAG.Cohomology.BaseChange.abelianBaseChange` and the sheaf `π_Y^{-1}(g_* J)` into the
argument. With the sheafification vanishing as the input none of those occur, and with its
per-section refinement the hypothesis quantifies over one object and one section at a time.

## Main results

In the namespace `DCAG.Cohomology.SheafifiedHigherDirectImage`:

* `isZero_presheafToSheaf_of_locallyZero`: a presheaf of abelian groups all of whose sections die
  on a covering sieve has zero sheafification.
* `isZero_rightDerived_pushforward_of_isZero_sheafify`: `R^p f_* F = 0` as soon as the cohomology
  presheaf of `F` for `u` sheafifies to zero. No positivity of `p` is needed.
* `isZero_rightDerived_pushforward_of_locallyZero`: the same vanishing with the hypothesis stated
  on sections.

In the namespace `DCAG.Topology.LocallyQuasiCompactZariskiSituation`:

## Implementation notes

That a presheaf with locally vanishing sections sheafifies to zero is proved through the
sheafification adjunction rather than through `GrothendieckTopology.W`: the instance identifying
`J.W` with local bijectivity is available only when the coefficient category's carrier types sit
in the universe `max u v` of the site, and the big Zariski site over `Y` carries coefficients in
`AddCommGrpCat.{max (u+1) v}` while its own `max` is `u+1`. What *is* available with no extra
hypothesis is `HasSheafCompose (forget AddCommGrpCat)`, and that is enough: it makes the presheaf
underlying a sheaf separated, so a morphism to a sheaf out of a locally zero presheaf vanishes,
and the adjunction turns that into `𝟙 = 0` on the sheafification.

## References

* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 01FW](https://stacks.math.columbia.edu/tag/01FW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace DCAG.Cohomology.SheafifiedHigherDirectImage

universe t v₁ u₁ v₂ u₂

section LocallyZero

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{t}] [J.HasSheafCompose (forget AddCommGrpCat.{t})]

/-- **A presheaf of abelian groups whose sections die locally has zero sheafification.** If for
every object `U` and every section `x` over `U` the sieve of morphisms along which `x` restricts
to zero is covering, then the sheafification of the presheaf is a zero object.

The proof does not go through `GrothendieckTopology.W`; see the implementation notes. A morphism
`φ` from the presheaf to the presheaf underlying a sheaf is zero, because `φ` applied to a section
restricts to zero on a covering sieve and the target is separated; the sheafification adjunction
then turns the vanishing of the unit into `𝟙 = 0`. -/
theorem isZero_presheafToSheaf_of_locallyZero (P : Cᵒᵖ ⥤ AddCommGrpCat.{t})
    (h : ∀ (U : C) (x : ToType (P.obj (op U))),
      Presheaf.equalizerSieve (F := P) (X := op U) x 0 ∈ J U) :
    IsZero ((presheafToSheaf J AddCommGrpCat.{t}).obj P) := by
  have key : ∀ (T : Sheaf J AddCommGrpCat.{t}) (φ : P ⟶ T.obj), φ = 0 := by
    intro T φ
    ext U x
    refine T.isSeparated _ _ (h U.unop x) _ _ ?_
    intro V g hg
    have hg' : P.map g.op x = P.map g.op (0 : ToType (P.obj U)) := hg
    rw [map_zero] at hg'
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hg']
    simp
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  refine ((sheafificationAdjunction J AddCommGrpCat.{t}).homEquiv P _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simpa using key _ (toSheafify J P)

end LocallyZero

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology D} {K : GrothendieckTopology C}
  (A : Type*) [Category* A] [Abelian A] [HasSheafify J A] [HasSheafify K A]
  (u : D ⥤ C) [u.IsContinuous J K] [EnoughInjectives (Sheaf K A)]

/-- **`R^p f_* F` vanishes as soon as its cohomology presheaf sheafifies to zero.** This is
[Stacks, Tag 072W] read as a vanishing criterion: `R^p f_* F` *is* the sheafification of the
presheaf `V ↦ H^p(u V, F)`.

Unlike `isZero_rightDerived_pushforward_of_cohomologyPresheafIso`, this needs neither `0 < p` nor
a sheaf on the target site whose cohomology presheaf matches. -/
theorem isZero_rightDerived_pushforward_of_isZero_sheafify (p : ℕ) (F : Sheaf K A)
    (h : IsZero ((presheafToSheaf J A).obj
      (((pushforwardCohomologyPresheaf (K := K) A u).rightDerived p).obj F))) :
    IsZero (((u.sheafPushforwardContinuous A J K).rightDerived p).obj F) :=
  IsZero.of_iso h ((rightDerivedPushforwardIso A u p).app F)

end Pushforward

section PushforwardSections

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology D} {K : GrothendieckTopology C}
  (u : D ⥤ C) [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{t}] [HasSheafify K AddCommGrpCat.{t}]
  [J.HasSheafCompose (forget AddCommGrpCat.{t})]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{t})]

/-- **`R^p f_* F = 0` from a per-section local vanishing.** The higher direct image of `F` along a
continuous functor vanishes in degree `p` as soon as every class in `H^p(u V, F)`, for every
object `V` of the target site, is killed by restriction along the members of some covering sieve
of `V`.

This is the form in which the vanishing of a higher direct image is reachable by a *pointwise*
argument: the hypothesis speaks of one object and one section at a time, so nothing has to be
natural in `V`. -/
theorem isZero_rightDerived_pushforward_of_locallyZero (p : ℕ)
    (F : Sheaf K AddCommGrpCat.{t})
    (h : ∀ (V : D) (ξ : ToType ((((pushforwardCohomologyPresheaf (K := K)
        AddCommGrpCat.{t} u).rightDerived p).obj F).obj (op V))),
      Presheaf.equalizerSieve (X := op V) ξ 0 ∈ J V) :
    IsZero (((u.sheafPushforwardContinuous AddCommGrpCat.{t} J K).rightDerived p).obj F) :=
  isZero_rightDerived_pushforward_of_isZero_sheafify AddCommGrpCat.{t} u p F
    (isZero_presheafToSheaf_of_locallyZero J _ h)

end PushforwardSections

end DCAG.Cohomology.SheafifiedHigherDirectImage

end
