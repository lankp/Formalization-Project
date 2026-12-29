/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/ZariskiSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.GrothendieckTopology
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Defs.Induced
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.Hypercover.ZeroFamily
public import Mathlib.CategoryTheory.Sites.Pretopology
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.UrysohnsLemma
public import Preliminaries.SetTheory.Cardinal.SizeBound
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Zariski site of locally quasi-compact spaces and its comparison morphisms

Section 21.31 of the Stacks project equips the bounded category `LC_α` of Hausdorff, locally
quasi-compact spaces with two topologies: the quasi-compact one of
`DCAG.Topology.LocallyQuasiCompactQcSite`, and the *Zariski* one, whose coverings are the
families of open embeddings whose images cover the target. Both live on the same category, and
`DCAG.Topology.LocallyQuasiCompactZariskiSituation` packages that common choice.

The point of the Zariski topology is that each object `X` of `LC_Zar` has a *small* Zariski site
`X_Zar` of its own open subsets, and the two are compared: sending an open `U ⊆ X` to the open
immersion `U → X`, viewed as an object of the slice `LC_Zar/X`, is a continuous functor
`opensToSlice`, and so induces a morphism of topoi

`Sh(LC_Zar/X) → Sh(X_Zar)`.

Continuity is proved here by checking that `opensToSlice` is cover-preserving and representably
flat: cover-preserving because an open covering of `U` in `X_Zar` is literally a Zariski
covering of `U → X` in the slice; representably flat because any two opens `U, V` containing the
image of a map `Z → X` are refined by `U ⊓ V`, which still contains it, so the comma categories
are cofiltered. Flatness also makes the inverse image left exact, i.e. the comparison is a
genuine morphism of topoi, and the same computation on abelian sheaves gives
`abelianComparisonInverseImage_exact`.

## Implementation notes

The Zariski topology is pulled back from the open-embedding precoverage on `TopCat` along the
inclusion of the bounded subcategory, rather than defined from scratch; this is what makes
`opensToSlice_coverPreserving` a statement about open embeddings of topological spaces.

`opensToSlice` is returned as a subtype: the functor together with the property that pins down
its values. The property is what every later argument uses — commutativity in the slice category
then determines the action on morphisms, so nothing more about the construction is needed
downstream.

The coefficient universe of the topos adjunction on sheaves of sets is `max u t` with `t`
arbitrary: the only constraint is that it contain the universe `u` of the *spaces*, not the
universe `u + 1` of the objects of the site, because the site is essentially `u`-small
(`essentiallySmall_over`) and so its sheafification and Kan-extension side conditions are
`u`-small. In particular the case `t = u` is available, which is the universe at which sheaves
of sets on the underlying topological spaces — hence `TopCat.Presheaf.stalk` and the germ model
of an inverse image — live.

The coefficient universe for the abelian-sheaf adjunction is still of the form `max (u + 1) v`;
the smallness side conditions there are supplied explicitly rather than found by instance
search.

`lanCompEvaluationIsoColim` and `lan_preservesFiniteLimits_of_flat` are the universe-general
forms of `CategoryTheory.lanEvaluationIsoColim` and
`CategoryTheory.Functor.lan_preservesFiniteLimits_of_flat` of
`Mathlib/CategoryTheory/Functor/Flat.lean`. Mathlib's versions require the source and target to
be small and the value category to have morphisms in the universe of its objects; here the
category of opens of a space and the slice of `LC_α` have their objects and morphisms in
different universes, so the restriction has to go. The proofs are unchanged; generalizing the
universes upstream would delete both.

## References

* [Stacks Project, Section 21.31 (Tag 09WY)](https://stacks.math.columbia.edu/tag/09WY)
* [Stacks Project, Tag 09X2](https://stacks.math.columbia.edu/tag/09X2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace DCAG.Topology

universe u w v a b t

/-- Evaluating the left Kan extension functor at an object of the target is, naturally in the
functor being extended, the colimit over the costructured-arrow category above that object.

This is `CategoryTheory.lanEvaluationIsoColim` with its restriction to small source and target
and to a value category whose morphisms live in the universe of its objects removed. -/
noncomputable def lanCompEvaluationIsoColim.{s₁, s₂, s₃, x₁, x₂, x₃}
    {A : Type x₁} [Category.{s₁} A] {D : Type x₂} [Category.{s₂} D]
    (E : Type x₃) [Category.{s₃} E] (F : A ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) E] :
    F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents
    (fun G => F.leftKanExtensionObjIsoColimit G X)
    (fun {G₁ G₂} φ => by
      apply (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit G₁ X).hom_ext
      intro T
      simp [Functor.lan])

/-- A representably flat functor has a left exact left Kan extension on presheaves. This is
`CategoryTheory.Functor.lan_preservesFiniteLimits_of_flat` with the smallness restrictions on
the source and target replaced by hypotheses, so that it applies to sites whose objects and
morphisms live in different universes. -/
@[sga "4 I 5.2" "special case", sga "4 I 5.4" "more general", sga "4 I 5.8.3" "special case"]
theorem lan_preservesFiniteLimits_of_flat
    {C D E : Type*} [Category* C] [Category* D] [Category.{t} E]
    {FE : E → E → Type*} {CE : E → Type t}
    [∀ X Y, FunLike (FE X Y) (CE X) (CE Y)] [ConcreteCategory.{t} E FE]
    [HasLimits E] [HasColimits E] [ReflectsLimits (forget E)]
    [PreservesLimits (forget E)]
    (F : C ⥤ D)
    (hPres : ∀ X : Dᵒᵖ, PreservesColimitsOfShape (CostructuredArrow F.op X) (forget E))
    [RepresentablyFlat F]
    [∀ X : Dᵒᵖ, Small.{t} (CostructuredArrow F.op X)]
    [∀ X : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow F.op X) E] :
    PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ E) ⥤ (Dᵒᵖ ⥤ E)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{t}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
  intro X
  have hfiltered : IsFiltered (CostructuredArrow F.op X) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F (Opposite.unop X))
  let := hfiltered
  let : PreservesColimitsOfShape (CostructuredArrow F.op X) (forget E) := hPres X
  have : PreservesLimitsOfShape J (colim : ((CostructuredArrow F.op X) ⥤ E) ⥤ E) :=
    inferInstance
  have : PreservesLimitsOfShape J
      ((Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F.op X) ⋙ colim) :=
    inferInstance
  exact preservesLimitsOfShape_of_natIso (lanCompEvaluationIsoColim E F.op X).symm

end DCAG.Topology

end
