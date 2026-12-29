/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineLocalSpanning.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineDescent
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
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
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Basic
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import Mathlib.AlgebraicGeometry.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import SchemeTheory.Descent.BigSiteColimits.SheafBaseChange

/-!
# Generation by global sections is an affine condition

A sheaf of modules on a site is locally spanned by its sections over a terminal object when every
section lies, after restriction along the arrows of some covering sieve, in the span of those
global sections.  The condition is local, so it may be tested on one covering family of each
object; on a slice of the fppf site associated with a category fibred in groupoids over a big
fppf category of schemes every object carries a covering family by *affine* objects, and the
condition therefore only has to be checked at affine objects, where the span is asked to be
everything.

This is the reduction that confines the question to the affine objects.  Nothing in it is about
modules over schemes: the index type of the affine covering family lives one universe above the
morphisms of the site and the testing criterion leaves that universe free, so the two fit, and
the statements below hold for an arbitrary sheaf of rings on the slice and an arbitrary sheaf of
modules over it.

The relations half of a global presentation is reduced in the same way.  Its conclusion is the
span condition for the kernel of an arbitrary covering of the module by a coproduct of copies of
the structure sheaf, so the reduction is the same criterion applied to that kernel, and the
hypothesis which remains is `SheafOfModules.HasSpannedRelationsOn`: the same quantification with
the span over the affine objects demanded outright.

What makes the span everything at one object is a comparison exhibiting the sections there as a
base change of the global sections: the base change is spanned over the larger ring by the pure
tensors `1 ⊗ n`, which the comparison carries to the restrictions of the global sections.  Only
surjectivity of the comparison is used, and surjectivity of the comparison for a presented
module needs nothing from the relations of the presentation — so the span condition at an object
follows from a presentation whose generators have their sections a base change there, which a
basis supplies, together with surjectivity of the presenting morphism on the sections over that
object.

## Main definitions

* `SheafOfModules.HasSpannedRelationsOn`: the relations half of a global presentation with the
  span of the global sections demanded at the objects of a prescribed class.

## Main results

* `SheafOfModules.globalSectionSpan_eq_top_of_baseChangeEquiv`: **the global sections span at an
  object whose sections are a base change of them.**

## Implementation notes

`SheafOfModules.HasSpannedRelationsOn` repeats the binders of
`SheafOfModules.HasLocallySpannedRelations` verbatim, including their explicit universe
arguments, so that the two are quantifications over the same data and the reduction between them
is the criterion applied pointwise.

The criterion is stated as a hypothesis on an arbitrary sheaf of modules rather than specialised
to the kernels, because the kernel of a covering is at the universe in which global
presentations are taken, which is above the universe of the module presented.

`AlgebraicGeometry.FibredSite.isAffineLocallySpanned_of_globalSectionSpan_eq_top` is stated in
the unfolded form of the span condition rather than through the abbreviation of
`StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.ColimitsClosure`, which is a
consumer of this file.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 06WV](https://stacks.math.columbia.edu/tag/06WV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w v u r m t

namespace SheafOfModules

section Generic

universe uC vC

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The relations half of a global presentation with the span of the global sections demanded
outright at the objects satisfying `Q`, rather than locally.  The quantification is that of
`SheafOfModules.HasLocallySpannedRelations`, so a criterion turning the span condition at the
objects satisfying `Q` into `SheafOfModules.IsLocallySpannedBySections` carries this to that. -/
def HasSpannedRelationsOn {T : C} (hT : IsTerminal T) (M : SheafOfModules.{m} R)
    (Q : C → Prop) : Prop :=
  ∀ (I : Type (max uC vC r m)) (P : SheafOfModules.{max uC vC r m} R)
    (ι : ∀ _ : I, uliftForPresentation.{uC, vC, r, r, max uC vC m} (unit R) ⟶ P),
    IsColimit (Cofan.mk P ι) →
    ∀ b : P ⟶ uliftForPresentation.{uC, vC, r, m, max uC vC r} M, Epi b →
    ∀ (Z : SheafOfModules.{max uC vC r m} R) (k : Z ⟶ P) (hk : k ≫ b = 0),
      IsLimit (KernelFork.ofι k hk) → ∀ W : C, Q W → Z.globalSectionSpan hT W = ⊤

/-- **The relations half from its unlocalised form.**  A criterion which turns the span condition
at the objects satisfying `Q` into being locally spanned by global sections carries
`SheafOfModules.HasSpannedRelationsOn` to
`SheafOfModules.HasLocallySpannedRelations`. -/
theorem hasLocallySpannedRelations_of_hasSpannedRelationsOn {T : C} (hT : IsTerminal T)
    (M : SheafOfModules.{m} R) (Q : C → Prop)
    (hQ : ∀ Z : SheafOfModules.{max uC vC r m} R,
      (∀ W : C, Q W → Z.globalSectionSpan hT W = ⊤) → Z.IsLocallySpannedBySections hT)
    (h : M.HasSpannedRelationsOn hT Q) : M.HasLocallySpannedRelations hT :=
  fun I P ι hP b hb Z k hk hZ => hQ Z (h I P ι hP b hb Z k hk hZ)

/-- **The global sections span at an object whose sections are a base change of them.**  Let the
sections of `N` over `W` be identified, as a module over a commutative ring `B` acting through
the ring of sections of the structure sheaf there, with the base change along `A → B` of the
sections of `N` over a terminal object, in such a way that `1 ⊗ n` is the restriction of `n`.
Then every section over `W` is a `B`-combination, hence a combination over the sections of the
structure sheaf, of restrictions of global sections.

This is the step from a comparison of the shape
`SheafOfModules.exists_baseChangeEquiv_of_presentation` produces to the span condition at one
object.  Only surjectivity of the comparison is used. -/
theorem globalSectionSpan_eq_top_of_baseChangeEquiv {T W : C} (hT : IsTerminal T)
    (N : SheafOfModules.{m} R) (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module A (N.val.obj (op T))] [Module B (N.val.obj (op W))]
    (ψ : B →+* R.obj.obj (op W))
    (hψ : ∀ (b : B) (n : N.val.obj (op W)), b • n = ψ b • n)
    (e : B ⊗[A] N.val.obj (op T) →ₗ[B] N.val.obj (op W)) (he : Function.Surjective e)
    (hone : ∀ n, e ((1 : B) ⊗ₜ[A] n) = N.val.restrictₛₗ (hT.from W).op n) :
    N.globalSectionSpan hT W = ⊤ := by
  rw [globalSectionSpan_eq_span_range]
  refine Submodule.eq_top_iff'.2 fun n => ?_
  obtain ⟨y, rfl⟩ := he n
  induction y with
  | tmul b x =>
    rw [show b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, hψ, hone]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'

end Generic

end SheafOfModules

end
