/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffinePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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
public import SchemeTheory.Descent.BigSiteColimits.PresentationLifting
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A global presentation is generation of a module and of its relations

A global presentation of a sheaf of modules, in the sense of Stacks 03DE(6), exhibits it as the
cokernel of a map between coproducts of copies of the structure sheaf.  This file splits that
single statement into its two halves and recombines them:

* the *generators*: a coproduct of copies of the structure sheaf maps onto the module;
* the *relations*: the kernel of such a map is again covered by a coproduct of copies of the
  structure sheaf.

The recombination is formal.  In the abelian category of sheaves of modules an epimorphism is
the cokernel of its kernel, and precomposing a cokernel with an epimorphism leaves it a
cokernel, so the composite of a covering of the kernel with the kernel inclusion presents the
module.  Nothing about sites or schemes enters.

What this buys is a reduction of the remaining module-theoretic field of
`DCAG.SheafOfModules.PresentingCover` — that a quasi-coherent module on the slice site at an
affine object is globally presented there — to *two instances of one statement*: that a
quasi-coherent module on that slice site is generated by its global sections.  The first
instance is applied to the module, the second to the kernel of the resulting covering, which is
again quasi-coherent over an affine base because the members of an fppf covering are flat.  In
particular the vanishing of the first cohomology of a quasi-coherent module on an affine
(Stacks 03DW) is *not* needed here: it is needed for the step from presentations of the source
and target of a morphism to a presentation of its cokernel, which is
`SheafOfModules.HasGlobalPresentation.of_isColimit_cokernelCofork_of_surjective_val_app`, not
for presenting a single module.

## Main definitions

* `SheafOfModules.IsGeneratedBy`: one sheaf of modules is a quotient of a coproduct of copies of
  another.
* `SheafOfModules.IsGeneratedByUnit`: the generators half of a global presentation.
* `SheafOfModules.HasGeneratedRelations`: the relations half.

## Main results

* `SheafOfModules.HasGlobalPresentation.of_isGeneratedByUnit`: the converse given the relations,
  that is, the recombination of the two halves.
* `SheafOfModules.isGeneratedBy_of_epi_sigmaDesc`: generation witnessed by a family of sections
  over a terminal object of the site.

## Implementation notes

`SheafOfModules.HasGeneratedRelations` quantifies over *every* covering of the module by a
coproduct of copies of the structure sheaf and over every kernel of it, presented as a limit
fork rather than as the chosen `CategoryTheory.Limits.kernel`.  This keeps the statement free of
the sheafification instances that the chosen kernel would need, and makes the hypothesis as weak
as the recombination can use.

The abelian structure on sheaves of modules at the universe in which global presentations live
is not assumed: it is produced inside the proof from
`CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat` and
`AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat`, which hold on every
site whose objects and morphisms lie below the universe of sections.

The identification of morphisms out of the universe lift of the structure sheaf with sections
over a terminal object, used by `SheafOfModules.isGeneratedBy_of_epi_sigmaDesc`, is
`SheafOfModules.uliftUnitHomEquiv`.  On the slice site at an object `U` the terminal object is
`CategoryTheory.Over.mk (𝟙 U)`, so that criterion reads: a family of sections over `U` generates.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- A sheaf of modules `N` is *generated by* `O` when some coproduct of copies of `O` admits an
epimorphism onto `N`.  The index type of the coproduct is unrestricted inside the universe of
the sections. -/
@[ega "0 5.1.1" "more general"]
def IsGeneratedBy (O N : SheafOfModules.{m} R) : Prop :=
  ∃ (I : Type m) (P : SheafOfModules.{m} R) (ι : ∀ _ : I, O ⟶ P),
    Nonempty (IsColimit (Cofan.mk P ι)) ∧ ∃ b : P ⟶ N, Epi b

/-- **The generators half of a global presentation.**  The universe lift of `M` in which global
presentations are taken is a quotient of a coproduct of copies of the structure sheaf.  On a
site with a terminal object this says that `M` is generated by its global sections. -/
def IsGeneratedByUnit (M : SheafOfModules.{m} R) : Prop :=
  IsGeneratedBy (uliftForPresentation.{u, v, r, r, max u v m} (unit R))
    (uliftForPresentation.{u, v, r, m, max u v r} M)

/-- **The relations half of a global presentation.**  Whenever a coproduct `P` of copies of the
structure sheaf maps onto the universe lift of `M`, the kernel of that map is itself a quotient
of a coproduct of copies of the structure sheaf.  The kernel is given as a limit fork, so no
sheafification instance is needed to state the condition. -/
def HasGeneratedRelations (M : SheafOfModules.{m} R) : Prop :=
  ∀ (I : Type (max u v r m)) (P : SheafOfModules.{max u v r m} R)
    (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, max u v m} (unit R) ⟶ P),
    IsColimit (Cofan.mk P ι) →
    ∀ b : P ⟶ uliftForPresentation.{u, v, r, m, max u v r} M, Epi b →
    ∀ (Z : SheafOfModules.{max u v r m} R) (k : Z ⟶ P) (hk : k ≫ b = 0),
      IsLimit (KernelFork.ofι k hk) →
        IsGeneratedBy (uliftForPresentation.{u, v, r, r, max u v m} (unit R)) Z

/-- **Generators and relations make a global presentation.**  If the universe lift of `M` is a
quotient of a coproduct `P` of copies of the structure sheaf and the kernel of that quotient map
is itself such a quotient, then `M` has a global presentation: the composite of the covering of
the kernel with the kernel inclusion is a map `Q ⟶ P` of which the original quotient map is the
cokernel, because in an abelian category an epimorphism is the cokernel of its kernel and
precomposition with an epimorphism preserves cokernels. -/
theorem HasGlobalPresentation.of_isGeneratedByUnit {M : SheafOfModules.{m} R}
    (hgen : M.IsGeneratedByUnit) (hrel : M.HasGeneratedRelations) :
    M.HasGlobalPresentation := by
  have h1 : HasSheafify J AddCommGrpCat.{max u v r m} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v r m, v, u} J
  have h2 : J.WEqualsLocallyBijective AddCommGrpCat.{max u v r m} :=
    _root_.AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v r m,
      u, v} J
  obtain ⟨I, P, ι, ⟨hP⟩, b, hb⟩ := hgen
  obtain ⟨K, Q, κ, ⟨hQ⟩, a, ha⟩ :=
    hrel I P ι hP b hb _ (kernel.ι b) (kernel.condition b) (kernelIsKernel b)
  refine ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a ≫ kernel.ι b, b, ?_, ⟨?_⟩⟩
  · rw [Category.assoc, kernel.condition b, comp_zero]
  · exact isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel b)) a rfl

/-- **Generation by a family of sections over a terminal object.**  On a site with a terminal
object `Z`, a family of sections of `N` over `Z` generates `N` as soon as the induced map from
the coproduct of copies of the structure sheaf is an epimorphism; the map induced by a section
is `SheafOfModules.fromUliftUnit`. -/
theorem isGeneratedBy_of_epi_sigmaDesc {I : Type (max t r)}
    {N : SheafOfModules.{max t r} R}
    [HasCoproduct (fun _ : I => uliftForPresentation.{u, v, r, r, t} (unit R))]
    {Z : C} (hZ : IsTerminal Z) (s : I → N.val.obj (op Z))
    (h : Epi (Sigma.desc fun i => fromUliftUnit.{u, v, r, t} hZ (s i))) :
    IsGeneratedBy (uliftForPresentation.{u, v, r, r, t} (unit R)) N :=
  ⟨I, _, Sigma.ι _, ⟨coproductIsCoproduct _⟩, _, h⟩

end SheafOfModules

end
