/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffinePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import SchemeTheory.Descent.BigSiteColimits.PresentationLifting

/-!
# Generators and relations of a sheaf of modules

## Main definitions

* `SheafOfModules.IsGeneratedBy`: a sheaf of modules is a quotient of a coproduct of copies of
  another one.
* `SheafOfModules.IsGeneratedByUnit`: it is a quotient of a coproduct of copies of the structure
  sheaf.
* `SheafOfModules.HasGeneratedRelations`: so is the kernel of every such quotient map.

## Main results

* `SheafOfModules.HasGlobalPresentation.of_isGeneratedByUnit`: the last two properties give a global
  presentation.
* `SheafOfModules.isGeneratedBy_of_epi_sigmaDesc`: a family of sections over a terminal object that
  gives an epimorphism generates the module.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The sheaf of modules `N` is a quotient of a coproduct of copies of `O`. See also
[EGA, 0 5.1.1]. -/
def IsGeneratedBy (O N : SheafOfModules.{m} R) : Prop :=
  ∃ (I : Type m) (P : SheafOfModules.{m} R) (ι : ∀ _ : I, O ⟶ P),
    Nonempty (IsColimit (Cofan.mk P ι)) ∧ ∃ b : P ⟶ N, Epi b

/-- The lift of `M` to the universe of global presentations is a quotient of a coproduct of copies
of the structure sheaf. -/
def IsGeneratedByUnit (M : SheafOfModules.{m} R) : Prop :=
  IsGeneratedBy (uliftForPresentation.{u, v, r, r, max u v m} (unit R))
    (uliftForPresentation.{u, v, r, m, max u v r} M)

/-- The kernel of every epimorphism from a coproduct of copies of the structure sheaf to the lift of
`M` is a quotient of a coproduct of copies of the structure sheaf. -/
def HasGeneratedRelations (M : SheafOfModules.{m} R) : Prop :=
  ∀ (I : Type (max u v r m)) (P : SheafOfModules.{max u v r m} R)
    (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, max u v m} (unit R) ⟶ P),
    IsColimit (Cofan.mk P ι) →
    ∀ b : P ⟶ uliftForPresentation.{u, v, r, m, max u v r} M, Epi b →
    ∀ (Z : SheafOfModules.{max u v r m} R) (k : Z ⟶ P) (hk : k ≫ b = 0),
      IsLimit (KernelFork.ofι k hk) →
        IsGeneratedBy (uliftForPresentation.{u, v, r, r, max u v m} (unit R)) Z

/-- A sheaf of modules with `IsGeneratedByUnit` and `HasGeneratedRelations` has a global
presentation. -/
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

/-- If a family of sections of `N` over a terminal object gives an epimorphism from a coproduct of
copies of the structure sheaf, then `N` is generated by the structure sheaf. -/
theorem isGeneratedBy_of_epi_sigmaDesc {I : Type (max t r)}
    {N : SheafOfModules.{max t r} R}
    [HasCoproduct (fun _ : I ↦ uliftForPresentation.{u, v, r, r, t} (unit R))]
    {Z : C} (hZ : IsTerminal Z) (s : I → N.val.obj (op Z))
    (h : Epi (Sigma.desc fun i ↦ fromUliftUnit.{u, v, r, t} hZ (s i))) :
    IsGeneratedBy (uliftForPresentation.{u, v, r, r, t} (unit R)) N :=
  ⟨I, _, Sigma.ι _, ⟨coproductIsCoproduct _⟩, _, h⟩

end SheafOfModules
