/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedClauseThreeConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove

/-!
# Cohomology sheaves of a complex that is locally a module in one degree

Let $E$ be a complex of $\mathcal O_X$-modules on a ringed space, $U \subseteq X$ open and $L$ an
$\mathcal O_U$-module with a quasi-isomorphism $L[-n] \to E|_U$.  Then $H^k(E)|_U = 0$ for $k \neq
n$ and $H^n(E)|_U \cong L$.

## Main results

* `DCAG.Cohomology.InvertibleDerived.isZero_restrictModules_homology_of_ne`: $H^k(E)|_U = 0$ for
  $k \neq n$.
* `DCAG.Cohomology.InvertibleDerived.nonempty_restrictModules_homology_iso`: $H^n(E)|_U \cong L$.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal

universe u

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}}

/-- $H^k(E|_U) \cong H^k(E)|_U$. -/
def restrictModulesHomologyIso (E : CochainComplex (Mod X.sheaf) ℤ)
    (U : Opens X.carrier) (k : ℤ) :
    (HomologicalComplex.homologyFunctor (OXMod.{u, u} (X.restrict U.isOpenEmbedding))
        (ComplexShape.up ℤ) k).obj
      (((X.restrictModules U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) ≅
      (X.restrictModules U).obj
        ((HomologicalComplex.homologyFunctor (OXMod.{u, u} X) (ComplexShape.up ℤ) k).obj E) :=
  ((X.restrictModules U).mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) k).app E

/-- If $L[-n] \to E|_U$ is a quasi-isomorphism, then $H^k(E)|_U = 0$ for $k \neq n$. -/
theorem isZero_restrictModules_homology_of_ne (E : CochainComplex (Mod X.sheaf) ℤ)
    {U : Opens X.carrier} {n : ℤ} {L : OXMod.{u, u} (X.restrict U.isOpenEmbedding)}
    (f : (CochainComplex.singleFunctor _ n).obj L ⟶
      ((X.restrictModules U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
    [QuasiIso f] {k : ℤ} (hk : k ≠ n) :
    IsZero ((X.restrictModules U).obj
      ((HomologicalComplex.homologyFunctor (OXMod.{u, u} X) (ComplexShape.up ℤ) k).obj E)) := by
  have : IsIso ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) k).map f) :=
    (quasiIsoAt_iff_isIso_homologyMap f k).mp (QuasiIso.quasiIsoAt (f := f) k)
  have h0 : IsZero ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) k).obj
      ((CochainComplex.singleFunctor _ n).obj L)) := by
    rcases lt_or_gt_of_ne hk with h | h
    · exact CochainComplex.isZero_of_isGE ((CochainComplex.singleFunctor _ n).obj L) n k h
    · exact CochainComplex.isZero_of_isLE ((CochainComplex.singleFunctor _ n).obj L) n k h
  refine IsZero.of_iso ?_ (restrictModulesHomologyIso E U k).symm
  exact h0.of_iso (asIso ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) k).map f)).symm

/-- If $L[-n] \to E|_U$ is a quasi-isomorphism, then $H^n(E)|_U \cong L$. -/
theorem nonempty_restrictModules_homology_iso (E : CochainComplex (Mod X.sheaf) ℤ)
    {U : Opens X.carrier} {n : ℤ} {L : OXMod.{u, u} (X.restrict U.isOpenEmbedding)}
    (f : (CochainComplex.singleFunctor _ n).obj L ⟶
      ((X.restrictModules U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
    [QuasiIso f] :
    Nonempty ((X.restrictModules U).obj
      ((HomologicalComplex.homologyFunctor (OXMod.{u, u} X) (ComplexShape.up ℤ) n).obj E) ≅ L) := by
  have : IsIso ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).map f) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).mp (QuasiIso.quasiIsoAt (f := f) n)
  exact ⟨(restrictModulesHomologyIso E U n).symm ≪≫
    (asIso ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).map f)).symm ≪≫
    (HomologicalComplex.homologyFunctorSingleIso
      (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) (ComplexShape.up ℤ) n).app L⟩

end DCAG.Cohomology.InvertibleDerived

end
