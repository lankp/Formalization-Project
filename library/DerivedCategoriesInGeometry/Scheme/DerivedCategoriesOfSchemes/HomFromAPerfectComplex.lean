/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/HomFromAPerfectComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSectionsOfTheRingedSite
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedDualTensorIsoSheafHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections

/-!
# Morphisms out of a perfect complex from the dual tensor product, on a scheme

Let `X` be a scheme, let `K` be a perfect object of `D(𝒪_X)` and let `RΓ` be a total right
derived functor of global sections. If the degree-zero cohomology of `RΓ(X, K^∨ ⊗^𝐋_{𝒪_X} M)`
vanishes, then there is no nonzero morphism `K ⟶ M` in `D(𝒪_X)`. This is one direction of the
identification `H⁰(X, K^∨ ⊗^𝐋_{𝒪_X} M) = Hom_{D(𝒪_X)}(K, M)` of [Stacks, Tag 08JJ].

## Main results

* `DCAG.DerivedQCoh.subsingleton_hom_of_isZero_homology_derivedTensorDual`.

## References

* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 09M4](https://stacks.math.columbia.edu/tag/09M4)
* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology (sectionsFunctor)
open DCAG.Cohomology.TorAmplitude (derTensor)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace DCAG.DerivedQCoh

variable (X : Scheme.{u})
  (RΓ : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, ⊤)))
  (α : (sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RΓ)
  [RΓ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]

include α in
/-- Vanishing of `H⁰(X, K^∨ ⊗^𝐋 M)` forces `Hom_{D(𝒪_X)}(K, M)` to vanish, for `K` perfect. -/
theorem subsingleton_hom_of_isZero_homology_derivedTensorDual
    (K M : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K)
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) 0).obj
      (RΓ.obj (((derTensor X.toRingedSpace).tensor.obj
        (DCAG.SheafOfModules.derivedDual X.sheaf K)).obj M)))) :
    Subsingleton (K ⟶ M) :=
  RingedSite.subsingleton_hom_of_isZero_homology_derivedTensorDual
    (DCAG.SheafOfModules.ringedSite X.sheaf) K M
    ((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSite X.toRingedSpace K).1 hK)
    ((isZero_homology_derivedModuleGlobalSections_iff X RΓ α _ 0).mpr h)

end DCAG.DerivedQCoh
