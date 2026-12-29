/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/ArtinianOverLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.RingTheory.Regular.Category
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.PowerTorsionFiltration
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.Endomorphisms
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.ChainConditions
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.LongExactSequence.Triangulated
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.DerivedCategories.AdjointsForExactFunctors
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support

/-!
# Local cohomology over a Noetherian local ring is Artinian

Let `A` be a Noetherian local ring with maximal ideal `𝔪`, and let `M` be a finite `A`-module.
Every local cohomology module `Hⁱ_𝔪(M)` satisfies the descending chain condition.

The proof is an induction on the dimension of the support of `M`. Killing the `𝔪`-primary
component of `M` changes no local cohomology in positive degrees, so one may assume `𝔪` is not
associated to `M` and choose an `M`-regular element `x` of `𝔪`; the support of `M/xM` then has
strictly smaller dimension. From the long exact sequence, the kernel of multiplication by `x` on
`Hⁱ_𝔪(M)` is a quotient of `Hⁱ⁻¹_𝔪(M/xM)`, which is Artinian by induction, so it has finite
socle; since `Hⁱ_𝔪(M)` is `𝔪`-power torsion, the finiteness criterion of Tag 08Z8 makes it
Artinian. Degree zero is separate: there `H⁰_𝔪(M)` embeds in `M` as a finite torsion
submodule, hence has finite length.

## Implementation notes

The descending chain condition is `IsArtinian`. Local cohomology is the homology of the derived
local-cohomology functor of Tag 0A6Q, with the module universe independent of the ring
universe.

The maps of the long exact sequence come from
`Scheme/DualizingComplexes/LocalCohomology/LongExactSequence/Triangulated.lean`:
`DCAG.LocalCohomology.localCohomologyModuleMap`, the two `ObjectProperty` instances for the
derived objects with `I`-power-torsion cohomology, and the middle exactness
`DCAG.LocalCohomology.exact_localCohomologyModuleMap`. That file is imported
rather than duplicated.

## References

* [Stacks Project, Tag 0DX0](https://stacks.math.columbia.edu/tag/0DX0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped ZeroObject Pointwise

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace DCAG.LocalCohomology

/-- The right adjoint of an `R`-linear functor between `R`-linear categories is `R`-linear. -/
public theorem rightAdjoint_linear
    {R : Type*} [CommRing R] {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    {F : C ⥤ D} {G : D ⥤ C} [Functor.Linear R F] (adj : F ⊣ G) :
    Functor.Linear R G := by
  constructor
  intro X Y f r
  apply (adj.homEquiv (G.obj X) Y).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit]
  calc
    F.map (G.map (r • f)) ≫ adj.counit.app Y = adj.counit.app X ≫ (r • f) := by
      simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, Functor.id_map] using
        adj.counit.naturality (r • f)
    _ = r • (adj.counit.app X ≫ f) := by rw [Linear.comp_smul]
    _ = r • (F.map (G.map f) ≫ adj.counit.app Y) :=
      congrArg (r • ·) (by simpa only [Functor.comp_map, Functor.id_map, Functor.id_obj] using
        (adj.counit.naturality f).symm)
  simp only [Functor.map_smul, Linear.smul_comp]

end DCAG.LocalCohomology

end
