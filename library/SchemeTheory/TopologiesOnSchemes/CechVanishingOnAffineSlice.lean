/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CechVanishingOnAffineSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Preliminaries.SimplicialMethods.ConstantCofaceMapComplex
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Sites.Cohomology.Cech.CoproductRefinement
public import SchemeTheory.Descent.Module.CechAmitsurComparisonOnTheSlice
public import SchemeTheory.TopologiesOnSchemes.AffineSliceAlgebraAdjunction
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongACoefficientFunctor

/-!
# Čech vanishing for a faithfully flat affine covering of an affine object

Let `S` be a scheme and `U` an object of `Over S` with affine total space. For a one-member covering
of `U` by the spectrum of a faithfully flat `Γ(U.left, 𝒪)`-algebra, the Čech cohomology of an
abelian presheaf on `Over S` vanishes in positive degrees if its sections on the fibre powers are
the base change of a module.

## Main results

* `AlgebraicGeometry.isZero_cechCohomology_singleton_succ_overAffine`.

## Implementation notes

The base change isomorphism is asked for on the fibre powers of the covering only: they are affine,
and at an object that is not affine it fails even for quasi-coherent modules.

## References

* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open DCAG.CechSite DCAG.Descent

universe u m

namespace AlgebraicGeometry

variable {S : Scheme.{u}} (U : Over S) [IsAffine U.left] (A : Type u) (M : Type m) [CommRing A]
  [Algebra (Γ(U.left, ⊤) : Type u) A] [AddCommGroup M] [Module (Γ(U.left, ⊤) : Type u) M]

/-- **Stacks 03FJ** for a one-member covering of an affine object `U` by an affine object. The
restriction of the abelian presheaf `F` to `Over U` underlies a presheaf `H` of `Γ(U.left,
𝒪)`-modules (`e`), whose sections on the fibre powers are `Γ(-, 𝒪) ⊗ M` (`hpow`); the map on
sections of the covering is the algebra map to `A` (`harrow`). -/
theorem isZero_cechCohomology_singleton_succ_overAffine
    [Module.FaithfullyFlat (Γ(U.left, ⊤) : Type u) A]
    (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{max u m})
    (H : (Over U)ᵒᵖ ⥤ ModuleCat.{max u m} (Γ(U.left, ⊤) : Type u))
    (e : (Over.forget U).op ⋙ F ≅
      H ⋙ forget₂ (ModuleCat.{max u m} (Γ(U.left, ⊤) : Type u)) AddCommGrpCat.{max u m})
    (a : CommAlgCat.{u} (ULift.{u} (Γ(U.left, ⊤) : Type u)))
    (hpow : powerSections ((overAffineAlgSpec U).obj (op a)) H ≅
      powerSections ((overAffineAlgSpec U).obj (op a)) (overAffineAlgΓ U).leftOp ⋙
        amitsurCoefficients.{u, u, m} (Γ(U.left, ⊤) : Type u) M)
    (harrow : sectionsTerminalArrow ((overAffineAlgSpec U).obj (op a))
        (overAffineAlgΓ U).leftOp ≅
      algebraMapArrow (Γ(U.left, ⊤) : Type u) A)
    (p : ℕ) :
    IsZero (cechCohomology
      (PreZeroHypercover.singleton.{max u m} ((overAffineAlgSpec U).obj (op a)).hom) F
        (p + 1)) :=
  isZero_cechCohomology_of_isZero_sliceModule _ (Γ(U.left, ⊤) : Type u) F H e (p + 1)
    (isZero_sliceCechCohomology_singleton_succ_of_adjunction_of_powerSections H
      (overAffineAlgAdjunction U) a hpow harrow p)

end AlgebraicGeometry
