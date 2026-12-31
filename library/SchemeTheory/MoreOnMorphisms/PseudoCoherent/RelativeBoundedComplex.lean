/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeBoundedComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.RelativePseudoCoherentPolynomial
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairs
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.StandardOpenSideCondition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Vanishing of a restriction by stalks

## Main results

* `AlgebraicGeometry.Scheme.Modules.isZero_restrict_iff_forall_isZero_stalk`: the restriction of a
  sheaf of modules to an open is zero if and only if its stalks at the points of the open are.

## References

* [Stacks Project, Tag 09UP](https://stacks.math.columbia.edu/tag/09UP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Vanishing of a sheaf of modules on an open subscheme -/

namespace Scheme.Modules

/-- The restriction of a sheaf of modules `M` to an open `U` is zero if and only if the stalks of
`M` at the points of `U` are. -/
public theorem isZero_restrict_iff_forall_isZero_stalk {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules) :
    IsZero ((restrictFunctor U.ι).obj M) ↔ ∀ x ∈ U, IsZero (M.presheaf.stalk x) := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ isZero_of_forall_isZero_stalk _ fun y ↦
    (h (U.ι.base y) y.2).of_iso ((restrictStalkNatIso U.ι y).app M)⟩
  have h₁ := (Functor.map_isZero (TopCat.Presheaf.stalkFunctor Ab.{u} (⟨x, hx⟩ : U.toScheme))
    (Functor.map_isZero (toPresheaf U.toScheme) h)).of_iso
      ((restrictStalkNatIso U.ι (⟨x, hx⟩ : U.toScheme)).app M).symm
  exact h₁

end Scheme.Modules

end AlgebraicGeometry
