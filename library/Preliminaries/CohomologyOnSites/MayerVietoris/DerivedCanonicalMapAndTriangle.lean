/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/MayerVietoris/DerivedCanonicalMapAndTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.ModulesOnSites.Sheaf.SeparatorUnivLE
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.CohomologyOnSites.MayerVietoris.CanonicalMapOfComplexes
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.HomologicalAlgebra.Subobject.Limits
public import Preliminaries.HomologicalAlgebra.Abelian.Subobject
public import Preliminaries.HomologicalAlgebra.Filtration.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.HomologicalAlgebra.Filtration.Preadditive
public import Preliminaries.HomologicalAlgebra.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs

/-!
# The derived canonical map of a square, and its triangle on derived objects

Given a square of objects of a site, this file descends the canonical map `I(X) ⟶ C(β)[-1]` of
[Stacks, Tag 0F16], from the sections over the fourth corner to the mapping cocone of the
signed restriction map, to the derived category of sheaves of modules, and builds the triangle
on derived sections, which is distinguished wherever the canonical map is invertible.

## Implementation notes

The construction is stated in the `General` namespace for an arbitrary contravariant system
`S : ιᵒᵖ ⥤ (A ⥤ B)` of additive section functors between abelian categories carrying derived
categories, together with a square of objects of `ι`; the per-corner sections are
`S.obj (op U)` and restriction is `S.map f.op`. The site-theoretic statements are that
construction at `sectionsSystem`, the system of sections functors of the site, and the two
structures `DerivedSectionsData` and `DerivedCSquareData` are abbreviations of the general ones.

The derived functors are the unbounded ones of [Stacks, Tag 079P], which need the coefficient
category to be Grothendieck abelian. The `Construction` sections assume
`IsGrothendieckAbelian`, and the declarations stated under `UnivLE` discharge it with
`SheafOfModules.isGrothendieckAbelian_of_univLE`.

Each of the three descended natural transformations is a `Functor.rightDerivedDesc`, which asks
only the source to be a right derived functor, so the pointwise biproduct functor on `D(𝒪)` is
never presented as one.

## References

* [Stacks Project, Tag 0F16](https://stacks.math.columbia.edu/tag/0F16)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Pretriangulated

universe u v w r t

namespace DCAG.MayerVietoris.CanonicalMapOfComplexes

namespace General

section Derived

variable {ι : Type*} [Category* ι]
  {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  (S : ιᵒᵖ ⥤ (A ⥤ B)) [∀ X : ιᵒᵖ, (S.obj X).Additive] (sq : Square ι)

namespace DerivedCSquareData

section Elementary

/-- Two squares with invertible vertical edges detect invertibility of one another's
horizontal edges. -/
theorem isIso_iff_of_comp_eq {V : Type*} [Category V] {X Y X' Y' : V} {f : X ⟶ Y} {g : X ⟶ X'}
    {h : X' ⟶ Y'} {k : Y ⟶ Y'} (hsq : f ≫ k = g ≫ h) [IsIso g] [IsIso k] :
    IsIso f ↔ IsIso h := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have : IsIso (g ≫ h) := hsq ▸ inferInstance
    exact IsIso.of_isIso_comp_left g h
  · have : IsIso (f ≫ k) := hsq ▸ inferInstance
    exact IsIso.of_isIso_comp_right f k

end Elementary

end DerivedCSquareData

end Derived

end General

end DCAG.MayerVietoris.CanonicalMapOfComplexes

end
