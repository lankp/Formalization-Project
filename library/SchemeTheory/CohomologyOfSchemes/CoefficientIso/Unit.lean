/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoefficientIso/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import SchemeTheory.CohomologyOfSchemes.RelativeCechComplex.Affine
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.RelativeCech.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Preliminaries.SitesAndSheaves.CechComplex
public import SchemeTheory.ConstructionsOfSchemes.SheafComplexLocality.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.Ring.Limits
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Preliminaries.DividedPowerAlgebra.Extend.Existence
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.Criteria

/-!
# The unit of `f^* ⊣ f_*` at an open immersion, on sections

The restriction maps of the coefficient system of [Stacks, Tag 01XL] are, by
`DCAG.AlgebraicGeometry.RelativeCechComplex.relativeCechRestriction_eq`, built from
`DCAG.AlgebraicGeometry.RelativeCechComplex.relativeUnit`, whose two ingredients are the unit
of `AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction` and the comparison
isomorphism `AlgebraicGeometry.Scheme.Modules.pullbackComp`.  Neither has a section-level formula
in pinned Mathlib, and that is what blocks the naturality in the open set of
`DCAG.CoefficientUnit.absoluteCechOpensPresheafEvalIso`.

This file supplies the first of the two, for an **open immersion**, which is the only case
[Stacks, Tag 01XL] uses: the unit of `f^* ⊣ f_*` is the unit of
`AlgebraicGeometry.Scheme.Modules.restrictAdjunction` — a single presheaf restriction map,
`Γ(M, U) ⟶ Γ(M, f ''ᵁ f ⁻¹ᵁ U)` — followed by the direct image of
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`.

The mechanism is that `restrictFunctorIsoPullback` is *by definition*
`CategoryTheory.Adjunction.leftAdjointUniq` of the two adjunctions with the same right adjoint
`f_*`, so `CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app` applies verbatim.

## Main results

* `DCAG.CoefficientUnit.unit_pullbackPushforwardAdjunction_app`: the unit of `f^* ⊣ f_*`
  factored through the unit of `restrictAdjunction`.
* `DCAG.CoefficientUnit.unit_pullbackPushforwardAdjunction_app_app`: **the same on
  sections over an open set**, the first factor being an honest presheaf restriction map.

## References

* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.CoefficientUnit

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

/-- **The unit of `f^* ⊣ f_*` at an open immersion is the unit of restriction**, followed by the
direct image of `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`.  The two left
adjoints `restrictFunctor f` and `pullback f` share the right adjoint `f_*`, and
`restrictFunctorIsoPullback` is their `CategoryTheory.Adjunction.leftAdjointUniq`. -/
theorem unit_pullbackPushforwardAdjunction_app (M : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M =
      (Scheme.Modules.restrictAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M) :=
  (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) M).symm

/-- **The unit of `f^* ⊣ f_*` at an open immersion, on sections over an open set.**  Its first
factor is the restriction map `Γ(M, U) ⟶ Γ(M, f ''ᵁ f ⁻¹ᵁ U)` of the presheaf of `M`; the second
is the component of `restrictFunctorIsoPullback` over `f ⁻¹ᵁ U`. -/
theorem unit_pullbackPushforwardAdjunction_app_app (M : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U =
      M.presheaf.map (homOfLE (f.image_preimage_le U)).op ≫
        ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M).app (f ⁻¹ᵁ U) := by
  rw [unit_pullbackPushforwardAdjunction_app f M]
  rfl

end DCAG.CoefficientUnit

end
