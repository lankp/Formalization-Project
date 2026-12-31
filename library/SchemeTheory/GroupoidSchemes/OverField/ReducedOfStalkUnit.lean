/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/ReducedOfStalkUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
/-
Copyright (c) 2026 AxiomMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Irreducible
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.OverField.Irreducible
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.MorphismsOfSchemes.Flat.ClosedSubscheme
public import SchemeTheory.Varieties.Geometrically.ConnectedCriterion
public import SchemeTheory.Varieties.Pullback.StalkTensor
public import SchemeTheory.GroupoidSchemes.OverField.IdentityComponent
public import Preliminaries.CommutativeAlgebra.LocalRing.CounitalComulReduced
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.GroupoidSchemes.OverField.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import SchemeTheory.LimitsOfSchemes.FinitePresentationDescent
public import SchemeTheory.LimitsOfSchemes.ClosedImmersionFinitePresentationLimit
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Reducing the reducedness of group schemes in characteristic zero to the unit of a nice group

Let `G` be a group scheme over a field `k` of characteristic zero. This file reduces the
statement "`G` is reduced" to the local ring at the unit of a group scheme `H` over an
algebraically closed field `Ω` of characteristic zero which is irreducible, Jacobson, and whose
closed points are `Ω`-rational:

* every local ring of `G` maps by a flat local homomorphism to the local ring at the unit of a
  group scheme over a field extension of `k`
  (`AlgebraicGeometry.exists_flat_localHom_stalk_identity`), and reducedness descends along flat
  local homomorphisms (they are faithfully flat, hence injective);
* the local ring at the unit of a group scheme `H` over `K` maps by a flat local homomorphism to
  that of its base change to a large algebraically closed field `Ω`, which is Jacobson with
  rational closed points ([Stacks, Tag 0479]);
* the local ring at the unit is that of the identity component ([Stacks, Tag 0B7R]), which is
  connected, hence irreducible ([Stacks, Tag 0B7Q]); closed points of the identity component are
  closed points of the ambient group, and rational points lift along the closed immersion since
  `Spec Ω` is reduced.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

universe u

/-- A morphism from a reduced scheme whose image lies in the image of a closed immersion factors
through it. -/
lemma exists_lift_of_isClosedImmersion {X Y T : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    [IsReduced T] (f : T ⟶ Y) (hf : Set.range f ⊆ Set.range i) : ∃ g : T ⟶ X, g ≫ i = f := by
  obtain ⟨g, hg⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    i.ker f).2 (by
      rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
      exact hf)
  refine ⟨g ≫ inv i.toImage, ?_⟩
  calc (g ≫ inv i.toImage) ≫ i = (g ≫ inv i.toImage) ≫ (i.toImage ≫ i.imageι) :=
        congrArg ((g ≫ inv i.toImage) ≫ ·) i.toImage_imageι.symm
    _ = g ≫ i.imageι := by simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = f := hg

end AlgebraicGeometry

end
