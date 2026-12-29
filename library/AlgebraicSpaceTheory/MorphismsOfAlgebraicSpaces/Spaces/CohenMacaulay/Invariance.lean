/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohenMacaulay/Invariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.Germ.Local
public import SchemeTheory.Descent.Germ.OfSchemeHom
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# Invariance of pointed-chart conditions under isomorphism

A condition of Tag 04RE on a morphism of algebraic spaces at a point of its source is
unchanged when the source and the target of the morphism are replaced by isomorphic
presheaves. In particular Cohen–Macaulayness at a point (Tag 0E0V) is invariant.

## Main definitions

* `AlgebraicGeometry.Space.EtaleChartAtPoint.ofIso`: a pointed étale chart of a morphism,
  transported along isomorphisms of its source and its target.

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChartAtPoint_of_iso` and
  `AlgebraicGeometry.Space.holdsOnEveryEtaleChartAtPoint_iso_iff`: invariance of an arbitrary
  pointed-chart condition.

## References

* [Stacks Project, Tag 04RE](https://stacks.math.columbia.edu/tag/04RE)
* [Stacks Project, Tag 0E0V](https://stacks.math.columbia.edu/tag/0E0V)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G K K' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A pointed étale chart of a morphism, transported along isomorphisms of its source and its
target: the chart morphisms are composed with the inverses of the isomorphisms, while the
chart objects, the induced morphism of charts and the field-valued representative of the point
are unchanged. -/
def EtaleChartAtPoint.ofIso (e : F ≅ G) (eK : K ≅ K') (f : F ⟶ K) (g : G ⟶ K')
    (hcomm : e.hom ≫ g = f ≫ eK.hom) (x : points B S hS F)
    (c : EtaleChartAtPoint B S hS g (pointsMap B S hS F e.hom x)) :
    EtaleChartAtPoint B S hS f x where
  U := c.U
  V := c.V
  a := c.a ≫ e.inv
  b := c.b ≫ eK.inv
  h := c.h
  a_etale := MorphismProperty.RespectsIso.postcomp _ e.inv c.a c.a_etale
  b_etale := MorphismProperty.RespectsIso.postcomp _ eK.inv c.b c.b_etale
  comm := by
    have hgi : g ≫ eK.inv = e.inv ≫ f := by
      rw [Iso.eq_inv_comp, ← Category.assoc, hcomm, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← Category.assoc, c.comm, Category.assoc, hgi, Category.assoc]
  representative := c.representative
  point := c.point
  maps_to := by
    rw [pointsMap_comp_apply, c.maps_to, ← pointsMap_comp_apply, e.hom_inv_id, pointsMap_id,
      id_eq]

/-- A pointed-chart condition of Tag 04RE is carried along isomorphisms of the source and of
the target of the morphism. -/
theorem holdsOnEveryEtaleChartAtPoint_of_iso
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (e : F ≅ G) (eK : K ≅ K') (f : F ⟶ K) (g : G ⟶ K')
    (hcomm : e.hom ≫ g = f ≫ eK.hom) (x : points B S hS F)
    (h : HoldsOnEveryEtaleChartAtPoint B S hS Q f x) :
    HoldsOnEveryEtaleChartAtPoint B S hS Q g (pointsMap B S hS F e.hom x) :=
  fun c => h (EtaleChartAtPoint.ofIso B S hS e eK f g hcomm x c)

/-- A pointed-chart condition of Tag 04RE is invariant under isomorphisms of the source and of
the target of the morphism. -/
theorem holdsOnEveryEtaleChartAtPoint_iso_iff
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (e : F ≅ G) (eK : K ≅ K') (f : F ⟶ K) (g : G ⟶ K')
    (hcomm : e.hom ≫ g = f ≫ eK.hom) (x : points B S hS F) :
    HoldsOnEveryEtaleChartAtPoint B S hS Q f x ↔
      HoldsOnEveryEtaleChartAtPoint B S hS Q g (pointsMap B S hS F e.hom x) := by
  refine ⟨holdsOnEveryEtaleChartAtPoint_of_iso B S hS Q e eK f g hcomm x, fun h => ?_⟩
  have hcomm' : e.inv ≫ f = g ≫ eK.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hcomm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h2 := holdsOnEveryEtaleChartAtPoint_of_iso B S hS Q e.symm eK.symm g f hcomm' _ h
  have h3 : pointsMap B S hS G e.symm.hom (pointsMap B S hS F e.hom x) = x := by
    rw [← pointsMap_comp_apply, Iso.symm_hom, e.hom_inv_id, pointsMap_id, id_eq]
  rwa [h3] at h2

end AlgebraicGeometry.Space

end
