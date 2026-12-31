/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreChartProduct/Prod.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreChartProduct.Covers
public import SchemeTheory.ConstructionsOfSchemes.SegreChartProduct.TargetCover
public import SchemeTheory.ConstructionsOfSchemes.SegreGlue.Product

/-!
# The inverse images of the product cover under the Segre projection

The inverse image of `D₊(x_i) × D₊(y_j)` under the Segre projection to the product is the standard
chart `D₊(x_i y_j)`.

## Main results

* `DCAG.AlgebraicGeometry.SegreChartProduct.preimage_pullbackOpens_of_lift`: Let a morphism from
  `Proj` of the Segre product to a fibre product of the two projective spaces have the two Segre
  projections as components. The inverse image of `D₊(x_i) × D₊(y_j)` is the standard chart `D₊(x_i
  y_j)`.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.RingTheory.SegreProduct DCAG.RingTheory.SegreProjection
open DCAG.AlgebraicGeometry.SegreProjection DCAG.AlgebraicGeometry.SegreGlue

namespace DCAG.AlgebraicGeometry.SegreChartProduct

universe u v

/-! ### The generic statement -/

section Generic

variable (R : Type u) [CommRing R] (X Y : Type v) [GradedAlgebra (grading R X Y)]
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)]
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)]

/-- Let a morphism from `Proj` of the Segre product to a fibre product of the two projective spaces
have the two Segre projections as components. The inverse image of `D₊(x_i) × D₊(y_j)` is the
standard chart `D₊(x_i y_j)`. -/
theorem preimage_pullbackOpens_of_lift {T : Scheme.{max u v}}
    (a : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule X R) ⟶ T)
    (b : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule Y R) ⟶ T)
    (f : AlgebraicGeometry.Proj (grading R X Y) ⟶ pullback a b)
    (hfst : f ≫ pullback.fst a b = projLeftGlued R X Y)
    (hsnd : f ≫ pullback.snd a b = projRightGlued R X Y) (i : X) (j : Y) :
    f ⁻¹ᵁ ((pullback.fst a b ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule X R) (MvPolynomial.X i)) ⊓
        (pullback.snd a b ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule Y R) (MvPolynomial.X j))) =
      AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i, j)) := by
  rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hfst,
    hsnd, preimage_inf_basicOpen_eq R X Y i j]

end Generic

/-! ### The statement for `segreProd` -/

section SegreProd

attribute [local instance] MvPolynomial.gradedAlgebra
  DCAG.RingTheory.SegreProduct.gradingGradedAlgebra

variable (n m : ℕ)

/-- The first component of `DCAG.AlgebraicGeometry.SegreGlue.segreProd` is the Segre projection to
the first factor. -/
theorem segreProd_fst :
    segreProd.{u} n m ≫ pullback.fst _ _ =
      projLeftGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) :=
  pullback.lift_fst _ _ _

/-- The second component of `DCAG.AlgebraicGeometry.SegreGlue.segreProd` is the glued Segre
projection to the second factor. -/
theorem segreProd_snd :
    segreProd.{u} n m ≫ pullback.snd _ _ =
      projRightGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) :=
  pullback.lift_snd _ _ _

/-- The open `D₊(x_i) × D₊(y_j)` of the product of the two integral models. -/
def segreProdTargetOpen (p : Fin (n + 1) × Fin (m + 1)) :
    (projectiveSpaceOver m (projectiveSpaceAtUniverse.{u} n)).Opens :=
  (pullback.fst (terminal.from (projectiveSpaceAtUniverse.{u} n))
        (terminal.from (projectiveSpaceAtUniverse.{u} m)) ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.1)) ⊓
    (pullback.snd (terminal.from (projectiveSpaceAtUniverse.{u} n))
        (terminal.from (projectiveSpaceAtUniverse.{u} m)) ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.2))

/-- The product opens cover the target of the Segre projection. -/
theorem iSup_segreProdTargetOpen_eq_top :
    (⨆ p : Fin (n + 1) × Fin (m + 1), segreProdTargetOpen.{u} n m p) = ⊤ :=
  iSup_pullbackOpens_eq_top (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1))
    (terminal.from (projectiveSpaceAtUniverse.{u} n))
    (terminal.from (projectiveSpaceAtUniverse.{u} m))

/-- The inverse image of `D₊(x_i) × D₊(y_j)` under the Segre projection to the product is the
standard chart `D₊(x_i y_j)`. -/
theorem segreProd_preimage_segreProdTargetOpen (p : Fin (n + 1) × Fin (m + 1)) :
    segreProd.{u} n m ⁻¹ᵁ segreProdTargetOpen.{u} n m p =
      AlgebraicGeometry.Proj.basicOpen (grading (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
        (SegreCharts.genSub (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p) :=
  preimage_pullbackOpens_of_lift (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) _ _
    (segreProd.{u} n m) (segreProd_fst n m) (segreProd_snd n m) p.1 p.2

/-- The Segre projection to the product is an isomorphism if its restriction to each open `D₊(x_i) ×
D₊(y_j)` of the target is. -/
theorem isIso_segreProd_of_restrict
    (h : ∀ p : Fin (n + 1) × Fin (m + 1),
      IsIso (segreProd.{u} n m ∣_ segreProdTargetOpen.{u} n m p)) :
    IsIso (segreProd.{u} n m) :=
  IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme.{u})
    (segreProdTargetOpen.{u} n m) (iSup_segreProdTargetOpen_eq_top n m) h

end SegreProd

end DCAG.AlgebraicGeometry.SegreChartProduct
