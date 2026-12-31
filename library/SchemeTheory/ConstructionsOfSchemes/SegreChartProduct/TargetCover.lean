/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreChartProduct/TargetCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.MapDomain

/-!
# The product cover of a fibre product of two projective spaces

The products `D₊(x_i) × D₊(y_j)` of standard opens cover the product of two projective spaces.

## Main results

* `DCAG.AlgebraicGeometry.SegreChartProduct.irrelevant_le_span_X`: The variables generate the
  irrelevant ideal of a polynomial ring.
* `DCAG.AlgebraicGeometry.SegreChartProduct.iSup_basicOpen_X_eq_top`: The loci `D₊(x_i)` cover
  `Proj` of a polynomial ring graded by total degree.
* `DCAG.AlgebraicGeometry.SegreChartProduct.iSup_pullbackOpens_eq_top`: The products of standard
  opens cover a fibre product of two projective spaces.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace DCAG.AlgebraicGeometry.SegreChartProduct

universe u v

/-! ### The standard affine cover of projective space -/

section PolyCover

variable (R : Type u) [CommRing R] (ι : Type v)
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R)]

/-- The variables generate the irrelevant ideal of a polynomial ring. -/
theorem irrelevant_le_span_X :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι R)) :=
  (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun _ hd _ hp ↦
    ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hp

/-- The loci `D₊(x_i)` cover `Proj` of a polynomial ring graded by total degree. -/
theorem iSup_basicOpen_X_eq_top :
    (⨆ i : ι, AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι R)
      (MvPolynomial.X i)) = ⊤ :=
  AlgebraicGeometry.Proj.iSup_basicOpen_eq_top _ _ (irrelevant_le_span_X R ι)

end PolyCover

/-! ### The product cover of a fibre product -/

section ProductCover

variable (R : Type u) [CommRing R] (X Y : Type v)
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)]
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)]

/-- The inverse images of the standard opens `D₊(x_i)` under any morphism into projective space
cover the source. -/
private theorem iSup_preimage_basicOpen_X_eq_top {S : Scheme.{max u v}} {ι : Type v}
    [GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R)]
    (f : S ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ι R)) :
    (⨆ i : ι, f ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i)) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, iSup_basicOpen_X_eq_top R ι, Scheme.Hom.preimage_top]

/-- The products of standard opens cover a fibre product of two projective spaces. -/
theorem iSup_pullbackOpens_eq_top {T : Scheme.{max u v}}
    (a : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule X R) ⟶ T)
    (b : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule Y R) ⟶ T) :
    (⨆ p : X × Y,
        ((pullback.fst a b ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule X R) (MvPolynomial.X p.1)) ⊓
          (pullback.snd a b ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule Y R) (MvPolynomial.X p.2)))) = ⊤ := by
  rw [← iSup_inf_iSup
      (f := fun i : X ↦ pullback.fst a b ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule X R) (MvPolynomial.X i))
      (g := fun j : Y ↦ pullback.snd a b ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule Y R) (MvPolynomial.X j)),
    iSup_preimage_basicOpen_X_eq_top R (pullback.fst a b),
    iSup_preimage_basicOpen_X_eq_top R (pullback.snd a b), top_inf_eq]

end ProductCover

end DCAG.AlgebraicGeometry.SegreChartProduct
