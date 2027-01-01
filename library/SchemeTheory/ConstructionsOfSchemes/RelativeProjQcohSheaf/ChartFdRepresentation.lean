/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartFdRepresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineFdRepresentable
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AlgebraTransport
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.DegreeOpenCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RestrictDegreeOpen

/-!
# Quadruples over an affine open and morphisms to a relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `f : X ⟶ S` its relative `Proj`, `U` an
affine open of `S` and `d ≥ 1`. The functor `F_d` for the restriction `𝒜|_U` is represented by the
open `U_d` of `Proj 𝒜(U)`, hence by the open `U_d ∩ f⁻¹(U)` of `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartEquiv`: the bijection of `F_d(T)` for `𝒜|_U`
  with the morphisms from `T` to the open `U_d` of `Proj 𝒜(U)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartRelativeEquiv`: the bijection with the
  morphisms from `T` to `U_d ∩ f⁻¹(U)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartHom`: the morphism `T ⟶ X` given by an
  element of `F_d(T)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartEquiv_pullback`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartRelativeEquiv_pullback`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartHom_pullback`: these maps are natural in
  `T`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### Postcomposition with an isomorphism of schemes -/

/-- The bijection of the morphisms to `X` with the morphisms to `Y` given by an isomorphism `X ≅
Y`. -/
def homEquivOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y) (T : Scheme.{u}) : (T ⟶ X) ≃ (T ⟶ Y) where
  toFun φ := φ ≫ e.hom
  invFun φ := φ ≫ e.inv
  left_inv φ := by simp
  right_inv φ := by simp

/-- This bijection is the composition with the isomorphism. -/
@[simp] theorem homEquivOfSchemeIso_apply {X Y : Scheme.{u}} (e : X ≅ Y) (T : Scheme.{u})
    (φ : T ⟶ X) : homEquivOfSchemeIso e T φ = φ ≫ e.hom := rfl

/-- This bijection is natural in `T`. -/
theorem homEquivOfSchemeIso_comp {X Y : Scheme.{u}} (e : X ≅ Y) {T T' : Scheme.{u}} (g : T' ⟶ T)
    (φ : T ⟶ X) :
    homEquivOfSchemeIso e T' (g ≫ φ) = g ≫ homEquivOfSchemeIso e T φ :=
  (Category.assoc g φ e.hom).symm

/-! ### `F_d` of the restricted algebra, at the chart's grading -/

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens) (hU : IsAffineOpen U)
  {k : ℕ}

/-- For an affine open `U` of `S` and `d ≥ 1`, the bijection of `F_d(T)` for the restriction `𝒜|_U`
with the morphisms from `T` to the open `U_d` of `Proj 𝒜(U)`. -/
@[stacks 01NU "the bijection with the morphisms to U_d"]
def Fd.chartEquiv (hk : 0 < k) (T : Scheme.{u}) :
    Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T
      ≃ (T ⟶ (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme) :=
  haveI : IsAffine U.toScheme := hU
  (Quadruple.fdEquiv (B := A.restrict U.ι) (T := T) hk).trans
    (SheafGradedAlgebra.restrictDegreeOpenHomEquiv A U k T)

/-- The bijection with the morphisms to the open `U_d` of `Proj 𝒜(U)` is natural in `T`. -/
theorem Fd.chartEquiv_pullback (hk : 0 < k) {T T' : Scheme.{u}} (g : T' ⟶ T)
    (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Fd.chartEquiv A U hU hk T' (Fd.pullback g ξ) = g ≫ Fd.chartEquiv A U hU hk T ξ := by
  have : IsAffine U.toScheme := hU
  have hnat := Quadruple.classifyingHomOfClass_pullback (B := A.restrict U.ι) hk g ξ
  have hstep : SheafGradedAlgebra.restrictDegreeOpenHomEquiv A U k T'
        (Quadruple.classifyingHomOfClass hk (fun n ↦ (A.restrict U.ι).isQuasicoherent n)
          (Fd.pullback g ξ).2)
      = SheafGradedAlgebra.restrictDegreeOpenHomEquiv A U k T'
        (g ≫ Quadruple.classifyingHomOfClass hk
          (fun n ↦ (A.restrict U.ι).isQuasicoherent n) ξ.2) := by
    rw [hnat]
  exact hstep.trans (SheafGradedAlgebra.restrictDegreeOpenHomEquiv_comp A U k g _)

/-! ### `F_d` of the restricted algebra and the relative degree-`d` open -/

variable (P : RelativeProjData A)

/-- For an affine open `U` of `S` and `d ≥ 1`, the bijection of `F_d(T)` for the restriction `𝒜|_U`
with the morphisms from `T` to the open `U_d ∩ f⁻¹(U)` of the relative `Proj` of `𝒜`. -/
def Fd.chartRelativeEquiv (hU : IsAffineOpen U) (hk : 0 < k) (T : Scheme.{u}) :
    Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T
      ≃ (T ⟶ (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen k).toScheme) :=
  (Fd.chartEquiv A U hU hk T).trans
    (homEquivOfSchemeIso (P.degreeOpenChartIso U hU k) T)

/-- The bijection with the morphisms to `U_d ∩ f⁻¹(U)` is natural in `T`. -/
theorem Fd.chartRelativeEquiv_pullback (hU : IsAffineOpen U) (hk : 0 < k)
    {T T' : Scheme.{u}} (g : T' ⟶ T) (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Fd.chartRelativeEquiv A U P hU hk T' (Fd.pullback g ξ)
      = g ≫ Fd.chartRelativeEquiv A U P hU hk T ξ := by
  change homEquivOfSchemeIso (P.degreeOpenChartIso U hU k) T'
      (Fd.chartEquiv A U hU hk T' (Fd.pullback g ξ)) = _
  rw [Fd.chartEquiv_pullback A U hU hk g ξ]
  exact homEquivOfSchemeIso_comp (P.degreeOpenChartIso U hU k) g _

/-! ### The morphism into the relative homogeneous spectrum -/

/-- The morphism from `T` to the relative `Proj` of `𝒜` given by an element of `F_d(T)` for the
restriction `𝒜|_U`. -/
def Fd.chartHom (hU : IsAffineOpen U) (hk : 0 < k) (T : Scheme.{u})
    (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) : T ⟶ P.scheme :=
  Fd.chartRelativeEquiv A U P hU hk T ξ ≫ (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen k).ι

/-- This morphism is the composite of the morphism to the open `U_d` of `Proj 𝒜(U)` with the
chart. -/
theorem Fd.chartHom_eq_comp (hU : IsAffineOpen U) (hk : 0 < k) (T : Scheme.{u})
    (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Fd.chartHom A U P hU hk T ξ
      = Fd.chartEquiv A U hU hk T ξ
          ≫ (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).ι ≫ P.chart U hU := by
  rw [Fd.chartHom, Fd.chartRelativeEquiv, ← P.degreeOpenChartIso_hom_fac U hU k]
  simp [Fd.chartEquiv, homEquivOfSchemeIso]

/-- This morphism is natural in `T`. -/
theorem Fd.chartHom_pullback (hU : IsAffineOpen U) (hk : 0 < k) {T T' : Scheme.{u}} (g : T' ⟶ T)
    (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Fd.chartHom A U P hU hk T' (Fd.pullback g ξ) = g ≫ Fd.chartHom A U P hU hk T ξ := by
  rw [Fd.chartHom, Fd.chartHom, Fd.chartRelativeEquiv_pullback A U P hU hk g ξ, Category.assoc]

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
