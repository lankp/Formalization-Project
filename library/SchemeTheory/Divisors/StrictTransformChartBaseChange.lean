/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformChartBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ChartSectionRing
public import SchemeTheory.Divisors.StrictTransformChartBlowUp

/-!
# The base change of a chart of a blowup

Let `f : X ⟶ S` be a morphism, `ℐ` an ideal sheaf on `S`, `U` an affine open of `S` and `a` in
`ℐ(U)`. Over an affine open `UX` of `X` in the inverse image of `U`, the base change of the chart
`Spec Γ(S, U)[ℐ(U)/a]` of the blowup is the spectrum of `Γ(X, UX) ⊗ Γ(S, U)[ℐ(U)/a]`.

## Main definitions

* `DCAG.Blowup.chartBaseChangeOpen`: the open of the base change of the blowup.
* `DCAG.Blowup.chartBaseChangeSectionAlgEquiv`: its ring of functions.

## Main results

* `DCAG.Blowup.isAffineOpen_chartBaseChangeOpen`
* `DCAG.Blowup.ideal_comap_exceptionalIdeal_chartBaseChangeOpen`: the exceptional divisor is given
  by `a`.

## References

* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
* [Stacks Project, Tag 053H](https://stacks.math.columbia.edu/tag/053H)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 0810](https://stacks.math.columbia.edu/tag/0810)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

universe u

/-- If `D` is the pushout of `A` and `B` over `R` and `B` is isomorphic to `C`, then `D` is `A ⊗[R]
C`. -/
def CategoryTheory.IsPushout.tensorAlgEquiv {R A B D : CommRingCat.{u}} {f : R ⟶ A} {g : R ⟶ B}
    {h : A ⟶ D} {k : B ⟶ D} (sq : IsPushout f g h k) {C : Type u} [CommRing C] [Algebra R C]
    (e : letI : Algebra R B := g.hom.toAlgebra; B ≃ₐ[R] C) :
    letI : Algebra R A := f.hom.toAlgebra
    letI : Algebra A D := h.hom.toAlgebra
    (A ⊗[R] C) ≃ₐ[A] D :=
  letI : Algebra R A := f.hom.toAlgebra
  letI : Algebra R B := g.hom.toAlgebra
  letI : Algebra A D := h.hom.toAlgebra
  letI : Algebra B D := k.hom.toAlgebra
  letI : Algebra R D := ((algebraMap A D).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R B D :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  haveI : Algebra.IsPushout R A B D := CommRingCat.isPushout_iff_isPushout.mp sq
  (Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := A)) e.symm).trans
    (Algebra.IsPushout.equiv R A B D)

namespace DCAG.Blowup

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData) (U : S.affineOpens)
  {a : Γ(S, U.1)} [ha : Fact (a ∈ ℐ.ideal U)]

/-! ### The affine open of the base change over a chart -/

/-- The chart of the blowup given by `a`, as an open. -/
abbrev blowUpChartImage : (blowUp ℐ).Opens :=
  blowUpAffineChart ℐ U ha.out ''ᵁ ⊤

/-- The chart of the blowup given by `a` is affine. -/
theorem isAffineOpen_blowUpChartImage : IsAffineOpen (blowUpChartImage ℐ U (a := a)) :=
  (isAffineOpen_top _).image_of_isOpenImmersion (blowUpAffineChart ℐ U ha.out)

/-- The chart given by `a` in `ℐ(U)` lies in the inverse image of `U`. -/
theorem blowUpChartImage_le_preimage :
    blowUpChartImage ℐ U (a := a) ≤ blowUpToBase ℐ ⁻¹ᵁ U.1 :=
  blowUpAffineChart_image_le_preimage ℐ U ha.out

/-- The open of the base change of the blowup given by an open `UX` of `X` and the chart given by
`a`. -/
abbrev chartBaseChangeOpen (UX : X.Opens) :
    (Limits.pullback f (blowUpToBase ℐ)).Opens :=
  pullback.fst f (blowUpToBase ℐ) ⁻¹ᵁ UX ⊓
    pullback.snd f (blowUpToBase ℐ) ⁻¹ᵁ blowUpChartImage ℐ U (a := a)

variable {UX : X.Opens}

/-- `chartBaseChangeOpen` lies in the inverse image of `UX`. -/
theorem chartBaseChangeOpen_le_preimage_fst :
    chartBaseChangeOpen f ℐ U (a := a) UX ≤ pullback.fst f (blowUpToBase ℐ) ⁻¹ᵁ UX :=
  inf_le_left

/-- `chartBaseChangeOpen` lies in the inverse image of the chart. -/
theorem chartBaseChangeOpen_le_preimage_snd :
    chartBaseChangeOpen f ℐ U (a := a) UX ≤
      pullback.snd f (blowUpToBase ℐ) ⁻¹ᵁ blowUpChartImage ℐ U (a := a) :=
  inf_le_right

/-- If `UX` is affine and lies over `U`, then `chartBaseChangeOpen` is affine. -/
theorem isAffineOpen_chartBaseChangeOpen (hUXaff : IsAffineOpen UX) (hUX : UX ≤ f ⁻¹ᵁ U.1) :
    IsAffineOpen (chartBaseChangeOpen f ℐ U (a := a) UX) := by
  have : IsAffine UX.toScheme := hUXaff
  have : IsAffine (blowUpChartImage ℐ U (a := a)).toScheme :=
    isAffineOpen_blowUpChartImage ℐ U (a := a)
  have : IsAffine U.1.toScheme := U.2
  exact isAffineOpen_inf_preimage f (blowUpToBase ℐ) (S₀ := U.1) hUX
    (blowUpChartImage_le_preimage ℐ U (a := a))

/-! ### The section ring of the base change of a chart -/

/-- The functions on `chartBaseChangeOpen` are the pushout of the functions on `UX` and those on the
chart. -/
theorem isPushout_appLE_chartBaseChangeOpen (hUXaff : IsAffineOpen UX)
    (hUX : UX ≤ f ⁻¹ᵁ U.1) :
    IsPushout (f.appLE U.1 UX hUX)
      ((blowUpToBase ℐ).appLE U.1 (blowUpChartImage ℐ U (a := a))
        (blowUpChartImage_le_preimage ℐ U (a := a)))
      ((pullback.fst f (blowUpToBase ℐ)).appLE UX
        (chartBaseChangeOpen f ℐ U (a := a) UX)
        (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := UX)))
      ((pullback.snd f (blowUpToBase ℐ)).appLE (blowUpChartImage ℐ U (a := a))
        (chartBaseChangeOpen f ℐ U (a := a) UX)
        (chartBaseChangeOpen_le_preimage_snd f ℐ U (a := a) (UX := UX))) :=
  (isIso_pushoutSection_iff (IsPullback.of_hasPullback f (blowUpToBase ℐ))
      (blowUpChartImage_le_preimage ℐ U (a := a)) hUX rfl).mp
    (isIso_pushoutSection_of_isAffineOpen (IsPullback.of_hasPullback f (blowUpToBase ℐ))
      (blowUpChartImage_le_preimage ℐ U (a := a)) hUX rfl U.2
      (isAffineOpen_blowUpChartImage ℐ U (a := a)) hUXaff)

/-- The functions on the chart given by `a` are the affine blowup algebra of `ℐ(U)`, as an algebra
over the functions on `U`. -/
def chartSectionAlgEquivBlowup :
    letI : Algebra Γ(S, U.1) Γ(blowUp ℐ, blowUpChartImage ℐ U (a := a)) :=
      ((blowUpToBase ℐ).appLE U.1 (blowUpChartImage ℐ U (a := a))
        (blowUpChartImage_le_preimage ℐ U (a := a))).hom.toAlgebra
    Γ(blowUp ℐ, blowUpChartImage ℐ U (a := a)) ≃ₐ[Γ(S, U.1)] Blowup (ℐ.ideal U) a :=
  letI : Algebra Γ(S, U.1) Γ(blowUp ℐ, blowUpChartImage ℐ U (a := a)) :=
    ((blowUpToBase ℐ).appLE U.1 (blowUpChartImage ℐ U (a := a))
      (blowUpChartImage_le_preimage ℐ U (a := a))).hom.toAlgebra
  AlgEquiv.ofRingEquiv
    (f := (chartSectionRingIsoBlowup ℐ U (a := a)).commRingCatIsoToRingEquiv)
    fun r ↦ congrArg (fun h : _ ⟶ CommRingCat.of (Blowup (ℐ.ideal U) a) ↦ h.hom r)
      (blowUpToBase_appLE_chartSectionRingIsoBlowup_hom ℐ U (a := a))

/-- The functions on `chartBaseChangeOpen` are the tensor product of the functions on `UX` and the
affine blowup algebra of `ℐ(U)`. -/
def chartBaseChangeSectionAlgEquiv (hUXaff : IsAffineOpen UX) (hUX : UX ≤ f ⁻¹ᵁ U.1) :
    letI : Algebra Γ(S, U.1) Γ(X, UX) := (f.appLE U.1 UX hUX).hom.toAlgebra
    letI : Algebra Γ(X, UX) Γ(Limits.pullback f (blowUpToBase ℐ),
        chartBaseChangeOpen f ℐ U (a := a) UX) :=
      ((pullback.fst f (blowUpToBase ℐ)).appLE UX (chartBaseChangeOpen f ℐ U (a := a) UX)
        (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := UX))).hom.toAlgebra
    (Γ(X, UX) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a) ≃ₐ[Γ(X, UX)]
      Γ(Limits.pullback f (blowUpToBase ℐ), chartBaseChangeOpen f ℐ U (a := a) UX) :=
  (isPushout_appLE_chartBaseChangeOpen f ℐ U (a := a) hUXaff hUX).tensorAlgEquiv
    (chartSectionAlgEquivBlowup ℐ U (a := a))

/-! ### The torsion generator -/

/-- On `chartBaseChangeOpen` the inverse image of the exceptional divisor is given by `a`. -/
theorem ideal_comap_exceptionalIdeal_chartBaseChangeOpen (hUXaff : IsAffineOpen UX)
    (hUX : UX ≤ f ⁻¹ᵁ U.1) :
    ((exceptionalIdeal ℐ).comap (pullback.snd f (blowUpToBase ℐ))).ideal
        ⟨chartBaseChangeOpen f ℐ U (a := a) UX,
          isAffineOpen_chartBaseChangeOpen f ℐ U hUXaff hUX⟩
      = Ideal.span {
          ((pullback.fst f (blowUpToBase ℐ)).appLE UX
            (chartBaseChangeOpen f ℐ U (a := a) UX)
            (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := UX))).hom
            ((f.appLE U.1 UX hUX).hom a)} := by
  rw [DCAG.StrictTransform.ideal_comap_exceptionalIdeal_blowUpAffineChart f ℐ U ha.out
    ⟨chartBaseChangeOpen f ℐ U (a := a) UX,
      isAffineOpen_chartBaseChangeOpen f ℐ U hUXaff hUX⟩
    (chartBaseChangeOpen_le_preimage_snd f ℐ U (a := a) (UX := UX))]
  refine congrArg (fun t ↦ Ideal.span {t}) ?_
  rw [exceptionalChartSection_eq_appLE ℐ U ha.out]
  exact congrArg (fun h : Γ(S, U.1) ⟶ _ ↦ h.hom a)
    (isPushout_appLE_chartBaseChangeOpen f ℐ U (a := a) hUXaff hUX).w.symm

end DCAG.Blowup

end
