/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/SmoothAscent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Witnesses
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# Cohen–Macaulay local rings along a smooth morphism

## Main results

* `AlgebraicGeometry.isCohenMacaulayLocalRing_stalk_of_smooth`: for a smooth morphism `f : X ⟶ Y` of
  locally Noetherian schemes, if `𝒪_{Y, f x}` is Cohen–Macaulay, then so is `𝒪_{X, x}`.

## References

* [Stacks Project, Tag 045J](https://stacks.math.columbia.edu/tag/045J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be a smooth morphism of locally Noetherian schemes.  If the local ring `𝒪_{Y, f
x}` is Cohen–Macaulay, then so is `𝒪_{X, x}`.  See also [EGA IV, 6.3.5], [EGA IV, 7.3.11]. -/
theorem isCohenMacaulayLocalRing_stalk_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (x : X)
    (h : IsCohenMacaulayLocalRing (Y.presheaf.stalk (f x))) :
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let _ : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := by
    rw [RingHom.algebraMap_toAlgebra]
    infer_instance
  have : Module.Flat A B := Flat.stalkMap f x
  have := isLocallyNoetherian_fiber f (f x)
  have hsmooth : Smooth (f.fiberToSpecResidueField (f x)) :=
    inferInstanceAs (Smooth (pullback.snd f (Y.fromSpecResidueField (f x))))
  have : IsRegularLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) :=
    IsRegular.isRegularLocalRing_stalk
      (@isRegular_of_smooth_over_field (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
        inferInstance (f.fiber (f x)) (f.fiberToSpecResidueField (f x)) hsmooth) _
  let I : Ideal B := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
  let Q := B ⧸ I
  let e : Q ≃+* (f.fiber (f x)).presheaf.stalk (f.asFiber x) := quotientStalkEquivFiberStalk f x
  have hQsurj : Function.Surjective (algebraMap B Q) := Ideal.Quotient.mk_surjective
  have : Nontrivial Q := ⟨0, 1, fun h ↦ by simpa using congrArg e h⟩
  have : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) hQsurj
  have : IsNoetherianRing Q := isNoetherianRing_of_ringEquiv _ e.symm
  have hQdepth : (Module.depth B (IsLocalRing.maximalIdeal B) Q : WithBot ℕ∞) = ringKrullDim Q :=
    (isCohenMacaulayLocalRing_iff_depth_eq_ringKrullDim hQsurj).mp
      ((isCohenMacaulayLocalRing_iff_of_ringEquiv e).mpr
        (IsRegularLocalRing.isCohenMacaulayLocalRing _))
  exact (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay B).mpr
    ((Module.isMaximalCohenMacaulay_self_iff_of_flat A B).mpr
      ⟨(isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay A).mp h, hQdepth⟩)

end AlgebraicGeometry
