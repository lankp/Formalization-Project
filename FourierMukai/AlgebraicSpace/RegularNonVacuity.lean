/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Regular
import StacksFrontier.AlgebraicGeometry.Spaces.AbsolutelyQuasiSeparatedAffine
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactFpqcLocalAtTarget

/-!
# Non-vacuity of the regular locus

The hypotheses of [GL26b, Remark 5.5] (`RelativeFM.Spaces.Regular.isRegularAt_of_specializes`)
are satisfiable: the algebraic space represented by a regular affine scheme is Noetherian, hence
decent, and it is regular at each of its points.

## Main results

* `RelativeFM.Spaces.Regular.isNoetherianSpace_yonedaSpace_of_isRegularRing`: the algebraic space
  represented by a regular affine scheme is Noetherian.
* `RelativeFM.Spaces.Regular.isRegularAt_yonedaSpace_of_isRegularRing`: it is regular at every
  point.

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace RelativeFM.Spaces.Regular

open RelativeFM.Spaces.Statements

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The algebraic space represented by an affine scheme $T = \operatorname{Spec}(R)$ of the site
with $R = \Gamma(T, \mathcal{O}_T)$ regular is Noetherian. -/
theorem isNoetherianSpace_yonedaSpace_of_isRegularRing (hZ : B.Contains (⊤_ Scheme.{u}))
    (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsRegularRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] :
    IsNoetherianSpace hZ (yonedaSpace B S hS T) :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS T inferInstance,
    isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS hZ T inferInstance,
    hasEtaleLocalProperty_of_representable B S hS _
      (fun W : Scheme.{u} ↦ IsLocallyNoetherian W) T (Iso.refl _)
      ((isRegular_iff_regular_stalks _).mp
        ((isRegular_iff_isRegularRing_appTop _).2 inferInstance)).1⟩

/-- The algebraic space represented by an affine scheme $T = \operatorname{Spec}(R)$ of the site
with $R$ regular is regular at each of its points.  This exhibits the three hypotheses of
[GL26b, Remark 5.5] (`isRegularAt_of_specializes`) together: the space is decent, every point
specializes to itself, and the space is regular at that point. -/
theorem isRegularAt_yonedaSpace_of_isRegularRing (hZ : B.Contains (⊤_ Scheme.{u}))
    (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsRegularRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]
    (x : Pts (yonedaSpace B S hS T)) : IsRegularAt B S hS (yonedaSpace B S hS T).1 x :=
  have hN := isNoetherianSpace_yonedaSpace_of_isRegularRing hZ T
  isRegularAt_of_specializes (isDecentSpace_of_isNoetherianSpace hN) (specializes_refl x)
    ((isRegularSpace_iff_forall_isRegularAt hN.2.2).mp
      (hasEtaleLocalProperty_of_representable B S hS _ (fun W : Scheme.{u} ↦ IsRegular W) T
        (Iso.refl _) ((isRegular_iff_isRegularRing_appTop _).2 inferInstance)) x)

end RelativeFM.Spaces.Regular
