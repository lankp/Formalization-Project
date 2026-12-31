/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Proper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.ReesSheafData

/-!
# Blowups are separated and proper

The blowup of a scheme in an ideal sheaf `ℐ` is separated. It is proper if `ℐ` is of finite type,
thus if the scheme is locally Noetherian. Both statements are local on the target and hold for
`Proj` of the Rees algebra of an ideal.

## Main results

* `DCAG.Blowup.of_forall_toSpec`: a property that is local on the target holds for the blowup if it
  does over the affine opens.
* `DCAG.Blowup.isProper_blowUpToBase`: the blowup in an ideal sheaf of finite type is proper.

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
* [Stacks Project, Tag 02NS](https://stacks.math.columbia.edu/tag/02NS)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.Blowup

section Affine

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The Rees algebra of a finitely generated ideal of `R` is of finite type over `R`. -/
theorem finiteType_reesAlgebra_of_fg (hI : I.FG) : Algebra.FiniteType R (reesAlgebra I) :=
  ⟨(reesAlgebra I).fg_top.mpr (reesAlgebra.fg hI)⟩

/-- The Rees algebra of a finitely generated ideal is of finite type over its part of degree zero.
-/
theorem finiteType_reesGradingZero_of_fg (hI : I.FG) :
    Algebra.FiniteType (reesGrading I 0) (reesAlgebra I) :=
  have := finiteType_reesAlgebra_of_fg I hI
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

/-- The blowup of an affine scheme in a finitely generated ideal is proper. -/
theorem isProper_toSpec_of_fg (hI : I.FG) : IsProper (toSpec I) := by
  have := finiteType_reesGradingZero_of_fg I hI
  change IsProper (Proj.toSpecZero (reesGrading I) ≫
    Spec.map (CommRingCat.ofHom (reesGradingZeroEquiv I).toRingHom))
  rw [MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

end Affine

variable {S : Scheme.{u}} (ℐ : S.IdealSheafData)

/-- The morphism from the chart of the blowup over an affine open `U` to `U` is the affine blowup in
`ℐ(U)`, followed by the isomorphism of the spectrum with `U`. -/
theorem chartToOpen_eq (U : S.affineOpens) :
    DCAG.RelativeProj.chartToOpen (fun W : S.affineOpens ↦ reesGrading (ℐ.ideal W)) U
        (reesBase ℐ U) =
      toSpec (ℐ.ideal U) ≫ (DCAG.RelativeProj.isAffineOpen U).isoSpec.inv :=
  rfl

/-- Let `P` be a property of morphisms that is local on the target. The blowup in `ℐ` has `P` if the
affine blowups in the ideals `ℐ(U)` have it. -/
theorem of_forall_toSpec (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ U : S.affineOpens, P (toSpec (ℐ.ideal U))) : P (blowUpToBase ℐ) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun U : S.affineOpens ↦ (U : S.Opens))
    (iSup_affineOpens_eq_top S) fun U ↦ ?_
  have hres := isPullback_morphismRestrict (blowUpToBase ℐ) (U : S.Opens)
  rw [← P.cancel_left_of_respectsIso
      ((isPullback_blowUpChart ℐ U).isoIsPullback _ _ hres).hom,
    (isPullback_blowUpChart ℐ U).isoIsPullback_hom_fst _ _ hres, chartToOpen_eq]
  exact (P.cancel_right_of_respectsIso (toSpec (ℐ.ideal U)) _).mpr (h U)

/-- The blowup of a scheme in an ideal sheaf is separated. -/
instance instIsSeparatedBlowUpToBase : IsSeparated (blowUpToBase ℐ) :=
  of_forall_toSpec ℐ _ fun _ ↦ inferInstance

/-- The blowup of a scheme in an ideal sheaf of finite type is proper. -/
theorem isProper_blowUpToBase (hfg : ∀ U : S.affineOpens, (ℐ.ideal U).FG) :
    IsProper (blowUpToBase ℐ) :=
  of_forall_toSpec ℐ _ fun U ↦ isProper_toSpec_of_fg _ (hfg U)

/-- The blowup of a locally Noetherian scheme in an ideal sheaf is proper. -/
@[ega "IV 19.4.10" "more general"]
instance instIsProperBlowUpToBase [IsLocallyNoetherian S] : IsProper (blowUpToBase ℐ) :=
  isProper_blowUpToBase ℐ fun U ↦
    have : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
    IsNoetherian.noetherian _

end DCAG.Blowup

end
