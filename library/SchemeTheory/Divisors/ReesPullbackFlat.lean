/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesPullbackFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import SchemeTheory.Divisors.ReesPullbackChart
public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Affine

/-!
# The pullback of the Rees algebra along a flat morphism

Let `g : Z ⟶ X` be a flat morphism of schemes and `ℐ` an ideal sheaf on `X`. The homomorphism from
`g^* ⨁ₙ ℐⁿ` to the Rees algebra of `ℐ 𝒪_Z` is an isomorphism in the degrees `n ≥ 0`. Over affine
opens it is the base change of the inclusion of `ℐⁿ(U)` in the functions, which is injective by
flatness.

## Main results

* `DCAG.Blowup.injective_reesPullbackComparisonLinear`
* `DCAG.Blowup.isIso_reesGradedPullbackHom_app`

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
* [Stacks Project, Tag 00HL](https://stacks.math.columbia.edu/tag/00HL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open SheafOfModules.GradedAlgebra
open scoped ChangeOfRings

universe u

namespace DCAG.Blowup

variable {Z X : Scheme.{u}} (g : Z ⟶ X) (I : X.IdealSheafData)

/-! ### The comparison on affine opens -/

/-- Over affine opens `V` of `Z` and `U` of `X`, the homomorphism from `g^* ℐⁿ` to the functions on
`V` is the base change of the inclusion of `ℐⁿ(U)` in the functions on `U`. -/
lemma reesChartSquare (n : ℤ) [(DCAG.Conormal.reesModule I n).IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {V : Z.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) :
    (affinePullbackSectionsBaseChangeIso g (DCAG.Conormal.reesModule I n) hU hV hVU).hom ≫
        ModuleCat.ofHom (reesPullbackComparisonLinear g I n V) ≫
        ModuleCat.ofHom (reesAmbientLinearMap (I.comap g) n V) =
      (ModuleCat.extendScalars (g.appLE U V hVU).hom).map
          (ModuleCat.ofHom (reesAmbientLinearMap I n U)) ≫
        (RingHom.extendScalarsRingIso (g.appLE U V hVU).hom).hom := by
  refine ModuleCat.ExtendScalars.hom_ext_one_tmul _ fun a ↦ ?_
  have hL := affinePullbackSectionsBaseChangeIso_one_tmul g
    (DCAG.Conormal.reesModule I n) hU hV hVU a
  have hA := reesAmbientLinearMap_reesPullbackComparisonLinear g I n U V hVU a
  have hM := ModuleCat.ExtendScalars.map_tmul (g.appLE U V hVU).hom
    (ModuleCat.ofHom (reesAmbientLinearMap I n U)) (1 : Γ(Z, V)) a
  have hR := ModuleCat.ExtendScalars.objSelfIso_hom_tmul (g.appLE U V hVU).hom
    (1 : Γ(Z, V)) (reesAmbientLinearMap I n U a)
  exact (congrArg (fun z ↦ reesAmbientLinearMap (I.comap g) n V
      (reesPullbackComparisonLinear g I n V z)) hL).trans
    (hA.trans (((_root_.one_mul _).symm.trans hR.symm).trans
      (congrArg (RingHom.extendScalarsRingIso (g.appLE U V hVU).hom).hom hM).symm))

/-- If the ring of `V` is flat over that of `U`, then the homomorphism from `g^* ℐⁿ` to `(ℐ 𝒪_Z)ⁿ`
is injective over `V`. -/
lemma injective_reesPullbackComparisonLinear (n : ℤ) (hn : 0 ≤ n) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Z.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (hflat : (g.appLE U V hVU).hom.Flat) :
    Function.Injective (reesPullbackComparisonLinear g I n V) := by
  have : (DCAG.Conormal.reesModule I n).IsQuasicoherent := reesPiece_isQuasicoherent I n
  have hα : Function.Injective
      ((affinePullbackSectionsBaseChangeIso g (DCAG.Conormal.reesModule I n)
            hU hV hVU).hom ≫
        ModuleCat.ofHom (reesPullbackComparisonLinear g I n V) ≫
        ModuleCat.ofHom (reesAmbientLinearMap (I.comap g) n V)) := by
    rw [reesChartSquare g I n hU hV hVU]
    have h2 := (ConcreteCategory.bijective_of_isIso
      (RingHom.extendScalarsRingIso (g.appLE U V hVU).hom).hom).1
    have h1 := ModuleCat.ExtendScalars.injective_map_of_flat (g.appLE U V hVU).hom hflat
      (ModuleCat.ofHom (reesAmbientLinearMap I n U))
      (injective_reesAmbientLinearMap I n hn U)
    intro x y hxy
    exact h1 (h2 hxy)
  refine Function.Injective.of_comp_right (g := fun x ↦
      (affinePullbackSectionsBaseChangeIso g (DCAG.Conormal.reesModule I n)
        hU hV hVU).hom x) ?_ ?_
  · intro x y hxy
    exact hα (congrArg (reesAmbientLinearMap (I.comap g) n V) hxy)
  · exact (ConcreteCategory.bijective_of_isIso
      (affinePullbackSectionsBaseChangeIso g (DCAG.Conormal.reesModule I n) hU hV hVU).hom).2

/-- If the ring of `V` is flat over that of `U`, then the homomorphism from `g^* ℐⁿ` to `(ℐ 𝒪_Z)ⁿ`
is bijective over `V`. -/
lemma bijective_reesPullbackComparisonLinear (n : ℤ) (hn : 0 ≤ n) (U : X.affineOpens)
    (V : Z.affineOpens) (hVU : V.1 ≤ g ⁻¹ᵁ U.1) (hflat : (g.appLE U.1 V.1 hVU).hom.Flat) :
    Function.Bijective (reesPullbackComparisonLinear g I n V.1) :=
  ⟨injective_reesPullbackComparisonLinear g I n hn U.2 V.2 hVU hflat,
    surjective_reesPullbackComparisonLinear g I n hn U V hVU⟩

/-- If the ring of `V` is flat over that of `U`, then `reesGradedPullbackHom` is an isomorphism over
`V` in the degrees `n ≥ 0`. -/
lemma isIso_reesGradedPullbackHom_app_val_app (n : ℤ) (hn : 0 ≤ n) (U : X.affineOpens)
    (V : Z.affineOpens) (hVU : V.1 ≤ g ⁻¹ᵁ U.1) (hflat : (g.appLE U.1 V.1 hVU).hom.Flat) :
    IsIso (((reesGradedPullbackHom g I).app n).val.app (op V.1)) :=
  (ConcreteCategory.isIso_iff_bijective
    (((reesGradedPullbackHom g I).app n).val.app (op V.1))).2
      (bijective_reesPullbackComparisonLinear g I n hn U V hVU hflat)

/-! ### The comparison -/

/-- For a flat morphism `g`, the homomorphism from `g^* ℐⁿ` to `(ℐ 𝒪_Z)ⁿ` is an isomorphism for `n ≥
0`. -/
lemma isIso_reesGradedPullbackHom_app [AlgebraicGeometry.Flat g] (n : ℤ) (hn : 0 ≤ n) :
    IsIso ((reesGradedPullbackHom g I).app n) := by
  refine DCAG.LeibnizDerivation.isIso_of_isIso_app_basis _
    (DCAG.LeibnizDerivation.isBasis_affineOpens_le_preimage g) ?_
  rintro ⟨⟨U, V⟩, hU, hV, hVU⟩
  exact isIso_reesGradedPullbackHom_app_val_app g I n hn ⟨U, hU⟩ ⟨V, hV⟩ hVU
    (AlgebraicGeometry.Flat.flat_appLE g hU hV hVU)

/-- The statement of `isIso_reesGradedPullbackHom_app` for the graded algebras of `reesSituation`.
-/
lemma isIso_reesSituationGradedPullbackHom_app [AlgebraicGeometry.Flat g] (m : ℕ) :
    IsIso ((reesSituationGradedPullbackHom g I).app (m : ℤ)) :=
  isIso_reesGradedPullbackHom_app g I (m : ℤ) (Int.natCast_nonneg m)

end DCAG.Blowup

end
