/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PushforwardOverRingQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardOverRingConservative

/-!
# A complex of quasi-coherent modules computes its own derived direct image over `f_* 𝒪_X`

Let `f : X ⟶ S` be an affine morphism of schemes and `Φ : D(𝒪_X) ⥤ D(f_* 𝒪_X)` the derived direct
image over `f_* 𝒪_X`. If `K` is a complex of quasi-coherent `𝒪_X`-modules, then `f_*K ⟶ ΦK` is an
isomorphism. For `Rf_*` this is [Stacks, Tag 0G9N], and restriction of scalars reflects
isomorphisms. The results are in the namespace `DCAG.AlgebraicGeometry.DerivedAffinePushforward`.

## Main results

* `isIso_derivedPushforwardOverRingUnit_app_of_isAffineHom` — a complex of quasi-coherent
  `𝒪_X`-modules computes its own `Φ`.

## References

* [Stacks, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe w u

namespace DCAG.AlgebraicGeometry.DerivedAffinePushforward

open DCAG.AlgebraicGeometry.AffineQcohPushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)
  [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]

/-- For a complex `K` of quasi-coherent `𝒪_X`-modules and `f` affine, the canonical morphism
`f_*K ⟶ ΦK` is an isomorphism. This is [Stacks, Tag 0G9N] over `f_* 𝒪_X`. -/
theorem isIso_derivedPushforwardOverRingUnit_app_of_isAffineHom [IsAffineHom f]
    (K : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ)
    (hqc : ∀ n : ℤ, (K.X n).IsQuasicoherent) :
    IsIso ((derivedPushforwardOverRingUnit.{w} f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf)
        (ComplexShape.up ℤ)).obj K)) := by
  obtain ⟨I, s, hI, hs⟩ := AlgebraicGeometry.exists_quasiIso_isKInjective_ringCatSheaf X K
  refine (DCAG.SmallDerivedCategory.isIso_rightDerivedUnit_app_quotient_iff
      (AlgebraicGeometry.exists_quasiIso_isKInjective_ringCatSheaf X)
      (pushforwardOverRingToDerivedCategory.{w} f) (derivedPushforwardOverRing.{w} f)
      (derivedPushforwardOverRingUnit.{w} f) s hI hs).2 ?_
  rw [← isIso_iff_of_reflects_iso _ (scalarRestriction f).mapDerivedCategory,
    ← Functor.comp_map, ← NatIso.isIso_map_iff (derivedFactorisationComparison.{w} f)]
  exact (DCAG.SmallDerivedCategory.isIso_mapHomotopyCategoryCompQh_map_quotient_map_iff
    (AlgebraicGeometry.pushforwardSheafOfModules f) s).2
    (AlgebraicGeometry.quasiIso_modulePushforward_map_of_isAffineHom f hqc s hI hs)

end DCAG.AlgebraicGeometry.DerivedAffinePushforward
