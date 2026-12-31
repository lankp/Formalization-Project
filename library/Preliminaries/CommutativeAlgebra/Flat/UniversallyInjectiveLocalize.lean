/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/UniversallyInjectiveLocalize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Tensor
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective

/-!
# Localization of a flat module over an algebra at a prime

Let `N` be a module over an `R`-algebra `S`, flat over `R`, and let `q` be a prime of `S` over `p`.

## Main results

* `DCAG.UniversalInjectivity.flat_localizedModule`: the localization of `N` at a submonoid of `S` is
  flat over `R`.
* `DCAG.UniversalInjectivity.isScalarTower_atPrime_localizedModule`: the actions of `R` and `R_p` on
  `N_q` are compatible.
* `DCAG.UniversalInjectivity.isLocalHom_algebraMap_atPrime`: the map `R_p → S_q` is local.

## References

* [Stacks Project, Tag 05DH](https://stacks.math.columbia.edu/tag/05DH)
* [Stacks Project, Tag 05DG](https://stacks.math.columbia.edu/tag/05DG)
* [Stacks Project, Tag 05CL](https://stacks.math.columbia.edu/tag/05CL)
-/

@[expose] public section

open scoped TensorProduct
open TensorProduct

universe u v w

namespace DCAG.UniversalInjectivity

/-! ### Flatness of a localized module over a base ring -/

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- A module over `S` which is flat over a base ring `R` stays flat over `R` after localizing at
a submonoid of `S`. -/
theorem flat_localizedModule [Module.Flat R N] (T : Submonoid S) :
    Module.Flat R (LocalizedModule T N) := by
  refine Module.Flat.iff_lTensor_injective'.mpr fun I ↦ ?_
  have hlinj := IsLocalizedModule.map_injective T
    (AlgebraTensorModule.rTensor R (↥I) (LocalizedModule.mkLinearMap T N))
    (AlgebraTensorModule.rTensor R R (LocalizedModule.mkLinearMap T N))
    (AlgebraTensorModule.lTensor S N I.subtype) (Module.Flat.iff_lTensor_injective'.mp ‹_› I)
  have nat : (AlgebraTensorModule.lTensor S (LocalizedModule T N) I.subtype) ∘ₗ
      (AlgebraTensorModule.rTensor R (↥I) (LocalizedModule.mkLinearMap T N)) =
      (AlgebraTensorModule.rTensor R R (LocalizedModule.mkLinearMap T N)) ∘ₗ
      (AlgebraTensorModule.lTensor S N I.subtype) := by
    ext n i
    simp
  have heq : IsLocalizedModule.map T
      (AlgebraTensorModule.rTensor R (↥I) (LocalizedModule.mkLinearMap T N))
      (AlgebraTensorModule.rTensor R R (LocalizedModule.mkLinearMap T N))
      (AlgebraTensorModule.lTensor S N I.subtype) =
      AlgebraTensorModule.lTensor S (LocalizedModule T N) I.subtype := by
    refine IsLocalizedModule.linearMap_ext T
      (AlgebraTensorModule.rTensor R (↥I) (LocalizedModule.mkLinearMap T N))
      (AlgebraTensorModule.rTensor R R (LocalizedModule.mkLinearMap T N)) ?_
    rw [IsLocalizedModule.map_comp, nat]
  rwa [heq] at hlinj

/-- The `R_p`-action on `N_q` of `DCAG.UniversalInjectivity.LocalizationCriteria.moduleRpMq`,
which is the `S_q`-action restricted along `R_p → S_q`, is compatible with the `R`-action. -/
instance isScalarTower_atPrime_localizedModule (q : Ideal S) [q.IsPrime] :
    IsScalarTower R (Localization.AtPrime (q.under R)) (LocalizedModule q.primeCompl N) :=
  IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebraMap R (Localization.AtPrime (q.under R)) r)) • x = r • x
    rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime (q.under R))
      (Localization.AtPrime q), IsScalarTower.algebraMap_smul]

/-! ### The local ring map `R_p → S_q` -/

/-- The canonical map `R_p → S_q` attached to a prime `q` of `S` and its contraction
`p = q.under R` is a local homomorphism of local rings. See also [EGA, IV 1.3.10]. -/
instance isLocalHom_algebraMap_atPrime (q : Ideal S) [q.IsPrime]
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)] :
    IsLocalHom (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)) := by
  rw [show algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q) =
      Localization.localRingHom (q.under R) q (algebraMap R S) Ideal.LiesOver.over from
    Localization.AtPrime.algebraMap_eq (q.under R) q]
  infer_instance

end DCAG.UniversalInjectivity
