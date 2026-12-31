/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CoherentSerreVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionAffineCover.Basic

/-!
# Vanishing of the cohomology of nonnegative twists

Let `R` be a commutative ring and `n : ℕ`.

## Main results

* `DCAG.ProjectiveSpace.SerreVanishing.isZero_Hgroup_twistingSheaf_of_pos`: `H^m(ℙⁿ_R, 𝒪(e)) = 0`
  for `m > 0` and `e ≥ 0`.
* `DCAG.ProjectiveSpace.SerreVanishing.isInvertibleModule_twistingSheaf_one`: `𝒪(1)` is invertible
  on `ℙⁿ_R`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistFunctor
open DCAG.ProjectiveCohomology (polyGrading)
open DCAG.ProjectiveSpace.Cohomology (twistCohomology isZero_twistCohomology)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace DCAG.ProjectiveSpace.SerreVanishing

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The higher cohomology of a nonnegative twist of the structure sheaf of `ℙⁿ_R` vanishes:
`H^m(ℙⁿ_R, 𝒪(e)) = 0` for `m > 0` and `e ≥ 0`. -/
theorem isZero_Hgroup_twistingSheaf_of_pos (e : ℤ) (he : 0 ≤ e) (m : ℕ) (hm : 0 < m) :
    IsZero (Hgroup (projRingSheaf (polyGrading R n)) ⊤ m
      (twistingSheaf (polyGrading R n) e)) := by
  have h0 : IsZero (twistCohomology R n e m) :=
    isZero_twistCohomology R n e m (by
      rintro (⟨hm0, -⟩ | ⟨-, hlt⟩)
      · lia
      · lia)
  have h1 : IsZero (((DCAG.Cohomology.sectionsFunctor
      (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived m).obj
      (twistingSheaf (polyGrading R n) e)) := by
    have hs : Subsingleton (twistCohomology R n e m) := ModuleCat.subsingleton_of_isZero h0
    rw [ModuleCat.isZero_iff_subsingleton]
    exact hs
  exact (DCAG.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    (projRingSheaf (polyGrading R n)) ⊤ m (twistingSheaf (polyGrading R n) e)).mp h1

/-- The module `𝒪(1)` on `ℙⁿ_R` is invertible. -/
instance isInvertibleModule_twistingSheaf_one :
    DCAG.Ample.IsInvertibleModule
      (AlgebraicGeometry.Proj (polyGrading R n)) (twistingSheaf (polyGrading R n) 1) :=
  DCAG.AlgebraicGeometry.TwistMapsInvertible.isInvertibleModule_twistingSheaf_of_adjoin
    (polyGrading R n) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R) 1

/-- Every finite-type quasi-coherent module on `ℙⁿ_R` is a quotient of a finite direct sum of
negative tensor powers of the ample sheaf `𝒪(1)`. -/
theorem isQuotientOfNegativeTwists_twistingSheaf_one :
    DCAG.AmpleGlobalGeneration.IsQuotientOfNegativeTwists
      (AlgebraicGeometry.Proj (polyGrading R n)) (twistingSheaf (polyGrading R n) 1) :=
  DCAG.AmpleLocalGeneration.isQuotientOfNegativeTwists_of_isAmple
    (X := AlgebraicGeometry.Proj (polyGrading R n)) (twistingSheaf (polyGrading R n) 1)
    (DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple
      (AlgebraicGeometry.Proj (polyGrading R n)) (twistingSheaf (polyGrading R n) 1)
      (DCAG.ProjAmple.isAmple_twistingModule_one_polyGrading R n))

/-- A polynomial ring is generated in degree one over its degree-zero part. -/
theorem adjoin_one_polyGrading :
    Algebra.adjoin (polyGrading R n 0)
      ((polyGrading R n 1 : Set (MvPolynomial (Fin (n + 1)) R))) = ⊤ :=
  MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R

/-- The degree-one part of a polynomial ring is the range of its own inclusion. -/
theorem range_coe_polyGrading_one :
    (Set.range fun f : polyGrading R n 1 => (f : MvPolynomial (Fin (n + 1)) R))
      = (polyGrading R n 1 : Set (MvPolynomial (Fin (n + 1)) R)) :=
  Set.ext fun x => ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- A polynomial ring is generated in degree one over its degree-zero part, in the range
spelling. -/
theorem adjoin_range_one_polyGrading :
    Algebra.adjoin (polyGrading R n 0)
      (Set.range fun f : polyGrading R n 1 => (f : MvPolynomial (Fin (n + 1)) R)) = ⊤ := by
  rw [range_coe_polyGrading_one]
  exact adjoin_one_polyGrading R n

end DCAG.ProjectiveSpace.SerreVanishing

end
