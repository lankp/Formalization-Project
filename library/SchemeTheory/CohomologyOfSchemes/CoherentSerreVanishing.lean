/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CoherentSerreVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessCoproduct.RingBase
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison
public import SchemeTheory.CohomologyOfSchemes.LerayAffineBase.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import SchemeTheory.CohomologyOfSchemes.ProjTwistCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistPowers.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import Preliminaries.Tags.StacksAttribute

/-!
# Finiteness and Serre vanishing for coherent sheaves on projective space

Let `R` be a Noetherian ring and `ℱ` a coherent sheaf on `ℙⁿ_R = Proj R[T₀, …, Tₙ]`. Then every
cohomology module `H^i(ℙⁿ_R, ℱ)` is a finite `R`-module, and the higher cohomology of a
sufficiently high twist vanishes:
$$ H^i(\mathbf{P}^n_R, \mathcal{F}(d)) = 0 \qquad (i > 0,\ d \gg 0). $$

Both are proved as the source proves them, from the presentation of `ℱ` as a quotient of a finite
direct sum of twists together with the computation of `H^i(ℙⁿ_R, 𝒪(d))`.

## Main results

* `DCAG.ProjectiveSpace.SerreVanishing.isZero_Hgroup_twistingSheaf_of_pos`: the higher
  cohomology of a nonnegative twist of the structure sheaf vanishes.

## Implementation notes

`ℙⁿ_R` is `AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)`, the
source's own definition, and the `R`-module structure on the cohomology is the one the structure
morphism `DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff` induces, which is the structure
`DCAG.ProjectiveSpace.Cohomology.coeffScalar` carries.

The presentation as a quotient of twists is the source's own first assertion, and the vanishing
above degree `n` used below is its second. Neither carries a tag attribute here: both are already
attached, on the base-change model of projective space, to
`DCAG.ProjectiveSpace.exists_epi_biproduct_tensorPowModule` and to
`DCAG.ProjectiveSpace.Cohomology.isZero_cohomology_of_lt_zero_or_dim_lt`, and the two models of
`ℙⁿ_R` are not identified for a general coefficient ring, so a second attribute would put one tag
on two unidentified statements.

The last assertion of the tag — finiteness of the graded `R[T₀, …, Tₙ]`-module
`⨁_{d ≥ k} H⁰(ℙⁿ_R, ℱ(d))` — is proved not here but in
`StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistSectionsDegreeOne.lean`, as
`DCAG.ProjectiveSpace.Cohomology.moduleFinite_truncation_of_isCoherent`, which carries the
attribute for it. Clause (4) below is one of its inputs.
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

/-- The higher cohomology of a nonnegative twist of the structure sheaf of `ℙⁿ_R` vanishes:
`H^m(ℙⁿ_R, 𝒪(e)) = 0` for `m > 0` and `e ≥ 0`. -/
theorem isZero_Hgroup_twistingSheaf_of_pos (e : ℤ) (he : 0 ≤ e) (m : ℕ) (hm : 0 < m) :
    IsZero (Hgroup (projRingSheaf (polyGrading R n)) ⊤ m
      (twistingSheaf (polyGrading R n) e)) := by
  have h0 : IsZero (twistCohomology R n e m) :=
    isZero_twistCohomology R n e m (by
      rintro (⟨hm0, -⟩ | ⟨-, hlt⟩)
      · omega
      · omega)
  have h1 : IsZero (((DCAG.Cohomology.sectionsFunctor
      (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived m).obj
      (twistingSheaf (polyGrading R n) e)) := by
    have hs : Subsingleton (twistCohomology R n e m) := ModuleCat.subsingleton_of_isZero h0
    rw [ModuleCat.isZero_iff_subsingleton]
    exact hs
  exact (DCAG.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    (projRingSheaf (polyGrading R n)) ⊤ m (twistingSheaf (polyGrading R n) e)).mp h1

/-- `𝒪(1)` is invertible on `ℙⁿ_R`, in the class the ampleness theory uses. -/
instance isInvertibleModule_twistingSheaf_one :
    DCAG.Ample.IsInvertibleModule
      (AlgebraicGeometry.Proj (polyGrading R n)) (twistingSheaf (polyGrading R n) 1) :=
  DCAG.AlgebraicGeometry.ProjTwistQuotient.isInvertibleModule_twistingSheaf_of_adjoin_degree_one
    (polyGrading R n) (adjoin_range_one_polyGrading R n) 1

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

end DCAG.ProjectiveSpace.SerreVanishing

end
