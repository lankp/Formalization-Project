/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/SectionQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjClosedImmersion.KerQuotient
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.SectionwiseQuotient

/-!
# The chart of `Proj_S(𝒜/ℐ)` is the absolute `Proj` of a homogeneous quotient

Let `𝒜` be a quasi-coherent graded algebra over a scheme `S` and `ℐ` a graded ideal with
quasi-coherent pieces. Over an affine open `U` of `S` the closed immersion `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)`
is the morphism of projective spectra of the graded quotient map `Γ(U, 𝒜) ⟶ Γ(U, 𝒜) ⧸ I_U`, where
`I_U` is the homogeneous ideal of the sections that lie in `ℐ` degree by degree.

## Main definitions

* `…RelativeProjGradedIdeal.sectionGradedIdeal`: the homogeneous ideal of `Γ(U, 𝒜)` cut out by a
  graded ideal `ℐ`: the kernel of the graded ring homomorphism that `𝒜 ⟶ 𝒜/ℐ` induces on the
  sections over `U`
* `…RelativeProjGradedIdeal.sectionProjIso`: the chart isomorphism: the chart of `Proj_S(𝒜/ℐ)` over
  an affine open of the base is the absolute `Proj` of the homogeneous quotient `Γ(U, 𝒜) ⧸ I_U`

## Main results

* `…RelativeProjGradedIdeal.mem_sectionGradedIdeal_iff`: a local section of `Γ(U, 𝒜)` lies in `I_U`
  exactly when each of its homogeneous components lies in `ℐ`
* `…RelativeProjGradedIdeal.chartMap_quotMk_eq`: the chart map of `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)` is the
  absolute `Proj` of the graded quotient map by `I_U`, precomposed with the chart isomorphism

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open HomogeneousIdeal
open DCAG.HomogeneousIdeal
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

namespace DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

universe u

/-! ### The induced homomorphism of section rings, read on the homogeneous components -/

section SectionRingHom

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

/-- The homomorphism induced on the graded rings of sections, read on the homogeneous components. -/
public theorem sectionRingHom_apply_component (ψ : SheafGradedAlgebraHom A B) (U : S.Opens)
    (w : A.sectionRing U) (n : ℕ) :
    ψ.sectionRingHom U w n = ψ.sectionPieceHom U n (w n) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of m y =>
    rw [ψ.sectionRingHom_of, DirectSum.of_apply, DirectSum.of_apply]
    rcases eq_or_ne m n with rfl | hmn
    · simp
    · simp [hmn]
  | add x y hx hy => rw [map_add]; simp [hx, hy]

/-- A section of the graded ring of sections is killed by the induced homomorphism exactly when
every homogeneous component is. -/
public theorem sectionHom_eq_zero_iff (ψ : SheafGradedAlgebraHom A B) (U : S.Opens)
    (w : A.sectionRing U) :
    ψ.sectionHom U w = 0 ↔ ∀ n : ℕ, (ψ.app (n : ℤ)).app U (w n) = 0 := by
  have key (n : ℕ) : ψ.sectionHom U w n = (ψ.app (n : ℤ)).app U (w n) := by
    simp [show ψ.sectionHom U w = ψ.sectionRingHom U w from rfl,
      sectionRingHom_apply_component ψ U w n, ψ.sectionPieceHom_apply]
  rw [DFinsupp.ext_iff]
  simp [key]

end SectionRingHom

/-! ### The homogeneous ideal of local sections cut out by a graded ideal -/

section Ideal

variable {S : Scheme.{u}} (𝒜 : SheafGradedAlgebra S) (ℐ : GradedIdeal 𝒜)
  (hqc : IsQuasicoherentQuotPieces 𝒜 ℐ)

/-- The homogeneous ideal of `Γ(U, 𝒜)` cut out by a graded ideal `ℐ`: the kernel of the graded ring
homomorphism that `𝒜 ⟶ 𝒜/ℐ` induces on the sections over `U`. -/
public def sectionGradedIdeal (U : S.Opens) : HomogeneousIdeal (𝒜.grading U) :=
  DCAG.GradedKerQuotient.homogeneousKer (𝒜.grading U)
    ((quotSheafGradedAlgebra 𝒜 ℐ hqc).grading U) ((quotMk 𝒜 ℐ hqc).sectionHom U)

/-- A local section of `Γ(U, 𝒜)` lies in `I_U` exactly when each of its homogeneous components lies
in `ℐ`. -/
public theorem mem_sectionGradedIdeal_iff (U : S.Opens) (w : 𝒜.sectionRing U) :
    w ∈ (sectionGradedIdeal 𝒜 ℐ hqc U).toIdeal ↔
      ∀ n : ℕ, (w n : Γ(𝒜.piece (n : ℤ), U)) ∈ (ℐ.piece (n : ℤ)).toSubmodule.obj (op U) :=
  (DCAG.GradedKerQuotient.mem_homogeneousKer_iff (𝒜.grading U)
      ((quotSheafGradedAlgebra 𝒜 ℐ hqc).grading U) ((quotMk 𝒜 ℐ hqc).sectionHom U) w).trans
    ((sectionHom_eq_zero_iff (quotMk 𝒜 ℐ hqc) U w).trans
      (forall_congr' fun n => quotMkApp_app_eq_zero_iff 𝒜 ℐ (n : ℤ) U (w n)))

end Ideal

/-! ### The graded ring isomorphism, and the chart isomorphism it induces -/

section Chart

variable {S : Scheme.{u}} (𝒜 : SheafGradedAlgebra S) (ℐ : GradedIdeal 𝒜)
  (hqc : IsQuasicoherentQuotPieces 𝒜 ℐ)
  (hℐ : ∀ n : ℤ, ((ℐ.piece n).toSheafOfModules : S.Modules).IsQuasicoherent)

include hℐ in
/-- The quotient homomorphism is surjective on the graded ring of sections over an affine open of
the base. -/
public theorem surjective_sectionHom_quotMk {U : S.Opens} (hU : IsAffineOpen U) :
    Function.Surjective ((quotMk 𝒜 ℐ hqc).sectionHom U) :=
  ProjBundleSurjection.surjective_sectionHom
    (surjectiveOnAffineSections_quotMk 𝒜 ℐ hqc hℐ) hU

/-- The chart isomorphism: the chart of `Proj_S(𝒜/ℐ)` over an affine open of the base is the
absolute `Proj` of the homogeneous quotient `Γ(U, 𝒜) ⧸ I_U`. -/
public def sectionProjIso {U : S.Opens} (hU : IsAffineOpen U) :
    AlgebraicGeometry.Proj ((quotSheafGradedAlgebra 𝒜 ℐ hqc).grading U) ≅
      AlgebraicGeometry.Proj (quotientGrading (sectionGradedIdeal 𝒜 ℐ hqc U)) :=
  DCAG.GradedKerQuotient.projIso (𝒜.grading U)
    ((quotSheafGradedAlgebra 𝒜 ℐ hqc).grading U) ((quotMk 𝒜 ℐ hqc).sectionHom U)
    (surjective_sectionHom_quotMk 𝒜 ℐ hqc hℐ hU)

/-- The morphism `Proj (Γ(U, 𝒜) ⧸ I_U) ⟶ Proj Γ(U, 𝒜)` of the graded quotient map, which is the
shape `DCAG.ClosedSubschemeProjQuotient.ambientHom` has. -/
public abbrev sectionAmbientHom (U : S.Opens) :
    AlgebraicGeometry.Proj (quotientGrading (sectionGradedIdeal 𝒜 ℐ hqc U)) ⟶
      AlgebraicGeometry.Proj (𝒜.grading U) :=
  Proj.map (quotientMk (sectionGradedIdeal 𝒜 ℐ hqc U))
    (DCAG.GradedKerQuotient.irrelevant_le_map_quotientMk (𝒜.grading U)
      ((quotSheafGradedAlgebra 𝒜 ℐ hqc).grading U) ((quotMk 𝒜 ℐ hqc).sectionHom U))

/-- The chart map of `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)` is the absolute `Proj` of the graded quotient map by
`I_U`, precomposed with the chart isomorphism. -/
public theorem chartMap_quotMk_eq {U : S.Opens} (hU : IsAffineOpen U) :
    ProjBundleSurjection.chartMap (surjectiveOnAffineSections_quotMk 𝒜 ℐ hqc hℐ) U hU =
      (sectionProjIso 𝒜 ℐ hqc hℐ hU).hom ≫ sectionAmbientHom 𝒜 ℐ hqc U := by
  rw [ProjBundleSurjection.chartMap_eq_map]
  exact DCAG.GradedKerQuotient.projMap_eq _ _ _ (surjective_sectionHom_quotMk 𝒜 ℐ hqc hℐ hU) _

end Chart

end DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

end
