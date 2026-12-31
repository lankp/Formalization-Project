/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineBaseHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleClassifyingMorphism
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineQuadrupleRoundTrip

/-!
# The morphism given by a quadruple is one over the base

Let `S` be an affine scheme, `𝒜` a quasi-coherent graded algebra on `S` with ring of sections `A`,
and `d ≥ 1`. A quadruple `(d, f : T ⟶ S, L, ψ)` gives a morphism from `T` to the open `U_d` of
`Proj A`. Its composite with `Proj A ⟶ Spec A₀ ⟶ S` is `f`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.toProj_classifyingHom_comp_toSpecZero`:
  this statement for a quadruple.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.`
  `Quadruple.toProj_classifyingHomOfClass_comp_toSpecZero`:
  the same for a class of quadruples.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.MorphismsIntoProj (toProj)
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S T : Scheme.{u}} {B : SheafGradedAlgebra S} {k : ℕ} {f : T ⟶ S}

/-- The morphism `T ⟶ U_d` given by a quadruple `(d, f, L, ψ)` over an affine base, followed by the
morphism to the base, is `f`. -/
theorem Quadruple.toProj_classifyingHom_comp_toSpecZero [IsAffine S] (hk : 0 < k)
    (Q : Quadruple f (situationAlgebra B) (k : ℤ)) :
    toProj (B.grading (⊤ : S.Opens)) (Quadruple.classifyingHom hk B.isQuasicoherent Q)
        ≫ AlgebraicGeometry.Proj.toSpecZero (B.grading (⊤ : S.Opens))
        ≫ Spec.map (AffineTripleSections.structureRingHom B) ≫ S.isoSpec.inv
      = f := by
  have h := Quadruple.iSup_nonvanishingOpen_psiSection_eq_top B.isQuasicoherent Q
  exact (ProjTripleDegreeZeroScalar.toProj_comp_toSpecZero_structureMorphism
      (𝒜 := B.grading (⊤ : S.Opens)) (ψ := veroneseSections Q.twisting)
      (AffineTripleSections.toFun_zero_eq_unitGlobal B (veroneseSections Q.twisting) h)
      (AffineTripleSections.structureRingHom B) hk h
      (ProjTripleClassifying.isCompatible_classifyingPair (B.grading (⊤ : S.Opens)) hk
        (veroneseSections Q.twisting) h)).trans
    (AffineTripleSections.structureHom_veroneseSections (B := B) Q.twisting h)

/-- The morphism `T ⟶ U_d` given by a strict equivalence class of quadruples over an affine base,
followed by the morphism to the base, is the morphism of the class. -/
theorem Quadruple.toProj_classifyingHomOfClass_comp_toSpecZero [IsAffine S] (hk : 0 < k)
    (ξ : Fd (situationAlgebra B) (k : ℤ) T) :
    toProj (B.grading (⊤ : S.Opens)) (Quadruple.classifyingHomOfClass hk B.isQuasicoherent ξ.2)
        ≫ AlgebraicGeometry.Proj.toSpecZero (B.grading (⊤ : S.Opens))
        ≫ Spec.map (AffineTripleSections.structureRingHom B) ≫ S.isoSpec.inv
      = ξ.1 := by
  obtain ⟨g, cls⟩ := ξ
  induction cls using Quotient.ind with
  | _ Q => exact Quadruple.toProj_classifyingHom_comp_toSpecZero hk Q

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
