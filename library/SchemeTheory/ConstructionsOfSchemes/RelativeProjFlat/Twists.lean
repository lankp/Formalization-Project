/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjFlat/Twists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjFlat.GradedPieces

/-!
# The structure morphism of the relative `Proj` on standard opens

Let `A` be a quasi-coherent graded `𝒪_S`-algebra, `U` an affine open of `S` and `f` a homogeneous
element of positive degree of `A(U)`. On functions, `D₊(f) ⟶ U` is the homomorphism `Γ(S, U) → A(U)₀
→ A(U)_{(f)}`.

## References

* [Stacks Project, Tag 0D4C](https://stacks.math.columbia.edu/tag/0D4C)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjFlat

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

include A in
/-- The homomorphism from the functions on `U` to the functions on `D₊(f)` is `Γ(S, U) → A(U)₀ →
A(U)_{(f)}`. -/
theorem chart_appLE (U : S.Opens) (hU : IsAffineOpen U) {d : ℕ}
    {f : A.sectionRing U} (hf : f ∈ A.grading U d) (hd : 0 < d)
    (h : Proj.basicOpen (A.grading U) f ≤
      ((relativeProj A).chart U hU ≫ (relativeProj A).toBase) ⁻¹ᵁ U) :
    letI := A.sectionRingAlgebra U
    ((relativeProj A).chart U hU ≫ (relativeProj A).toBase).appLE U
        (Proj.basicOpen (A.grading U) f) h =
      CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (A.grading U) (Submonoid.powers f)).comp
          (GradedRing.toGradeZero (A.grading U) (A.strHom_mem U))) ≫
        Proj.awayToSection (A.grading U) f := by
  let _ := A.sectionRingAlgebra U
  rw [A.toGradeZero_eq U]
  have hdef : projInclusionToOpen A U hU =
      Proj.toSpecZero (A.grading U) ≫
        Spec.map (CommRingCat.ofHom
          ((GradedRing.projZeroRingHom' (A.grading U)).comp (A.strHom U))) ≫
        hU.isoSpec.inv := rfl
  have hV := Proj.isAffineOpen_basicOpen (A.grading U) f hf hd
  have ht : (Proj.basicOpen (A.grading U) f).ι ≫ Proj.toSpecZero (A.grading U) =
      Proj.basicOpenToSpec (A.grading U) f ≫
        Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.fromZeroRingHom (A.grading U) (Submonoid.powers f))) := by
    rw [← Proj.awayι_toSpecZero (A.grading U) f hf hd]
    simp [Proj.awayι, ← Proj.basicOpenIsoSpec_hom (A.grading U) f hf hd]
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  apply (cancel_epi hV.isoSpec.hom).mp
  rw [← Category.assoc, hV.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc,
    ← hU.isoSpec_hom, hU.isoSpec_hom_fromSpec, Scheme.Hom.resLE_comp_ι,
    ((relativeProj A).chart_isPullback U hU).w, hdef]
  simp only [Spec.map_comp, CommRingCat.ofHom_comp, Category.assoc,
    IsAffineOpen.isoSpec_inv_ι]
  rw [reassoc_of% ht]
  simp only [Proj.basicOpenToSpec, Category.assoc]

end DCAG.AlgebraicGeometry.RelativeProjFlat

end
