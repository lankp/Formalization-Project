/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaAffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaAffineCokernel

/-!
# The projection formula for an affine morphism to an affine scheme

Let `h : T ⟶ S` be an affine morphism of schemes, `G` a quasi-coherent `𝒪_T`-module and `H` a
quasi-coherent `𝒪_S`-module.

## Main results

* `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_presentation`: let `h` be
  affine, `G` quasi-coherent and `H` a module with a presentation; then `h_*G ⊗ H ⟶ h_*(G ⊗ h^*H)`
  is an isomorphism.
* `DCAG.AlgebraicGeometry.ProjectionFormula.nonempty_presentation_of_isAffine`: a quasi-coherent
  module on an affine scheme has a presentation.
* `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_isAffine`: let `h : T ⟶ S`
  be an affine morphism to an affine scheme, and let `G` and `H` be quasi-coherent; then
  `h_*G ⊗ H ⟶ h_*(G ⊗ h^*H)` is an isomorphism.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace DCAG.AlgebraicGeometry.ProjectionFormula

universe u

variable {T S : Scheme.{u}} (h : T ⟶ S)

/-- Let `h` be affine, `G` quasi-coherent and `H` a module with a presentation. Then
`h_*G ⊗ H ⟶ h_*(G ⊗ h^*H)` is an isomorphism. -/
lemma isIso_projectionFormulaMap_of_presentation [IsAffineHom h]
    {G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)} (hG : G.IsQuasicoherent)
    {H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (P : H.Presentation) :
    IsIso (projectionFormulaMap h G H) :=
  isIso_projectionFormulaMap_of_freePresentation_of_isAffineHom h hG
    (SheafOfModules.freeCofan P.relations.I) (SheafOfModules.isColimitFreeCofan _)
    (SheafOfModules.freeCofan P.generators.I) (SheafOfModules.isColimitFreeCofan _)
    ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π)
    ((colimit.isColimit (parallelPair
      ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π)
      0)).coconePointUniqueUpToIso P.isColimit)

/-- A quasi-coherent module on an affine scheme has a presentation. -/
lemma nonempty_presentation_of_isAffine [IsAffine S]
    {H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (hH : H.IsQuasicoherent) :
    Nonempty H.Presentation :=
  have : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf) H := hH
  AffinePushforward.nonempty_presentation_of_isoSpec S.isoSpec H

/-- Let `h : T ⟶ S` be an affine morphism to an affine scheme, and let `G` and `H` be
quasi-coherent. Then `h_*G ⊗ H ⟶ h_*(G ⊗ h^*H)` is an isomorphism. This is [Stacks Project, Tag
0FZE] for an affine base. -/
theorem isIso_projectionFormulaMap_of_isAffine [IsAffine S] [IsAffineHom h]
    {G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)} (hG : G.IsQuasicoherent)
    {H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (hH : H.IsQuasicoherent) :
    IsIso (projectionFormulaMap h G H) :=
  (nonempty_presentation_of_isAffine hH).elim
    (isIso_projectionFormulaMap_of_presentation h hG)

end DCAG.AlgebraicGeometry.ProjectionFormula
