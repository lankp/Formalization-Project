/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocalSectionMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Divisors.ProjectiveBundle.LocalSection

/-!
# The section of a projective bundle given by an invertible quotient

Let `ℱ` be a quasi-coherent sheaf on a scheme `X`, `q : ℱ ⟶ ℒ` a morphism and `V` an affine open of
`X` with an isomorphism `e` of `ℒ|_V` with the structure sheaf, such that `q` is surjective on the
sections over `V`. The composite `ℱ|_V ⟶ 𝒪_V` gives a homomorphism `Γ(V, Sym ℱ) ⟶ Γ(V, 𝒪)`, hence a
morphism from `V` to the chart `Proj Γ(V, Sym ℱ)` of `ℙ(ℱ)`. It is a section of `ℙ(ℱ) ⟶ X` over `V`.

## Main definitions

* `DCAG.RelativeProj.localDehomogenize`: the homomorphism `Γ(V, Sym ℱ) ⟶ Γ(V, 𝒪)`.
* `DCAG.RelativeProj.localChartMap`: the morphism from `V` to the chart.
* `DCAG.RelativeProj.localSection`: the section `V ⟶ ℙ(ℱ)`.

## Main results

* `DCAG.RelativeProj.localSection_comp_projectiveBundleToBase`: the morphism `V ⟶ ℙ(ℱ)` is a section
  over `V`.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.SymGraded

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F L : X.Modules} [F.IsQuasicoherent] (V : X.Opens) (q : F ⟶ L)
  (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))

/-- The homomorphism `Γ(V, Sym ℱ) ⟶ Γ(V, 𝒪)` given by `q : ℱ ⟶ ℒ` and an isomorphism of `ℒ|_V` with
the structure sheaf. -/
def localDehomogenize :
    (schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).sectionRing V →+*
      Γ(V.toScheme, ⊤) :=
  DCAG.SymmetricDehomogenize.dehomogenize V.ι F (trivializedQuotientHom V q e) V
    (preimageSelfTopRingHom V) (isQuasicoherentPieces_of_isQuasicoherent F)

/-- This homomorphism sends an element of degree zero given by a function on `V` to the function. -/
theorem localDehomogenize_strHom (x : Γ(X, V)) :
    localDehomogenize V q e
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).strHom V x) =
      (V.topIso.inv ≫ (𝟙 V.toScheme : V.toScheme ⟶ V.toScheme).appTop).hom x := by
  refine (DCAG.SymmetricDehomogenize.dehomogenize_strHom_app V.ι F
    (trivializedQuotientHom V q e) V (preimageSelfTopRingHom V)
    (isQuasicoherentPieces_of_isQuasicoherent F) x).trans ?_
  rw [AlgebraicGeometry.Scheme.Hom.id_appTop, Category.comp_id,
    ← appLE_self_top_eq_topIso_inv V]
  rfl

/-- If `q` is surjective on the sections over `V`, then the image of the irrelevant ideal generates
the unit ideal. -/
theorem map_irrelevant_localDehomogenize_eq_top
    (hq : Function.Surjective (q.val.app (op V))) :
    (HomogeneousIdeal.irrelevant
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)).toIdeal.map
      (localDehomogenize V q e) = ⊤ := by
  obtain ⟨m, hm⟩ := exists_app_trivializedQuotientHom_eq_one V q e hq
  have hval : localDehomogenize V q e
      (DirectSum.of ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).sectionPieces V) 1
        ((symmetricAlgebraGen X F).val.app (op V) m)) = 1 :=
    (DCAG.SymmetricDehomogenize.dehomogenize_of_one V.ι F (trivializedQuotientHom V q e) V
        (preimageSelfTopRingHom V) (isQuasicoherentPieces_of_isQuasicoherent F) m).trans
      ((congrArg (fun z ↦ preimageSelfTopRingHom V z) hm).trans
        (map_one (preimageSelfTopRingHom V)))
  exact DCAG.AlgebraicGeometry.ProjF1DegreeOneChart.map_irrelevant_eq_top_of_isUnit _
    (localDehomogenize V q e) Nat.one_pos
    (SheafGradedAlgebra.of_mem_grading _ V _) (hval ▸ isUnit_one)

/-- The morphism from `V` to the chart `Proj Γ(V, Sym ℱ)` given by the homomorphism
`Γ(V, Sym ℱ) ⟶ Γ(V, 𝒪)`. -/
def localChartMap (hq : Function.Surjective (q.val.app (op V))) :
    V.toScheme ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) :=
  AlgebraicGeometry.Proj.fromOfGlobalSections _ (localDehomogenize V q e)
    (map_irrelevant_localDehomogenize_eq_top V q e hq)

/-- The composite of this morphism with the morphism from the chart to `V` is the identity. -/
theorem localChartMap_comp_projInclusionToOpen (hV : IsAffineOpen V)
    (hq : Function.Surjective (q.val.app (op V))) :
    localChartMap V q e hq ≫ projInclusionToOpen
        (schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)) V hV =
      𝟙 V.toScheme :=
  DCAG.AlgebraicGeometry.RelativeProj.fromOfGlobalSections_comp_projInclusionToOpen _ hV
    (𝟙 V.toScheme) (localDehomogenize V q e) _ (localDehomogenize_strHom V q e)

/-- The morphism `V ⟶ ℙ(ℱ)` given by `q : ℱ ⟶ ℒ` and an isomorphism of `ℒ|_V` with the structure
sheaf. -/
def localSection (hV : IsAffineOpen V)
    (hq : Function.Surjective (q.val.app (op V))) : V.toScheme ⟶ projectiveBundle X F :=
  localChartMap V q e hq ≫ (symGradedBundle F).chart V hV ≫ (bundlePresentationIso F).hom

/-- The composite `V ⟶ ℙ(ℱ) ⟶ X` is the inclusion. -/
theorem localSection_comp_projectiveBundleToBase (hV : IsAffineOpen V)
    (hq : Function.Surjective (q.val.app (op V))) :
    localSection V q e hV hq ≫ projectiveBundleToBase X F = V.ι := by
  rw [localSection, Category.assoc, Category.assoc, bundlePresentationIso_hom_comp_toBase,
    ((symGradedBundle F).chart_isPullback V hV).w, ← Category.assoc,
    localChartMap_comp_projInclusionToOpen V q e hV hq, Category.id_comp]

end DCAG.RelativeProj

end
