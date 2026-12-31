/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/StandardCoveringSingletonReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongACoefficientFunctor
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.TopologiesOnSchemes.BigSites.OverSliceContinuity

/-!
# Čech cohomology of a standard covering and of its disjoint union

## Main results

* `AlgebraicGeometry.IsStandardCovering.isZero_cechCohomology_of_isZero_singleton_bigSite`: if the
  Čech cohomology of an abelian sheaf vanishes in degree `p` for the covering `∐ Uᵢ ⟶ T` given by a
  standard covering `{Uᵢ ⟶ T}`, it vanishes for the standard covering.
* `AlgebraicGeometry.IsStandardCovering.faithfullyFlat_left_sigmaDesc`: `Γ(∐ Uᵢ, 𝒪)` is faithfully
  flat over `Γ(T, 𝒪)`.

## References

* [Stacks Project, Tag 03OZ](https://stacks.math.columbia.edu/tag/03OZ)
* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.CechSite
open scoped AlgebraicGeometry

universe u w

namespace AlgebraicGeometry

/-- For an abelian sheaf on a topology on `Over S` finer than the big Zariski topology, the Čech
cohomology of a finite family of morphisms to `T` vanishes in degree `p` if that of the morphism
from the disjoint union does. -/
theorem isZero_cechCohomology_of_isZero_singleton_sigmaDesc (S : Scheme.{u})
    (J : GrothendieckTopology (Over S)) (hJ : Scheme.zariskiTopology.over S ≤ J) {T : Over S}
    (E : PreZeroHypercover.{u} T) [Finite E.I₀] (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (hF : Presheaf.IsSheaf J F) (p : ℕ)
    (h : IsZero (cechCohomology (PreZeroHypercover.singleton.{u} (Sigma.desc E.f)) F p)) :
    IsZero (cechCohomology E F p) := by
  have hiso := isIso_cechComplexMap_coproductRefinement_over S J hJ E F hF
  have hlift : IsZero (cechCohomology (PreZeroHypercover.singleton.{u} (Sigma.desc E.f))
      (F ⋙ AddCommGrpCat.uliftFunctor.{u, u}) p) :=
    isZero_cechCohomology_comp_coefficients _ AddCommGrpCat.uliftFunctor.{u, u} F p h
  have hfam : IsZero (cechCohomology E (F ⋙ AddCommGrpCat.uliftFunctor.{u, u}) p) :=
    hlift.of_iso ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u}
      (ComplexShape.up ℕ) p).mapIso (asIso (cechComplexMap E
        (PreZeroHypercover.singleton.{u} (Sigma.desc E.f)) (coproductRefinement E)
        (F ⋙ AddCommGrpCat.uliftFunctor.{u, u})))).symm
  exact IsZero.of_full_of_faithful_of_isZero AddCommGrpCat.uliftFunctor.{u, u} _
    (hfam.of_iso (sliceCechCohomologyCompCoefficientsIso E AddCommGrpCat.uliftFunctor.{u, u}
      ((Over.forget T).op ⋙ F) p).symm)

/-- The Čech cohomology of an abelian sheaf for a standard `τ`-covering of an affine object vanishes
in degree `p` if that of the morphism from the disjoint union does. -/
theorem IsStandardCovering.isZero_cechCohomology_of_isZero_singleton_bigSite
    (τ : CoveringTopology) (S : Scheme.{u}) {T : Over S} [IsAffine T.left]
    (E : PreZeroHypercover.{u} T)
    (h : IsStandardCovering τ (fun i ↦ (E.X i).left) (fun i ↦ (E.f i).left))
    (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (hF : Presheaf.IsSheaf
      ((Scheme.grothendieckTopology (coveringMorphismProperty τ)).over S) F)
    (p : ℕ)
    (hone : letI : Finite E.I₀ := h.finite_index
      IsZero (cechCohomology (PreZeroHypercover.singleton.{u} (Sigma.desc E.f)) F p)) :
    IsZero (cechCohomology E F p) := by
  have : Finite E.I₀ := h.finite_index
  refine isZero_cechCohomology_of_isZero_singleton_sigmaDesc S _ (fun T' R hR ↦ ?_) E F hF p hone
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  exact Scheme.zariskiTopology_le_grothendieckTopology τ _ hR

/-- For a standard `τ`-covering `{Uᵢ ⟶ T}` of an affine object of `Over S`, the ring `Γ(∐ Uᵢ, 𝒪)` is
faithfully flat over `Γ(T, 𝒪)`. -/
theorem IsStandardCovering.faithfullyFlat_left_sigmaDesc (τ : CoveringTopology) (S : Scheme.{u})
    {T : Over S} [IsAffine T.left] (E : PreZeroHypercover.{w} T)
    (h : IsStandardCovering τ (fun i ↦ (E.X i).left) (fun i ↦ (E.f i).left)) :
    letI : Finite E.I₀ := h.finite_index
    letI : Algebra (Γ(T.left, ⊤) : Type u) (Γ((∐ E.X).left, ⊤) : Type u) :=
      ((Sigma.desc E.f).left).appTop.hom.toAlgebra
    Module.FaithfullyFlat (Γ(T.left, ⊤) : Type u) (Γ((∐ E.X).left, ⊤) : Type u) := by
  have : Finite E.I₀ := h.finite_index
  have : IsAffine (∐ E.X).left := h.isAffine_left_sigmaObj τ S E
  have (i : E.I₀) : Flat (E.f i).left :=
    (coveringMorphismProperty_le_flat_inf_locallyOfFinitePresentation τ _
      (((Scheme.ofArrows_mem_precoverage_iff _).1 (h.ofArrows_mem_precoverage τ _ _)).2 i)).1
  let d : (∐ fun i ↦ (Over.forget S).obj (E.X i)) ⟶ T.left := Sigma.desc fun i ↦ (E.f i).left
  have : Flat d := inferInstanceAs (Flat (Sigma.desc fun i ↦ (E.f i).left))
  have : Surjective d :=
    Surjective.sigmaDesc_of_union_range_eq_univ h.jointly_surjective
  have he : (Sigma.desc E.f).left = (PreservesCoproduct.iso (Over.forget S) E.X).hom ≫ d :=
    (Iso.inv_comp_eq _).1 ((congrArg (· ≫ (Sigma.desc E.f).left)
      (PreservesCoproduct.inv_hom (Over.forget S) E.X)).trans
        (sigmaComparison_map_desc (Over.forget S) E.X T E.f))
  refine (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (Sigma.desc E.f).left).1 ?_
  rw [he]
  exact ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry
