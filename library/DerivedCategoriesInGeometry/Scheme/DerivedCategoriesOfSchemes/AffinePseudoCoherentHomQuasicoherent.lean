/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffinePseudoCoherentHomQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePseudoCoherentDerivedHom
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedEvaluation

/-!
# Derived internal Hom from a pseudo-coherent complex on an affine scheme

Let `R` be a commutative ring, `K` pseudo-coherent and `L` bounded below in `D(R)`. The derived
internal Hom of the associated objects of `D(𝒪_{Spec R})` is in `D⁺_QCoh(𝒪_{Spec R})`.

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_tildeDerived`: the cohomology of an associated object
  is quasi-coherent.
* `AlgebraicGeometry.derivedCategoryBPlus_affinePseudoCoherentDerivedSheafHom`: the statement above.

## References

* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- The object of `D(𝒪_{Spec R})` associated with an object of `D(R)` has quasi-coherent cohomology.
-/
theorem isQuasicoherent_homology_tildeDerived (R : CommRingCat.{u})
    (M : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        ((tilde.functor R).mapDerivedCategory.obj M)) := by
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (((tilde.functor R).mapDerivedCategoryHomologyIso n).app M).symm
    (inferInstanceAs
      (tilde ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M)).IsQuasicoherent)

/-- For `K` pseudo-coherent and `L` bounded below in `D(R)`, the derived internal Hom of the
associated objects has quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_affinePseudoCoherentDerivedSheafHom (R : CommRingCat.{u})
    (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) (n : ℤ) :
    SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
            (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
              ((tilde.functor R).mapDerivedCategory.obj L))) :=
  (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso
      (affinePseudoCoherentDerivedSheafHomIso R K L hK hL)).symm
    (isQuasicoherent_homology_tildeDerived R _ n)

/-- For `K` pseudo-coherent and `L` bounded below in `D(R)`, the derived internal Hom of the
associated objects is bounded below. -/
theorem isBoundedBelow_affinePseudoCoherentDerivedSheafHom (R : CommRingCat.{u})
    (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) :
    DerivedCategoryB.IsBoundedBelow
      (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
            ((tilde.functor R).mapDerivedCategory.obj L)) := by
  obtain ⟨E, hE, ⟨eE⟩⟩ := id hK
  obtain ⟨b, hb⟩ := hE.upperBound
  obtain ⟨a, ha⟩ := id hL
  have hLGE : (DerivedCategory.TStructure.t).IsGE L a := ha
  obtain ⟨J, hJ, ⟨eJ⟩⟩ := L.exists_iso_Q_obj_of_isGE a
  have : ∀ i, Projective (E.X i) := fun i ↦ have := (hE.finiteFree i).2; inferInstance
  have hC : CochainComplex.IsStrictlyGE
      (CochainComplex.HomComplexR (R : Type u) E J) (a - b) :=
    DCAG.DerivedHom.homComplexR_isStrictlyGE E J b a hb hJ
  have hCt : CochainComplex.IsStrictlyGE
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.HomComplexR (R : Type u) E J)) (a - b) :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (tilde.functor R) _).2 hC
  let ι := affinePseudoCoherentDerivedSheafHomIso R K L hK hL ≪≫
    (tilde.functor R).mapDerivedCategory.mapIso
      ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.mapIso
          (Iso.prod eE.op eJ) ≪≫
        (DCAG.DerivedHom.projectiveHomComparison (R := R)).iso E J b) ≪≫
    (tilde.functor R).mapDerivedCategoryFactors.app
      (CochainComplex.HomComplexR (R : Type u) E J)
  have hGE : (DerivedCategory.TStructure.t).IsGE
      ((((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        DerivedCategory.Q).obj (CochainComplex.HomComplexR (R : Type u) E J)) (a - b) :=
    inferInstanceAs ((DerivedCategory.TStructure.t).IsGE
      (DerivedCategory.Q.obj (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.HomComplexR (R : Type u) E J))) (a - b))
  have hres := DerivedCategory.TStructure.t.isGE_of_iso ι.symm (a - b)
  exact ⟨a - b, (DerivedCategory.isGE_iff _ (a - b)).1 hres⟩

/-- For `K` pseudo-coherent and `L` bounded below in `D(R)`, the derived internal Hom of the
associated objects is in `D⁺_QCoh(𝒪_{Spec R})` ([Stacks, Tag 0A6H, (1)]). -/
theorem derivedCategoryBPlus_affinePseudoCoherentDerivedSheafHom (R : CommRingCat.{u})
    (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) :
    DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
            ((tilde.functor R).mapDerivedCategory.obj L)) :=
  ⟨isBoundedBelow_affinePseudoCoherentDerivedSheafHom R K L hK hL,
    isQuasicoherent_homology_affinePseudoCoherentDerivedSheafHom R K L hK hL⟩

end AlgebraicGeometry

end
