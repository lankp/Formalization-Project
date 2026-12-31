/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedTildeEquivalence/AbsoluteRightDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality

/-!
# Right derived functors computed by K-injective complexes are absolute

Let `A` be an abelian category in which every complex has a quasi-isomorphism to a K-injective
complex. A right derived functor `RF` on `D(A)` of a functor `F` on `K(A)` is absolute: for each
functor `G`, the composition `RF ⋙ G` is a right derived functor of `F ⋙ G`.

## Main results

* `DCAG.SmallDerivedCategory.isRightDerivedFunctor_comp_of_exists_quasiIso_isKInjective`

## References

* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 070Y](https://stacks.math.columbia.edu/tag/070Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace DCAG.SmallDerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- If every complex over `A` has a quasi-isomorphism to a K-injective complex, then every object
of `D(A)` is isomorphic to the image of a K-injective complex. -/
theorem exists_isKInjective_iso_of_exists_quasiIso_isKInjective
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (X : DerivedCategory A) :
    ∃ I : CochainComplex A ℤ, I.IsKInjective ∧
      Nonempty (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj I) ≅ X) := by
  obtain ⟨I, f, hI, _⟩ := hA (DerivedCategory.Q.objPreimage X)
  exact ⟨I, hI, ⟨(DerivedCategory.quotientCompQhIso A).app I ≪≫
    (asIso (DerivedCategory.Q.map f)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso X⟩⟩

variable {H : Type*} [Category* H] {H' : Type*} [Category* H']

/-- A natural transformation of functors on `D(A)` is an isomorphism if it is one at the
K-injective complexes. -/
private lemma isIso_of_isIso_app_of_isKInjective
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    {R R' : DerivedCategory A ⥤ H} (θ : R ⟶ R')
    (h : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      IsIso (θ.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj I)))) :
    IsIso θ := by
  have (X : DerivedCategory A) : IsIso (θ.app X) := by
    obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_iso_of_exists_quasiIso_isKInjective hA X
    exact (NatTrans.isIso_app_iff_of_iso θ e).1 (h I hI)
  exact NatIso.isIso_of_isIso_app θ

/-- Let every complex over `A` have a quasi-isomorphism to a K-injective complex, let `RF` be a
right derived functor on `D(A)` of a functor `F` on `K(A)`, and let `G` be a functor. Then
`RF ⋙ G` is a right derived functor of `F ⋙ G`. -/
theorem isRightDerivedFunctor_comp_of_exists_quasiIso_isKInjective
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) (RF : DerivedCategory A ⥤ H)
    (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : H ⥤ H') :
    (RF ⋙ G).IsRightDerivedFunctor (whiskerRight α G ≫ (Functor.associator _ _ _).hom)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  set W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  have hα := (hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    F hA).2 DerivedCategory.Qh RF α
  obtain ⟨_, hγ⟩ := hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (F ⋙ G) hA
  let R := (F ⋙ G).totalRightDerived DerivedCategory.Qh W
  let γ := (F ⋙ G).totalRightDerivedUnit DerivedCategory.Qh W
  rw [isRightDerivedFunctor_iff_isIso_rightDerivedDesc R γ W]
  refine isIso_of_isIso_app_of_isKInjective hA _ fun I hI ↦ ?_
  have := hα I hI
  have := hγ DerivedCategory.Qh R γ I hI
  have h := R.rightDerived_fac_app γ W (RF ⋙ G) (whiskerRight α G ≫ (Functor.associator _ _ _).hom)
    ((HomotopyCategory.quotient _ _).obj I)
  have : IsIso ((whiskerRight α G ≫ (Functor.associator _ _ _).hom).app
      ((HomotopyCategory.quotient _ _).obj I)) := by
    simp only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, Category.comp_id]
    infer_instance
  exact IsIso.of_isIso_fac_left h

end DCAG.SmallDerivedCategory

end
