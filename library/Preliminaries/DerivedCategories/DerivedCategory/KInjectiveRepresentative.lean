/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/KInjectiveRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality

/-!
# Right derived functors at K-injective complexes

Let `C` be an abelian category in which every complex has a quasi-isomorphism to a K-injective one.

## Main definitions

* `CategoryTheory.rightDerivedObjIso`: the isomorphism `F(I) ≅ RF(I)` for a K-injective complex `I`.

## Main results

* `CategoryTheory.exists_isKInjective_representative`: every object of `D(C)` is isomorphic to a
  K-injective complex.

## References

* [The Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [The Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace CategoryTheory

universe u

/-- If every complex has a quasi-isomorphism to a K-injective one, then every object of the derived
category is isomorphic to a K-injective complex. -/
lemma exists_isKInjective_representative
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
    (hres : ∀ K : CochainComplex C ℤ,
      ∃ (J : CochainComplex C ℤ) (i : K ⟶ J), J.IsKInjective ∧ QuasiIso i)
    (E : DerivedCategory C) :
    ∃ I : CochainComplex C ℤ, I.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj I ≅ E) := by
  obtain ⟨I, i, hI, hi⟩ := hres (DerivedCategory.Q.objPreimage E)
  have := hi
  exact ⟨I, hI, ⟨(asIso (DerivedCategory.Q.map i)).symm ≪≫
    DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- If every complex has a quasi-isomorphism to a K-injective one, then a right derived functor `RF`
of an additive functor `F` satisfies `F(I) ≅ RF(I)` for every K-injective complex `I`. -/
def rightDerivedObjIso
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
    {A : Type (u + 1)} [Category.{u} A] [Abelian A] [HasDerivedCategory.{u + 1} A]
    (hres : ∀ K : CochainComplex C ℤ,
      ∃ (J : CochainComplex C ℤ) (i : K ⟶ J), J.IsKInjective ∧ QuasiIso i)
    (F : C ⥤ A) (hF : F.Additive)
    (RF : DerivedCategory C ⥤ DerivedCategory A)
    (α : F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (hRF : RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ)))
    (I : CochainComplex C ℤ) (hI : I.IsKInjective) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I) ≅
      RF.obj (DerivedCategory.Q.obj I) := by
  have := hF
  have := hRF
  have := hI
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh) hres).2
    DerivedCategory.Qh RF α I inferInstance
  exact (DerivedCategory.quotientCompQhIso A).symm.app _ ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).symm.app I) ≪≫
    asIso (α.app ((HomotopyCategory.quotient C (.up ℤ)).obj I)) ≪≫
    RF.mapIso ((DerivedCategory.quotientCompQhIso C).app I)

end CategoryTheory

end
