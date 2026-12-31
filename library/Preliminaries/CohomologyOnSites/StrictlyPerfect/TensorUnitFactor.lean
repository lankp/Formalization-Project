/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/TensorUnitFactor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; docstrings; proofs.
-/
module

public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections
public import Preliminaries.DerivedCategories.ReindexCochainComplex
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.ExtensionByZeroTensor
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The tensor product with a complex in one degree

Let `(C, O)` be a ringed site and `Z` a complex of `O`-modules whose only term is `Z^k`. Then
`(Y ⊗ Z)^n ≅ Y^{n-k} ⊗ Z^k`, and this is `Y^{n-k}` if `Z^k ≅ O`.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_ιTotal_of_unitFactorRight`
* `AlgebraicGeometry.RingedSite.unitFactorRightIso`

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)]

variable {A Y : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- If all summands but one are zero, then the inclusion of this summand is an isomorphism. -/
private theorem isIso_cofan_inj_of_isZero {C : Type*} [Category C] [HasZeroMorphisms C]
    {ι : Type*} {F : ι → C} (c : Cofan F) (hc : IsColimit c) (j : ι)
    (hz : ∀ i, i ≠ j → IsZero (F i)) : IsIso (c.inj j) := by
  classical
  let f (i : ι) : F i ⟶ F j := if h : i = j then eqToHom (congrArg F h) else 0
  refine ⟨⟨Cofan.IsColimit.desc hc f, ?_, ?_⟩⟩
  · rw [Cofan.IsColimit.fac]
    simp [f]
  · refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_
    rw [← Category.assoc, Cofan.IsColimit.fac]
    by_cases hi : i = j
    · subst i; simp [f]
    · exact (hz i hi).eq_of_src _ _

/-- If `K^p ⊗ L^q = 0` for `p + q = n` and `p ≠ a`, then the inclusion of `K^a ⊗ L^b` into
`(K ⊗ L)^n` is an isomorphism for `a + b = n`. -/
private theorem isIso_ιTotal_of_isZero_of_ne {K L : CochainComplex
    (SheafOfModules.{u} (ringSheaf X.O)) ℤ} (a b n : ℤ) (h : a + b = n)
    (hz : ∀ p q, p + q = n → p ≠ a → IsZero (((sheafTensor.{u, u, u, u, u} X.O).obj (K.X p)).obj
      (L.X q))) :
    IsIso ((DCAG.SheafOfModules.Tensor.tensorBicomplex X.O K L).ιTotal
      (ComplexShape.up ℤ) a b n h) := by
  refine isIso_cofan_inj_of_isZero _
    ((DCAG.SheafOfModules.Tensor.tensorBicomplex X.O K L).toGradedObject.isColimitCofanMapObj
      _ n) _ ?_
  rintro ⟨⟨p, q⟩, hpq⟩ hb
  refine hz p q hpq ?_
  rintro rfl
  exact hb (Subtype.ext (Prod.ext rfl (by have hs : p + q = n := hpq; exact (by lia : q = b))))

variable {Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- If `Z^k` is the only term of `Z`, then `Y^{n-k} ⊗ Z^k ⟶ (Y ⊗ Z)^n` is an isomorphism. -/
theorem isIso_ιTotal_of_unitFactorRight (k n : ℤ) (hZ : ∀ q, q ≠ k → IsZero (Z.X q)) :
    IsIso ((DCAG.SheafOfModules.Tensor.tensorBicomplex X.O Y Z).ιTotal (ComplexShape.up ℤ)
      (-k + n) k n (by simp)) :=
  isIso_ιTotal_of_isZero_of_ne X _ _ n _ fun p q hpq hp ↦
    ((sheafTensor.{u, u, u, u, u} X.O).obj (Y.X p)).map_isZero (hZ q (by lia))

/-- The isomorphism `Y^{n-k} ≅ Y^{n-k} ⊗ Z^k` for `Z^k ≅ O`. -/
def unitFactorRightIso (k : ℤ)
    (e : Z.X k ≅ SheafOfModules.unit (ringSheaf X.O)) (n : ℤ) :
    Y.X (-k + n) ≅ ((sheafTensor.{u, u, u, u, u} X.O).obj (Y.X (-k + n))).obj (Z.X k) :=
  (sheafTensorUnitIsoRight.{u, u, u} X.O (Y.X (-k + n))).symm ≪≫
    (((sheafTensor.{u, u, u, u, u} X.O).obj (Y.X (-k + n))).mapIso e).symm

end AlgebraicGeometry.RingedSite

end
