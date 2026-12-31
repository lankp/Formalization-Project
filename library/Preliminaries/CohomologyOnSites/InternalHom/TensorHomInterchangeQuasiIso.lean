/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.ReindexCochainComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.InternalHomUnitSource
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.CompositionFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchange
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso

/-!
# The interchange morphism in the source of the internal Hom

Let `X` be a ringed site and let `A`, `I`, `N` be complexes of `O`-modules. The interchange morphism
is `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))`.

## Main definitions

* `AlgebraicGeometry.RingedSite.interchangeArrowFunctor`: the interchange morphism as a functor of
  `N` with values in the arrow category.
* `AlgebraicGeometry.RingedSite.homUnitReindexIso`: the isomorphism `SheafHom(E, F)ⁿ ≅ Fᵏ⁺ⁿ` of
  complexes for a complex `E` which is `O` in degree `k` and zero in the others.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotalMap_comp`,
  `AlgebraicGeometry.RingedSite.isIso_tensorTotalMap`: `Tot(f ⊗ g)` is functorial in both arguments.
* `AlgebraicGeometry.RingedSite.tensorTotal_isZero_of_isZero_right`: `Tot(A ⊗ Z) = 0` for `Z = 0`.
* `AlgebraicGeometry.RingedSite.tensorHomInterchange_quasiIso_of_retract`,
  `AlgebraicGeometry.RingedSite.tensorHomInterchange_quasiIso_of_isZero`: the interchange morphism
  is a quasi-isomorphism for a retract of `N` if it is one for `N`, and for `N = 0`.

## References

* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 0BYT](https://stacks.math.columbia.edu/tag/0BYT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

/-- `Tot(f ⊗ g) ≫ Tot(f' ⊗ g') = Tot((f ≫ f') ⊗ (g ≫ g'))`. -/
theorem tensorTotalMap_comp
    {A A' A'' B B' B'' :
      CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    tensorTotalMap X f g ≫ tensorTotalMap X f' g' =
      tensorTotalMap X (f ≫ f') (g ≫ g') := by
  refine tensorTotal_hom_ext X fun U t r a b ↦ ?_
  rw [HomologicalComplex.comp_f, comp_val_app_apply, tensorTotalMap_tensorTotalSection,
    tensorTotalMap_tensorTotalSection, tensorTotalMap_tensorTotalSection]
  rfl

/-- The interchange morphism `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` as a functor of `N`
with values in the arrow category. -/
def interchangeArrowFunctor
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ ⥤
      Arrow
        (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) where
  obj N := Arrow.mk (tensorHomInterchange X A I N.unop)
  map g := Arrow.homMk
    (tensorTotalMap X (𝟙 A) (homMap X g.unop (𝟙 I)))
    (homMap X g.unop (𝟙 (tensorTotal X A I)))
    ((tensorHomInterchange_natural_source X A I g.unop).symm)
  map_id N := Arrow.hom_ext _ _
    ((congrArg (tensorTotalMap X (𝟙 A)) (homMap_id X N.unop I)).trans (tensorTotalMap_id X A _))
    (homMap_id X N.unop _)
  map_comp g h := by
    apply Arrow.hom_ext <;>
      simp only [Arrow.homMk_left, Arrow.homMk_right, Arrow.comp_left, Arrow.comp_right,
        unop_comp, tensorTotalMap_comp, homMap_comp, Category.comp_id]

/-- If the interchange morphism is a quasi-isomorphism for `N'`, then it is one for every retract of
`N'`. -/
theorem tensorHomInterchange_quasiIso_of_retract
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {N N' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (ρ : Retract N N') [QuasiIso (tensorHomInterchange X A I N')] :
    QuasiIso (tensorHomInterchange X A I N) :=
  quasiIso_of_retractArrow (ρ.op.map (interchangeArrowFunctor X A I))

/-- `Tot(f ⊗ g)` is an isomorphism if `f` and `g` are. -/
theorem isIso_tensorTotalMap
    {A A' B B' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (f : A ⟶ A') (g : B ⟶ B') [IsIso f] [IsIso g] :
    IsIso (tensorTotalMap X f g) := by
  refine ⟨tensorTotalMap X (inv f) (inv g), ?_, ?_⟩ <;>
    simp only [tensorTotalMap_comp, IsIso.hom_inv_id, IsIso.inv_hom_id, tensorTotalMap_id]

/-- The section `a ⊗ 0` of the total complex is zero. -/
lemma tensorTotalSection_zero_right
    (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C) (t r : ℤ)
    (a : (A.X t).val.obj (op U)) :
    tensorTotalSection X A B U t r a 0 = 0 :=
  (tensorTotalSectionAt_self X A B U t r a 0).symm.trans
    (tensorTotalSectionAt_zero_right X U t r (t + r) rfl a)

/-- `Tot(A ⊗ Z) = 0` if `Z = 0`. -/
theorem tensorTotal_isZero_of_isZero_right
    (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hZ : IsZero Z) :
    IsZero (tensorTotal X A Z) := by
  have hid : (𝟙 Z) = (0 : Z ⟶ Z) := hZ.eq_of_src _ _
  rw [IsZero.iff_id_eq_zero, ← tensorTotalMap_id X A Z, hid]
  refine tensorTotal_hom_ext X fun U t r a b ↦ ?_
  rw [tensorTotalMap_tensorTotalSection]
  have hz : ∀ {W W' : SheafOfModules.{u} (ringSheaf X.O)}
      (x : W.val.obj (op U)),
      (ConcreteCategory.hom ((SheafOfModules.Hom.val (0 : W ⟶ W')).app (op U))) x = 0 :=
    fun x ↦ rfl
  simp only [HomologicalComplex.zero_f, hz, tensorTotalSection_zero_right]

/-- The interchange morphism is a quasi-isomorphism for `N = 0`. -/
theorem tensorHomInterchange_quasiIso_of_isZero
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hN : IsZero N) :
    QuasiIso (tensorHomInterchange X A I N) := by
  have h := (tensorTotal_isZero_of_isZero_right X A (sheafHomComplex_isZero_of_isZero X hN I)).isIso
    (sheafHomComplex_isZero_of_isZero X hN (tensorTotal X A I)) (tensorHomInterchange X A I N)
  infer_instance

/-- Let `E` be `O` in degree `k` and zero in the other degrees. The isomorphisms
`SheafHom(E, F)ⁿ ≅ Fᵏ⁺ⁿ` commute with the differentials, without a sign. -/
noncomputable def homUnitReindexIso
    {E F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    (sheafHomComplex X E F).obj ≅ CochainComplex.reindexBy F k :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ homUnitEvaluationIso X k n e hE)
    (fun i j hij ↦ (homUnitEvaluation_d X k i j (by simpa using hij) e
      ((hE (k + 1) (by lia)).eq_of_tgt _ _)).symm)

end AlgebraicGeometry.RingedSite

end
