/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalDegreeFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism

/-!
# Maps of total tensor products from maps in each degree

Let `X` be a ringed site and let `A`, `B`, `B'` be complexes of `O`-modules. Morphisms
`g q : B^q ⟶ B'^q`, not necessarily compatible with the differentials, give a morphism
`Tot(A ⊗ B)^n ⟶ Tot(A ⊗ B')^n` in each degree `n`.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorTotalDegreeFamilyMap`: this morphism.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotal_degree_hom_ext`: morphisms out of `Tot(A ⊗ B)^n` which
  agree on the sections `a ⊗ b` are equal.
* `AlgebraicGeometry.RingedSite.tensorTotalDegreeFamilyMap_tensorTotalSectionAt`: the morphism takes
  `a ⊗ b` to `a ⊗ g(b)`.
* `AlgebraicGeometry.RingedSite.tensorTotalMap_comp_tensorTotalDegreeFamilyMap`,
  `AlgebraicGeometry.RingedSite.tensorTotalDegreeFamilyMap_comp_tensorTotalMap`,
  `AlgebraicGeometry.RingedSite.tensorTotalDegreeFamilyMap_id`,
  `AlgebraicGeometry.RingedSite.tensorTotalDegreeFamilyMap_add`: compositions, identities and sums.

## References

* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})

variable (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
  {B B' B'' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- Morphisms out of `Tot(A ⊗ B)^n` which agree on the sections `a ⊗ b` are equal. -/
lemma tensorTotal_degree_hom_ext
    {W : SheafOfModules.{u} (ringSheaf X.O)} (n : ℤ)
    {α β : (tensorTotal X A B).X n ⟶ W}
    (hab : ∀ (U : X.C) (p q : ℤ) (h : p + q = n) (a : (A.X p).val.obj (op U))
      (b : (B.X q).val.obj (op U)),
      α.val.app (op U) (tensorTotalSectionAt X A B U p q n h a b) =
        β.val.app (op U) (tensorTotalSectionAt X A B U p q n h a b)) :
    α = β := by
  refine ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf X.O).obj)).homEquiv _ _).injective ?_
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  refine PresheafOfModules.hom_ext fun U ↦ ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  exact hab U.unop p q (by simpa using hpq) a b

/-- The morphism in degree `n` between the presheaf tensor products given by morphisms
`g q : B^q ⟶ B'^q`. -/
def tensorTotalDegreePresheafMap (g : ∀ q, B.X q ⟶ B'.X q) (n : ℤ) :
    (tensorTotalPresheaf X A B).X n ⟶ (tensorTotalPresheaf X A B').X n :=
  HomologicalComplex.mapBifunctorDesc fun p q h ↦
    ((curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj)).obj
        ((underlyingPresheafComplex X A).X p)).map (g q).val ≫
      ιTensorTotalPresheaf X A B' p q n (by simpa using h)

/-- The morphism `Tot(A ⊗ B)^n ⟶ Tot(A ⊗ B')^n` given by morphisms `g q : B^q ⟶ B'^q`, not
necessarily compatible with the differentials. -/
def tensorTotalDegreeFamilyMap (g : ∀ q, B.X q ⟶ B'.X q) (n : ℤ) :
    (tensorTotal X A B).X n ⟶ (tensorTotal X A B').X n :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf X.O).obj)).map
    (tensorTotalDegreePresheafMap X A g n)

/-- The morphism given by the `g q` takes `a ⊗ b` to `a ⊗ g(b)`. -/
lemma tensorTotalDegreeFamilyMap_tensorTotalSectionAt (g : ∀ q, B.X q ⟶ B'.X q) (n : ℤ)
    (U : X.C) (p q : ℤ) (h : p + q = n) (a : (A.X p).val.obj (op U))
    (b : (B.X q).val.obj (op U)) :
    (tensorTotalDegreeFamilyMap X A g n).val.app (op U)
        (tensorTotalSectionAt X A B U p q n h a b) =
      tensorTotalSectionAt X A B' U p q n h a ((g q).val.app (op U) b) := by
  have key := congrArg (fun z : tensorTotalPresheafTerm X A B p q ⟶
      (tensorTotalPresheaf X A B').X n ↦
    z.app (op U) (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b))
    (HomologicalComplex.ι_mapBifunctorDesc
      (fun p q (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) (p, q) = n) =>
        ((curriedTensor
            (PresheafOfModules.{u} (ringSheaf X.O).obj)).obj
            ((underlyingPresheafComplex X A).X p)).map (g q).val ≫
          ιTensorTotalPresheaf X A B' p q n (by simpa using h))
      p q (by simpa using h))
  refine Eq.trans (sheafification_map_unit_apply X
    (tensorTotalDegreePresheafMap X A g n) (op U) _) ?_
  exact congrArg
    (fun z ↦ ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf X.O).obj)).unit.app
      ((tensorTotalPresheaf X A B').X n)).app (op U) z) key

/-- `Tot(1 ⊗ φ)` followed by the morphism given by the `g q` is the morphism given by the
`φ q ≫ g q`. -/
lemma tensorTotalMap_comp_tensorTotalDegreeFamilyMap (φ : B ⟶ B')
    (g : ∀ q, B'.X q ⟶ B''.X q) (n : ℤ) :
    (tensorTotalMap X (𝟙 A) φ).f n ≫ tensorTotalDegreeFamilyMap X A g n =
      tensorTotalDegreeFamilyMap X A (fun q ↦ φ.f q ≫ g q) n := by
  refine tensorTotal_degree_hom_ext X A n fun U p q h a b ↦ ?_
  rw [comp_val_app_apply, tensorTotalMap_tensorTotalSectionAt,
    tensorTotalDegreeFamilyMap_tensorTotalSectionAt,
    tensorTotalDegreeFamilyMap_tensorTotalSectionAt, comp_val_app_apply]
  rfl

/-- The morphism given by the `g q` followed by `Tot(1 ⊗ φ)` is the morphism given by the
`g q ≫ φ q`. -/
lemma tensorTotalDegreeFamilyMap_comp_tensorTotalMap (g : ∀ q, B.X q ⟶ B'.X q) (φ : B' ⟶ B'')
    (n : ℤ) :
    tensorTotalDegreeFamilyMap X A g n ≫ (tensorTotalMap X (𝟙 A) φ).f n =
      tensorTotalDegreeFamilyMap X A (fun q ↦ g q ≫ φ.f q) n := by
  refine tensorTotal_degree_hom_ext X A n fun U p q h a b ↦ ?_
  rw [comp_val_app_apply, tensorTotalDegreeFamilyMap_tensorTotalSectionAt,
    tensorTotalMap_tensorTotalSectionAt, tensorTotalDegreeFamilyMap_tensorTotalSectionAt,
    comp_val_app_apply]
  rfl

/-- The identities of the `B^q` give the identity. -/
lemma tensorTotalDegreeFamilyMap_id (n : ℤ) :
    tensorTotalDegreeFamilyMap X A (fun q ↦ 𝟙 (B.X q)) n = 𝟙 ((tensorTotal X A B).X n) := by
  refine tensorTotal_degree_hom_ext X A n fun U p q h a b ↦ ?_
  exact tensorTotalDegreeFamilyMap_tensorTotalSectionAt ..

/-- The morphism given by the sums is the sum of the morphisms. -/
lemma tensorTotalDegreeFamilyMap_add (g g' : ∀ q, B.X q ⟶ B'.X q) (n : ℤ) :
    tensorTotalDegreeFamilyMap X A (fun q ↦ g q + g' q) n =
      tensorTotalDegreeFamilyMap X A g n + tensorTotalDegreeFamilyMap X A g' n := by
  refine tensorTotal_degree_hom_ext X A n fun U p q h a b ↦ ?_
  rw [tensorTotalDegreeFamilyMap_tensorTotalSectionAt, add_val_app_apply, add_val_app_apply,
    tensorTotalDegreeFamilyMap_tensorTotalSectionAt,
    tensorTotalDegreeFamilyMap_tensorTotalSectionAt, tensorTotalSectionAt_add_right]

end AlgebraicGeometry.RingedSite

end
