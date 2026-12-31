/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DoubleComplexesOfModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.DerivedCategories.MapHomologicalComplexExactness
public import Preliminaries.HomologicalAlgebra.Homology.AbelianGroupComplexResolutions

/-!
# The product total complex of a double complex of modules

Let `0 ⟶ M ⟶ K⁰ ⟶ K¹ ⟶ ⋯` be an exact complex of complexes of `R`-modules such that the complexes of
cokernels of the differentials are exact too. Then the map from `M` to the product total complex of
`K` is a quasi-isomorphism.

## Main definitions

* `CochainComplex.forget₂AddCommGrpCat`, `HomologicalComplex₂.forget₂AddCommGrpCat`: the forgetful
  functors from complexes and double complexes of `R`-modules to those of abelian groups.

## Main results

* `HomologicalComplex₂.quasiIso_toProductTotal_forget₂`: the statement for the product total complex
  of abelian groups.
* `HomologicalComplex₂.quasiIso_of_isProductTotal`: the statement for a complex of `R`-modules whose
  complex of abelian groups is the product total complex.

## References

* [Stacks Project, Tag 09J0](https://stacks.math.columbia.edu/tag/09J0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex

/-- The forgetful functor from cochain complexes of `R`-modules to cochain complexes of abelian
groups, degreewise `forget₂ (ModuleCat R) AddCommGrpCat`. -/
abbrev forget₂AddCommGrpCat (R : Type u) [Ring R] :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)

end CochainComplex

namespace HomologicalComplex₂

/-- The forgetful functor from double complexes of `R`-modules, with first index in `ℕ` and
second index in `ℤ`, to double complexes of abelian groups. -/
abbrev forget₂AddCommGrpCat (R : Type u) [Ring R] :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℤ) ⥤
      HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℤ) :=
  (CochainComplex.forget₂AddCommGrpCat.{u} R).mapHomologicalComplex (ComplexShape.up ℕ)

variable {R : Type u} [Ring R]
  {K : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℤ)}
  {M : CochainComplex (ModuleCat.{u} R) ℤ} (ε : M ⟶ K.X 0) (w : ε ≫ K.d 0 1 = 0)

include w

/-- The composite of `M ⟶ K⁰ ⟶ K¹` is zero also for the complexes of abelian groups. -/
lemma forget₂AddCommGrpCat_w :
    (CochainComplex.forget₂AddCommGrpCat.{u} R).map ε ≫
      ((forget₂AddCommGrpCat.{u} R).obj K).d 0 1 = 0 :=
  CochainComplex.map_augment_w K ε w _

/-- The forgetful functor maps the complex `0 ⟶ M ⟶ K⁰ ⟶ K¹ ⟶ ⋯` of complexes of `R`-modules to the
one of the complexes of abelian groups. -/
def forget₂AddCommGrpCatAugmentIso :
    ((CochainComplex.forget₂AddCommGrpCat.{u} R).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (CochainComplex.augment K ε w) ≅
      CochainComplex.augment ((forget₂AddCommGrpCat.{u} R).obj K)
        ((CochainComplex.forget₂AddCommGrpCat.{u} R).map ε) (forget₂AddCommGrpCat_w ε w) :=
  CochainComplex.mapHomologicalComplexAugmentIso K ε w _

/-- If the complex `0 ⟶ M ⟶ K⁰ ⟶ K¹ ⟶ ⋯` of complexes of `R`-modules is exact, then so is the one of
the complexes of abelian groups. -/
lemma acyclic_augment_forget₂ (hA : (CochainComplex.augment K ε w).Acyclic) :
    (CochainComplex.augment ((forget₂AddCommGrpCat.{u} R).obj K)
      ((CochainComplex.forget₂AddCommGrpCat.{u} R).map ε)
      (forget₂AddCommGrpCat_w ε w)).Acyclic :=
  fun i ↦ ((hA i).map _).of_iso (forget₂AddCommGrpCatAugmentIso ε w)

/-- If the complexes `0 ⟶ Coker(d_M^q) ⟶ Coker(d_{K⁰}^q) ⟶ ⋯` of cokernels of `R`-modules are exact,
then so are those of abelian groups. -/
lemma acyclic_opcycles_augment_forget₂
    (hC : ∀ q : ℤ, (((HomologicalComplex.opcyclesFunctor (ModuleCat.{u} R)
        (ComplexShape.up ℤ) q).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (CochainComplex.augment K ε w)).Acyclic) (q : ℤ) :
    (((HomologicalComplex.opcyclesFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ)
        q).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (CochainComplex.augment ((forget₂AddCommGrpCat.{u} R).obj K)
        ((CochainComplex.forget₂AddCommGrpCat.{u} R).map ε)
        (forget₂AddCommGrpCat_w ε w))).Acyclic :=
  fun i ↦ ((hC q i).map (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).of_iso
    ((NatIso.mapHomologicalComplex
        ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplexOpcyclesFunctorIso
          (ComplexShape.up ℤ) q).symm (ComplexShape.up ℕ)).app
        (CochainComplex.augment K ε w) ≪≫
      ((HomologicalComplex.opcyclesFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ)
        q).mapHomologicalComplex (ComplexShape.up ℕ)).mapIso
          (forget₂AddCommGrpCatAugmentIso ε w))

/-- Let the complex `0 ⟶ M ⟶ K⁰ ⟶ K¹ ⟶ ⋯` of complexes of `R`-modules and the complexes of cokernels
of the differentials be exact. Then the map from `M` to the product total complex of `K` is a
quasi-isomorphism of complexes of abelian groups. -/
theorem quasiIso_toProductTotal_forget₂ (hA : (CochainComplex.augment K ε w).Acyclic)
    (hC : ∀ q : ℤ, (((HomologicalComplex.opcyclesFunctor (ModuleCat.{u} R)
        (ComplexShape.up ℤ) q).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (CochainComplex.augment K ε w)).Acyclic) :
    QuasiIso (toProductTotal (K := (forget₂AddCommGrpCat.{u} R).obj K)
      ((CochainComplex.forget₂AddCommGrpCat.{u} R).map ε) (forget₂AddCommGrpCat_w ε w)) :=
  quasiIso_toProductTotal _ _ (acyclic_augment_forget₂ ε w hA)
    (acyclic_opcycles_augment_forget₂ ε w hC)

/-- Let the complex `0 ⟶ M ⟶ K⁰ ⟶ K¹ ⟶ ⋯` of complexes of `R`-modules and the complexes of cokernels
of the differentials be exact. Let `φ : M ⟶ T` be a map of complexes of `R`-modules whose map of
complexes of abelian groups is isomorphic, by `e`, to the map from `M` to the product total complex
of `K`. Then `φ` is a quasi-isomorphism. -/
theorem quasiIso_of_isProductTotal {T : CochainComplex (ModuleCat.{u} R) ℤ} (φ : M ⟶ T)
    (hA : (CochainComplex.augment K ε w).Acyclic)
    (hC : ∀ q : ℤ, (((HomologicalComplex.opcyclesFunctor (ModuleCat.{u} R)
        (ComplexShape.up ℤ) q).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (CochainComplex.augment K ε w)).Acyclic)
    (e : (CochainComplex.forget₂AddCommGrpCat.{u} R).obj T ≅
      ((forget₂AddCommGrpCat.{u} R).obj K).productTotal)
    (he : (CochainComplex.forget₂AddCommGrpCat.{u} R).map φ ≫ e.hom =
      toProductTotal (K := (forget₂AddCommGrpCat.{u} R).obj K)
        ((CochainComplex.forget₂AddCommGrpCat.{u} R).map ε) (forget₂AddCommGrpCat_w ε w)) :
    QuasiIso φ := by
  have := quasiIso_toProductTotal_forget₂ ε w hA hC
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})]
  refine quasiIso_of_arrow_mk_iso
    (toProductTotal (K := (forget₂AddCommGrpCat.{u} R).obj K)
      ((CochainComplex.forget₂AddCommGrpCat.{u} R).map ε) (forget₂AddCommGrpCat_w ε w))
    ((CochainComplex.forget₂AddCommGrpCat.{u} R).map φ)
    (Arrow.isoMk (Iso.refl _) e.symm ?_)
  dsimp only [Arrow.mk_hom, Iso.refl_hom, Iso.symm_hom]
  rw [Category.id_comp, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]

end HomologicalComplex₂
