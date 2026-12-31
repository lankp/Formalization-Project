/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/TotalSingleRowNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor

/-!
# Naturality of the total complex of a double complex with one row

Let `F : A ⥤ B ⥤ D` be a bifunctor that is additive in both variables, `K` a complex in `A` and `M`
an object of `B`. The isomorphism `CochainComplex.KFlatBifunctor.totalSingleIso` identifies the
total complex of `F(K, M[0])` with the complex with the terms `F(Kᵖ, M)`.

## Main definitions

* `CochainComplex.KFlatBifunctor.rowComplexMap`: the morphism of the complexes `F(K, M)` given by a
  morphism of `K`.

## Main results

* `DCAG.TotalSingleRow.totalSingleRowUnit_naturality`: the isomorphism of `W⟦-q⟧` with the total
  complex of the double complex with the single row `W` in degree `q` is natural in `W`.
* `CochainComplex.KFlatBifunctor.mapBifunctorSingleIso_naturality`: the isomorphism of the double
  complex `F(K, M[q])` with the one with the single row `F(K, M)` is natural in `K`.
* `CochainComplex.KFlatBifunctor.totalSingleIso_hom_naturality`: the isomorphism
  `Tot(F(K, M[0])) ≅ F(K, M)` is natural in `K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.TotalSingleRow

variable {A : Type*} [Category A] [Preadditive A] [HasZeroObject A]

/-- The isomorphism of `W⟦-q⟧` with the total complex of the double complex with the single row `W`
in degree `q` is natural in `W`. -/
lemma totalSingleRowUnit_naturality {W W' : CochainComplex A ℤ} (φ : W ⟶ W') (q : ℤ)
    [(singleRow W q).HasTotal (ComplexShape.up ℤ)]
    [(singleRow W' q).HasTotal (ComplexShape.up ℤ)] :
    (CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-q)).map φ ≫ totalSingleRowUnit W' q =
      totalSingleRowUnit W q ≫
        HomologicalComplex₂.total.map
          (((HomologicalComplex.single A (ComplexShape.up ℤ) q).mapHomologicalComplex
            (ComplexShape.up ℤ)).map φ) (ComplexShape.up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ (fun n ↦ ?_)
  have hι := HomologicalComplex₂.ιTotal_map (singleRow W q) (singleRow W' q)
    (((HomologicalComplex.single A (ComplexShape.up ℤ) q).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ) (ComplexShape.up ℤ) (n + -q) q n (by dsimp; lia)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctor_map_f' φ (-q) n]
  dsimp only [totalSingleRowUnit]
  rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc, hι]
  simp only [Functor.mapHomologicalComplex_map_f, HomologicalComplex.single_map_f_self,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The inverse of the isomorphism of `W⟦-q⟧` with the total complex of the double complex with the
single row `W` in degree `q` is natural in `W`. -/
lemma total_map_comp_inv_totalSingleRowUnit {W W' : CochainComplex A ℤ} (φ : W ⟶ W') (q : ℤ)
    [(singleRow W q).HasTotal (ComplexShape.up ℤ)]
    [(singleRow W' q).HasTotal (ComplexShape.up ℤ)]
    [IsIso (totalSingleRowUnit W q)] [IsIso (totalSingleRowUnit W' q)] :
    HomologicalComplex₂.total.map
        (((HomologicalComplex.single A (ComplexShape.up ℤ) q).mapHomologicalComplex
          (ComplexShape.up ℤ)).map φ) (ComplexShape.up ℤ) ≫
        CategoryTheory.inv (totalSingleRowUnit W' q) =
      CategoryTheory.inv (totalSingleRowUnit W q) ≫
        (CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-q)).map φ := by
  rw [IsIso.comp_inv_eq, Category.assoc, totalSingleRowUnit_naturality φ q, IsIso.inv_hom_id_assoc]

end DCAG.TotalSingleRow

namespace CochainComplex.KFlatBifunctor

open DCAG.TotalSingleRow

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

/-- The morphism `F(K, M) ⟶ F(K', M)` given by a morphism `K ⟶ K'` of complexes. -/
def rowComplexMap {K K' : CochainComplex A ℤ} (f : K ⟶ K') (M : B) :
    rowComplex F K M ⟶ rowComplex F K' M where
  f p := (F.map (f.f p)).app M
  comm' p p' _ := by
    dsimp [rowComplex]
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← F.map_comp, ← F.map_comp, f.comm]

/-- The isomorphism of the double complex `F(K, M[q])` with the one with the single row `F(K, M)` in
degree `q` is natural in `K`. -/
lemma mapBifunctorSingleIso_naturality {K K' : CochainComplex A ℤ} (f : K ⟶ K') (M : B)
    (q : ℤ) :
    ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map f).app
          ((HomologicalComplex.single B (ComplexShape.up ℤ) q).obj M) ≫
        (mapBifunctorSingleIso F K' M q).hom =
      (mapBifunctorSingleIso F K M q).hom ≫
        ((HomologicalComplex.single D (ComplexShape.up ℤ) q).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (rowComplexMap F f M) := by
  refine HomologicalComplex.hom_ext _ _ (fun p ↦ ?_)
  exact (DCAG.TotalSingleRow.singleMapHomologicalComplex_naturality
    (F.map (f.f p)) q M).symm

variable [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- The isomorphism `totalSingleIso` commutes with the morphisms given by `f : K ⟶ K'` and
`g : M[0] ⟶ M'[0]` if `mapBifunctorSingleIso` does. -/
theorem mapBifunctorMap_comp_totalSingleIso_hom {K K' : CochainComplex A ℤ} {M M' : B}
    (f : K ⟶ K') (g : (HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj M ⟶
      (HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj M')
    (ψ : rowComplex F K M ⟶ rowComplex F K' M')
    (h : (((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map f).app
          ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj M) ≫
        ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K').map
          g) ≫ (mapBifunctorSingleIso F K' M' 0).hom =
      (mapBifunctorSingleIso F K M 0).hom ≫
        ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).mapHomologicalComplex
          (ComplexShape.up ℤ)).map ψ) :
    HomologicalComplex.mapBifunctorMap f g F (ComplexShape.up ℤ) ≫
        (totalSingleIso F K' M').hom =
      (totalSingleIso F K M).hom ≫ ψ := by
  let _hT : (singleRow (rowComplex F K M) 0).HasTotal (ComplexShape.up ℤ) :=
    HomologicalComplex₂.hasTotal_of_iso (mapBifunctorSingleIso F K M 0) _
  let _hT' : (singleRow (rowComplex F K' M') 0).HasTotal (ComplexShape.up ℤ) :=
    HomologicalComplex₂.hasTotal_of_iso (mapBifunctorSingleIso F K' M' 0) _
  have : IsIso (totalSingleRowUnit (rowComplex F K M) 0) := isIso_totalSingleRowUnit _ _
  have : IsIso (totalSingleRowUnit (rowComplex F K' M') 0) := isIso_totalSingleRowUnit _ _
  have hK : (totalSingleIso F K M).hom =
      HomologicalComplex₂.total.map (mapBifunctorSingleIso F K M 0).hom (ComplexShape.up ℤ) ≫
        inv (totalSingleRowUnit (rowComplex F K M) 0) ≫
          (CategoryTheory.shiftFunctorZero' (CochainComplex D ℤ) (-0 : ℤ) neg_zero).hom.app
            (rowComplex F K M) := rfl
  have hK' : (totalSingleIso F K' M').hom =
      HomologicalComplex₂.total.map (mapBifunctorSingleIso F K' M' 0).hom (ComplexShape.up ℤ) ≫
        inv (totalSingleRowUnit (rowComplex F K' M') 0) ≫
          (CategoryTheory.shiftFunctorZero' (CochainComplex D ℤ) (-0 : ℤ) neg_zero).hom.app
            (rowComplex F K' M') := rfl
  have h1 := total_map_comp_inv_totalSingleRowUnit ψ 0
  rw [show HomologicalComplex.mapBifunctorMap f g F (ComplexShape.up ℤ) =
      HomologicalComplex₂.total.map _ (ComplexShape.up ℤ) from rfl, hK, hK', ← Category.assoc,
    ← HomologicalComplex₂.total.map_comp, h, HomologicalComplex₂.total.map_comp, Category.assoc,
    reassoc_of% h1, NatTrans.naturality, Category.assoc, Category.assoc]
  exact rfl

/-- The isomorphism `Tot(F(K, M[0])) ≅ F(K, M)` is natural in `K`. -/
lemma totalSingleIso_hom_naturality {K K' : CochainComplex A ℤ} (f : K ⟶ K') (M : B) :
    HomologicalComplex.mapBifunctorMap f
          (𝟙 ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj M)) F
          (ComplexShape.up ℤ) ≫
        (totalSingleIso F K' M).hom =
      (totalSingleIso F K M).hom ≫ rowComplexMap F f M :=
  mapBifunctorMap_comp_totalSingleIso_hom F f _ _ (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact mapBifunctorSingleIso_naturality F f M 0)

end CochainComplex.KFlatBifunctor

end
