/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorSingleBothFactors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor

/-!
# A bifunctor against two factors concentrated in degree zero

Let `F` be an additive bifunctor and `M`, `N` objects.  The total complex of `F(M[0], N[0])` is
`F(M, N)[0]`.

## Main definitions

* `CochainComplex.KFlatBifunctor.mapBifunctorSingleBothIso`: `Tot(F(M[0], N[0])) ≅ F(M, N)[0]`.

## Main results

* `CochainComplex.KFlatBifunctor.rowComplex_eq_mapHomologicalComplex`: the termwise complex
  `p ↦ F(G^p, N)` is `F(-, N)` applied degreewise to `G`.

## References

* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive]

omit [Abelian B] in
/-- The complex `p ↦ F(G^p, N)` is `F(-, N)` applied termwise to `G`. -/
theorem rowComplex_eq_mapHomologicalComplex (G : CochainComplex A ℤ) (N : B)
    [(F.flip.obj N).Additive] :
    rowComplex F G N = ((F.flip.obj N).mapHomologicalComplex (ComplexShape.up ℤ)).obj G :=
  rfl

variable [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- Two factors concentrated in degree zero make the total complex their image in degree
zero: `Tot(F(M[0], N[0])) ≅ F(M, N)[0]`. -/
def mapBifunctorSingleBothIso (M : A) (N : B) [(F.flip.obj N).Additive] :
    HomologicalComplex.mapBifunctor ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M)
        ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj N) F (ComplexShape.up ℤ) ≅
      (HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj ((F.obj M).obj N) :=
  totalSingleIso F ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M) N ≪≫
    eqToIso (rowComplex_eq_mapHomologicalComplex F _ N) ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (F.flip.obj N)
      (ComplexShape.up ℤ) 0).app M

end CochainComplex.KFlatBifunctor
