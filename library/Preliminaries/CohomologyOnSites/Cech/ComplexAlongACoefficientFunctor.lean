/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/ComplexAlongACoefficientFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.CohomologyOnSites.Cech.ComplexOnTheSlice

/-!
# The Čech complex and functors of coefficients

Let `Φ : A ⥤ A'` be an additive functor that preserves products. For a presheaf `G` with values in
`A`, the functor `Φ` takes the Čech complex of `G` to that of `G ⋙ Φ`. If `Φ` is exact, then it
takes the Čech cohomology of `G` to that of `G ⋙ Φ`.

## Main definitions

* `DCAG.CechSite.sliceCechComplexCompCoefficientsIso`: the isomorphism of Čech complexes.
* `DCAG.CechSite.sliceCechCohomologyCompCoefficientsIso`: the isomorphism of Čech cohomology.

## Main results

* `DCAG.CechSite.isZero_cechCohomology_of_isZero_sliceModule`: the Čech cohomology of a presheaf of
  modules on the slice vanishes only if that of the underlying presheaf of abelian groups does.

## References

* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe w v v' v'' u u' u''

namespace DCAG.CechSite

variable {C : Type u} [Category.{v} C] {X : C} (E : PreZeroHypercover.{w} X)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]
  {A : Type u'} [Category.{v'} A] [HasProducts.{w} A]
  {A' : Type u''} [Category.{v''} A'] [HasProducts.{w} A']

/-- The differential of the complex of a cosimplicial object is the alternating sum of the coface
maps. -/
theorem alternatingCofaceMapComplex_obj_d {A : Type*} [Category* A] [Preadditive A]
    (T : CosimplicialObject A) (n : ℕ) :
    ((alternatingCofaceMapComplex A).obj T).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • T.δ i := by
  simp [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj]

/-- An additive functor takes the complex of a cosimplicial object to the complex of its image. -/
def mapAlternatingCofaceMapComplexIso {A : Type*} [Category* A] [Preadditive A] {A' : Type*}
    [Category* A'] [Preadditive A'] (Φ : A ⥤ A') [Φ.Additive] (T : CosimplicialObject A) :
    (Φ.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((alternatingCofaceMapComplex A).obj T) ≅
      (alternatingCofaceMapComplex A').obj (T ⋙ Φ) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    have hd := congrArg (fun f ↦ Φ.map f) (alternatingCofaceMapComplex_obj_d T i)
    refine (alternatingCofaceMapComplex_obj_d (T ⋙ Φ) i).trans (Eq.trans ?_ hd.symm)
    refine Eq.trans ?_ (Φ.map_sum _ _).symm
    exact Finset.sum_congr rfl fun _ _ ↦ Φ.map_zsmul.symm

section Preadditive

variable [Preadditive A] [Preadditive A'] (Φ : A ⥤ A') [Φ.Additive]
  [∀ J : Type w, PreservesLimitsOfShape (Discrete J) Φ]

/-- An additive functor that preserves products takes the Čech complex of `G` to that of
`G ⋙ Φ`. -/
def sliceCechComplexCompCoefficientsIso (G : (Over X)ᵒᵖ ⥤ A) :
    (Φ.mapHomologicalComplex (ComplexShape.up ℕ)).obj (sliceCechComplex E G) ≅
      sliceCechComplex E (G ⋙ Φ) :=
  mapAlternatingCofaceMapComplexIso Φ (sliceCechCosimplicialObject E G) ≪≫
    (alternatingCofaceMapComplex A').mapIso
      (Functor.isoWhiskerLeft (cechSimplicialObject E).rightOp
        (NatIso.ofComponents
          (fun Y ↦ PreservesProduct.iso Φ fun i ↦ G.obj (op (Y.unop.obj i)))
          fun _ ↦ Pi.hom_ext _ _ fun _ ↦ by
            dsimp only [Functor.comp_map, Functor.comp_obj, FormalCoproduct.evalOp]
            simp only [PreservesProduct.iso_hom, Category.assoc, piComparison_comp_π,
              Pi.lift_comp_π, piComparison_comp_π_assoc, ← Φ.map_comp] :
        (FormalCoproduct.evalOp.{w} (Over X) A).obj G ⋙ Φ ≅
          (FormalCoproduct.evalOp.{w} (Over X) A').obj (G ⋙ Φ)))

end Preadditive

section Abelian

variable [Abelian A] [Abelian A'] (Φ : A ⥤ A') [Φ.Additive]
  [∀ J : Type w, PreservesLimitsOfShape (Discrete J) Φ] [Φ.PreservesHomology]

/-- An exact functor that preserves products takes the Čech cohomology of `G` to that of
`G ⋙ Φ`. -/
def sliceCechCohomologyCompCoefficientsIso (G : (Over X)ᵒᵖ ⥤ A) (p : ℕ) :
    sliceCechCohomology E (G ⋙ Φ) p ≅ Φ.obj (sliceCechCohomology E G p) :=
  (HomologicalComplex.homologyFunctor A' (ComplexShape.up ℕ) p).mapIso
      (sliceCechComplexCompCoefficientsIso E Φ G).symm ≪≫
    ShortComplex.mapHomologyIso ((sliceCechComplex E G).sc p) Φ

/-- If the Čech cohomology of the presheaf `G` on the slice vanishes in degree `p`, then so does
that of `G ⋙ Φ`. -/
theorem isZero_sliceCechCohomology_comp_coefficients (G : (Over X)ᵒᵖ ⥤ A) (p : ℕ)
    (h : IsZero (sliceCechCohomology E G p)) : IsZero (sliceCechCohomology E (G ⋙ Φ) p) :=
  (Φ.map_isZero h).of_iso (sliceCechCohomologyCompCoefficientsIso E Φ G p)

/-- If the Čech cohomology of the presheaf `I` vanishes in degree `p`, then so does that of
`I ⋙ Φ`. -/
theorem isZero_cechCohomology_comp_coefficients (I : Cᵒᵖ ⥤ A) (p : ℕ)
    (h : IsZero (cechCohomology E I p)) : IsZero (cechCohomology E (I ⋙ Φ) p) :=
  isZero_sliceCechCohomology_comp_coefficients E Φ ((Over.forget X).op ⋙ I) p h

end Abelian

/-- Let `G` be a presheaf of modules on the slice whose underlying presheaf of abelian groups is
isomorphic to the restriction of `F`. If the Čech cohomology of `G` vanishes in degree `p`, then so
does that of `F`. -/
theorem isZero_cechCohomology_of_isZero_sliceModule (R : Type u'') [Ring R]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (G : (Over X)ᵒᵖ ⥤ ModuleCat.{w} R)
    (e : (Over.forget X).op ⋙ F ≅ G ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) (p : ℕ)
    (h : IsZero (sliceCechCohomology E G p)) : IsZero (cechCohomology E F p) :=
  isZero_cechCohomology_of_isZero_slice E e p
    (isZero_sliceCechCohomology_comp_coefficients E (forget₂ _ _) G p h)

end DCAG.CechSite
