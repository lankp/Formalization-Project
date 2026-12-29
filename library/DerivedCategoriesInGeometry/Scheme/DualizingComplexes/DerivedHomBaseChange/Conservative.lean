/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomBaseChange/Conservative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Exact functors on derived categories reflect isomorphisms

Let `F : C₁ ⥤ C₂` be an exact additive functor between abelian categories. Cohomology commutes
with `F` on cochain complexes, and on derived categories there is a natural isomorphism
`F.mapDerivedCategory ⋙ Hⁿ ≅ Hⁿ ⋙ F`. Consequently `F.mapDerivedCategory` reflects isomorphisms
as soon as `F` does.

## Main results

* `CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso` — cohomology commutes
  with an exact functor on cochain complexes.
* `CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso` — the same on the derived
  category.
* `CategoryTheory.Functor.reflectsIsomorphisms_mapDerivedCategory` — an exact functor which
  reflects isomorphisms induces a conservative functor on derived categories.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory Limits

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Degree-`n` cohomology of cochain complexes commutes with an exact functor. -/
noncomputable def mapHomologicalComplexCompHomologyFunctorIso (n : ℤ) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor C₂ (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor C₁ (ComplexShape.up ℤ) n ⋙ F :=
  NatIso.ofComponents (fun K ↦ (K.sc n).mapHomologyIso F) (fun {_ _} f ↦
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C₁ (ComplexShape.up ℤ) n).map f) F)

/-- Degree-`n` cohomology on the derived category commutes with the functor induced by an exact
functor: the isomorphism induced by `mapHomologicalComplexCompHomologyFunctorIso` along the
localisation `DerivedCategory.Q`. -/
noncomputable def mapDerivedCategoryCompHomologyFunctorIso (n : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n ≅
      DerivedCategory.homologyFunctor C₁ n ⋙ F := by
  letI : Localization.Lifting (DerivedCategory.Q (C := C₁))
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor C₂ (ComplexShape.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n) :=
    ⟨associator _ _ _ ≪≫ isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C₂ n)⟩
  letI : Localization.Lifting (DerivedCategory.Q (C := C₁))
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (ComplexShape.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C₁ n ⋙ F) :=
    ⟨associator _ _ _ ≪≫ isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ n) _⟩
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) _ _ _ _
    (F.mapHomologicalComplexCompHomologyFunctorIso n)

/-- An exact functor which reflects isomorphisms induces a conservative functor on derived
categories: a morphism of `DerivedCategory C₁` is invertible as soon as its image is. -/
instance reflectsIsomorphisms_mapDerivedCategory [F.ReflectsIsomorphisms] :
    F.mapDerivedCategory.ReflectsIsomorphisms where
  reflects {X Y} φ h := by
    rw [DerivedCategory.isIso_iff]
    intro n
    have h₂ : IsIso ((F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n).map φ) :=
      have := h
      inferInstanceAs
        (IsIso ((DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategory.map φ)))
    have h₃ : IsIso (F.map ((DerivedCategory.homologyFunctor C₁ n).map φ)) := by
      rw [show F.map ((DerivedCategory.homologyFunctor C₁ n).map φ) =
          (DerivedCategory.homologyFunctor C₁ n ⋙ F).map φ from rfl,
        ← NatIso.naturality_1 (F.mapDerivedCategoryCompHomologyFunctorIso n) φ]
      infer_instance
    exact isIso_of_reflects_iso ((DerivedCategory.homologyFunctor C₁ n).map φ) F

end CategoryTheory.Functor

end
