/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.MoreOnAlgebra.Truncation.DerivedKoszulObject

/-!
# Restriction of the class of a complex

An exact functor maps the class of a complex `K` to zero if it maps `K` to an acyclic complex. This
is applied to the restriction of the Koszul complex of `f₁, …, f_r` to
`D(f₁) ∪ … ∪ D(f_r) ⊆ Spec A`.

## Main results

* `DerivedCategory.isZero_Q_obj_of_acyclic`: the class of an acyclic complex is zero.
* `CategoryTheory.Functor.isZero_mapDerivedCategory_obj_Q_obj_of_acyclic`: the statement for an
  exact functor.
* `DCAG.Koszul.Truncation.isZero_derivedRestrict_koszulObject_of_acyclic`: the statement for the
  Koszul complex.

## References

* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ZeroObject

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The class of an acyclic complex in the derived category is zero. -/
theorem isZero_Q_obj_of_acyclic (K : CochainComplex C ℤ) (hK : K.Acyclic) :
    IsZero (DerivedCategory.Q.obj K) := by
  have hzero : ∀ i : ℤ, IsZero ((0 : CochainComplex C ℤ).homology i) := fun i ↦
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)
  have hq : QuasiIso (0 : K ⟶ (0 : CochainComplex C ℤ)) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (hK i).isZero_homology.isIso (hzero i) _
  exact ((DerivedCategory.Q (C := C)).map_isZero (isZero_zero (CochainComplex C ℤ))).of_iso
    (asIso (DerivedCategory.Q.map (0 : K ⟶ (0 : CochainComplex C ℤ))))

end DerivedCategory

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- If an exact functor `F` maps the complex `K` to an acyclic complex, then the induced functor
maps the class of `K` to zero. -/
theorem isZero_mapDerivedCategory_obj_Q_obj_of_acyclic (K : CochainComplex C₁ ℤ)
    (hK : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic) :
    IsZero (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) :=
  (DerivedCategory.isZero_Q_obj_of_acyclic _ hK).of_iso (F.mapDerivedCategoryFactors.app K)

end CategoryTheory.Functor

namespace DCAG.Duality.OpenImmersion

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- If the restriction of a complex along an open immersion is acyclic, then the restriction of its
class is zero. -/
theorem isZero_derivedRestrict_Q_obj_of_acyclic (K : CochainComplex Y.Modules ℤ)
    (hK : (((Scheme.Modules.restrictFunctor j).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).Acyclic) :
    IsZero ((derivedRestrict j).obj (DerivedCategory.Q.obj K)) :=
  (Scheme.Modules.restrictFunctor j).isZero_mapDerivedCategory_obj_Q_obj_of_acyclic K hK

end DCAG.Duality.OpenImmersion

namespace DCAG.Koszul.Truncation

open DCAG.Duality.OpenImmersion

variable {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
  [HasDerivedCategory.{w} (Spec (CommRingCat.of A)).Modules]
  [HasDerivedCategory.{w} (openComplement f).toScheme.Modules]

/-- If the restriction to `D(f₁) ∪ … ∪ D(f_r)` of the complex associated with the Koszul complex of
`f₁, …, f_r` is acyclic, then the restriction of its class is zero. -/
theorem isZero_derivedRestrict_koszulObject_of_acyclic
    (hf : (((Scheme.Modules.restrictFunctor (openComplement f).ι).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat))).Acyclic) :
    IsZero ((derivedRestrict (openComplement f).ι).obj (koszulObject f)) :=
  isZero_derivedRestrict_Q_obj_of_acyclic (openComplement f).ι _ hf

end DCAG.Koszul.Truncation

end
