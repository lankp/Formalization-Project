/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackInvertibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsViaAKInjectiveModel
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality

/-!
# The tensor-hom bijection of the derived category is natural in the source

Let `(Z, O_Z)` be a ringed space. The bijection of morphisms `A ⟶ RSheafHom(B, C)` and `A ⊗^L B ⟶ C`
in `D(O_Z)` is natural in `A`.

## Main definitions

* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.TensorHomEquivNaturalLeft`: the condition on
  a tensor-hom bijection.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.tensorHomEquivNaturalLeft_ringedSpace`: the statement
  for ringed spaces.

## References

* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

namespace Transpose

section OneCategory

variable {D : Type*} [Category D] (H : Dᵒᵖ ⥤ D ⥤ D) (T : D × D ⥤ D)
  (e : ∀ A B C : D, (A ⟶ (H.obj (op B)).obj C) ≃ (T.obj (A, B) ⟶ C))

/-- The condition that a bijection `Hom(A, H(B, C)) ≃ Hom(T(A, B), C)` is natural in `A`. -/
def TensorHomEquivNaturalLeft : Prop :=
  ∀ (A A' B C : D) (φ : A ⟶ A') (ψ : A' ⟶ (H.obj (op B)).obj C),
    e A B C (φ ≫ ψ) = T.map (φ ×ₘ 𝟙 B) ≫ e A' B C ψ

end OneCategory

end Transpose

/-! ### Naturality of the bijection on a ringed space -/

section SourceNaturality

variable (Z : RingedSpace.{u, u})

/-- Let `φ : A ⟶ A'` be a morphism of `D(O_Z)`. Under the bijection of morphisms
`A' ⟶ RSheafHom(B, C)` and `A' ⊗^L B ⟶ C`, the composition with `φ` corresponds to the composition
with `φ ⊗ 1`. -/
theorem derivedCurryHomEquiv_naturality_source_uncurried
    (A A' B C : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
    (φ : A ⟶ A')
    (ψ : A' ⟶ ((RingedSite.derivedSheafHomBifunctor
      (DCAG.SheafOfModules.ringedSite Z.sheaf)).obj (op B)).obj C) :
    (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv (φ ≫ ψ) =
      (internalHomTensorUncurried Z).map (φ ×ₘ 𝟙 B) ≫
        (RingedSite.derivedCurryHomEquiv
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A' B C).toEquiv ψ :=
  (congrFun (AddEquiv.coe_toEquiv (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C)) (φ ≫ ψ)).trans
    ((RingedSite.derivedCurryHomEquiv_naturality_source
          (DCAG.SheafOfModules.ringedSite Z.sheaf) φ ψ).trans
      ((congrArg (· ≫ RingedSite.derivedCurryHomEquiv
              (DCAG.SheafOfModules.ringedSite Z.sheaf) A' B C ψ)
          (CategoryTheory.uncurry_map_mkHom_id (internalHomTensorProduct Z).tensor φ B).symm).trans
        (congrArg ((internalHomTensorUncurried Z).map (φ ×ₘ 𝟙 B) ≫ ·)
          (congrFun (AddEquiv.coe_toEquiv (RingedSite.derivedCurryHomEquiv
            (DCAG.SheafOfModules.ringedSite Z.sheaf) A' B C)) ψ).symm)))

/-- On a ringed space, the bijection of morphisms `A ⟶ RSheafHom(B, C)` and `A ⊗^L B ⟶ C` is natural
in `A`. -/
@[sga "4½ Etat_0 6.2" "partial"]
theorem tensorHomEquivNaturalLeft_ringedSpace :
    Transpose.TensorHomEquivNaturalLeft
      (D := DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
      (RingedSite.derivedSheafHomBifunctor (DCAG.SheafOfModules.ringedSite Z.sheaf))
      (internalHomTensorUncurried Z)
      (fun A B C ↦ (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv) := by
  intro A A' B C φ ψ
  refine Eq.trans ?_ (derivedCurryHomEquiv_naturality_source_uncurried Z A A' B C φ ψ)
  congr 1

end SourceNaturality

end DCAG.Cohomology.DerivedInternalHomPullback

end
