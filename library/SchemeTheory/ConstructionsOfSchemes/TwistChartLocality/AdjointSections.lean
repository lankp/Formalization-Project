/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/AdjointSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentAffine

/-!
# The global sections of a transpose over an affine base

Let `φ : R ⟶ T` be a morphism of commutative rings, `F` a module on `Spec R` and `G` a module on
`Spec T`. The transpose `(Spec.map φ)^* F ⟶ G` of a morphism `g : F ⟶ (Spec.map φ)_* G` is on global
sections the `T`-linear extension of `Γ(g)`.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.moduleSpecΓ_transpose_specSectionsMap`: On global
  sections, the canonical map to the inverse image followed by the transpose is `Γ(g)`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.moduleSpecΓ_transpose_tmul`: On global sections, the
  transpose sends `1 ⊗ₜ m` to `Γ(g) m`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.moduleSpecΓ_transpose_eq`: A `T`-linear map out of `T
  ⊗_R Γ(F, ⊤)` that agrees with `Γ(g)` on the tensors `1 ⊗ₜ m` is the transpose on global sections.
* `DCAG.AlgebraicGeometry.TwistChartLocality.isIso_transpose_of_isIso_extension`: Let both modules
  be quasi-coherent. If an isomorphism `T ⊗_R Γ(F, ⊤) ⟶ Γ(G, ⊤)` of `T`-modules agrees with `Γ(g)`
  on the tensors `1 ⊗ₜ m`, then the transpose of `g` is an isomorphism.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct ChangeOfRings
open Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.TwistChartLocality

open DCAG.AlgebraicGeometry.SectionsColimit DCAG.Sites

variable {R T : CommRingCat.{u}} (φ : R ⟶ T) (F : (Spec R).Modules) (G : (Spec T).Modules)
  (g : F ⟶ (pushforward (Spec.map φ)).obj G)

/-- The inverse adjoint transpose of `g : F ⟶ (Spec.map φ)_* G`, a morphism
`(Spec.map φ)^* F ⟶ G`. -/
def transpose : (pullback (Spec.map φ)).obj F ⟶ G :=
  ((pullbackPushforwardAdjunction (Spec.map φ)).homEquiv F G).symm g

/-- The defining property of the transpose: it is the unique morphism whose direct image,
preceded by the unit of the adjunction, is `g`. -/
theorem unit_comp_pushforward_transpose :
    (pullbackPushforwardAdjunction (Spec.map φ)).unit.app F ≫
      (pushforward (Spec.map φ)).map (transpose φ F G g) = g := by
  have h := ((pullbackPushforwardAdjunction (Spec.map φ)).homEquiv F G).apply_symm_apply g
  rwa [Adjunction.homEquiv_unit] at h

/-- On global sections, the canonical map to the inverse image followed by the transpose is `Γ(g)`.
-/
theorem moduleSpecΓ_transpose_specSectionsMap (m : ToType (moduleSpecΓFunctor.obj F)) :
    moduleSpecΓFunctor.map (transpose φ F G g) (specSectionsMap φ F m) =
      moduleSpecΓFunctor.map g m := by
  have h := congrArg moduleSpecΓFunctor.map (unit_comp_pushforward_transpose φ F G g)
  rw [Functor.map_comp] at h
  have h2 := ConcreteCategory.congr_hom h m
  simp only [ConcreteCategory.comp_apply] at h2
  rw [moduleSpecΓFunctor_map_pushforward_apply] at h2
  exact h2

/-- On global sections, the transpose sends `1 ⊗ₜ m` to `Γ(g) m`. -/
theorem moduleSpecΓ_transpose_tmul [F.IsQuasicoherent]
    (m : ToType (moduleSpecΓFunctor.obj F)) :
    moduleSpecΓFunctor.map (transpose φ F G g)
        ((sectionsPullbackIso φ F).inv ((1 : T) ⊗ₜ[(R : Type u), φ.hom] m)) =
      moduleSpecΓFunctor.map g m := by
  have h : (sectionsPullbackIso φ F).inv ((1 : T) ⊗ₜ[(R : Type u), φ.hom] m) =
      specSectionsMap φ F m := by
    have h1 := sectionsPullbackIso_specSectionsMap φ F m
    refine Eq.trans (congrArg (ConcreteCategory.hom (sectionsPullbackIso φ F).inv) h1.symm) ?_
    exact ConcreteCategory.congr_hom (sectionsPullbackIso φ F).hom_inv_id _
  rw [h]
  exact moduleSpecΓ_transpose_specSectionsMap φ F G g m

/-- A `T`-linear map out of `T ⊗_R Γ(F, ⊤)` that agrees with `Γ(g)` on the tensors `1 ⊗ₜ m` is the
transpose on global sections. -/
theorem moduleSpecΓ_transpose_eq [F.IsQuasicoherent]
    (e : (ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj F) ⟶
      moduleSpecΓFunctor.obj G)
    (he : ∀ m : ToType (moduleSpecΓFunctor.obj F),
      e ((1 : T) ⊗ₜ[(R : Type u), φ.hom] m) = moduleSpecΓFunctor.map g m) :
    moduleSpecΓFunctor.map (transpose φ F G g) = (sectionsPullbackIso φ F).hom ≫ e := by
  have key : (sectionsPullbackIso φ F).inv ≫ moduleSpecΓFunctor.map (transpose φ F G g) = e := by
    refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
    refine Eq.trans (ConcreteCategory.comp_apply _ _ _) ?_
    exact Eq.trans (moduleSpecΓ_transpose_tmul φ F G g m) (he m).symm
  rw [← key, Iso.hom_inv_id_assoc]

/-- Let both modules be quasi-coherent. If an isomorphism `T ⊗_R Γ(F, ⊤) ⟶ Γ(G, ⊤)` of `T`-modules
agrees with `Γ(g)` on the tensors `1 ⊗ₜ m`, then the transpose of `g` is an isomorphism. -/
theorem isIso_transpose_of_isIso_extension [F.IsQuasicoherent] [G.IsQuasicoherent]
    (e : (ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj F) ⟶
      moduleSpecΓFunctor.obj G)
    (he : ∀ m : ToType (moduleSpecΓFunctor.obj F),
      e ((1 : T) ⊗ₜ[(R : Type u), φ.hom] m) = moduleSpecΓFunctor.map g m)
    [IsIso e] : IsIso (transpose φ F G g) := by
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_moduleSpecΓ _ ?_
  rw [moduleSpecΓ_transpose_eq φ F G g e he]
  infer_instance

end DCAG.AlgebraicGeometry.TwistChartLocality
