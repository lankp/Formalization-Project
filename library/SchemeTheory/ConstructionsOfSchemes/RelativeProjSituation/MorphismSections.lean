/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/MorphismSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.AffineOpenSectionsBaseChange.Basic

/-!
# Base change of the sections of a quasi-coherent module

Let `f : Y ⟶ X` be a morphism of schemes, `F` a quasi-coherent `𝒪_X`-module, and `U ⊆ X`, `V ⊆ Y`
affine opens with `V ≤ f⁻¹U`. Then `Γ(f^*F, V) = Γ(F, U) ⊗_{Γ(X, U)} Γ(Y, V)`, and likewise for
sheaves of algebras.

## Main results

* `isBaseChange_pullbackSection_of_isAffineOpen`: for affine opens `U ⊆ X` and `V ⊆ Y` with `V ≤
  f⁻¹U`, the pullback of sections exhibits `Γ(f^*F, V)` as the base change of `Γ(F, U)` along `Γ(X,
  U) ⟶ Γ(Y, V)`.
* `isPushout_pullbackSections_of_isAffineOpen`: let `U ⊆ X` and `V ⊆ Y` be affine opens with `V ≤
  f⁻¹U`, and let `A` and `B` be commutative rings isomorphic as modules to `Γ(F, U)` and `Γ(f^*F,
  V)` such that `A ⟶ B` is the pullback of sections. Then `B = A ⊗_{Γ(X, U)} Γ(Y, V)`.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent]
  {U : X.Opens} {V : Y.Opens}

/-- For affine opens `U ⊆ X` and `V ⊆ Y` with `V ≤ f⁻¹U`, the pullback of sections exhibits `Γ(f^*F,
V)` as the base change of `Γ(F, U)` along `Γ(X, U) ⟶ Γ(Y, V)`. -/
theorem isBaseChange_pullbackSection_of_isAffineOpen
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    [inst : Algebra Γ(X, U) Γ(Y, V)]
    (halg : ∀ r : Γ(X, U), algebraMap Γ(X, U) Γ(Y, V) r = (f.appLE U V hVU).hom r)
    [Module Γ(X, U) Γ((Scheme.Modules.pullback f).obj F, V)]
    [IsScalarTower Γ(X, U) Γ(Y, V) Γ((Scheme.Modules.pullback f).obj F, V)]
    (ρ : Γ(F, U) →ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback f).obj F, V))
    (hρ : ∀ a, ρ a = Scheme.Modules.pullbackSection f F U V hVU a) :
    IsBaseChange Γ(Y, V) ρ :=
  ModuleCat.isBaseChange_of_extendScalarsIso (f.appLE U V hVU).hom
    (Algebra.algebra_ext _ _ halg)
    (affinePullbackSectionsBaseChangeIso f F hU hV hVU) ρ
    (fun a ↦ (affinePullbackSectionsBaseChangeIso_one_tmul f F hU hV hVU a).trans (hρ a).symm)

/-- Let `U ⊆ X` and `V ⊆ Y` be affine opens with `V ≤ f⁻¹U`, and let `A` and `B` be commutative
rings isomorphic as modules to `Γ(F, U)` and `Γ(f^*F, V)` such that `A ⟶ B` is the pullback of
sections. Then `B = A ⊗_{Γ(X, U)} Γ(Y, V)`. -/
theorem isPushout_pullbackSections_of_isAffineOpen
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    [inst : Algebra Γ(X, U) Γ(Y, V)]
    (halg : ∀ r : Γ(X, U), algebraMap Γ(X, U) Γ(Y, V) r = (f.appLE U V hVU).hom r)
    [Module Γ(X, U) Γ((Scheme.Modules.pullback f).obj F, V)]
    [IsScalarTower Γ(X, U) Γ(Y, V) Γ((Scheme.Modules.pullback f).obj F, V)]
    (ρ : Γ(F, U) →ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback f).obj F, V))
    (hρ : ∀ a, ρ a = Scheme.Modules.pullbackSection f F U V hVU a)
    {A B : Type u} [CommRing A] [CommRing B]
    [Algebra Γ(X, U) A] [Algebra Γ(Y, V) B] [Algebra A B] [Algebra Γ(X, U) B]
    [IsScalarTower Γ(X, U) A B] [IsScalarTower Γ(X, U) Γ(Y, V) B]
    (eA : A ≃ₗ[Γ(X, U)] Γ(F, U)) (eB : B ≃ₗ[Γ(Y, V)] Γ((Scheme.Modules.pullback f).obj F, V))
    (he : ∀ a : A, eB (algebraMap A B a) = Scheme.Modules.pullbackSection f F U V hVU (eA a)) :
    Algebra.IsPushout Γ(X, U) Γ(Y, V) A B :=
  ⟨IsBaseChange.of_linearEquiv
    (isBaseChange_pullbackSection_of_isAffineOpen f F hU hV hVU halg ρ hρ) eA eB
    (IsScalarTower.toAlgHom Γ(X, U) A B).toLinearMap
    (fun a ↦ by rw [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', he a, hρ])⟩

end AlgebraicGeometry

end
