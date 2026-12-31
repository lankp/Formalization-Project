/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineHomRecovery.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.CohomologyOfSchemes.InternalHomCoherent.AffineSections

/-!
# Morphisms from the pullback of a quasi-coherent module on an affine scheme

Let `S` be an affine scheme, `M` a quasi-coherent `𝒪_S`-module, `g : T ⟶ S` a morphism of schemes
and `N` an `𝒪_T`-module.  The morphisms `g^* M ⟶ N` are the `Γ(S, 𝒪_S)`-linear maps `Γ(S, M) → Γ(S,
g_* N)`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineHomRecovery.homEquiv`: the bijection.

## References

* [Stacks Project, Tag 01I7](https://stacks.math.columbia.edu/tag/01I7)
* [Stacks Project, Tag 01IA](https://stacks.math.columbia.edu/tag/01IA)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineHomRecovery

open DCAG.RingedSpace (structureRingSheaf pullbackFunctor pushforwardFunctor pullbackAdjunction)

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsSMulCommClassΓ
  DCAG.Algebraization.sectionsModuleΓPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafVal

variable {S T : Scheme.{u}} (g : T ⟶ S)

/-- The direct image of an `𝒪_T`-module along `g`.  It is reducible, so that the instances of
modules on its sections are found. -/
abbrev pushforward (N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) : S.Modules :=
  (pushforwardFunctor g.toLRSHom.toShHom).obj N

variable (M : S.Modules) (N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))

/-- The map on global sections of the morphism `M ⟶ g_* N` which is adjoint to `g^* M ⟶ N`. -/
def sectionsMap (h : (pullbackFunctor g.toLRSHom.toShHom).obj M ⟶ N) :
    Γ(M, ⊤) →ₗ[Γ(S, ⊤)] Γ(pushforward g N, ⊤) :=
  ((((pullbackAdjunction g.toLRSHom.toShHom).homEquiv M N) h).val.app (op ⊤)).hom

/-- The morphisms `g^* M ⟶ N` are the linear maps `Γ(S, M) → Γ(S, g_* N)`, for `S` affine and `M`
quasi-coherent. -/
@[ega "I 2.2.5" "more general"]
def homEquiv [IsAffine S] [M.IsQuasicoherent] :
    ((pullbackFunctor g.toLRSHom.toShHom).obj M ⟶ N) ≃
      (Γ(M, ⊤) →ₗ[Γ(S, ⊤)] Γ(pushforward g N, ⊤)) :=
  ((pullbackAdjunction g.toLRSHom.toShHom).homEquiv M N).trans
    (Equiv.ofBijective _ (DCAG.Algebraization.sectionsTop_bijective M (pushforward g N)))

/-- The bijection `homEquiv` maps a morphism to `sectionsMap`. -/
@[simp]
theorem homEquiv_apply [IsAffine S] [M.IsQuasicoherent]
    (h : (pullbackFunctor g.toLRSHom.toShHom).obj M ⟶ N) :
    homEquiv g M N h = sectionsMap g M N h :=
  rfl

/-- Two morphisms `g^* M ⟶ N` which agree on global sections are equal. -/
theorem hom_ext [IsAffine S] [M.IsQuasicoherent]
    {h h' : (pullbackFunctor g.toLRSHom.toShHom).obj M ⟶ N}
    (hyp : ∀ x : Γ(M, ⊤), sectionsMap g M N h x = sectionsMap g M N h' x) :
    h = h' :=
  (homEquiv g M N).injective (LinearMap.ext hyp)

end DCAG.AlgebraicGeometry.AffineHomRecovery
