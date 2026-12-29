/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHomCoherent/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomVariance
public import Preliminaries.SheavesOfModules.ProperMapping.CoherenceClosure
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.Adjunction
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison

/-!
# Sections of the internal hom over an affine open

Let `X` be a scheme, `G` a quasi-coherent `𝒪_X`-module, `M` an `𝒪_X`-module and `U ⊆ X` an
affine open. A section of `SheafHom(G, M)` over `U` is a morphism `G|_U ⟶ M|_U` on the slice
site over `U`, and `DCAG.Algebraization.internalHomEvaluation` reads off its component at the
terminal object of that site, a `Γ(X, U)`-linear map `Γ(G, U) → Γ(M, U)`. This file proves that
this comparison is bijective.

## Main results

* `DCAG.Algebraization.specΓ_map_bijective` — on the spectrum of a ring, taking global
  sections is bijective on morphisms out of a quasi-coherent module, with no hypothesis on the
  target.
* `DCAG.Algebraization.sectionsTop_bijective` — the same statement on an arbitrary affine
  scheme: a morphism of modules out of a quasi-coherent module is the same datum as a linear map
  on global sections.

## Implementation notes

Global sections over `⊤` of a module on the open subscheme `U` are the sections over
`U.ι ''ᵁ ⊤`, which is `U` only up to `Scheme.Opens.ι_image_top`, so the comparisons here pass
through restriction along that equality.

`DCAG.Coherent.affineQuasicoherentSectionsFullyFaithful` gives the hom-set bijection in one
step but requires both modules to be quasi-coherent, whereas `specΓ_map_bijective` asks nothing
of the target.

## References

* [Stacks Project, Tag 0882](https://stacks.math.columbia.edu/tag/0882)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  monoSubmoduleι sectionsModuleΓPresheaf sectionsModuleΓSheafPresheaf sectionsModuleΓSheafVal

/-! ### Global sections of a module on an affine scheme -/

/-- **Global sections are bijective on morphisms out of a quasi-coherent module on a spectrum.**
The target `G` is an arbitrary module. -/
public theorem specΓ_map_bijective {R : CommRingCat.{u}} (F G : (Spec R).Modules)
    [F.IsQuasicoherent] :
    Function.Bijective (moduleSpecΓFunctor.map :
      (F ⟶ G) → (moduleSpecΓFunctor.obj F ⟶ moduleSpecΓFunctor.obj G)) := by
  have : IsIso ((tilde.adjunction (R := R)).counit.app F) :=
    (inferInstance : IsIso F.fromTildeΓ)
  let adj := tilde.adjunction (R := R)
  let c := asIso (adj.counit.app F)
  let e : (F ⟶ G) ≃ (moduleSpecΓFunctor.obj F ⟶ moduleSpecΓFunctor.obj G) :=
    (c.symm.homCongr (Iso.refl G)).trans (adj.homEquiv _ G)
  have he : ∀ f : F ⟶ G, e f = moduleSpecΓFunctor.map f := by
    intro f
    change adj.homEquiv _ G (adj.counit.app F ≫ f ≫ 𝟙 G) = _
    rw [Category.comp_id, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
      Adjunction.right_triangle_components, Category.id_comp]
  have h : Function.Bijective (fun f : F ⟶ G => e f) := e.bijective
  simpa only [he] using h

/-- **On an affine scheme a morphism out of a quasi-coherent module is a linear map of global
sections.** The target `B` is an arbitrary module. -/
public theorem sectionsTop_bijective {Y : Scheme.{u}} [IsAffine Y] (A B : Y.Modules)
    [A.IsQuasicoherent] :
    Function.Bijective (fun h : A ⟶ B =>
      show Γ(A, ⊤) →ₗ[Γ(Y, ⊤)] Γ(B, ⊤) from (h.val.app (op ⊤)).hom) := by
  have hpb : (Scheme.Modules.pullback (isAffineOpen_top Y).fromSpec).IsEquivalence := by
    rw [IsAffineOpen.fromSpec_top]
    exact DCAG.Coherent.pullback_isEquivalence_of_iso Y.isoSpec.symm
  have hr : (Scheme.Modules.restrictFunctor (isAffineOpen_top Y).fromSpec).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful
      (Scheme.Modules.pullback (isAffineOpen_top Y).fromSpec)).ofIso
      (Scheme.Modules.restrictFunctorIsoPullback (isAffineOpen_top Y).fromSpec).symm
  have : (A.restrict (isAffineOpen_top Y).fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor (isAffineOpen_top Y).fromSpec A
  let eA := affineSectionsEquiv A ⊤ (isAffineOpen_top Y)
  let eB := affineSectionsEquiv B ⊤ (isAffineOpen_top Y)
  let e : (A ⟶ B) ≃ (Γ(A, ⊤) →ₗ[Γ(Y, ⊤)] Γ(B, ⊤)) :=
    (hr.homEquiv (X := A) (Y := B)).trans
      ((Equiv.ofBijective _ (specΓ_map_bijective
        (A.restrict (isAffineOpen_top Y).fromSpec)
        (B.restrict (isAffineOpen_top Y).fromSpec))).trans
        (ModuleCat.homEquiv.trans (LinearEquiv.arrowCongr eA eB).toEquiv))
  have he : ∀ h : A ⟶ B,
      e h = show Γ(A, ⊤) →ₗ[Γ(Y, ⊤)] Γ(B, ⊤) from (h.val.app (op ⊤)).hom := by
    intro h
    apply LinearMap.ext
    intro x
    change eB (((Scheme.Modules.restrictFunctor (isAffineOpen_top Y).fromSpec).map h).app ⊤
      (eA.symm x)) = _
    rw [affineSectionsEquiv_naturality, LinearEquiv.apply_symm_apply]
    rfl
  have hb : Function.Bijective (fun h : A ⟶ B => e h) := e.bijective
  simpa only [he] using hb

end DCAG.Algebraization

end
