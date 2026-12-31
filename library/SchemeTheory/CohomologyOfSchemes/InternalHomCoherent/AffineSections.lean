/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHomCoherent/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomVariance
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.Adjunction
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule
public import SchemeTheory.Schemes.InternalHomTilde.Basic

/-!
# Homomorphisms from a quasi-coherent module on an affine scheme

On an affine scheme `Y` the homomorphisms from a quasi-coherent module `A` to a module `B` are the
linear maps `Γ(Y, A) ⟶ Γ(Y, B)`.

## Main results

* `specΓ_map_bijective`: the statement on the spectrum of a ring.
* `sectionsTop_bijective`: the statement on an affine scheme.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01I7
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  Scheme.Modules.mono_submodule_ι sectionsModuleΓPresheaf sectionsModuleΓSheafPresheaf
    sectionsModuleΓSheafVal

/-! ### Global sections of a module on an affine scheme -/

/-- On `Spec R` the homomorphisms from a quasi-coherent module `F` to a module `G` are the
homomorphisms of global sections. -/
theorem specΓ_map_bijective {R : CommRingCat.{u}} (F G : (Spec R).Modules)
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
  have h : Function.Bijective (fun f : F ⟶ G ↦ e f) := e.bijective
  simpa only [he] using h

/-- On an affine scheme the homomorphisms from a quasi-coherent module `A` to a module `B` are the
linear maps of global sections. -/
theorem sectionsTop_bijective {Y : Scheme.{u}} [IsAffine Y] (A B : Y.Modules)
    [A.IsQuasicoherent] :
    Function.Bijective (fun h : A ⟶ B ↦
      show Γ(A, ⊤) →ₗ[Γ(Y, ⊤)] Γ(B, ⊤) from (h.val.app (op ⊤)).hom) := by
  have hpb : (Scheme.Modules.pullback (isAffineOpen_top Y).fromSpec).IsEquivalence := by
    rw [IsAffineOpen.fromSpec_top]
    exact AlgebraicGeometry.isEquivalence_modulesPullback_of_iso Y.isoSpec.symm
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
    rw [affineSectionsEquiv_naturality]
    exact congrArg _ (LinearEquiv.apply_symm_apply ..)
  have hb : Function.Bijective (fun h : A ⟶ B ↦ e h) := e.bijective
  simpa only [he] using hb

end DCAG.Algebraization
