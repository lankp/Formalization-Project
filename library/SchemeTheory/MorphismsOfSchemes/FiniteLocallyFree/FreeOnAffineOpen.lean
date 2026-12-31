/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/FreeOnAffineOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree

/-!
# Finite morphisms with free direct image of the structure sheaf

## Main results

* `DCAG.Modules.module_free_of_iso_free`: the global sections of a free module on an affine scheme
  form a free module.
* `DCAG.Morphisms.module_finite_and_free_of_pushforwardStructureSheaf_iso_free`: if the direct image
  of the structure sheaf under a finite morphism `Z ⟶ S` to an affine scheme is free, `Γ(Z, 𝒪_Z)` is
  a finite free `Γ(S, 𝒪_S)`-module.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Modules

/-- On an affine scheme `X`, the global sections of a module isomorphic to a free module form a free
`Γ(X, 𝒪_X)`-module. -/
theorem module_free_of_iso_free {X : Scheme.{u}} [IsAffine X] (F : X.Modules)
    [F.IsQuasicoherent] (I : Type u) (e : F ≅ SheafOfModules.free.{u} I) :
    Module.Free Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) := by
  have hXtop : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  refine (AlgebraicGeometry.exists_tilde_iso_free_iff Γ(X, ⊤) Γ(F, (⊤ : X.Opens))).mp ⟨I, ⟨?_⟩⟩
  exact tildeIsoRestrictFromSpec F hXtop ≪≫
    (Scheme.Modules.restrictFunctor hXtop.fromSpec).mapIso e ≪≫
      AlgebraicGeometry.Scheme.Modules.restrictFunctorObjFreeIso hXtop.fromSpec I

end DCAG.Modules

namespace DCAG.Morphisms

/-- If the direct image of the structure sheaf under a finite morphism `Z ⟶ S` to an affine scheme
is free, `Γ(Z, 𝒪_Z)` is a finite free `Γ(S, 𝒪_S)`-module. -/
theorem module_finite_and_free_of_pushforwardStructureSheaf_iso_free {S Z : Scheme.{u}}
    [IsAffine S] (p : Z ⟶ S) [IsFinite p] (I : Type u)
    (e : pushforwardStructureSheaf p ≅ SheafOfModules.free.{u} I) :
    letI := p.appTop.hom.toAlgebra
    Module.Finite Γ(S, ⊤) Γ(Z, ⊤) ∧ Module.Free Γ(S, ⊤) Γ(Z, ⊤) := by
  let := p.appTop.hom.toAlgebra
  exact ⟨module_finite_pushforwardStructureSheaf p ⟨⊤, isAffineOpen_top S⟩,
    DCAG.Modules.module_free_of_iso_free (pushforwardStructureSheaf p) I e⟩

end DCAG.Morphisms

end
