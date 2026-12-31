/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessLinear
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeCoherentDerivedHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomLinearSource
public import Preliminaries.DerivedCategories.DerivedHomologyLinear

/-!
# Functions which act as zero on a complex

A global function $c$ on a scheme $X$ acts on every object of $D(\mathcal{O}_X)$.  Since the
multiplication by $c$ on $\mathbf{R}\mathcal{H}om(E, K)$ is induced by that on $E$, a function
which acts as zero on $E$ acts as zero on $\mathbf{R}\mathcal{H}om(E, K)$.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsAnnihilatedByFunction`: the function $c$ acts as zero on a
  complex.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsAnnihilatedByFunction.derivedSheafHom`: the statement above.
* `AlgebraicGeometry.Scheme.Modules.IsAnnihilatedByFunction.smul_homology_eq_zero`: such a function
  annihilates the sections of the cohomology sheaves.
* `AlgebraicGeometry.Scheme.Modules.isAnnihilatedByFunction_Q_obj`: a function which annihilates
  the terms of a complex acts as zero on it in the derived category.

## References

* [Stacks, Tag 0A97]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The multiplication by a global function, as an endomorphism of the identity functor of the
category of modules. -/
def functionToEnd (c : Γ(X, ⊤)) : CatCenter X.Modules :=
  DCAG.SheafOfModules.terminalSectionToEnd X.ringCatSheaf (⊤ : X.Opens) isTerminalTop c

/-- The multiplication by a function on the sections of a module. -/
theorem functionToEnd_app_apply (c : Γ(X, ⊤)) (M : X.Modules) (V : X.Opens) (m : Γ(M, V)) :
    (((functionToEnd c).asHom.app M).app V) m =
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c • m := rfl

/-- The modules on a scheme form a linear category over its centre. -/
@[instance_reducible]
def linearCatCenter : Linear (CatCenter X.Modules) X.Modules :=
  Linear.ofRingMorphism (RingHom.id _)

attribute [local instance] linearCatCenter

/-- The global function $c$ acts as zero on the object $E$ of $D(\mathcal{O}_X)$. -/
def IsAnnihilatedByFunction (c : Γ(X, ⊤)) (E : DerivedCategory X.Modules) : Prop :=
  functionToEnd c • 𝟙 E = 0

variable {c : Γ(X, ⊤)} {E F : DerivedCategory X.Modules}

/-- The condition is invariant under isomorphisms. -/
theorem IsAnnihilatedByFunction.of_iso (h : IsAnnihilatedByFunction c E) (e : E ≅ F) :
    IsAnnihilatedByFunction c F := by
  have h' : functionToEnd c • 𝟙 F = e.inv ≫ (functionToEnd c • 𝟙 E) ≫ e.hom := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]
  exact h'.trans (by rw [show functionToEnd c • 𝟙 E = 0 from h, zero_comp, comp_zero])

/-- **A function which acts as zero on $E$ acts as zero on $\mathbf{R}\mathcal{H}om(E, K)$**
([Stacks, Tag 0A97]). -/
theorem IsAnnihilatedByFunction.derivedSheafHom (h : IsAnnihilatedByFunction c E)
    (K : DerivedCategory X.Modules) :
    IsAnnihilatedByFunction c
      (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj K) := by
  refine (RingedSite.derivedSheafHom_map_globalSectionToEnd_source
    (DCAG.SheafOfModules.ringedSite X.sheaf)
      (DCAG.SheafOfModules.terminalSection X.ringCatSheaf (⊤ : X.Opens) isTerminalTop c)
      E K).symm.trans ?_
  have := RingedSite.additive_derivedSheafHom_flip_obj
    (DCAG.SheafOfModules.ringedSite X.sheaf) K
  exact (congrArg (fun t : E ⟶ E ↦
    ((DCAG.SheafOfModules.derivedSheafHom X.sheaf).map t.op).app K) h).trans
      (((RingedSite.derivedSheafHomBifunctor
        (DCAG.SheafOfModules.ringedSite X.sheaf)).flip.obj K).map_zero _ _)

/-- A function which acts as zero on a complex annihilates the sections of its cohomology
sheaves. -/
theorem IsAnnihilatedByFunction.smul_homology_eq_zero (h : IsAnnihilatedByFunction c E) (n : ℤ)
    (V : X.Opens) (m : Γ((DerivedCategory.homologyFunctor X.Modules n).obj E, V)) :
    X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c • m = 0 := by
  have h₁ : functionToEnd c • 𝟙 ((DerivedCategory.homologyFunctor X.Modules n).obj E) = 0 := by
    refine ((congrArg _ (CategoryTheory.Functor.map_id _ E)).symm.trans
      (Functor.map_smul (DerivedCategory.homologyFunctor X.Modules n) (functionToEnd c)
        (𝟙 E)).symm).trans ?_
    rw [show functionToEnd c • 𝟙 E = 0 from h, Functor.map_zero]
  exact ConcreteCategory.congr_hom (congrArg (fun t ↦ Scheme.Modules.Hom.app t V) h₁) m

/-- A function which annihilates the terms of a complex acts as zero on the complex in the derived
category. -/
theorem isAnnihilatedByFunction_Q_obj (C : CochainComplex X.Modules ℤ)
    (h : ∀ (n : ℤ) (V : X.Opens) (m : Γ(C.X n, V)),
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c • m = 0) :
    IsAnnihilatedByFunction c (DerivedCategory.Q.obj C) := by
  have h₁ : functionToEnd c • 𝟙 C = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ Scheme.Modules.hom_ext _ _ fun V ↦ ?_
    ext m
    exact h n V m
  refine ((congrArg _ (DerivedCategory.Q.map_id C)).symm.trans
    (Functor.map_smul DerivedCategory.Q (functionToEnd c) (𝟙 C)).symm).trans ?_
  rw [h₁, Functor.map_zero]

end AlgebraicGeometry.Scheme.Modules
