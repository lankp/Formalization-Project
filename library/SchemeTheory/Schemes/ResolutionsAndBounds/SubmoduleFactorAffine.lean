/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubmoduleFactorAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru
public import SchemeTheory.PropertiesOfSchemes.Coherent.HomColimit.Injectivity

/-!
# Factoring a morphism through a submodule

A morphism `f : P ⟶ M` of modules on a scheme factors through a submodule sheaf `Q` of `M` if its
values lie in `Q` locally, or over the affine opens.

## Main definitions

* `AlgebraicGeometry.factorThruOfLocalMem`: the factorization if the values lie in `Q` near each
  point.
* `AlgebraicGeometry.factorThruOfForallAffineOpens`: the factorization if the values over the affine
  opens lie in `Q`.

## Main results

* `AlgebraicGeometry.val_factorThruOfForallAffineOpens_app`: the factorization has the values of
  `f`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealPowerColimit

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The factorization of `f : P ⟶ M` through a submodule sheaf `Q` of `M`, if every value of `f`
lies in `Q` on a neighbourhood of each point. -/
noncomputable def factorThruOfLocalMem {P M : X.Modules} (Q : M.Submodule) (f : P ⟶ M)
    (hf : ∀ (W : X.Opens) (x : Γ(P, W)) (p : X), p ∈ W →
      ∃ (V : X.Opens) (hV : V ≤ W), p ∈ V ∧
        f.app V (P.presheaf.map (homOfLE hV).op x) ∈ Q.toSubmodule.obj (op V)) :
    P ⟶ subMod Q :=
  Q.factorThru f (by
    intro W x
    obtain ⟨W, rfl⟩ : ∃ W' : X.Opens, op W' = W := ⟨W.unop, rfl⟩
    refine Q.isSheaf (X := op W) (f.app W x) fun p hp ↦ ?_
    obtain ⟨V, hVW, hpV, hmem⟩ := hf W x p hp
    have hres : M.presheaf.map (homOfLE hVW).op (f.app W x) ∈ Q.toSubmodule.obj (op V) := by
      rw [app_naturality f hVW x]
      exact hmem
    exact ⟨V, homOfLE hVW, hres, hpV⟩)

/-- The factorization of `f : P ⟶ M` through a submodule sheaf `Q` of `M`, if the values of `f` over
the affine opens lie in `Q`. -/
noncomputable def factorThruOfForallAffineOpens {P M : X.Modules} (Q : M.Submodule)
    (f : P ⟶ M)
    (hf : ∀ (V : X.affineOpens) (x : Γ(P, V.1)),
      f.app V.1 x ∈ Q.toSubmodule.obj (op V.1)) :
    P ⟶ subMod Q :=
  Q.factorThru f (by
    intro W x
    obtain ⟨W, rfl⟩ : ∃ W' : X.Opens, op W' = W := ⟨W.unop, rfl⟩
    exact mem_of_forall_affineOpens Q (f.app W x) fun V hV ↦
      (app_naturality f hV x).symm ▸ hf V _)

/-- The factorization through `Q` does not change the value of a section. -/
theorem val_factorThruOfForallAffineOpens_app {P M : X.Modules} (Q : M.Submodule) (f : P ⟶ M)
    (hf : ∀ (V : X.affineOpens) (x : Γ(P, V.1)),
      f.app V.1 x ∈ Q.toSubmodule.obj (op V.1))
    (W : X.Opens) (x : Γ(P, W)) :
    (((factorThruOfForallAffineOpens Q f hf).app W x).1 : Γ(M, W)) = f.app W x := rfl

end AlgebraicGeometry
