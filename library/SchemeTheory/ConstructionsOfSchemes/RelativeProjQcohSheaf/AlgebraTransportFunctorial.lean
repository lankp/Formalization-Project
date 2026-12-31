/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AlgebraTransportFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AlgebraTransport

/-!
# Transport of quadruples along a composite

The transport of quadruples along a composite of homomorphisms of graded algebras is the composite
of the transports.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.algebraTransport_comp`: the statement for
  the map `ψ`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.algebraTransport_comp`: the statement for
  quadruples.
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T X : Scheme.{u}}

/-! ### The two laws for the map `ψ` -/

namespace Twisting

variable {A B C : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}
    {d : ℤ} {f : T ⟶ X} {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The transport of the map `ψ` along `Ψ` and then along `Φ` is the transport along the
composite. -/
theorem algebraTransport_comp (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (Ψ : SheafOfModules.GradedAlgebra.UnitalHom B C) (χ : Twisting f C d L) :
    algebraTransport Φ (algebraTransport Ψ χ) = algebraTransport (Φ.comp Ψ) χ :=
  Twisting.ext fun i ↦ by
    change (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ≫
        (pullbackFunctor (ringedSpaceHom f)).map (Ψ.app (i * d)) ≫ χ.app i =
      (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d) ≫ Ψ.app (i * d)) ≫ χ.app i
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

end Twisting

/-! ### The two laws for a quadruple -/

namespace Quadruple

variable {A B C : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}
    {d : ℤ} {f : T ⟶ X}

/-- The transport of a quadruple along `Ψ` and then along `Φ` is the transport along the
composite. -/
theorem algebraTransport_comp (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (Ψ : SheafOfModules.GradedAlgebra.UnitalHom B C) (hΦ : ∀ n : ℤ, IsIso (Φ.app n))
    (hΨ : ∀ n : ℤ, IsIso (Ψ.app n)) (hΦΨ : ∀ n : ℤ, IsIso ((Φ.comp Ψ).app n))
    (P : Quadruple f C d) :
    algebraTransport Φ hΦ (algebraTransport Ψ hΨ P) = algebraTransport (Φ.comp Ψ) hΦΨ P :=
  Quadruple.ext rfl fun i ↦
    heq_of_eq (congrArg (Twisting.app · i) (Twisting.algebraTransport_comp Φ Ψ P.twisting))

end Quadruple

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
