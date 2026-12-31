/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohPushforwardOpen/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local

/-!
# Localization of sections at an open that equals a basic open

## Main results

* `DCAG.AlgebraicGeometry.QcohPushforwardOpen.isLocalizedModule_restrictₗ_of_eq`: the localization
  of the sections of a quasi-coherent module, for an open that is only equal to `X.basicOpen g`.

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.QcohPushforwardOpen

/-- Let `W` be a quasi-compact and quasi-separated open, `g ∈ Γ(X, W)` and `V` an open that equals
the basic open of `g`.  For a quasi-coherent module `F`, the restriction `Γ(F, W) ⟶ Γ(F, V)` is the
localization away from `g`. -/
@[ega "I 9.6.2" "Γ(D(f)"]
theorem isLocalizedModule_restrictₗ_of_eq {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    {W : X.Opens} (hWc : IsCompact W.1) (hWs : IsQuasiSeparated W.1) (g : Γ(X, W))
    {V : X.Opens} (hV : V = X.basicOpen g) (hVW : V ≤ W) :
    let _ := moduleOfLE F hVW
    IsLocalizedModule.Away g (restrictₗ F hVW) := by
  subst hV
  exact isLocalizedModule_restriction_basicOpen_of_qcqs F hWc hWs g

end DCAG.AlgebraicGeometry.QcohPushforwardOpen
