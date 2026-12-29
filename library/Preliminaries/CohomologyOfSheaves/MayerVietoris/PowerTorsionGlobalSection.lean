/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/PowerTorsionGlobalSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.MayerVietoris.PowerTorsionRestriction
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul

/-!
# Power-torsion morphism groups and a section over the whole space

`DCAG.ExtensionByZero.homPowerTorsion_of_restrictions` is the Mayer--Vietoris step of
[Stacks, Tag 08EJ] with its scalar an element of
`DCAG.Cohomology.SiteModules.GlobalSectionRing O` — a compatible family of sections over all
the opens — and its three hypotheses read at the restricted families
`DCAG.ExtensionByZero.restrictGlobalSection`. This file shows that the family of a section
`f ∈ Γ(X, 𝒪_X)` restricts to the family of the restricted section `f|_U ∈ Γ(U, 𝒪_U)`, and states
the Mayer--Vietoris step with every scalar a section over the whole space.

## Main definitions

* `DCAG.ExtensionByZero.globalScalar` and `DCAG.ExtensionByZero.globalScalarHom`: a section
  over the whole space, read as a global scalar, and the ring homomorphism it defines.

## References

* [Stacks Project, Tag 08EJ](https://stacks.math.columbia.edu/tag/08EJ)
* [Stacks Project, Tag 08BW](https://stacks.math.columbia.edu/tag/08BW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.SiteModules
open ExtensionByZeroModules
open scoped IsMulCommutative

universe u

namespace DCAG.ExtensionByZero

open DCAG.Koszul.PowerLift

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous
attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [∀ Y : (Opens X)ᵒᵖ, IsMulCommutative (O.obj.obj Y)]

/-- A section over the whole space, as a global scalar: the compatible family of its restrictions
to all the opens. -/
public def globalScalar (f : O.obj.obj (op (⊤ : Opens X))) : GlobalSectionRing O :=
  ⟨(DCAG.SheafOfModules.terminalSection O ⊤ isTerminalTop f).val,
    (DCAG.SheafOfModules.terminalSection O ⊤ isTerminalTop f).property⟩

omit [∀ Y : (Opens X)ᵒᵖ, IsMulCommutative (O.obj.obj Y)] in
/-- The component of `DCAG.ExtensionByZero.globalScalar O f` over an open `W` is the
restriction of `f` to `W`. -/
@[simp]
public theorem globalScalar_val (f : O.obj.obj (op (⊤ : Opens X))) (W : (Opens X)ᵒᵖ) :
    (globalScalar O f).val W = O.obj.map (isTerminalTop.from W.unop).op f := rfl

/-- `DCAG.ExtensionByZero.globalScalar` as a ring homomorphism. -/
public def globalScalarHom : O.obj.obj (op (⊤ : Opens X)) →+* GlobalSectionRing O where
  toFun := globalScalar O
  map_one' := by ext W; exact map_one _
  map_mul' _ _ := by ext W; exact map_mul _ _ _
  map_zero' := by ext W; exact map_zero _
  map_add' _ _ := by ext W; exact map_add _ _ _

/-- The ring homomorphism `DCAG.ExtensionByZero.globalScalarHom O` sends `f` to
`DCAG.ExtensionByZero.globalScalar O f`. -/
@[simp]
public theorem globalScalarHom_apply (f : O.obj.obj (op (⊤ : Opens X))) :
    globalScalarHom O f = globalScalar O f := rfl

/-- The global scalar of `f ^ k` is the `k`-th power of the global scalar of `f`. -/
@[simp]
public theorem globalScalar_pow (f : O.obj.obj (op (⊤ : Opens X))) (k : ℕ) :
    globalScalar O (f ^ k) = globalScalar O f ^ k :=
  map_pow (globalScalarHom O) f k

end DCAG.ExtensionByZero

end
