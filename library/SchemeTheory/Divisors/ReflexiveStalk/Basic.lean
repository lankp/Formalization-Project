/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveStalk/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk

/-!
# Germs of functionals

## Main results

* `dualStalkEquiv_germAt`: the isomorphism from the stalk of the dual to the dual of the stalk maps
  the germ of a functional to the functional on germs.

## References

* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
* [Stacks Project, Tag 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

open DCAG.SheafOfModules.SheafHomStalk

variable {X : Scheme.{u}}

/-! ### The germ formula for the stalk of a dual -/

/-- The identification of the stalk of `F^∨` with the dual of the stalk of `F` sends the germ of a
local functional, evaluated at the germ of a local section, to the germ of the value
`DCAG.AlgebraicGeometry.ReflexiveModules.evalAt` of the functional at the section. -/
theorem dualStalkEquiv_germAt (F : X.Modules) [F.IsFinitePresentation] (x : X)
    (U : X.Opens) (hxU : x ∈ U) (s : Γ(dualSheaf F, U)) (m : Γ(F, U)) :
    dualStalkEquiv F x (germAt (dualSheaf F) U x hxU s) (germAt F U x hxU m)
      = ringGermAt X U x hxU (evalAt F s m) :=
  dualStalkEquiv_germ F x U hxU s m

/-! ### The compatibility square -/

/-- **The stalk of the canonical map to the double dual is evaluation.**  Read through the
identifications of Tag 01CP at `F^∨` and at `F`, the stalk at `x` of `toDoubleDual F` sends the
germ `m` to the functional `λ ↦ λ m` on the dual of the stalk.

This is the compatibility square underlying
[Stacks, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3). -/
public theorem dualStalkEquiv_stalkHom_toDoubleDual (F : X.Modules) [F.IsFinitePresentation]
    [(dualSheaf F).IsFinitePresentation] (x : X) (m : modStalk F x)
    (lam : modStalk (dualSheaf F) x) :
    dualStalkEquiv (dualSheaf F) x (stalkHom (toDoubleDual F) x m) lam
      = dualStalkEquiv F x lam m := by
  obtain ⟨W, hxW, t, rfl⟩ := exists_germ_eq F m
  obtain ⟨V, hxV, l, rfl⟩ := exists_germ_eq (dualSheaf F) lam
  have hxZ : x ∈ W ⊓ V := ⟨hxW, hxV⟩
  rw [← germAt_resLE F (inf_le_left (a := W) (b := V)) hxZ t,
    ← germAt_resLE (dualSheaf F) (inf_le_right (a := W) (b := V)) hxZ l]
  set Z : X.Opens := W ⊓ V with hZ
  set tZ := resLE F (inf_le_left (a := W) (b := V)) t with htZ
  set lZ := resLE (dualSheaf F) (inf_le_right (a := W) (b := V)) l with hlZ
  rw [stalkHom_germAt (toDoubleDual F) x Z hxZ tZ,
    dualStalkEquiv_germAt (dualSheaf F) x Z hxZ _ lZ,
    dualStalkEquiv_germAt F x Z hxZ lZ tZ]
  exact congrArg (ringGermAt X Z x hxZ) (toDoubleDual_val_app_apply F Z tZ lZ)

/-! ### Reflexivity of the stalk -/

/-- Tag 01CP's identification `dualStalkEquiv`, with its scalar ring and its two modules spelled
by `ringStalk` and `modStalk` rather than by `X.presheaf.stalk` and `F.presheaf.stalk`.  The two
spellings are definitionally equal but carry separately declared `Semiring` and `Module`
instances, so composing identifications across them needs the crossing to be made explicitly;
it is made here once, by ascription, and the statements below use this form throughout. -/
public noncomputable def dualModStalkEquiv (F : X.Modules) [F.IsFinitePresentation] (x : X) :
    modStalk (dualSheaf F) x ≃ₗ[ringStalk X.sheaf x]
      Module.Dual (ringStalk X.sheaf x) (modStalk F x) :=
  dualStalkEquiv F x

/-- `dualStalkEquiv_stalkHom_toDoubleDual` in the `ringStalk`/`modStalk` spelling. -/
public theorem dualModStalkEquiv_stalkHom_toDoubleDual (F : X.Modules) [F.IsFinitePresentation]
    [(dualSheaf F).IsFinitePresentation] (x : X) (m : modStalk F x)
    (lam : modStalk (dualSheaf F) x) :
    dualModStalkEquiv (dualSheaf F) x (stalkHom (toDoubleDual F) x m) lam
      = dualModStalkEquiv F x lam m :=
  dualStalkEquiv_stalkHom_toDoubleDual F x m lam

/-- The identification of the stalk of `F^∨∨` with the double `𝒪_{X,x}`-dual of the stalk of
`F`, obtained by applying Tag 01CP twice. -/
public noncomputable def dualEvalEquiv (F : X.Modules) [F.IsFinitePresentation]
    [(dualSheaf F).IsFinitePresentation] (x : X) :
    modStalk (dualSheaf (dualSheaf F)) x ≃ₗ[ringStalk X.sheaf x]
      Module.Dual (ringStalk X.sheaf x) (Module.Dual (ringStalk X.sheaf x) (modStalk F x)) :=
  (dualModStalkEquiv (dualSheaf F) x).trans (dualModStalkEquiv F x).symm.dualMap

/-- **Tag 0AY3's compatibility square, packaged.**  Composing the stalk of `toDoubleDual F`
with `dualEvalEquiv` gives the algebraic evaluation map of the stalk. -/
public theorem dualEvalEquiv_stalkHom_toDoubleDual (F : X.Modules) [F.IsFinitePresentation]
    [(dualSheaf F).IsFinitePresentation] (x : X) (m : modStalk F x) :
    dualEvalEquiv F x (stalkHom (toDoubleDual F) x m)
      = Module.Dual.eval (ringStalk X.sheaf x) (modStalk F x) m := by
  refine LinearMap.ext fun phi => ?_
  have h := dualModStalkEquiv_stalkHom_toDoubleDual F x m ((dualModStalkEquiv F x).symm phi)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

/-- **The stalk of the canonical map is bijective exactly when the stalk is reflexive.** -/
public theorem bijective_stalkHom_toDoubleDual_iff (F : X.Modules) [F.IsFinitePresentation]
    [(dualSheaf F).IsFinitePresentation] (x : X) :
    Function.Bijective (stalkHom (toDoubleDual F) x) ↔
      Module.IsReflexive (ringStalk X.sheaf x) (modStalk F x) := by
  have hcomp : (dualEvalEquiv F x) ∘ (stalkHom (toDoubleDual F) x)
      = Module.Dual.eval (ringStalk X.sheaf x) (modStalk F x) :=
    funext (dualEvalEquiv_stalkHom_toDoubleDual F x)
  rw [← (dualEvalEquiv F x).bijective.of_comp_iff', hcomp]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.bijective_dual_eval'⟩

/-- A module whose every stalk is a reflexive module is reflexive.  This is the implication
(2) ⟹ (1) of [Stacks, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3), and needs no
hypothesis on `X` beyond the finite presentation that Tag 01CP uses. -/
public theorem isReflexive_of_forall_modStalk (F : X.Modules) [F.IsFinitePresentation]
    [(dualSheaf F).IsFinitePresentation]
    (h : ∀ x : X, Module.IsReflexive (ringStalk X.sheaf x) (modStalk F x)) :
    IsReflexive F :=
  isIso_of_bijective_stalkHom _ fun x =>
    (bijective_stalkHom_toDoubleDual_iff F x).mpr (h x)

end DCAG.AlgebraicGeometry.ReflexiveModules

end
