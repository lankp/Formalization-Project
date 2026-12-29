/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChange/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Flat base change preserves finiteness of the sections over a qcqs open

Let `φ : A ⟶ B` be a flat ring map and `V` an open of `Spec A` whose underlying scheme is
quasi-compact and quasi-separated. Then

  `Module.Finite A Γ(Spec A, V) → Module.Finite B Γ(Spec B, Spec.map φ ⁻¹ᵁ V)`.

This is a degree-zero consequence of [Stacks, Tag 02KH].

## Implementation notes

* The scalar structures of [Stacks, Tag 02KH] are restrictions of scalars along
  `AlgebraicGeometry.Scheme.Hom.appLE ⊤ ⊤` and are not instances. The module structures of
  `module_finite_baseModule_iff` and `module_finite_of_ringEquiv` are therefore *explicit*
  arguments, so that no rewriting happens underneath an instance argument.
* The site functor `TopologicalSpace.Opens.map ψ.base` of a morphism of schemes is
  `CategoryTheory.Functor.Final`, and
  `(SheafOfModules.pushforward ψ.toRingCatSheafHom).IsRightAdjoint` holds by
  `AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction`; neither is found by instance
  search at the spelling `SheafOfModules.pullbackObjUnitToUnit` needs, so both are restated here.

## References

* [Stacks Project, Tag 0AWC](https://stacks.math.columbia.edu/tag/0AWC)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChange

/-! ### The pullback of the structure sheaf -/

/-- The direct image functor on sheaves of modules along a morphism of schemes is a right
adjoint. -/
instance isRightAdjoint_pushforward_toRingCatSheafHom {Y Z : Scheme.{u}} (ψ : Y ⟶ Z) :
    (SheafOfModules.pushforward.{u} ψ.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction ψ).isRightAdjoint

/-- The canonical comparison out of the pullback of the structure sheaf is an isomorphism, for any
morphism of schemes. -/
instance isIso_pullbackObjUnitToUnit {Y Z : Scheme.{u}} (ψ : Y ⟶ Z) :
    IsIso (SheafOfModules.pullbackObjUnitToUnit ψ.toRingCatSheafHom) :=
  letI : (Opens.map ψ.base).Final := final_of_representablyFlat _
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

end DCAG.AlgebraicGeometry.FlatBaseChange

end
