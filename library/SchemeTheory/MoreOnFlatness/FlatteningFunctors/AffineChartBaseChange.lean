/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/AffineChartBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.ModuleMapBaseChange
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.SheavesOfModules.FiniteType

/-!
# A homomorphism of quasi-coherent modules on an affine chart

Let `u : F ⟶ G` be a homomorphism of quasi-coherent modules on a scheme `X` over `S`, and let `W`
be an affine open of `X`, identified with `Spec A`.  Over `W` the homomorphism is the associated
sheaf of a homomorphism of `A`-modules, namely of its module of global sections, and for every
`A`-algebra `R` the inverse image of `u` on `Spec R` is the associated sheaf of the extension of
scalars of that homomorphism along `A ⟶ R`.  In particular the inverse image of `u` on `Spec R`
vanishes exactly when that extension of scalars does, and the chart's module of global sections
is a finite `A`-module as soon as `F` is of finite type.

This is the chart-level dictionary which turns the conditions of
`DCAG.Flatness.ModuleMapBaseChangeSituation` into commutative algebra.

## Implementation notes

The translation is assembled from two naturality squares whose vertical maps are isomorphisms:
that of the counit `SheafOfModules.fromTildeΓ` of the associated-sheaf adjunction, which is an
isomorphism on quasi-coherent modules over an affine scheme, and that of the canonical
comparison `AlgebraicGeometry.pullbackTildeIso` between inverse image of an associated sheaf and
the associated sheaf of an extension of scalars (Stacks Tag 01I9).  Nothing depends on a choice
of presentation of the modules: both are natural transformations, so each square is an instance
of naturality.

## References

* [Stacks Project, Tag 05MH](https://stacks.math.columbia.edu/tag/05MH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace CategoryTheory

/-- In a square whose two vertical maps are isomorphisms, one horizontal map is an isomorphism
exactly when the other is. -/
theorem isIso_iff_of_sq_of_isIso {C : Type*} [Category C] {P Q Y Z : C} {a : P ⟶ Q}
    {b : Y ⟶ Z} {x : P ⟶ Y} {y : Q ⟶ Z} (ha : IsIso a) (hb : IsIso b) (h : a ≫ y = x ≫ b) :
    IsIso x ↔ IsIso y := by
  have := ha
  have := hb
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have : IsIso (a ≫ y) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left a y
  · have : IsIso (x ≫ b) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_right x b

end CategoryTheory

end
