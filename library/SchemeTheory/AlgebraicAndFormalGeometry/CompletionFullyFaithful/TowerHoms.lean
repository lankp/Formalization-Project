/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFullyFaithful/TowerHoms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.SheavesOfModules.Coherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Functor.OfSequence
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Natural
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.Divisors.ZeroSchemeData

/-!
# Morphisms between modules pulled back along a tower

Condition (4) of [Stacks, Tag 0EK2] is about the morphisms `𝒢|_{Y_n} ⟶ ℱ|_{Y_n}` between the
restrictions of two modules to the infinitesimal neighbourhoods of a closed subscheme, about the
inverse system they form, and about which of its compatible families come from a morphism
`𝒢|_W ⟶ ℱ|_W` defined on an open neighbourhood `W`. This file records those maps and the
resulting condition.

The identification needed to define them is the one already used to build
`AlgebraicGeometry.pullbackSectionsMap`: if `g ≫ b = a` then pulling a module back along `b` and
then along `g` is pulling it back along `a`.

## Implementation notes

Everything is phrased with the structure morphisms written out and a factorization equation
supplied, rather than with objects and morphisms of `CategoryTheory.Over Z`. The reason is a
performance cliff: `AlgebraicGeometry.Scheme.Modules.pullback` is built from the sheafification of
a comparison of presheaves of modules, and deciding `(Over.mk f).hom =?= f` inside its argument
exhausts the elaborator's budget. Taking the morphism itself as the argument means the question is
never asked. The morphisms of `Over Z` that do occur — the transitions of a tower — are consumed
through `CategoryTheory.Over.w`, which is an equation between morphisms and so costs nothing.

## References

* [Stacks Project, Tag 0EK2](https://stacks.math.columbia.edu/tag/0EK2)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.Algebraization

/-- Restriction along an equality of opens is an isomorphism on sections. -/
public instance isIso_presheaf_map_eqToHom {Z : Scheme.{u}} (M : Z.Modules) {U V : Z.Opens}
    (e : U = V) : IsIso (M.presheaf.map (eqToHom e).op) :=
  inferInstanceAs (IsIso (M.presheaf.mapIso (eqToIso e).op).hom)

/-- Evaluating an isomorphism of modules at an open gives a bijection on sections. -/
public theorem bijective_app_of_isIso {Z : Scheme.{u}} {M N : Z.Modules} (φ : M ⟶ N) [IsIso φ]
    (W : Z.Opens) : Function.Bijective (φ.app W) := by
  have : IsIso (φ.app W) := by
    change IsIso (((Scheme.Modules.toPresheaf Z).map φ).app (.op W))
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

end DCAG.Algebraization

end
