/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheafQuasiIso
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies

/-!
# The décalage of an invertible ideal as a functor

In Situation 0GT4 — a ringed space `(X, O_X)` together with a sheaf of ideals `ι : I ⟶ O_X`
which is invertible and a subsheaf — the Berthelot–Ogus operator `η_I` of `EtaSheaf.lean` is
defined on complexes of `I`-torsion-free `O_X`-modules, one complex at a time.  This file
organises the `I`-torsion-free modules into a full additive subcategory and promotes `η_I` to
a genuine functor on complexes over it.

## Implementation notes

`IsIdealTorsionFree` is the vanishing of the degree-one ideal-power annihilator subsheaf of
Tag 0GT5, a supremum of subsheaves; the hypotheses available here are `Mono ι` together with
invertibility of `I`, that is condition (2) of Tag 0GT3 rather than condition (1) demanded by
Situation 0GT4, exactly as in `EtaSheaf.lean` and `EtaSheafQuasiIso.lean`.  Under those
hypotheses the equivalent criteria of Tag 0GT5 are unavailable — that tag is stated for an
ideal which is finite locally free of rank one — so the three closure statements are proved
from the definition.  Each runs the same way: a member of the family the annihilator is the
supremum of is a subsheaf whose sections are annihilated by the ideal, its inclusion is a
monomorphism, the image of a monomorphism is a subsheaf again (`monoRange`), and a subsheaf
of an `I`-torsion-free module with annihilated sections lies in the zero subsheaf.  For a
biproduct the two components are treated in turn: the kernel of one component maps
monomorphically to the other factor, hence vanishes, which makes the component itself a
monomorphism and so zero.  That half of the argument is about an arbitrary abelian category
and is stated there (`eq_zero_of_biprod_components`), which also keeps it inside the
elaboration budget.

The degree-`n` term of `η_I F` is a categorical fibre product whose definition this module may
not unfold, so a composite mixing `(η_I F).X n` with the projections of that fibre product is
type-correct only at `default` transparency and no rewrite can act on it.  The functor laws
are therefore proved at the `etaTerm` spelling, where every object is a fibre product, and
crossed to `η_I F` by `exact`, which elaborates at that transparency; this is the discipline
of `EtaSheafCohomology.lean` and `EtaSheafQuasiIso.lean`.

## References

* [Stacks Project, Tag 0GT4](https://stacks.math.columbia.edu/tag/0GT4)
* [Stacks Project, Tag 0GT3](https://stacks.math.columbia.edu/tag/0GT3)
* [Stacks Project, Tag 0GT5](https://stacks.math.columbia.edu/tag/0GT5)
* [Stacks Project, Tag 0GT6](https://stacks.math.columbia.edu/tag/0GT6)
* [Stacks Project, Tag 0F8P](https://stacks.math.columbia.edu/tag/0F8P)
-/
@[expose] public section

attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

open scoped ZeroObject

universe u v w

namespace DCAG.IdealTorsion.Eta

/-! ## The subcategory of `I`-torsion-free modules -/

section Subcategory

variable (X : RingedSpace.{u})

local notation "Oₓ" => (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)
local notation "𝒪" => SheafOfModules.unit Oₓ

end Subcategory

/-! ## The décalage as a functor on complexes of torsion-free modules -/

section Functoriality

variable (X : RingedSpace.{u})

local notation "Oₓ" => (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)
local notation "𝒪" => SheafOfModules.unit Oₓ

/-- Twisting by an ideal power is an equivalence, hence preserves binary biproducts, hence is
additive. -/
private instance tensorPowerFunctor_additive (I : SheafOfModules.{u} Oₓ)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).property I]
    (n : ℤ) :
    (DCAG.SheafOfModules.Invertible.tensorPowerEquivalence X.sheaf.obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).property I n).functor.Additive :=
  have _h : Limits.PreservesBinaryBiproducts
      (DCAG.SheafOfModules.Invertible.tensorPowerEquivalence X.sheaf.obj
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).property I n).functor :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryProducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-! The degree-`n` term of `η_I F` is a categorical fibre product whose definition this module
may not unfold, so a composite mixing `(η_I F).X n` with the projections of that fibre product
is type-correct only at `default` transparency.  The functoriality of the décalage is therefore
proved one degree at a time at the `etaTerm` spelling, where every object is a fibre product,
and crossed to `η_I F` by `exact`, which elaborates at that transparency. -/

end Functoriality

end DCAG.IdealTorsion.Eta

end
