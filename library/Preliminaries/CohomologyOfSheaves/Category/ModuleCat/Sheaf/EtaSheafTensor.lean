/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Data.Int.Basic
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Data.Int.Init
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
import Preliminaries.Tags.StacksAttribute

/-!
# Décalage commutes with tensoring by an invertible module

In Situation 0GT4 — `X` a ringed space, `I` an invertible sheaf of `O_X`-modules and
`ι : I ⟶ O_X` a monomorphism exhibiting `I` as an invertible ideal sheaf — let `F` be a cochain
complex of `I`-torsion-free `O_X`-modules and let `L` be an invertible `O_X`-module. Then the
décalage of `F ⊗ L` is the décalage of `F`, tensored with `L`.

## Main results

* `etaTensorInvertible` (Tag 0F9W) identifies the décalage of `F ⊗ L` with the décalage of `F`
  tensored by `L`.

## Implementation notes

The source writes an *equality* `η_I(F ⊗ L) = (η_I F) ⊗ L`. No such equality is available
here: `(η_I F)^n` is by construction a categorical fibre product (`etaTerm`), and the two sides
are fibre products of different — though isomorphic — diagrams, so they agree only up to the
canonical comparison that a limit cone determines. The statement is therefore formalized as a
specified isomorphism of cochain complexes, together with the two degreewise identities
`etaTensorInvertible_fst` and `etaTensorInvertible_snd` describing its composite with each
projection of the defining fibre product. Tensoring by `L` is an equivalence, so it carries the
fibre product defining `(η_I F)^n` to a fibre product; a map into a fibre product is determined
by its two projections, so those two identities determine the comparison uniquely in terms of
`idealPowerTensorIso`, which `IdealPowerTensorComparison.map_eq` in turn pins down in every
integer degree. The identification is therefore canonical and not merely existent.

The comparison is assembled from two inputs. Degreewise, `idealPowerTensorIso` interchanges an
integer ideal power with the invertible tensor factor; it is built at the zeroth power from the
braiding and transported to every integer power by the successor comparison `powSuccIso` of
Tag 01CU, which is why `idealPowerTensorIso_zero`, `idealPowerTensorIso_natural` and
`idealPowerTensorIso_incl` are the characterizing facts rather than a closed formula. Those three
determine it only in nonnegative degrees: the induction from degree `0` runs along
`idealPowerTensorIso_incl`, whose right-hand factor `idealPowerIncl` is a monomorphism on an
`I`-torsion-free module (`idealPowerIncl_mono`), and in negative degrees the recursion runs the
other way, where a monomorphism is not enough. Since the source's `I^i F` is defined for every
`i : ℤ` and the negative twists are the point of the construction, uniqueness in negative
degrees is recorded separately: `IdealPowerTensorComparison` carries the degree-`0`
normalization together with the recursion step itself, and `IdealPowerTensorComparison.map_eq`
shows any two such families agree in every integer degree — downwards because tensoring by `I`
is an equivalence, hence faithful, so the recursion step can be solved backwards.

Globally, tensoring by an invertible module is an equivalence, hence preserves the fibre
products defining the décalage terms, and `PreservesPullback.iso` turns that into the required
comparison of pullbacks.

Both sides of the main statement have to be *formable*, and the right-hand side is
`η_I F` tensored by `L` whereas the left-hand side needs the terms of `F ⊗ L` to be
`I`-torsion-free. That is `idealTorsionFree_tensorInvertible`, which is proved by transporting
the multiplication map `I ⊗ - ⟶ -` across the equivalence `- ⊗ L`; most of
`IdealTorsionFree.lean` is private, so the facts about the annihilator subsheaf that this needs
are re-proved here as private lemmas.

Invertibility is taken in the `DCAG.SheafOfModules.IsInvertible` spelling of Tag 01CS and the
tensor-power calculus in the `DCAG.SheafOfModules.Invertible` spelling of Tag 01CU, exactly as
in `EtaSheaf.lean`; the bridging instance `algebraicGeometryIsInvertible` of that file converts
between the two invertibility predicates.

## References

* [Stacks Project, Tag 0F9W](https://stacks.math.columbia.edu/tag/0F9W)
* [Stacks Project, Tag 0GT4](https://stacks.math.columbia.edu/tag/0GT4)
* [Stacks Project, Tag 0GT6](https://stacks.math.columbia.edu/tag/0GT6)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

/- Three spellings of the structure sheaf of rings of `X` meet in this file: `TopCat.Sheaf
RingCat` (the spelling of `Oₓ`), `Sheaf (Opens.grothendieckTopology X) RingCat` (the spelling the
tensor-sheafification calculus of Tag 05NA is stated over) and the ring presheaf
`structureRingPresheaf`, which is what indexes `PresheafOfModules`. They are the same object, but
the definitions between them are not reducible, so unification below instance transparency does
not see through them. Making them locally unfoldable, as here, is necessary but not sufficient:
every declaration below that computes with the sheafification adjunction at presheaf level, or
that composes the tensor-power calculus across two of the spellings, needs unification at full
transparency, and each such declaration carries that option on its own rather than the file
imposing it globally. -/
attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

open DCAG.SheafOfModules.Invertible (tensorRightFunctor_isEquivalence tensorPowerEquivalence powSuccIso tensorProductRightUnitor)

open DCAG.SheafOfModules.TensorSheafification (structureRingPresheaf
  isIso_sheafify_map_whiskerRight)

universe u v w

namespace DCAG.IdealTorsion.Eta

variable (X : RingedSpace.{u})

local notation "Oₓ" => (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)
local notation "𝒪" => SheafOfModules.unit Oₓ

open Opposite MonoidalCategory
open scoped TensorProduct
open scoped ZeroObject

/-- Tensoring by an invertible module is an equivalence. -/
private instance tensorRight_isEquivalence (L : SheafOfModules.{u} Oₓ)
    [DCAG.SheafOfModules.IsInvertible X.presheaf (Oₓ).property L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).IsEquivalence :=
  tensorRightFunctor_isEquivalence X.presheaf (Oₓ).property L

private instance tensorRight_full (L : SheafOfModules.{u} Oₓ)
    [DCAG.SheafOfModules.IsInvertible X.presheaf (Oₓ).property L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).Full :=
  Functor.IsEquivalence.full

private instance tensorRight_faithful (L : SheafOfModules.{u} Oₓ)
    [DCAG.SheafOfModules.IsInvertible X.presheaf (Oₓ).property L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).Faithful :=
  Functor.IsEquivalence.faithful

end DCAG.IdealTorsion.Eta
