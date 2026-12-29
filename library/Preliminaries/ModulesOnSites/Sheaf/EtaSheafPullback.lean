/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Equivalence.PowIntertwiner
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.Tags.StacksAttribute

/-!
# Pulling an integer invertible ideal power back along a morphism of ringed spaces

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `I` be an invertible sheaf of
`𝒪_Y`-modules. The degree-`n` term of the sheaf-theoretic décalage of Tag 0GT6 is built from the
integer ideal power `I^{⊗ n} ⊗ -` of
`Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf`, so
comparing a décalage on `Y` with a décalage on `X` requires first knowing that `f^*` carries that
power to the corresponding power of `f^*I`. This file proves exactly that, in every integer
degree, naturally in the module:

`f^*(I^{⊗ n} ⊗ M) ≅ (f^*I)^{⊗ n} ⊗ f^*M`.

Nothing about the décalage itself is used or claimed here: this is the interchange of a pullback
with an integer ideal power, and it is the first of the two inputs that a comparison of décalages
needs (the second being that `f^*` carries the fibre product defining the décalage term to the
corresponding fibre product, which is **not** proved here).

## Main results

* `DCAG.IdealTorsion.Eta.isInvertible_pullbackIdeal`: the pullback of an invertible sheaf of
  modules is invertible, restated at the spelling of the structure sheaf that `EtaSheaf.lean`
  uses, so that `idealPowerTerm` can be formed for `f^*I`. This is Tag 0B8L, retyped; the
  mathematics is `DCAG.RingedSpace.modulePullback_isInvertible`.

## Implementation notes

**Where the content comes from, and what is new.** Both ingredients already existed and neither
is rebuilt. The degree-`1` case is `DCAG.RingedSpace.comparisonBifunctorIso`, the Tag 01CD
isomorphism of bifunctors `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` of
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso`, which is
already
identified with the canonical comparison morphism. The passage from degree `1` to every integer
degree is `DCAG.Equivalence.powIntertwineObj` of
`Preliminaries.Categories.Equivalence.PowIntertwiner`, which transports a comparison between
two autoequivalences across a functor to all their integer iterates; `idealPowerTerm` is by
definition such an iterate, since `DCAG.SheafOfModules.Invertible.tensorPowerEquivalence` is
`(- ⊗ I).asEquivalence ^ n`. What this file adds is the observation that the two fit together on
the nose — the degree-`1` comparison of Tag 01CD *is* an `α` for that transport, with no
conversion at all, which is why `pullbackIdealPowerIso_one` is `rfl` — together with the
naturality, which `powIntertwineObj` does not provide and which
`StacksFrontier.CategoryTheory.Equivalence.PowIntertwinerNaturality` supplies from naturality of the
degree-`1` comparison.

**The two spellings of the structure sheaf.** `EtaSheaf.lean` indexes its sheaves of modules by
`structureSheaf X.sheaf`, while the Tag 01CD development indexes them by
`DCAG.RingedSpace.structureRingSheaf X`. The two are the same sheaf of rings — compare
`DCAG.SheafOfModules.TensorEncodings.ringSheaf_eq_structureSheaf` — and the equality is by
`rfl`, so every statement below is written once, at the `EtaSheaf.lean` spelling, and the
definitional check of `:=` crosses the boundary. What does *not* cross is instance search: the
recorded form of Tag 0B8L is stated at the `X.presheaf` spelling and its discrimination-tree key
does not match a goal written with `X.sheaf.obj`, which is why `isInvertible_pullbackIdeal`
exists and supplies the hypothesis by ascription rather than by `inferInstance`.

For the same reason `isEquivalence_tensorRightFunctorObj` is a `private` instance here. It is
definitionally `DCAG.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence`, restated at
the `EtaSheaf.lean` spelling so that the two `asEquivalence` in `pullbackIdealPowerIso` — one on
`Y` and one on `X`, the latter at the pulled-back ideal — are found without unfolding. This is the
same discipline as the `private instance isEquivalence_tensorRightFunctor` of
`Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheafTensor`, and no limit is raised
anywhere.

**What is not here.** No tag is attached. Tag 0F9X asserts an equality
`Lf^*(Lη_I M) = Lη_J(Lf^* M)` in the derived category, and the named comparison map it needs
requires, beyond the interchange proved here, that `f^*` carry the fibre product of
`DCAG.IdealTorsion.Eta.etaTerm` to the fibre product of the pulled-back data. That is a
statement about `f^*` preserving a limit, which a left adjoint does not do in general; it is true
under flatness of `f`, and it is not proved here. Until it is, the degreewise comparison of
décalages cannot be written down, so neither can the map of Tag 0F9X.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0GT6](https://stacks.math.columbia.edu/tag/0GT6)
-/

@[expose] public section

/- The spelling `structureSheaf X.sheaf` of the structure sheaf of rings is a composite of
definitions that are not reducible, so instance search does not see through it and the
`IsEquivalence` instances for `tensorRightFunctor` are not found at goals written this way.
Making the links locally unfoldable is what lets them be found; this is the same declaration,
for the same reason, as in
`Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheafTensor`. -/
attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry CategoryTheory

open DCAG.SheafOfModules.Invertible ( tensorRightFunctor_isEquivalence)

open DCAG.RingedSpace (pullbackFunctor comparisonBifunctorIso)

universe u

namespace DCAG.IdealTorsion.Eta

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- Tensoring on the right by an invertible module is an equivalence, restated at the spelling
of the structure sheaf used by `EtaSheaf.lean` so that instance search finds it without
unfolding. -/
private noncomputable instance isEquivalence_tensorRightFunctorObj (Z : RingedSpace.{u})
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)))
    [DCAG.SheafOfModules.IsInvertible Z.sheaf.obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)).property L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} Z.sheaf).flip.obj L).IsEquivalence :=
  tensorRightFunctor_isEquivalence Z.sheaf.obj
    ((DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)).property L

/-- **Stacks Project, Tag 0B8L**, at the structure-sheaf spelling of `EtaSheaf.lean`: the
pullback of an invertible sheaf of modules along a morphism of ringed spaces is invertible. The
mathematics is `DCAG.RingedSpace.modulePullback_isInvertible`; only the spelling of the
structure sheaf, and hence the shape instance search sees, is different. -/
public instance isInvertible_pullbackIdeal
    (I : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    [h : DCAG.SheafOfModules.IsInvertible Y.sheaf.obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)).property I] :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).property ((pullbackFunctor f).obj I) :=
  letI : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ Y.presheaf (forget₂ CommRingCat RingCat) Y.IsSheaf) I :=
    h
  DCAG.RingedSpace.modulePullback_isInvertible f I

end DCAG.IdealTorsion.Eta

end
