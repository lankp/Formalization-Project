/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ConstantSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Tensor
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.StdBasis
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The constant sheaf on a module of homomorphisms

Let `(C, J)` be a site and `Λ` a commutative ring. For a finitely presented `Λ`-module `M` and an
arbitrary `Λ`-module `N`, Stacks Tag 093T (1) asserts the isomorphism of sheaves of `Λ`-modules
`Hom_Λ(M, N)̲ = SheafHom_{Λ̲}(M̲, N̲)`,
where `-̲` is the constant sheaf and `SheafHom` is the internal hom, whose sections over an object
`X` are the morphisms between the restrictions to the slice site `C/X`. This file constructs that
isomorphism and shows it is the canonical comparison.

The computation of the sections is `DCAG.ConstantSheaf.bijective_homComparison`
(`ConstantSheafExactness.lean`): for `M` finitely presented, `Γ(X, Hom_Λ(M, N)̲)` is
`Hom_Λ(M, Γ(X, N̲))`. What this file adds is everything needed to turn that objectwise statement
into an isomorphism of sheaves, namely the internal hom as a sheaf of modules, the compatibility
of the constant sheaf with restriction to a slice site, and the two naturality statements which
exhibit both sides as presheaves comparable with `X ↦ Hom_Λ(M, Γ(X, N̲))`.

## Main results

* `DCAG.ConstantSheaf.hasSheafify_moduleCat`: the sheafification hypothesis used above holds on
  every site, for the module universe `max u v x`. This one, and the `_of_univLE` variants below,
  need only `[Ring Λ]`: sheafification of modules is indifferent to commutativity, and the
  finite type locally constant sheaves of Tag 093U are wanted over a possibly noncommutative
  ring.
* `DCAG.ConstantSheaf.hasSheafify_moduleCat_of_univLE`,
  `DCAG.ConstantSheaf.hasWeakSheafify_addCommGrp_of_univLE`,
  `DCAG.ConstantSheaf.preservesSheafification_forget_moduleCat_of_univLE` and
  `DCAG.ConstantSheaf.hasSheafify_over_moduleCat_of_univLE`: the same
  sheafification data under the weaker hypothesis `UnivLE.{max u v, x}`, which is what a
  statement whose module universe is a free variable can assume. The last one is what lets the
  main results be instantiated at a module universe not written as `max u v x`; see the
  implementation notes.

## Implementation notes

**What was missing from Mathlib.** The compatibility of `constantSheaf` with pullback is an
explicit `TODO` in `Mathlib/CategoryTheory/Sites/ConstantSheaf.lean`, which proves only the
compatibility with the equivalence of sheaf categories induced by a dense subsite. The case
needed here, restriction along `Over.forget X`, is immediate once one notices that `Over.forget X`
is both continuous and cocontinuous for `J.over X` and `J`, so that
`Functor.pushforwardContinuousSheafificationCompatibility` applies, and that restricting the
constant presheaf along `(Over.forget X).op` gives the constant presheaf *definitionally*. That is
`overPullbackConstantSheafIso`, and it is stated for a general target category because nothing
about modules enters.

**Why the proof goes through a third presheaf.** The two sides of Tag 093T (1) are compared
objectwise by two different mechanisms — `bijective_homComparison` on the left, the constant sheaf
adjunction on the slice site on the right — and neither comparison is directly a map to the other
side. Both are, however, maps to the presheaf `constantHomPresheaf`, and both are natural, so the
isomorphism is obtained as `homComparisonNatTrans ≫ (sheafHomEval)⁻¹` and then transported along
the fully faithful `sheafToPresheaf`. The sheaf condition on `constantHomPresheaf` is never
needed, so it is not proved: it is only used as a comparison object.

**Universes.** `moduleSheafHom` raises the module universe: the sections of the internal hom over
`X` are natural transformations indexed by `(Over X)ᵒᵖ`, which lives in `Type (max u v)`, so the
internal hom of two sheaves valued in `ModuleCat.{x} Λ` is valued in `ModuleCat.{max u v x} Λ`.
Consequently the tagged statement can only be an isomorphism of sheaves when the module universe
already absorbs `max u v`, and the main results are therefore stated for modules in
`ModuleCat.{max u v x} Λ`. This is forced by the shape of the statement, not chosen: there is no
isomorphism to state at a smaller module universe. The universes of the site (`u`, `v`), of the
ring (`w`) and of the modules (`x`) are otherwise independent.

**The sheafification hypotheses.** The main results take `HasSheafify J (ModuleCat.{max u v x} Λ)`
and `HasWeakSheafify (J.over Y) (ModuleCat.{max u v x} Λ)` as hypotheses, matching the companion
files `ConstantSheafModules.lean` and `ConstantSheafExactness.lean`, and the final section proves
both are automatic at this universe: `hasSheafify_moduleCat`. As the implementation notes of
`ConstantSheafModules.lean` record, these are *derivable* but not found by `infer_instance`,
because Mathlib's generic instance additionally wants
`PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget (ModuleCat.{max u v x} Λ))`, whose only route is
the size shrink `preservesFilteredColimitsOfSize_of_univLE` — a lemma, not an instance. That step
is isolated as `preservesColimitsOfShape_forget_addCommGrp`. Both classes are propositions, so
registering them as instances carries no risk of incompatible data.

The `_of_univLE` variants replace the module universe `max u v x` by the inequality
`UnivLE.{max u v, x}`, which is what a statement with a free module universe can carry as a
hypothesis; `max u v x` satisfies it. Mathlib states the two further ingredients they need —
`preservesFilteredColimitsOfSize_of_univLE` and `ModuleCat.hasLimitsOfSize` — as lemmas rather
than instances, and the `PreservesSheafification` instance has to be applied by name because
instance search for it exhausts its heartbeat budget.

**Instantiating the main results at a module universe presented otherwise.** The module universe
`max u v x` is the general one — any universe dominating `max u v` is of that form — but `x` is
not *inferred*: a consumer whose module universe reads, say, `max (u' + 1) r w` over a site in
`Type (u' + 1)` with `Category.{u'}` must pin it, as `constantSheafHomIsoOfHom.{u' + 1, u', r,
max r w}`, since `max u v ?x =?= max (u' + 1) r w` is a universe constraint Lean leaves stuck.
With `x` pinned, `HasSheafify J (ModuleCat.{max (u' + 1) r w} Λ)` is then found by instance
search through `hasSheafify_moduleCat_of_univLE`, whose module universe is the bare variable
`x` and so matches any presentation. The slice hypothesis is the one that has to be supplied by
hand, as `haveI := hasSheafify_over_moduleCat_of_univLE.{_, _, _, max (u' + 1) r w} J Λ Y`: the
only instance for it is the `max u v x`-shaped `hasSheafify_over_moduleCat`, unmatchable for the
reason just given, and `hasSheafify_over_moduleCat_of_univLE` cannot be made an instance without
breaking the `max u v x`-shaped slice goals of `CategoryTheory/Sites/LocallyConstant/` — see its
docstring.

**Only part (1) is proved here.** Part (3), the statement that the internal hom of two locally
constant sheaves is locally constant, is proved in `LocallyConstantSheafHom.lean` from part (1)
and the functoriality added here. Parts (2) and (4), the corresponding statements for `Isom`
rather than `Hom`, are proved in `ConstantSheafIsom.lean` from the subsheaf of invertible sections
built in `ModuleSheafIsom.lean` and the comparison of part (1) established here.

## References

* [Stacks Project, Tag 093T](https://stacks.math.columbia.edu/tag/093T)
* [Stacks Project, Tag 093J](https://stacks.math.columbia.edu/tag/093J)
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w x

namespace DCAG.ConstantSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-! ### The comparison of Tag 093T (1) -/

section Comparison

variable (Λ : Type w) [CommRing Λ]

/-! ### The sheafification hypotheses are dischargeable -/

section Instances

variable (Λ : Type w) [Ring Λ]

/-- The size shrink that makes the forgetful functor of abelian groups commute with the filtered
colimits over the covers of a site. This is `preservesFilteredColimitsOfSize_of_univLE`, which is
a lemma rather than an instance; supplying it is what makes sheafification of presheaves of
modules available. -/
theorem preservesColimitsOfShape_forget_addCommGrp (Y : C) :
    Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{max u v x}) := by
  have : Limits.PreservesFilteredColimitsOfSize.{max u v, max u v}
      (forget AddCommGrpCat.{max u v x}) :=
    Limits.preservesFilteredColimitsOfSize_of_univLE.{max u v x, max u v x, max u v, max u v} _
  infer_instance

/-- Sheafification of presheaves of `Λ`-modules in a universe containing the site is available on
every site, together with its left exactness. -/
instance hasSheafify_moduleCat : HasSheafify J (ModuleCat.{max u v x} Λ) := by
  have h : ∀ Y : C, Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ
      (forget (ModuleCat.{max u v x} Λ)) := by
    intro Y
    have := preservesColimitsOfShape_forget_addCommGrp.{u, v, x} J Y
    exact Limits.comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{max u v x} Λ) AddCommGrpCat.{max u v x})
      (forget AddCommGrpCat.{max u v x})
  infer_instance

/-- The same for the localized topology on a slice site. -/
instance hasSheafify_over_moduleCat (Y : C) :
    HasSheafify (J.over Y) (ModuleCat.{max u v x} Λ) :=
  hasSheafify_moduleCat.{max u v, v, w, x} (J.over Y) Λ

end Instances

/-! ### The same hypotheses under a universe inequality

The section above is stated at the section universe `max u v x`, which is the shape that
instance search can match when the module universe is built from the site universes. The
same arguments run whenever the section universe merely *dominates* the site universes,
which is the form a universe-polymorphic statement needs: `UnivLE.{max u v, x}` is implied
by `x = max u v x'` but is also available as a hypothesis on its own.
-/

section UnivLEInstances

variable [UnivLE.{max u v, x}]

/-- The forgetful functor of abelian groups commutes with the colimits over the covers of a
site as soon as the section universe dominates the site universes. This generalizes
`preservesColimitsOfShape_forget_addCommGrp` from `max u v x` to the inequality. -/
theorem preservesColimitsOfShape_forget_addCommGrp_of_univLE (Y : C) :
    Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{x}) := by
  have : Limits.PreservesFilteredColimitsOfSize.{max u v, max u v} (forget AddCommGrpCat.{x}) :=
    Limits.preservesFilteredColimitsOfSize_of_univLE.{x, x, max u v, max u v} _
  infer_instance

/-- Weak sheafification of presheaves of abelian groups is available on every site whose
universes the section universe dominates. -/
instance hasWeakSheafify_addCommGrp_of_univLE : HasWeakSheafify J AddCommGrpCat.{x} := by
  have h : ∀ Y : C, Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{x}) :=
    fun Y => preservesColimitsOfShape_forget_addCommGrp_of_univLE J Y
  infer_instance

/-- Sheafification of presheaves of `Λ`-modules, together with its left exactness, on every
site whose universes the module universe dominates. This generalizes `hasSheafify_moduleCat`
from `max u v x` to the inequality. -/
instance hasSheafify_moduleCat_of_univLE (Λ : Type w) [Ring Λ] :
    HasSheafify J (ModuleCat.{x} Λ) := by
  have h : ∀ Y : C, Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ
      (forget (ModuleCat.{x} Λ)) := by
    intro Y
    have : Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{x}) :=
      preservesColimitsOfShape_forget_addCommGrp_of_univLE J Y
    exact Limits.comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{x} Λ) AddCommGrpCat.{x}) (forget AddCommGrpCat.{x})
  exact HasSheafify.mk' J (ModuleCat.{x} Λ) (plusPlusAdjunction J (ModuleCat.{x} Λ))

/-- Sheafification of presheaves of `Λ`-modules commutes with the forgetful functor to types,
on every site whose universes the module universe dominates. -/
instance preservesSheafification_forget_moduleCat_of_univLE (Λ : Type w) [Ring Λ] :
    J.PreservesSheafification (forget (ModuleCat.{x} Λ)) := by
  -- `ModuleCat.hasLimitsOfSize` is a lemma rather than an instance; supplying it is what
  -- unblocks the multicospan limits in Mathlib's `PreservesSheafification` instance.
  have hlim : Limits.HasLimitsOfSize.{max u v, max u v} (ModuleCat.{x} Λ) :=
    ModuleCat.hasLimitsOfSize
  have hcol : ∀ Y : C, Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ
      (forget (ModuleCat.{x} Λ)) := by
    intro Y
    have : Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{x}) :=
      preservesColimitsOfShape_forget_addCommGrp_of_univLE J Y
    exact Limits.comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{x} Λ) AddCommGrpCat.{x}) (forget AddCommGrpCat.{x})
  exact GrothendieckTopology.instPreservesSheafification J (forget (ModuleCat.{x} Λ))

end UnivLEInstances

end Comparison

end DCAG.ConstantSheaf
