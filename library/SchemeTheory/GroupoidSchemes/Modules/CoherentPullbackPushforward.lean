/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/CoherentPullbackPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.AlgebraFibreProductQcoh.Basic
public import Mathlib.Algebra.Category.Grp.EpiMono
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import SchemeTheory.Schemes.QcohLimits.Basic
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.SheavesOfModules.Quasicoherent

/-!
# Coherence of a fibre product of a module with the pushforward of a coherent submodule

Let `f : Y ⟶ X` be a flat, surjective, quasi-compact and quasi-separated morphism of locally
Noetherian schemes, let `F` be a quasi-coherent module on `X`, and let `G ⊆ f^*F` be a coherent
submodule. Then the fibre product of the unit `F ⟶ f_* f^* F` of the pullback-pushforward
adjunction with `f_* G ⟶ f_* f^* F` is coherent on `X`.

Quasi-coherence of that fibre product is formal and is supplied by
`DCAG.AlgebraicGeometry.AlgebraFibreProduct.isQuasicoherent_fibreProductModules`: the fibre
product of two morphisms into a common target is the kernel of the difference out of the
biproduct, and quasi-coherence is stable under biproducts, pullbacks, pushforwards along
quasi-compact quasi-separated morphisms and kernels. Finite type is the only place flatness is
used: pulling the fibre product back along `f` exhibits it as a submodule of `G`, which is
coherent, and `f` being flat the pullback functor is left exact, so the comparison morphism is
still a monomorphism. Finite type then descends along the fpqc covering `{f}` (Stacks 05AZ), and
coherence for a locally Noetherian scheme is quasi-coherence together with finite type
(Stacks 01XZ).

## Main results

* `AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat`: module pullback along a
  flat morphism of schemes is left exact.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 05AZ](https://stacks.math.columbia.edu/tag/05AZ)
* [Stacks Project, Tag 07TT](https://stacks.math.columbia.edu/tag/07TT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- Module pullback along a flat morphism of schemes is left exact: on underlying ringed spaces
it is the module pullback of a flat morphism of ringed spaces. -/
theorem preservesFiniteLimits_modulesPullback_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    PreservesFiniteLimits (Scheme.Modules.pullback f) :=
  preservesFiniteLimits_modulePullback_of_isFlat f.toLRSHom.toShHom
    fun x => Flat.stalkMap f x

end AlgebraicGeometry

end
