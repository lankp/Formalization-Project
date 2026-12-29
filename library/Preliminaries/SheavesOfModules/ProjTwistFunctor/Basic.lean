/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist

/-!
# The twist on `Proj 𝒜` as a functor

`AlgebraicGeometry.ProjectiveSpectrum.Proj.twistSheafOfModules 𝒜 ℱ d` is the twist `ℱ(d)` of an
`𝒪_{Proj 𝒜}`-module by the `d`-th twisting sheaf, defined as the tensor product sheaf
`ℱ ⊗_{𝒪} 𝒪(d)`. As defined it is a *function* of the module, with no action on morphisms; this
file promotes it to a functor

`DCAG.AlgebraicGeometry.ProjTwistFunctor.twistFunctor 𝒜 d : Mod(𝒪_{Proj 𝒜}) ⥤ Mod(𝒪_{Proj 𝒜})`

whose object map is `twistSheafOfModules 𝒜 · d` **on the nose**, and records its exactness.

That functor, together with a `CategoryTheory.Functor.PreservesZeroMorphisms` instance and
preservation of short exact sequences, is the input that
`DCAG.HighTwistDevissage.exists_isZero_hgroup_twist_of_descending_devissage` names as missing;
`StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/Devissage.lean` instantiates the dévissage
engine with it.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistFunctor.projRingSheaf`: the sheaf of rings `𝒪_{Proj 𝒜}`
  over which the twists are modules, in the spelling
  `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistSheafOfModules` uses.

## Implementation notes

**The functor is not built by hand.** `twistSheafOfModules 𝒜 ℱ d` is the bifunctor
`DCAG.SheafOfModules.Tensor.sheafTensor` evaluated at `ℱ` and the twisting sheaf, and its flip
evaluated at the twisting sheaf is already that tensor product as a functor in its first
variable. The two agree by `rfl`, so `twistFunctor_obj` needs no transport and the dévissage
engine can be instantiated with hypotheses phrased in `twistSheafOfModules` directly. Building
the functor by hand instead would have produced a second notion of the twist, with a bridge
isomorphism between them and every downstream statement having to choose a side.

**Why invertibility of `𝒪(d)` is a hypothesis and not a theorem.** For a graded ring that is
not generated in degree one, `𝒪_{Proj 𝒜}(d)` is genuinely not invertible, so short exactness of
the twist cannot be unconditional. What the repository has towards discharging the hypothesis is
`DCAG.AlgebraicGeometry.CommonDegreeTwist.isInvertible_restrict_twistingSheaf_mul_degree`,
which gives invertibility of the twist *restricted along an open immersion* `Y.ι` for an open
`Y` carrying a cover by standard opens of a common degree; transporting that to `Y = ⊤` is the
step not taken here.

**Where `preservesFiniteColimits_twistFunctor` gets `Sheaf J CommRingCat`.** Right exactness is
stated in `library/Preliminaries/SheavesOfModules/ProjTwistFunctor/TensorExact.lean` for a sheaf of
*commutative* rings rather than for a presheaf with the sheaf condition on its `RingCat`
composite, because [Stacks, Tag 05NB] is. On `Proj` that costs nothing:
`AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf 𝒜` is already a
`CategoryTheory.Sheaf` of commutative rings, and `projRingSheaf` is its image under
`CategoryTheory.sheafCompose`.

No tag attribute is attached: Tag 01MN is the twist itself and already carries its attribute at
`AlgebraicGeometry.ProjectiveSpectrum.Proj.twistSheafOfModules`; the functoriality and exactness
recorded here are the statement of no tag.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 05ND](https://stacks.math.columbia.edu/tag/05ND)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

namespace DCAG.AlgebraicGeometry.ProjTwistFunctor

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]

/-- The sheaf of rings `𝒪_{Proj 𝒜}`: the structure sheaf of `Proj 𝒜` with its commutativity
forgotten, which is the ring sheaf over which
`AlgebraicGeometry.ProjectiveSpectrum.Proj.twistSheafOfModules` takes its modules. -/
abbrev projRingSheaf (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    Sheaf (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒜)) RingCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒜))
    (forget₂ CommRingCat.{u} RingCat.{u})).obj
    (ProjectiveSpectrum.Proj.structureSheaf 𝒜)

end DCAG.AlgebraicGeometry.ProjTwistFunctor

end
