/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentAdicPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentAdicSystem
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# Pullback of coherent adic systems on an algebraic space

Let `f : X' ⟶ X` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`, let `𝓘 ⊆ 𝒪_X` be a sheaf of ideals on the small étale ringed site of `X` and let
`𝓘' = f⁻¹𝓘 · 𝒪_{X'}`.  Termwise pullback of an inverse system of `𝒪_X`-modules is again an
adic system, so it defines a functor

`f^* : Coh(X, 𝓘) ⟶ Coh(X', 𝓘')`,

and that functor is right exact.  This is the algebraic-spaces counterpart of the scheme-level
`DCAG.Coherent.coherentAdicPullback`
(`StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/Pullback.lean`).

The transport of the three defining conditions of a coherent adic system is carried out once,
for an arbitrary functor `L : Mod(𝒪_X) ⥤ Mod(𝒪_{X'})` which preserves cokernels, carries
coherent modules to coherent modules, and is compatible with ideal-power multiples in the sense
of `AlgebraicGeometry.Space.IdealPowerMultipleCompatible`; the pullback of Stacks 03LU is the
instantiation.  Annihilation by `𝓘 ⁿ⁺¹` becomes annihilation by `𝓘' ⁿ⁺¹`, and — `L` being right
exact — the quotient presentation `E_n = E_{n+1} / 𝓘 ⁿ⁺¹ E_{n+1}` is carried to
`L E_n = L E_{n+1} / 𝓘' ⁿ⁺¹ L E_{n+1}`.

Right exactness is the source's argument, with the two inputs the unconditional part of this
tree already supplies: cokernels in `Coh(X, 𝓘)` are the levelwise ones
(`AlgebraicGeometry.Space.preservesColimitParallelPairι`) and pullback of modules preserves all
colimits, being a left adjoint (`AlgebraicGeometry.Space.modulePullbackAdjunction`).  So the
composite of `f^*` with the inclusion of `Coh(X', 𝓘')` preserves finite colimits, and that
inclusion reflects them.

## Implementation notes

### No tag is placed

The scheme-level statement is [Stacks Project, Tag 0887], which is about Noetherian *schemes*;
the algebraic-spaces statement is clause (3) of [Stacks Project, Tag 089P].  Neither tag is
claimed here.  0887 is a scheme-level tag, and 089P (3) asserts in addition that `f^*` is
*exact* when `f` is flat, which is not proved here.  Neither kernels nor the abelian structure
are the obstruction any more: on a Noetherian algebraic space `Coh(X, 𝓘)` has kernels by
`AlgebraicGeometry.Space.hasKernels_coherentAdicSystems` and is abelian by
`AlgebraicGeometry.Space.abelian_coherentAdicSystems`, so exactness of a short complex in
`Coh(X, 𝓘)` is a statement with no side condition.  What is missing is the left exactness
itself: the kernel in `Coh(X, 𝓘)` is not the levelwise kernel, so preservation of kernels by
`f^*` does not follow from flatness of `f` termwise, and flatness enters nowhere below.  What is
proved here is therefore an untagged prerequisite of 089P (3), as is the right exactness of
0887 at scheme level.

### The two hypotheses carried, and why

The scheme-level construction has two inputs for free which this tree does not have at the level
of algebraic spaces, and both are carried as hypotheses rather than quietly assumed:

* **Compatibility with ideal-power multiples.**  `IdealPowerMultipleCompatible` is the
  algebraic-spaces form of `DCAG.Algebraization.pullback_idealPowerMultiple_comp_eq_zero_iff`:
  a morphism out of `f^*M` kills the image of `f^*(𝓘 ⁿ M)` exactly when it kills
  `𝓘' ⁿ (f^*M)`.  It is the statement that `𝓘'` *is* the inverse image ideal `f⁻¹𝓘 · 𝒪_{X'}`,
  in the only form the construction uses.  The intended instance of `𝓘'` is
  `AlgebraicGeometry.Space.pullbackIdealImage`, the image of `f^*𝓘 ⟶ 𝒪_{X'}`, which is defined
  for an arbitrary `f`; `AlgebraicGeometry.Space.pullbackIdealSubsheaf` is the same ideal
  described through base-changed charts and is available only for a representable `f`.

  One half of the equivalence is proved, as
  `AlgebraicGeometry.Space.modulePullback_map_idealPowerMultiple_ι_comp_eq_zero`
  (`StacksFrontier.AlgebraicGeometry.Spaces.PullbackIdealPowerCompatible`): a morphism killing
  `𝓘' ⁿ (f^*M)` kills the image of `f^*(𝓘 ⁿ M)`, which needs only that the unit of `f^* ⊣ f_*`
  is `𝒪_X`-linear.  The other half needs, in addition, that the sections of `f^*M` are locally
  on an étale chart combinations of unit images of sections of `M`; that local generation
  statement *is* now available, as
  `AlgebraicGeometry.Space.spanSieve_modulePullbackUnitSections_mem`
  (`StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackUnitGeneration`).  What is still missing
  is a *common
  chart*: the generators of `𝓘' ⁿ` and the unit sections generating `f^*M` arrive on the charts
  of different chart diagrams, and the identity that multiplies them,
  `AlgebraicGeometry.Space.modulePullbackUnitSection_smul`, is about one chart diagram.  So the
  equivalence is still not proved here and the compatibility is still a hypothesis.

* **Preservation of coherence.**  Coherence on an algebraic space is quasi-coherence on the small
  étale ringed site together with coherence on that site (`AlgebraicGeometry.Space.IsCoherent`).
  Pullback preserves the first only under the inverse-image hypothesis
  `AlgebraicGeometry.Space.HasLocalInverseImagePresentations` of Stacks 03GA, and this tree has
  no statement at all about pullback and `SheafOfModules.IsCoherentOnSite`.  So preservation of
  coherence is a hypothesis too.

Neither hypothesis touches right exactness: `AlgebraicGeometry.Space.coherentAdicMap_rightExact`
needs only that `L` preserves finite colimits, which for the pullback of Stacks 03LU is its
adjunction.

### Why the transport is stated for a general functor

`AlgebraicGeometry.Space.isCoherentAdicSystem_map` mentions no morphism of algebraic spaces: the
argument uses only that `L` preserves cokernels and is compatible with ideal-power multiples, as
at the scheme level.  Stating it that way keeps the two hypotheses above in one place and makes
the pullback case a single instantiation.

## References

* [Stacks Project, Tag 089P](https://stacks.math.columbia.edu/tag/089P)
* [Stacks Project, Tag 0887](https://stacks.math.columbia.edu/tag/0887)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The pullback functor -/

section Pullback

variable {X X' : AlgebraicSpaces B S hS} (f : X' ⟶ X)

/-- Pullback of `𝒪`-modules along a morphism of algebraic spaces preserves all colimits: it is
the left adjoint of the adjunction of Stacks 03LU. -/
theorem preservesColimits_modulePullback :
    PreservesColimitsOfSize.{u, u + 1} (modulePullback B S hS f) :=
  (modulePullbackAdjunction B S hS f).leftAdjoint_preservesColimits

/-- Pullback of `𝒪`-modules along a morphism of algebraic spaces preserves finite colimits. -/
theorem preservesFiniteColimits_modulePullback :
    PreservesFiniteColimits (modulePullback B S hS f) :=
  have := preservesColimits_modulePullback B S hS f
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- Pullback of `𝒪`-modules along a morphism of algebraic spaces preserves zero morphisms: it is
a left adjoint. -/
theorem preservesZeroMorphisms_modulePullback :
    (modulePullback B S hS f).PreservesZeroMorphisms :=
  have : (modulePullback B S hS f).IsLeftAdjoint :=
    ⟨_, ⟨modulePullbackAdjunction B S hS f⟩⟩
  inferInstance

end Pullback

end AlgebraicGeometry.Space

end
