/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/LocallySplitShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.RestrictFree
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.LocallyFree
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A short exact sequence with finite locally free quotient splits locally

Let `X` be a scheme and let `0 → ℰ → ℱ → 𝒢 → 0` be a short exact sequence of `𝒪_X`-modules
with `𝒢` finite locally free. Then every point of `X` has an open neighbourhood `U` over which
the sequence splits: the restricted sequence carries a `CategoryTheory.ShortComplex.Splitting`,
that is, a section `𝒢|_U ⟶ ℱ|_U` of the surjection together with the retraction
`ℱ|_U ⟶ ℰ|_U` it determines. Only a *local* splitting can be expected, because the lift of a
section of `𝒢` through the surjection exists only locally.

The argument is the standard one. Near a point `𝒢` is free on a finite index set, so it has
finitely many sections over an open `V` forming a basis; the surjection `ℱ ⟶ 𝒢` is surjective on
stalks, so each of those sections lifts over a neighbourhood of the point, and the finitely many
neighbourhoods obtained can be intersected. Over the resulting open `U` the universal property of
the free module turns the lifted sections into a morphism `𝒢|_U ⟶ ℱ|_U` splitting the surjection,
and the retraction comes for free from
`CategoryTheory.ShortComplex.Splitting.ofExactOfSection`, since restriction along an open
immersion is exact.

## Main results

* `AlgebraicGeometry.Scheme.Modules.shortExact_map_restrictFunctor`: restriction of modules along
  an open immersion preserves short exactness.

## Implementation notes

The lifted sections are assembled into a morphism out of the free module not over the open
subscheme `U` but over `X`, through the adjunction
`AlgebraicGeometry.Scheme.Modules.restrictAdjunction` between restriction and pushforward: a
morphism `(free I)|_U ⟶ ℱ|_U` is a morphism `free I ⟶ (U.ι)_*(ℱ|_U)`, and the latter is a family
of global sections of `(U.ι)_*(ℱ|_U)`, i.e. of sections of `ℱ` over the opens `U ⊓ V`. Phrased
this way the equation to be checked compares two families of *global* sections of `𝒢`, so the
trivialisation of `𝒢` never has to be transported to a smaller open; the unit of the adjunction
is restriction of sections, which
`AlgebraicGeometry.Scheme.Modules.restrictAdjunction_unit_app_app` computes definitionally.

Restriction to an open is spelled `AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι`, the
form with the best definitional behaviour: `Γ(M.restrict f, W)` is `Γ(M, f ''ᵁ W)` by `rfl`.
Restricting to an open of an open subscheme produces a restriction along the composite open
immersion rather than along the inclusion of an open of `X`; the two are compared through
`AlgebraicGeometry.Scheme.Hom.isoOpensRange`, by transporting the splitting along an isomorphism
of restriction functors rather than by transporting the trivialisation.

The germ lemmas are stated for presheaves of abelian groups on a topological space because the
underlying presheaf of a sheaf of modules is one, and because the intersection of finitely many
opens is where the finiteness of the rank is used:
`TopologicalSpace.Opens.coe_iInf` needs a finite index type.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-! ### Germs of finite families of sections -/

variable {X : Scheme.{u}}

/-! ### Restriction along an open immersion is exact -/

/-- **Restriction of modules along an open immersion preserves short exactness.** Restriction
preserves finite limits, hence monomorphisms and exactness, and is a left adjoint, hence
preserves epimorphisms. -/
theorem shortExact_map_restrictFunctor {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    (S.map (restrictFunctor j)).ShortExact := by
  have hcol : PreservesColimitsOfSize.{u, u} (restrictFunctor j) :=
    (Adjunction.ofIsLeftAdjoint (restrictFunctor j)).leftAdjoint_preservesColimits
  have hlim := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (restrictFunctor j)).1 inferInstance S hS
  have hepi := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (restrictFunctor j)).1 inferInstance S hS
  exact { exact := hlim.1, mono_f := hlim.2, epi_g := hepi.2 }

end AlgebraicGeometry.Scheme.Modules

end
