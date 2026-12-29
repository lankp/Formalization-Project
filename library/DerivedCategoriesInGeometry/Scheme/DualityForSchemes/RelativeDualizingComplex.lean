/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizingComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Algebras
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional

/-!
# Relative dualizing complexes

Let `f : X ⟶ S` be flat and locally of finite presentation and let `W ⊆ X ×_S X` be an open
through which the relative diagonal factors as a closed immersion `Δ : X ⟶ W`. A relative
dualizing complex is a pair `(K, ξ)` consisting of an object `K` of `D(𝒪_X)` and a map
`ξ : Δ_*𝒪_X ⟶ L pr₁^*K|_W` in `D(𝒪_W)` such that `K` is `S`-perfect and `ξ` identifies
`Δ_*𝒪_X` with `R SheafHom_{𝒪_W}(Δ_*𝒪_X, L pr₁^*K|_W)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.DiagonalOpen` is an open `W ⊆ X ×_S X` together with the
  factorization of the relative diagonal through it as a closed immersion.
* `AlgebraicGeometry.Scheme.Hom.DiagonalOpen.diagonalAction` is the map
  `Δ_*𝒪_X ⟶ R SheafHom_{𝒪_W}(Δ_*𝒪_X, L pr₁^*K|_W)` that `ξ` defines.
* `AlgebraicGeometry.Scheme.Hom.IsRelativeDualizingComplex` is the property of being a relative
  dualizing complex, with `S`-perfectness read against a family `Dten` of derived tensor
  certificates. It is a generalisation of Stacks 0E2T, which it equals at a genuine family
  (`AlgebraicGeometry.Scheme.Hom.isRelativeDualizingComplex_iff_isRelativeDualizingPair`);
  Stacks 0E2T itself is `AlgebraicGeometry.Scheme.Hom.IsRelativeDualizingPair`.

## Implementation notes

The second condition of the source is a condition on `ξ`, not the assertion that some
isomorphism exists, so it needs the morphism that `ξ` induces. `Δ_*𝒪_X` is a sheaf of
`𝒪_W`-algebras, and that morphism is the image of its derived multiplication followed by `ξ`
under the tensor–internal-hom bijection of Stacks 08DI.

`L pr₁^*K|_W` is the derived pullback along the composite `W → X ×_S X → X`: restriction to an
open is pullback along its open immersion, so the composite is the source's `L pr₁^*K|_W`. The
module categories of `D(𝒪_W)` used by relative perfectness, by the derived pullback and by the
derived internal hom agree on the nose, so no comparison isomorphism intervenes.

The open `W` is a parameter, as in the source, which fixes it before speaking of the pair; the
type of `ξ` mentions it. That the condition does not depend on the choice of `W` is a theorem
about the notion and is not part of the definition.

## References

* [Stacks Project, Definition 48.28.1 (Tag 0E2T)](https://stacks.math.columbia.edu/tag/0E2T)
* [Stacks Project, Definition 36.35.1 (Tag 0DI0)](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite StrictlyPerfect

universe d' u

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- An open `W ⊆ X ×_S X` through which the relative diagonal `Δ_{X/S} : X ⟶ X ×_S X` factors
as a closed immersion `Δ : X ⟶ W`. -/
structure DiagonalOpen where
  /-- The open subscheme `W` of `X ×_S X`. -/
  W : Scheme.{u}
  /-- The open immersion exhibiting `W` as an open of `X ×_S X`. -/
  ι : W ⟶ Limits.pullback f f
  /-- `ι` is an open immersion. -/
  isOpenImmersion : IsOpenImmersion ι
  /-- The factorization `Δ : X ⟶ W` of the relative diagonal. -/
  diag : X ⟶ W
  /-- `Δ` is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion diag
  /-- `Δ` followed by the open immersion is the relative diagonal of `f`. -/
  fac : diag ≫ ι = Limits.pullback.diagonal f

namespace DiagonalOpen

variable {f} (D : DiagonalOpen f)

/-- The first projection restricted to `W`, that is `pr₁|_W : W ⟶ X`. -/
abbrev proj : D.W ⟶ X := D.ι ≫ Limits.pullback.fst f f

/-! The universes of the site `Opens W` and of the sections of `𝒪_W` coincide, so the
additivity of the tensor product and the existence of the total tensor complexes are named
rather than synthesized: the search would have to solve `max ?u ?v =?= u` with both unknown. -/

end DiagonalOpen

end AlgebraicGeometry.Scheme.Hom

end
