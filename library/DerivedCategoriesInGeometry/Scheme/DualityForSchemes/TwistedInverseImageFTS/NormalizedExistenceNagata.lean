/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/NormalizedExistenceNagata.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NagataFormalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NormalizedExistence

/-!
# Normalized dualizing complexes for the upper shriek functors of Nagata compactifications

In Situation [Stacks, Tag 0AU4] (`S` Noetherian with a dualizing complex `ω_S^•`), for `X` of
finite type over `S` and the upper shriek functors `f^!` of Nagata compactifications
(`DCAG.Duality.UpperShriek.nagata`): a dualizing complex normalized relative to `ω_S^•` and a
finite covering of `X` by opens separated over `S` exists ([Stacks, Tag 0AU9]), is unique up to
unique isomorphism ([Stacks, Tag 0AU7]) and does not depend on the covering
([Stacks, Tag 0AU8]); this defines the dualizing complex `ω_X^•` normalized relative to `ω_S^•`
([Stacks, Tag 0AUA]).

## Main results

* `DCAG.Duality.normalizedDualizingComplex`: [Stacks, Tag 0AUA].

## References

* [Stacks Project, Tag 0AU7](https://stacks.math.columbia.edu/tag/0AU7)
* [Stacks Project, Tag 0AU8](https://stacks.math.columbia.edu/tag/0AU8)
* [Stacks Project, Tag 0AU9](https://stacks.math.columbia.edu/tag/0AU9)
* [Stacks Project, Tag 0AUA](https://stacks.math.columbia.edu/tag/0AUA)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u w

namespace DCAG.Duality

/-- **[Stacks, Tag 0AUA]** Let `S` be Noetherian with a dualizing complex `ω_S^•` and `X` of finite
type over `S`. The dualizing complex `ω_X^•` normalized relative to `ω_S^•`: a complex on `X` with
isomorphisms `α_W : ω_X^•|_W ≅ (W → S)^! ω_S^•` for every open `W` separated over `S`,
compatible with restriction. It is unique up to unique isomorphism
(`DCAG.Duality.NormalizedOnOpens.existsUnique_iso_ofCompactifications`) and normalized relative
to `ω_S^•` and every finite covering of `X` by opens separated over `S`
(`DCAG.Duality.NormalizedOnOpens.toNormalized`). -/
@[stacks 0AUA]
def normalizedDualizingComplex {X S : Scheme.{u}} {p : X ⟶ S}
    (hp : IsFiniteTypeOverNoetherian p) (ωS : quasiCoherentDerivedCategoryPlusOfModel S)
    (hωS : haveI := hp.base_noetherian; IsDualizingComplex ωS.obj.obj) :
    NormalizedOnOpens UpperShriek.nagata hp ωS :=
  normalizedDualizingComplexOfCompactifications nagataCompactification hp ωS hωS

end DCAG.Duality
