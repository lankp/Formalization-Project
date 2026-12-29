/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelPairOpenExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.EtaleRelationChart
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.OpenCover
public import SchemeTheory.GroupoidSchemes.EquivalenceRelation.ExtensionAlongOpen
public import SchemeTheory.GroupoidSchemes.EquivalenceRelation.Slice
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The étale equivalence relation extending the kernel pair of an étale map from an open

Let `V` be an object of the big fppf site of `S`, let `j : W ⟶ V` be an open immersion of
objects of the site, and let `p : W ⟶ X` be an étale morphism to a presheaf `X` whose kernel pair
is represented by `q₁, q₂ : Q ⟶ W`. Glueing `V` to `Q` along the diagonal copy of `W` gives an
object `R` of the site with two morphisms `t, s : R ⟶ V`, the identity on `V` and `q₁ ≫ j`,
resp. `q₂ ≫ j`, on `Q`. This file proves that `(t, s)` is an étale equivalence relation on `V`,
so that by Stacks 02WW its quotient is an algebraic space.

It is the relation `R_i = V_i ⊔_{W_i} (W_i ×_{U_i} W_i)` on `V_i` of the proof of absolute
Noetherian approximation for algebraic spaces, Stacks 07SU, with `X = U_i`.

## Implementation notes

The kernel pair is a kernel pair of presheaves on the site, so its universal property only sees
objects of the site; the equivalence relation of Stacks 022P is one of schemes over `S`, tested
against all schemes. The two are connected by testing against the universal objects, which do
lie in the site: joint monicity is the equality of the two projections of the scheme
`Q ×_{W ×_S W} Q`, and transitivity is a lift on `Q ×_W Q`; both are fibre products of objects of
the site, hence objects of the site by Stacks 000R.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 022P](https://stacks.math.columbia.edu/tag/022P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

local notation "F" => BigFppfOver.toScheme B S hS

end Space

end AlgebraicGeometry

end
