/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/QuotientGradedMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.SymmetricToLaurentEpi
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The graded map attached to a quotient by an invertible module

Tag 01O4's datum on a test scheme, and therefore the inverse direction of Tag 0B3V's bijection,
is a homomorphism of graded algebras

  `ψ : Sym(ℰ) ⟶ ⨁_{n ≥ 0} ℒ^{⊗ n}`

whose degree-one part is a given map `q : ℰ ⟶ ℒ`. **This file constructs it, for every module `ℰ`
and every invertible `ℒ` on every scheme, with no cover and no affineness**, and records that it
is the unique such.

It is a composite of two existing homomorphisms and introduces no new mathematics:

* `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraMap q : Sym(ℰ) ⟶ Sym(ℒ)` is the functoriality
  of the symmetric algebra, and
* `DCAG.LineBundle.Situation.symmetricToLaurent : Sym(ℒ) ⟶ ⨁_{n ∈ ℤ} ℒ^{⊗ n}` compares the
  symmetric algebra of an invertible module with its Laurent algebra. That comparison is an
  isomorphism in *every* non-negative degree
  (`DCAG.LineBundle.Situation.isIso_symmetricToLaurent_app_natCast`), which is the content
  `Symⁿ ℒ ≅ ℒ^{⊗ n}` that a reader might otherwise expect to have to prove here.

The second of those is stated for a `DCAG.LineBundle.Situation`, a scheme carrying an
invertible module *together with a structure morphism to a base* used for the relative total
space. The Laurent algebra, the symmetric algebra and the comparison between them do not depend
on that morphism, so `DCAG.RelativeProj.invertibleSituation` supplies it as the identity.

## Main definitions

* `DCAG.RelativeProj.invertibleSituation`: a scheme with an invertible module, read as a line
  bundle situation over itself.

## Implementation notes

**Why the situation's base morphism is the identity.** `DCAG.LineBundle.Situation` bundles
`X`, a base `S`, a morphism `f : X ⟶ S` and the invertible module `L`. Of the four, only `X` and
`L` occur in `Situation.symmetricAlgebra`, `Situation.laurentAlgebra` and
`Situation.symmetricToLaurent`; `f` is what the *total space* of the line bundle is taken
relative to. Taking `S := X` and `f := 𝟙 X` therefore changes none of the three, and
`invertibleSituation_symmetricAlgebra` below is `rfl`, so no transport is introduced at any call
site.

**The degree index is `ℤ`.** `SheafOfModules.GradedAlgebra` is graded by `ℤ` and the Laurent
algebra is genuinely two-sided, while `Sym(ℰ)` vanishes below degree zero. The map therefore
exists in every integer degree and is zero in the negative ones
(`quotientGradedMap_app_eq_zero`); a consumer wanting Tag 01O4's `⨁_{n ≥ 0}` reads off the
non-negative components, as `DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra`
does with `sectionPieces`.

**No quasi-coherence is needed, and none is assumed.** The universal property of the symmetric
algebra of a sheaf of modules,
`AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra`, holds over an arbitrary
base for an arbitrary module, and the Laurent algebra needs only invertibility of `ℒ`.
Quasi-coherence of `ℰ` is what the *projective bundle* of `ℰ` needs in order to exist, not what
this map needs, so it is left to the consumer.

No `@[stacks]` attribute is attached. Tag 01O4 is the representability assertion and Tag 0B3V the
bijection; this file supplies one input of the datum those are stated about and asserts neither.
Tag 01CG's symmetric algebra and Tag 01CU's tensor powers are registered where they are built.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules (symmetricAlgebra symmetricAlgebraGen)
open SheafOfModules.GradedAlgebra (UnitalHom)

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- **A scheme carrying an invertible module, read as a line bundle situation over itself.** The
structure morphism is the identity: the symmetric algebra, the Laurent algebra and the comparison
between them do not involve it, so this choice is invisible downstream. -/
def invertibleSituation : DCAG.LineBundle.Situation.{u} where
  X := X
  S := X
  f := 𝟙 X
  L := L

/-- The underlying scheme of `invertibleSituation L` is `X`. -/
@[simp]
theorem invertibleSituation_X : (invertibleSituation L).X = X := rfl

/-- The invertible module of `invertibleSituation L` is `L`. -/
@[simp]
theorem invertibleSituation_L : (invertibleSituation L).L = L := rfl

end DCAG.RelativeProj

end
