/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/SymmetricAlgebraAffinePieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.AffineChartSections
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise

/-!
# The affine-open sections of the homogeneous pieces of `Sym(E)`

The library carries two presheaves of sectionwise symmetric powers:
`DCAG.SymGraded.siteGradedPiece`, used by the `DCAG.SymGraded` development of
`Sym(E)` on a scheme, and `PresheafOfModules.symPowInt`, used by
`PresheafOfModules.symmetricAlgebraSheafify` and hence by
`AlgebraicGeometry.Scheme.Modules.symmetricAlgebra`. This file records that **they are the same
presheaf of modules, on the nose**, and reads the affine-chart computation of the first one off as
a statement about the homogeneous pieces of the second.

## Main results

* `AlgebraicGeometry.Scheme.Modules.bijective_symmetricAlgebra_sheafifyUnit_of_isAffineOpen`:
  **the sheafification unit is bijective on the sections of the degree-`n` piece of `Sym(E)` over
  an affine open**, for `E` quasi-coherent.

## Implementation notes

The equality of the two presheaves is what makes
`DCAG.SymGraded.bijective_sheafifyUnit_app_of_isAffineOpen` — which is stated for
`siteGradedPiece` — applicable to the pieces of
`AlgebraicGeometry.Scheme.Modules.symmetricAlgebra`, whose degree-`n` piece is the sheafification
of `PresheafOfModules.symPowInt n E.val` by `PresheafOfModules.symmetricAlgebraSheafify_piece`.
The two spellings of the symmetric power are therefore crossed exactly once, here, and by the
type ascription in the statement of
`bijective_symmetricAlgebra_sheafifyUnit_of_isAffineOpen`; nothing downstream has to mention
`siteGradedPiece`.

**What this is for.** It is the degreewise input to the ring of sections of the *ungraded*
realization over an affine open, i.e. to
`Γ(V, Sym(E)) = Sym_{Γ(X, V)}(Γ(E, V))` and hence to finite presentation of the algebra sheaf
`AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf`. What is still missing for that is
bijectivity of `DCAG.GradedAlgebra.totalUnit` over an affine open — the identification of the
sections of the sheafification of the objectwise direct sum with the direct sum of the sections,
which is `DCAG.SheafOfModules.preservesCoproducts_evaluation_of_isCompact` (Tag 01AI) combined
with `DCAG.RelativeSpec.gradedCoprodIsoUnderlyingModule`, and which is not assembled anywhere.

**No `@[stacks]` tag.** The affine-chart computation is `DCAG.SymGraded`'s, and the tag
discussion in the module docstring of
`SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.AffineChartSections` applies unchanged:
nothing here is Tag 01CG's assertion.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01AI](https://stacks.math.columbia.edu/tag/01AI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open PresheafOfModules

universe v u w

namespace AlgebraicGeometry.Scheme.Modules

universe u'

variable {X : Scheme.{u'}} (E : SheafOfModules.{u'} X.ringCatSheaf) [E.IsQuasicoherent]
  {V : X.Opens}

/-- **The sheafification unit is bijective on the sections of the degree-`n` piece of `Sym(E)`
over an affine open**, for `E` quasi-coherent: this is
`DCAG.SymGraded.bijective_sheafifyUnit_app_of_isAffineOpen`, stated for
`PresheafOfModules.symPowInt` rather than for `DCAG.SymGraded.siteGradedPiece`. -/
theorem bijective_symmetricAlgebra_sheafifyUnit_of_isAffineOpen (hV : IsAffineOpen V) (n : ℤ) :
    Function.Bijective (PresheafOfModules.Hom.app
      (sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
        (PresheafOfModules.symPowInt n E.val)) (op V)) :=
  DCAG.SymGraded.bijective_sheafifyUnit_app_of_isAffineOpen E hV n

end AlgebraicGeometry.Scheme.Modules

end
