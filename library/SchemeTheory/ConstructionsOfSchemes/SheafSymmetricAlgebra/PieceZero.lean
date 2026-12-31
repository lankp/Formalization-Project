/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/PieceZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras

/-!
# The degree-zero piece of `Sym(E)` is the structure sheaf

`AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X E` is the degreewise sheafification of the
sectionwise symmetric algebra of an `𝒪_X`-module `E`. Its degree-zero piece is the sheafification
of `U ↦ Sym⁰_{𝒪(U)}(E(U))`, and that presheaf is the free presheaf of rank one; sheafification
carries the free presheaf of rank one to the free *sheaf* of rank one. **So the degree-zero piece
of `Sym(E)` is the structure sheaf, and the identification carries the unit of `Sym(E)` to `1`.**

This is the degree-zero comparison that the `Not done here` section of
`StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/ProjComparison.lean` records as owed, in the
form a consumer of the graded ring of sections needs it: the structure map
`Γ(X, U) →+* Γ(Sym(E), U)₀` of
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.strHom` is `r ↦ r • 1`, so
knowing the degree-zero piece and the unit pins that map down.

## Main definitions

* `DCAG.SymGraded.pieceZeroIso`: **the degree-zero piece of `Sym(E)` is the structure
  sheaf.**

## Implementation notes

`PresheafOfModules.symPow 0 E.val` and `DCAG.SymGraded.siteGradedPiece E.val 0` are the same
presheaf of modules by `rfl` — both are `U ↦ Sym⁰_{𝒪(U)}(E(U))` with the semilinear base changes
of the restriction maps of `E` — so the sectionwise lemmas of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean` apply
to the pieces of
`Scheme.Modules.symmetricAlgebra` with no comparison in between.

The naturality step of `pieceZeroIso_hom_one` names its sheafification map explicitly. Left as
an implicit argument it is a metavariable when the rewrite's instances are synthesized, and
`Presheaf.IsLocallyInjective` for the identity is then not found, although it is found as soon as
the map is given.

## References

* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

universe u v w

namespace DCAG.SymGraded

/-! ### The degree-zero piece on a scheme -/

variable {X : Scheme.{u}} (E : X.Modules)

/-- **The degree-zero piece of `Sym(E)` is the structure sheaf.** The zeroth sectionwise
symmetric power is the free presheaf of rank one, and sheafification carries that to the free
sheaf of rank one. -/
def pieceZeroIso :
    (Scheme.Modules.symmetricAlgebra X E).piece 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (PresheafOfModules.symPowZeroIso E.val).symm ≪≫
    PresheafOfModules.sheafificationObjUnitIso (𝟙 X.ringCatSheaf.obj)

end DCAG.SymGraded

end
