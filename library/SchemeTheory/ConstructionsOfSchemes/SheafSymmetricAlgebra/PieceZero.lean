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
sectionwise symmetric algebra of an `𝒪_X`-module `E`. Its degree-zero piece is the sheafification of
`U ↦ Sym⁰_{𝒪(U)}(E(U))`, a free presheaf of rank one. So it is isomorphic to the structure sheaf.

## Main definitions

* `DCAG.SymGraded.pieceZeroIso`: the isomorphism of the degree-zero piece of `Sym(E)` with the
  structure sheaf.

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
