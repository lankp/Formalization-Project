/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerCoherent
public import Preliminaries.Tags.Attribute
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Preliminaries.CohomologyOfSheaves.RestrictExact

/-!
# The graded pieces of the symmetric algebra of a coherent module

On a locally Noetherian scheme, every graded piece of the symmetric algebra of a coherent module
is coherent.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isCoherent_symmetricAlgebra_piece`: the graded pieces of
  $\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{F})$ are coherent.

## Implementation notes

The symmetric algebra is AxiomMath's `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra`.  In
positive degrees the statement is `DCAG.SheafOfModules.isCoherent_symmetricPower` (Stacks 01CK);
the piece of degree `0` is the structure sheaf (`symmetricAlgebraPieceZeroIso`), coherent by
`DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent`, and the pieces of negative
degree are
zero (`isZero_symmetricAlgebra_piece`).

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 5.1.

## Tags

symmetric algebra, coherent module
-/

public section

universe u

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (F : X.Modules)

/-- **Notation 5.1** (`not:graded_sym_modules`), the coherence of the graded pieces: on a locally
Noetherian scheme, every graded piece of the symmetric algebra of a coherent module is coherent.

Source statement: "By [Tags 00DM and 01CF], each graded piece is coherent and its formation
commutes with pullback."  The statement here is the coherence; the compatibility with pullback is
AxiomMath's `DCAG.RingedSpace.pullbackSymmetricPieceIso` (Stacks 01CI). -/
@[paper Lan26l "not:graded_sym_modules" "coherent pieces"]
theorem isCoherent_symmetricAlgebra_piece [IsLocallyNoetherian X] [hF : F.IsCoherent] (n : ℤ) :
    ((symmetricAlgebra X F).piece n).IsCoherent := by
  have := isWeakSerreClass_coherentModules X
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · exact ObjectProperty.prop_of_isZero (P := fun M : X.Modules ↦ M.IsCoherent)
      (isZero_symmetricAlgebra_piece X F n hn)
  · exact ObjectProperty.prop_of_iso (P := fun M : X.Modules ↦ M.IsCoherent)
      (symmetricAlgebraPieceZeroIso X F).symm
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X)
  · lift n to ℕ using hn.le
    have : SheafOfModules.IsCoherent (R := structureSheafRing X.toRingedSpace) F := hF
    exact ObjectProperty.prop_of_iso (P := fun M : X.Modules ↦ M.IsCoherent)
      ((SheafOfModules.algebras _ F).symmetric_isSymmetricAlgebra.pieceIso
        (isSymmetricAlgebra_symmetricAlgebra X F) n)
      (DCAG.SheafOfModules.isCoherent_symmetricPower (X := X.toRingedSpace) F
        (SheafOfModules.algebras _ F) n (by exact_mod_cast hn))

end AlgebraicGeometry.Scheme.Modules
