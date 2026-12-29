/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ChaoticSite/DerivedColimitPointResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso

/-!
# Weibel's acyclic assembly lemma for double complexes bounded above

Let `A` be an abelian category and let `Z` be a double complex of `A` indexed by `ℤ × ℤ`, with
cochain conventions in both directions, which is *bounded above*: it vanishes in first degrees
`> a` and in second degrees `> b`. Such a `Z` has, in each total degree, only finitely many
nonzero terms, and this module proves the criterion of [Stacks, Tag 0133] for it: a morphism
`f : Z ⟶ Z'` of double complexes bounded above which is a quasi-isomorphism on every column
induces a quasi-isomorphism `Tot(Z) ⟶ Tot(Z')`.

Double complexes of this shape are what a projective resolution evaluated on a cosimplicial
object produces: both the resolution degree and the Moore degree are bounded above and
unbounded below.

## Implementation notes

`DCAG.TotalComplexQuasiIso.quasiIso_total_map` is the same statement for double complexes
*bounded below*, where the induction deleting the bottom column terminates because the total
complex vanishes in low degrees. For a double complex bounded above that induction has no base
case, and the route taken here is different: with finitely many columns the induction on their
number terminates with the zero double complex, and the general case reduces to that one because
only the columns `p ≥ n - 1 - b` contribute to `H^n(Tot(Z))`, so that the inclusion of the stupid
truncation `Z^{≥ n - 1 - b} ⟶ Z` is invertible in the three total degrees which compute `H^n`.

The inductive step consumes the deletion of the bottom column exactly as the bounded below proof
does — `bottomSES`, `totalBottomSES_shortExact`, `totalBottomSESMap` and two out of three for
quasi-isomorphisms in the middle — none of which needs a bound in the second degree; what a bound
in the second degree supplies here is instead the existence of the total complexes.

## References

* [Stacks, Tag 0133]
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

namespace DCAG.TotalComplexQuasiIso

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-! ### The statement on the rows -/

/-- The image of a morphism of double complexes under the flip. -/
abbrev flipHom {Z Z' : HomologicalComplex₂ A (up ℤ) (up ℤ)} (f : Z ⟶ Z') : Z.flip ⟶ Z'.flip :=
  (HomologicalComplex₂.flipFunctor A (up ℤ) (up ℤ)).map f

/-- The identification of the total complex of a double complex with that of its flip is natural
in the double complex. -/
lemma totalFlipIso_naturality {Z Z' : HomologicalComplex₂ A (up ℤ) (up ℤ)} (f : Z ⟶ Z')
    [Z.HasTotal (up ℤ)] [Z'.HasTotal (up ℤ)] :
    HomologicalComplex₂.total.map (flipHom f) (up ℤ) ≫ (Z'.totalFlipIso (up ℤ)).hom =
      (Z.totalFlipIso (up ℤ)).hom ≫ HomologicalComplex₂.total.map f (up ℤ) := by
  ext n p q h
  simp only [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom_assoc,
    Units.smul_def, HomologicalComplex₂.flipFunctor_map_f_f]
  rw (transparency := .default) [Preadditive.zsmul_comp, HomologicalComplex₂.ιTotal_map,
    Preadditive.comp_zsmul]
  rfl

end DCAG.TotalComplexQuasiIso

end
