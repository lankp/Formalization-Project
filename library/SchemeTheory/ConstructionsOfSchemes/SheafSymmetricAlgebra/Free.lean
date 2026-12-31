/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Free.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.ModulesOnSites.Sheaf.SheafifyUnitIso
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The symmetric algebra of a finite free module

The presheaf `U ↦ Sym^k_{Γ(X, U)}(Γ(X, U)^ι)` on a scheme `X` is a sheaf for a finite set `ι`. So
the sections of `Sym^k(𝒪_X^ι)` over every open `U` are `Sym^k_{Γ(X, U)}(Γ(X, U)^ι)`, compatibly with
products and restriction.

## Main definitions

* `freePieceEquiv`: the isomorphism from the `k`-th symmetric power of the sections of `𝒪_X^ι` over
  `U` to the sections of `Sym^k(𝒪_X^ι)` over `U`.
* `freeSymGradedAlgebra`: the quasi-coherent graded `𝒪_X`-algebra `Sym(𝒪_X^ι)`.

## Main results

* `isSheaf_symPow_free`: the presheaf of `k`-th symmetric powers of a finite free module is a sheaf.
* `freePieceEquiv_mul`: the isomorphisms `freePieceEquiv` carry products of symmetric powers to
  products in `Sym(𝒪_X^ι)`.
* `isQuasicoherent_freeModule`: a free module on a scheme is quasi-coherent.
* `isQuasicoherentPieces_free`: the homogeneous parts of `Sym(𝒪_X^ι)` are quasi-coherent.
* `resPiece_freePieceEquiv`: the isomorphisms `freePieceEquiv` commute with restriction.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.SymGraded

universe u

variable {X : Scheme.{u}} (ι : Type u) [Finite ι]

/-- The free module `𝒪_X^ι` on a scheme. -/
abbrev freeModule : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) ι

/-- The presheaf of `k`-th symmetric powers of a finite free module is a sheaf. -/
theorem isSheaf_symPow_free (k : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X.carrier)
      (PresheafOfModules.symPow k (freeModule (X := X) ι).val).presheaf := by
  classical
  exact (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso
      (DCAG.SheafOfModules.symPowFreeIso X.ringCatSheaf.property k))).mpr
    (SheafOfModules.free (R := X.ringCatSheaf) {d : ι →₀ ℕ | d.degree = k}).isSheaf

/-- The isomorphism from the `k`-th symmetric power of the sections of `𝒪_X^ι` over `U` to the
sections of `Sym^k(𝒪_X^ι)` over `U`. -/
def freePieceEquiv (k : ℕ) (U : (Opens X.carrier)ᵒᵖ) :=
  PresheafOfModules.unitAppEquiv (𝟙 X.ringCatSheaf.obj) _ (isSheaf_symPow_free ι k) U

/-- The isomorphisms `freePieceEquiv` carry products of symmetric powers to products in
`Sym(𝒪_X^ι)`. -/
theorem freePieceEquiv_mul (i j : ℕ) (U : (Opens X.carrier)ᵒᵖ)
    (x : (siteGradedPiece (freeModule (X := X) ι).val (i : ℤ)).obj U)
    (y : (siteGradedPiece (freeModule (X := X) ι).val (j : ℤ)).obj U) :
    freePieceEquiv ι (i + j) U ((siteMul (freeModule (X := X) ι).val i j).app U x y) =
      ((Scheme.Modules.symmetricAlgebra X (freeModule (X := X) ι)).mul (i : ℤ) (j : ℤ)).app U
        (freePieceEquiv ι i U x) (freePieceEquiv ι j U y) :=
  (symmetricAlgebra_mul_unit (freeModule (X := X) ι) (i : ℤ) (j : ℤ) U x y).symm

/-! ### Quasi-coherence -/

omit [Finite ι] in
/-- A free module on a scheme is quasi-coherent. -/
instance isQuasicoherent_freeModule : (freeModule (X := X) ι).IsQuasicoherent :=
  inferInstanceAs (SheafOfModules.free (R := X.ringCatSheaf) ι).IsQuasicoherent

omit [Finite ι] in
/-- The homogeneous parts of `Sym(𝒪_X^ι)` are quasi-coherent. -/
@[ega "II 4.1.1" "special case"]
theorem isQuasicoherentPieces_free : IsQuasicoherentPieces (freeModule (X := X) ι) :=
  isQuasicoherentPieces_of_isQuasicoherent _

/-- The quasi-coherent graded `𝒪_X`-algebra `Sym(𝒪_X^ι)`. -/
abbrev freeSymGradedAlgebra : SheafGradedAlgebra X :=
  schemeSheafGradedAlgebra (freeModule (X := X) ι) (isQuasicoherentPieces_free ι)

/-- The isomorphisms `freePieceEquiv` commute with restriction. -/
theorem resPiece_freePieceEquiv (k : ℕ) {U V : X.Opens} (h : U ≤ V)
    (x : (PresheafOfModules.symPow k (freeModule (X := X) ι).val).obj (op V)) :
    (freeSymGradedAlgebra ι).resPiece h k (freePieceEquiv ι k (op V) x) =
      freePieceEquiv ι k (op U)
        ((PresheafOfModules.symPow k (freeModule (X := X) ι).val).map (homOfLE h).op x) :=
  (PresheafOfModules.naturality_apply
    (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj)
      (PresheafOfModules.symPow k (freeModule (X := X) ι).val)) (homOfLE h).op x).symm

end DCAG.SymGraded

end
