/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleCohomology/TopRow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.TopTrace
public import SchemeTheory.Divisors.ReflexiveHull.Adjunction

/-!
# The row `q = n` of the higher direct images of the twists on a projective bundle

Let `E` be finite locally free of constant rank `n + 1 ≥ 2` on a scheme `S` and `π : 𝐏(E) ⟶ S` its
projective bundle. Write `Sym^k(E)` for the degree-`k` piece of `Sym(E)`, which is zero for `k < 0`.
For `q = n` the higher direct images of the twists are ([Stacks, Tag 01XX])

`Rⁿ π_* 𝒪(d) ≅ SheafHom(Sym^{-n-1-d}(E) ⊗ ⋀ⁿ⁺¹ E, 𝒪_S)`.

This file proves it for `d ≥ -n - 1`: at `d = -n - 1` it is the trace of the Koszul filtration,
and for `d ≥ -n` both sides vanish.

## Main results

* `DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.isZero_dualSheaf_of_isZero`: the dual of a
  zero module is zero.

## References

* [Stacks Project, Tag 01XX](https://stacks.math.columbia.edu/tag/01XX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProjBridge DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.ReflexiveModules (dualSheaf dualMap)

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

/-- **The dual of a zero module is zero.** -/
public theorem isZero_dualSheaf_of_isZero {X : Scheme.{u}} {F : X.Modules} (hF : IsZero F) :
    IsZero (dualSheaf F) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have h : dualMap (𝟙 F) = dualMap (0 : F ⟶ F) := congrArg dualMap (hF.eq_of_src _ _)
  refine (DCAG.AlgebraicGeometry.ReflexiveModules.dualMap_id F).symm.trans (h.trans ?_)
  refine DCAG.AlgebraicGeometry.ReflexiveModules.hom_ext_dualSheaf fun U x W y => ?_
  rw [DCAG.AlgebraicGeometry.ReflexiveModules.dualPairing_dualMap]
  change (x.app (op W)).hom ((0 : F ⟶ F).val.app (op W.left) y) = 0
  exact (congrArg (x.app (op W)).hom (by rfl : (0 : F ⟶ F).val.app (op W.left) y = 0)).trans
    (map_zero _)

attribute [local instance 10000] HasDerivedCategory.standard

variable {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent]
  (hqc : DCAG.SymGraded.IsQuasicoherentPieces E)
  (D : TwistData (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc))

/-- **The right-hand side of the row `q = n`**: `SheafHom(Sym^{-n-1-d}(E) ⊗ ⋀ⁿ⁺¹ E, 𝒪_S)`. -/
public abbrev topRowTarget (n : ℕ) (d : ℤ) : S.Modules :=
  dualSheaf ((DCAG.ProjectionFormula.tensorRightInvertible S
    (Scheme.Modules.exteriorPower E ((n + 1 : ℕ) : ℤ))).obj
      ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).piece (-(n : ℤ) - 1 - d)))

variable {n : ℕ} (hn : 1 ≤ n) (hfree : Scheme.Modules.IsFiniteLocallyFreeOfRank E (n + 1))
include hn hfree

/-- **The row `q = n` for `d ≥ -n`**: both `Rⁿ π_* 𝒪(d)` and
`SheafHom(Sym^{-n-1-d}(E) ⊗ ⋀ⁿ⁺¹ E, 𝒪_S)` vanish. -/
public theorem isZero_topRow_of_le {d : ℤ} (hd : -(n : ℤ) ≤ d) :
    IsZero (((bundlePushforward E hqc).rightDerivedPlus (n : ℤ)).obj (D.algebra.piece d)) ∧
      IsZero (topRowTarget E hqc n d) := by
  refine ⟨isZero_rightDerivedPlus_pushforward_twist_top E hqc hn hfree D d hd,
    isZero_dualSheaf_of_isZero ?_⟩
  have := isInvertible_det E hfree
  exact (DCAG.ProjectionFormula.tensorRightInvertible S _).map_isZero
    ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).negative_isZero _ (by lia))

end DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

end
