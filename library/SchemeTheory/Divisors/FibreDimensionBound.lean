/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/FibreDimensionBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import SchemeTheory.Divisors.AffineChart
public import SchemeTheory.Divisors.FiniteTrivialize.Basic
public import SchemeTheory.Divisors.InvertiblePullbackFlat.FiberChart
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# The charts of an affine blowup over the base

Let `I` be an ideal of a ring `R` and `a` an element of `I`. The composite of the chart `Spec
R[I/a]` of the blowup with the blowup morphism is given by the ring map `R ⟶ R[I/a]`.

## Main results

* `DCAG.Blowup.specAffineBlowupι_comp_toSpec`

## References

* [Stacks Project, Tag 0GA6](https://stacks.math.columbia.edu/tag/0GA6)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Blowup

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The composite of the chart `Spec R[I/a]` of the blowup with the morphism to `Spec R` is given by
the ring map `R ⟶ R[I/a]`. -/
theorem specAffineBlowupι_comp_toSpec {a : R} (ha : a ∈ I) :
    specAffineBlowupι I a ha ≫ toSpec I =
      Spec.map (CommRingCat.ofHom (algebraMap R (affineBlowup I a))) := by
  have h1 := Proj.awayι_toSpecZero (reesGrading I) (reesDegOne I ha)
    (reesDegOne_mem_reesGrading I ha) Nat.one_pos
  change (Spec.map (reesAwayEquivAffineBlowup I a ha).toCommRingCatIso.hom ≫
      Proj.awayι (reesGrading I) (reesDegOne I ha) (reesDegOne_mem_reesGrading I ha)
        Nat.one_pos) ≫ (Proj.toSpecZero (reesGrading I) ≫
      Spec.map (CommRingCat.ofHom (reesGradingZeroEquiv I).toRingHom)) = _
  rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), h1, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext r
  have h2 := reesAwayEquivAffineBlowup_fromZeroRingHom I a ha ((reesGradingZeroEquiv I) r)
  rw [RingEquiv.symm_apply_apply] at h2
  exact congrArg Subtype.val h2

end DCAG.Blowup

end
