/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/ResidueFieldTrdeg.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Residue fields of algebras of finite type

Let `T` be an `R`-algebra of finite type, let `𝔮` be a prime ideal of `T` and `𝔭` its inverse image
in `R`. Then `κ(𝔮)` is essentially of finite type over `κ(𝔭)`, and its transcendence degree is
finite.

## Main results

* `Algebra.essFiniteType_residueField_of_finiteType`: `κ(𝔮)` is essentially of finite type over `R`,
  for `R → T` of finite type.
* `Algebra.exists_trdeg_residueField_eq_natCast`: the transcendence degree of `κ(𝔮)` over `κ(𝔭)` is
  a natural number.

## References

* [Stacks Project, Lemma 10.125.3 (Tag 0520)](https://stacks.math.columbia.edu/tag/0520)
* [Stacks Project, Lemma 37.47.1 (Tag 052E)](https://stacks.math.columbia.edu/tag/052E)
-/

@[expose] public section

namespace Algebra

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- The residue field at a prime of a finite type algebra is essentially of finite type over the
base ring. -/
theorem essFiniteType_residueField_of_finiteType [Algebra.FiniteType R T]
    (q : Ideal T) [q.IsPrime] :
    Algebra.EssFiniteType R q.ResidueField :=
  Algebra.EssFiniteType.of_surjective
    (IsScalarTower.toAlgHom R (Localization.AtPrime q) q.ResidueField)
    IsLocalRing.residue_surjective

/-- For `R → T` of finite type and primes `𝔮 ⊂ T`, `𝔭 ⊂ R` with a compatible residue-field
extension, the transcendence degree of `κ(𝔮)` over `κ(𝔭)` is a natural number. -/
theorem exists_trdeg_residueField_eq_natCast [Algebra.FiniteType R T]
    (p : Ideal R) [p.IsPrime] (q : Ideal T) [q.IsPrime]
    [Algebra p.ResidueField q.ResidueField] [IsScalarTower R p.ResidueField q.ResidueField] :
    ∃ r : ℕ, Algebra.trdeg p.ResidueField q.ResidueField = r := by
  have hR : Algebra.EssFiniteType R q.ResidueField :=
    essFiniteType_residueField_of_finiteType q
  have hk : Algebra.EssFiniteType p.ResidueField q.ResidueField :=
    Algebra.EssFiniteType.of_comp R p.ResidueField q.ResidueField
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 _ _)

end Algebra
