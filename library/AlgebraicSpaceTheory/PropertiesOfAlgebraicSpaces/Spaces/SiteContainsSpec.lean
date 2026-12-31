/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PrimeResidueFieldSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.RingTheory.Algebraic.Cardinality
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Rings whose spectra lie in the big fppf site

The site contains the spectrum of a ring if and only if the ring has fewer elements than the
cardinal bound of the site. So it contains, with $\operatorname{Spec} A$, the spectra of the residue
fields of $A$ and of their algebraic closures, and those of tensor products ([Stacks, Tag 000R]).

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_spec_of_mk_lt_cutoff` and
  `AlgebraicGeometry.BigFppfSite.mk_lt_cutoff_of_contains_spec`: the criterion.
* `AlgebraicGeometry.BigFppfSite.contains_spec_tensorProduct`: tensor products.
* `AlgebraicGeometry.BigFppfSite.contains_spec_residueField_atPrime`: residue fields.
* `AlgebraicGeometry.BigFppfSite.contains_spec_algebraicClosure`: algebraic closures.

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

public section

open scoped TensorProduct

universe u

namespace AlgebraicGeometry.BigFppfSite

/-- A ring whose spectrum lies in the site has fewer elements than the bound of the site. -/
theorem mk_lt_cutoff_of_contains_spec (B : BigFppfSite.{u}) {A : Type u} [CommRing A]
    (hA : B.Contains (Spec (.of A))) : Cardinal.mk A < B.cutoff :=
  lt_of_le_of_lt (le_max_right _ _) (by simpa [Scheme.size_Spec] using hA)

/-- The spectrum of a ring with fewer elements than the bound of the site lies in the site. -/
theorem contains_spec_of_mk_lt_cutoff (B : BigFppfSite.{u}) {A : Type u} [CommRing A]
    (hA : Cardinal.mk A < B.cutoff) : B.Contains (Spec (.of A)) := by
  change (Spec (.of A)).size < B.cutoff
  rw [Scheme.size_Spec]
  exact max_lt B.aleph0_lt_cutoff hA

/-- If the site contains $\operatorname{Spec} A$ and $\operatorname{Spec} C$, it contains
$\operatorname{Spec}(A \otimes_R C)$. -/
@[stacks 000R "(9), for a tensor product"]
theorem contains_spec_tensorProduct (B : BigFppfSite.{u}) {R A C : Type u}
    [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    (hA : B.Contains (Spec (.of A))) (hC : B.Contains (Spec (.of C))) :
    B.Contains (Spec (.of (A ⊗[R] C))) :=
  contains_spec_of_mk_lt_cutoff B (Cardinal.mk_tensorProduct_le.trans_lt (max_lt
    B.aleph0_lt_cutoff
    (max_lt (mk_lt_cutoff_of_contains_spec B hA) (mk_lt_cutoff_of_contains_spec B hC))))

/-- If the site contains the spectrum of a field, it contains that of its algebraic closure. -/
@[stacks 000R "(9), for an algebraic closure"]
theorem contains_spec_algebraicClosure (B : BigFppfSite.{u}) {K : Type u} [Field K]
    (hK : B.Contains (Spec (.of K))) :
    B.Contains (Spec (.of (AlgebraicClosure K))) :=
  contains_spec_of_mk_lt_cutoff B
    ((Algebra.IsAlgebraic.cardinalMk_le_max K (AlgebraicClosure K)).trans_lt
      (max_lt (mk_lt_cutoff_of_contains_spec B hK) B.aleph0_lt_cutoff))

/-- If the site contains $\operatorname{Spec} A$, it contains the spectrum of the residue field of
each prime of $A$. -/
@[stacks 000R "(9), for the residue field of a prime"]
theorem contains_spec_residueField_atPrime (B : BigFppfSite.{u}) {A : Type u} [CommRing A]
    (hA : B.Contains (Spec (.of A))) (p : Ideal A) [p.IsPrime] :
    B.Contains (Spec (.of (IsLocalRing.ResidueField (Localization.AtPrime p)))) := by
  have hL : B.Contains (Spec (.of (Localization.AtPrime p))) :=
    Scheme.size_Spec_lt_of_isLocalization B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit
      p.primeCompl (Localization.AtPrime p) hA
  exact contains_spec_of_mk_lt_cutoff B ((Cardinal.mk_le_of_surjective
    (IsLocalRing.residue_surjective (R := Localization.AtPrime p))).trans_lt
      (mk_lt_cutoff_of_contains_spec B hL))

/-- If the site contains $\operatorname{Spec} A$ and $\operatorname{Spec} C$, it contains the
spectrum of an algebraic closure of the residue field of each prime of $A \otimes_R C$. -/
@[stacks 000R "(9), for an algebraic closure of a residue field of a tensor product"]
theorem contains_spec_algebraicClosure_residueField_tensorProduct (B : BigFppfSite.{u})
    {R A C : Type u} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    (hA : B.Contains (Spec (.of A))) (hC : B.Contains (Spec (.of C)))
    (s : Ideal (A ⊗[R] C)) [s.IsPrime] :
    B.Contains (Spec (.of (AlgebraicClosure
      (IsLocalRing.ResidueField (Localization.AtPrime s))))) :=
  contains_spec_algebraicClosure B
    (contains_spec_residueField_atPrime B (contains_spec_tensorProduct B hA hC) s)

end AlgebraicGeometry.BigFppfSite
