/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/TorComparison/QuotientTor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.Augmentation
public import Preliminaries.MoreOnAlgebra.TorComparison.Resolution

/-!
# `Tor` of a quotient by a Koszul-regular sequence

Let `f₁, …, f_r` be a Koszul-regular sequence in a commutative ring `R`. Its Koszul complex is a
projective resolution of `R/(f₁, …, f_r)`, so
`Tor_n(R/(f₁, …, f_r), M) ≅ H_n(K_•(f₁, …, f_r) ⊗ M)`.

## Main definitions

* `Koszul.seqProjectiveResolution`: the projective resolution of `R/(f₁, …, f_r)`.
* `Koszul.torIsoHomologySeqComplexTensor`: the isomorphism above.

## Main results

* `Koszul.isKoszulRegularOn_iff_isZero_tor`: the sequence is Koszul-regular on `M` if and only if
  `Tor_n(R/(f₁, …, f_r), M) = 0` for all `n ≠ 0`.
* `Koszul.d_seqDual_eq_sum_smul`: the Koszul differential as a combination with coefficients `f_i`.

## Implementation notes

`CategoryTheory.Tor'` is derived in the first variable, that of the quotient. The isomorphism
`torIsoTor'` leads to `CategoryTheory.Tor`.

## References

* [Stacks Project, Tag 062E](https://stacks.math.columbia.edu/tag/062E)
* [Stacks Project, Tag 0623](https://stacks.math.columbia.edu/tag/0623)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

open scoped TensorProduct

universe u

namespace Koszul

variable {R : Type u} [CommRing R] {r : ℕ}

/-- The Koszul complex of a Koszul-regular sequence as a projective resolution of the quotient by
the sequence. See also [SGA, 3 III 4.6.1], [SGA, 6 III 1.1.2], [SGA, 6 VII 1.1], [SGA, 6 VIII 1.4].
-/
def seqProjectiveResolution (f : Fin r → R) (hf : IsKoszulRegular f) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.span (Set.range f))) where
  complex := seqComplex f
  π := koszulAugmentation f
  quasiIso := koszulAugmentation_quasiIso f hf

/-- The complex of the resolution is the Koszul complex. -/
@[simp]
theorem seqProjectiveResolution_complex (f : Fin r → R) (hf : IsKoszulRegular f) :
    (seqProjectiveResolution f hf).complex = seqComplex f :=
  rfl

/-- The tensor product of the Koszul complex with `M` is the Koszul complex with coefficients in
`M`. -/
def tensoringRightSeqComplexIso (f : Fin r → R) (M : Type u) [AddCommGroup M] [Module R M] :
    (((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R M)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (seqComplex f) ≅ seqComplexTensor f M :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro i j (rfl : j + 1 = i)
    dsimp
    rw [seqComplexTensor_d, seqComplex_d]
    apply ModuleCat.hom_ext
    rfl)

/-- For a Koszul-regular sequence, `Tor_n(R/(f₁, …, f_r), M) ≅ H_n(K_•(f₁, …, f_r) ⊗ M)`. -/
@[sga "6 VII 1.2" "Tor_i^A(B"]
def torIsoHomologySeqComplexTensor (f : Fin r → R) (hf : IsKoszulRegular f)
    (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) :
    ((Tor' (ModuleCat.{u} R) n).obj (ModuleCat.of R (R ⧸ Ideal.span (Set.range f)))).obj
        (ModuleCat.of R M) ≅ (seqComplexTensor f M).homology n :=
  (seqProjectiveResolution f hf).isoLeftDerivedObj
      ((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R M)) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (tensoringRightSeqComplexIso f M)

/-- A Koszul-regular sequence is Koszul-regular on `M` if and only if `Tor_n(R/(f₁, …, f_r), M) = 0`
for all `n ≠ 0`. -/
theorem isKoszulRegularOn_iff_isZero_tor (f : Fin r → R) (hf : IsKoszulRegular f)
    (M : Type u) [AddCommGroup M] [Module R M] :
    IsKoszulRegularOn f M ↔ ∀ n ≠ 0,
      IsZero (((Tor' (ModuleCat.{u} R) n).obj
        (ModuleCat.of R (R ⧸ Ideal.span (Set.range f)))).obj (ModuleCat.of R M)) :=
  forall₂_congr fun n _ ↦ (torIsoHomologySeqComplexTensor f hf M n).isZero_iff.symm

/-- The Koszul differential of `f₁, …, f_r` is `∑ f_i d_i`, where `d_i` is that of the `i`-th
coordinate. -/
theorem d_seqDual_eq_sum_smul (f : Fin r → R) (n : ℕ) :
    d (seqDual f) n = ∑ i, f i • d (LinearMap.proj i) n := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  have hc : contraction (seqDual f)
      = ∑ i, f i • contraction (LinearMap.proj (R := R) (φ := fun _ : Fin r ↦ R) i) := by
    rw [seqDual_eq_sum_smul_proj]
    simp only [contraction, map_sum, map_smul]
  rw [d_apply_coe, hc]
  simp [LinearMap.sum_apply]

end Koszul
