/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/TorComparison/QuotientTor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.MoreOnAlgebra.TorComparison.Resolution
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
import Preliminaries.Tags.EgaSgaAttribute

/-!
# `Tor` against a quotient by a Koszul-regular sequence

Let `R` be a commutative ring and `f₁, …, f_r ∈ R` a Koszul-regular sequence, so that the Koszul
complex `K_•(f₁, …, f_r)` of `Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs` is a free
resolution of
`R ⧸ (f₁, …, f_r)` (`Koszul.koszulAugmentation_quasiIso`). Packaging that resolution as a
`CategoryTheory.ProjectiveResolution` and feeding it to
`CategoryTheory.ProjectiveResolution.isoLeftDerivedObj` computes `Tor` against the quotient as the
Koszul homology with coefficients:

`Torₙ^R(R ⧸ (f₁, …, f_r), M) = Hₙ(K_•(f₁, …, f_r) ⊗_R M)`.

Three consequences are recorded. The right-hand side is by definition what the `M`-coefficient
regularity predicates of Tag 062E talk about, so Koszul-regularity of `f` *on* `M` is exactly the
vanishing of these `Tor` groups in positive degrees; the Koszul complex is zero above degree `r`,
so these `Tor` groups vanish there too; and with coefficients in the quotient itself the Koszul
differential dies, because each of its coefficients lies in `(f₁, …, f_r)`, which gives
`Tor_*^R(B, B) = ⋀^*(Rʳ) ⊗_R B` for `B = R ⧸ (f₁, …, f_r)`.

## Main definitions

* `Koszul.seqProjectiveResolution`: the Koszul complex of a Koszul-regular sequence, read as a
  projective resolution of `R ⧸ (f₁, …, f_r)`.
* `Koszul.tensoringRightSeqComplexIso`: the image of `K_•(f)` under `- ⊗_R M` is
  `Koszul.seqComplexTensor f M`.
* `Koszul.torIsoHomologySeqComplexTensor`: the identification
  `Torₙ^R(R ⧸ (f), M) ≅ Hₙ(K_•(f) ⊗_R M)`.

## Main results

* `Koszul.isKoszulRegularOn_iff_isZero_tor`: for a Koszul-regular `f`, the sequence is
  Koszul-regular on `M` if and only if `Torₙ^R(R ⧸ (f), M) = 0` for every `n ≠ 0`.
* `Koszul.d_seqDual_eq_sum_smul`: the Koszul differential of `f₁, …, f_r` is
  `∑ i, fᵢ • (Koszul differential of the i-th coordinate projection)`, so all its coefficients
  lie in the ideal `(f₁, …, f_r)`.

## Implementation notes

`CategoryTheory.Tor'` rather than `CategoryTheory.Tor`: the left derived functor is taken in the
first variable, which is the quotient being resolved. The balancing isomorphism of Tag 00M1,
`Tor_iso_Tor'`, carries that over to `CategoryTheory.Tor`;
`Koszul.torIsoHomologySeqComplexTensorOfIsRegular` is that form.

`Koszul.seqComplexTensor f M` has `⋀ⁿ(Rʳ) ⊗[R] M` in degree `n` with differential
`LinearMap.rTensor M (Koszul.d (Koszul.seqDual f) n)`, while the monoidal functor `- ⊗ M` of
`ModuleCat R` sends the Koszul differential to `ModuleCat.hom_whiskerRight`, which is the same
`LinearMap.rTensor`. The comparison isomorphism is therefore the identity in each degree.

`Koszul.seqProjectiveResolution` is stated under `Koszul.IsKoszulRegular`, which is what Tag 062F
deduces from regularity; a regular sequence is Koszul-regular by
`Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular`.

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

/-- **The Koszul complex of a Koszul-regular sequence as a projective resolution.** Its terms are
the free modules `⋀ⁿ(Rʳ)` and its augmentation onto `R ⧸ (f₁, …, f_r)` is a
quasi-isomorphism by `Koszul.koszulAugmentation_quasiIso`. -/
@[sga "3 III 4.6.1" "partial, special case",
  sga "6 III 1.1.2" "special case",
  sga "6 VII 1.1" "special case",
  sga "6 VIII 1.4" "partial"]
def seqProjectiveResolution (f : Fin r → R) (hf : IsKoszulRegular f) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.span (Set.range f))) where
  complex := seqComplex f
  π := koszulAugmentation f
  quasiIso := koszulAugmentation_quasiIso f hf

/-- The complex underlying `Koszul.seqProjectiveResolution f hf` is the Koszul complex
`Koszul.seqComplex f`. -/
@[simp]
theorem seqProjectiveResolution_complex (f : Fin r → R) (hf : IsKoszulRegular f) :
    (seqProjectiveResolution f hf).complex = seqComplex f :=
  rfl

/-- Tensoring the Koszul complex `K_•(f₁, …, f_r)` with `M` through the monoidal structure of
`ModuleCat R` gives the Koszul complex with coefficients in `M`. In each degree both sides are
`⋀ⁿ(Rʳ) ⊗[R] M` and both differentials are `LinearMap.rTensor M` of the Koszul differential. -/
def tensoringRightSeqComplexIso (f : Fin r → R) (M : Type u) [AddCommGroup M] [Module R M] :
    (((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R M)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (seqComplex f) ≅ seqComplexTensor f M :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : j + 1 = i)
    dsimp
    rw [seqComplexTensor_d, seqComplex_d]
    apply ModuleCat.hom_ext
    rfl)

/-- **The Koszul complex computes `Tor` against the quotient.** For a Koszul-regular sequence
`f₁, …, f_r` and an `R`-module `M`,
`Torₙ^R(R ⧸ (f₁, …, f_r), M) ≅ Hₙ(K_•(f₁, …, f_r) ⊗_R M)`. -/
@[sga "6 VII 1.2" "Tor_i^A(B"]
def torIsoHomologySeqComplexTensor (f : Fin r → R) (hf : IsKoszulRegular f)
    (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) :
    ((Tor' (ModuleCat.{u} R) n).obj (ModuleCat.of R (R ⧸ Ideal.span (Set.range f)))).obj
        (ModuleCat.of R M) ≅ (seqComplexTensor f M).homology n :=
  (seqProjectiveResolution f hf).isoLeftDerivedObj
      ((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R M)) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (tensoringRightSeqComplexIso f M)

/-- For a Koszul-regular sequence `f₁, …, f_r`, Koszul-regularity on `M` is the vanishing of
`Torₙ^R(R ⧸ (f₁, …, f_r), M)` in every nonzero degree. -/
theorem isKoszulRegularOn_iff_isZero_tor (f : Fin r → R) (hf : IsKoszulRegular f)
    (M : Type u) [AddCommGroup M] [Module R M] :
    IsKoszulRegularOn f M ↔ ∀ n ≠ 0,
      IsZero (((Tor' (ModuleCat.{u} R) n).obj
        (ModuleCat.of R (R ⧸ Ideal.span (Set.range f)))).obj (ModuleCat.of R M)) :=
  forall₂_congr fun n _ => (torIsoHomologySeqComplexTensor f hf M n).isZero_iff.symm

/-! ### `Tor` of the quotient with itself -/

/-- Contraction against `Koszul.seqDual f` is the combination `∑ i, fᵢ • (contraction against the
`i`-th coordinate projection)`, because `Koszul.seqDual f = ∑ i, fᵢ • prᵢ` and
`CliffordAlgebra.contractLeft` is linear in the functional. Every coefficient of the Koszul
differential therefore lies in the ideal `(f₁, …, f_r)`. -/
theorem d_seqDual_eq_sum_smul (f : Fin r → R) (n : ℕ) :
    d (seqDual f) n = ∑ i, f i • d (LinearMap.proj i) n := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have hc : contraction (seqDual f)
      = ∑ i, f i • contraction (LinearMap.proj (R := R) (φ := fun _ : Fin r => R) i) := by
    rw [seqDual_eq_sum_smul_proj]
    simp only [contraction, map_sum, map_smul]
  rw [d_apply_coe, hc]
  simp [LinearMap.sum_apply]

end Koszul

end
