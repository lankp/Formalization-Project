/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/KoszulSpreadingOut.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.Resolution.NatIntBridge
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.RingTheory.Localization.Away.Basic
public import Preliminaries.CommutativeAlgebra.Localization.AwayToAtPrime
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocusNoetherian
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Spreading a Koszul description of a perfect complex out from a local ring

Let `R → S` be a flat map of finite type between Noetherian rings and let `q` be a prime of `S`.
Suppose a perfect object of the derived category of `S`-modules becomes, after derived base
change to the local ring `S_q`, the Koszul complex of a regular sequence whose quotient is flat
over `R`. Then the whole description — the sequence, its regularity, the flatness of its
quotient and the identification of the complex — already holds over a principal localization
`S_g` for some `g ∉ q`.

## Implementation notes

Koszul complexes are indexed by `ℕ` and homological; `extend ComplexShape.embeddingDownNat`
places them in the cohomological degrees `-r, …, 0` before passing to the derived category. Their
terms are finite free, so the extended complex is a bounded complex of finite projectives, which
is what makes it perfect and what makes the comparison map of the derived extension of scalars
an isomorphism on it.

The local ring `S_q` is the filtered colimit of the principal localizations `S_g` for
`g ∉ q` (`Localization.isColimitAwayCocone`), and a perfect complex has only finitely much
information, so an isomorphism over `S_q` is already realized over some `S_g`: this is
`DCAG.Perfect.exists_stage_iso`, which feeds the two-sided colimit description of
morphisms between base changes of perfect complexes.

Uniqueness of the comparison between the two iterated derived base changes is needed to identify
the composites appearing on either side; it is proved by testing on K-flat representatives, where
the comparison maps are isomorphisms.

## References

* [Stacks Project, Tag 0G0P](https://stacks.math.columbia.edu/tag/0G0P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u uI

open scoped TensorProduct

namespace Koszul

/-- Every term of the Koszul complex placed in cohomological degrees is projective: it is either
zero or a finite exterior power of a finite free module. -/
theorem projective_extend_seqComplex_X {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (i : ℤ) :
    Projective (((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat).X i) := by
  classical
  by_cases h : ∃ j : ℕ, ComplexShape.embeddingDownNat.f j = i
  · obtain ⟨j, hj⟩ := h
    have hPJ : Projective ((Koszul.seqComplex f).X j) := by
      change Projective (ModuleCat.of A (⋀[A]^j (Fin r → A)))
      have : Module.Projective A (⋀[A]^j (Fin r → A)) :=
        Module.Projective.of_basis (Module.Free.chooseBasis _ _)
      infer_instance
    exact Projective.of_iso
      ((Koszul.seqComplex f).extendXIso ComplexShape.embeddingDownNat hj).symm hPJ
  · exact ((Koszul.seqComplex f).isZero_extend_X ComplexShape.embeddingDownNat i
      (by simpa using h)).projective

end Koszul

namespace DCAG.Perfect

/-- The terms of the Koszul complex placed in cohomological degrees vanish outside `-r, …, 0`. -/
private theorem isZero_extend_seqComplex_X {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (i : ℤ) (hi : i < -(r : ℤ) ∨ 0 < i) :
    IsZero (((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat).X i) := by
  by_cases h : ∃ j : ℕ, ComplexShape.embeddingDownNat.f j = i
  · obtain ⟨j, hj⟩ := h
    have hr : r < j := by
      change -(j : ℤ) = i at hj
      rcases hi with hi | hi <;> omega
    exact (Koszul.seqComplex_isZero_of_lt f j hr).of_iso
      ((Koszul.seqComplex f).extendXIso ComplexShape.embeddingDownNat hj)
  · exact (Koszul.seqComplex f).isZero_extend_X ComplexShape.embeddingDownNat i
      (by simpa using h)

/-- The Koszul complex of a sequence of length `r`, placed in the cohomological degrees
`-r, …, 0`, is a perfect object of the derived category: it is a bounded complex of finite
projective modules. -/
theorem isPerfect_extend_koszul {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) :
    DCAG.Perfect.IsPerfect
      (DerivedCategory.Q.obj
        ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat)) := by
  classical
  let P : CochainComplex (ModuleCat.{u} A) ℤ :=
    (Koszul.seqComplex f).extend ComplexShape.embeddingDownNat
  have hge : P.IsStrictlyGE (-(r : ℤ)) :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => isZero_extend_seqComplex_X f i (Or.inl hi)
  have hle : P.IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => isZero_extend_seqComplex_X f i (Or.inr hi)
  have hfin (i : ℤ) : Module.Finite A (P.X i) := by
    by_cases h : ∃ j : ℕ, ComplexShape.embeddingDownNat.f j = i
    · obtain ⟨j, hj⟩ := h
      have hF : Module.Finite A ((Koszul.seqComplex f).X j) := by
        change Module.Finite A (⋀[A]^j (Fin r → A))
        infer_instance
      exact Module.Finite.equiv
        (((Koszul.seqComplex f).extendXIso ComplexShape.embeddingDownNat
          hj).toLinearEquiv.symm)
    · let : Subsingleton (P.X i) := ModuleCat.isZero_iff_subsingleton.mp
        ((Koszul.seqComplex f).isZero_extend_X ComplexShape.embeddingDownNat i
          (by simpa using h))
      exact Module.Finite.of_finite
  have hproj (i : ℤ) : Module.Projective A (P.X i) := by
    let : Projective (P.X i) := Koszul.projective_extend_seqComplex_X f i
    exact ModuleCat.projective_of_module_projective (P.X i)
  exact ⟨P, -(r : ℤ), 0, hge, hle, hfin, hproj, ⟨Iso.refl _⟩⟩

end DCAG.Perfect

end
