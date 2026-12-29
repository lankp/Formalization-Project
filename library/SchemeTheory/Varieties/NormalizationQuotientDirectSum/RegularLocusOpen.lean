/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationQuotientDirectSum/RegularLocusOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.NormalClosure
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.PropertiesOfSchemes.Regular
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import Preliminaries.CommutativeAlgebra.Nagata.Shrink
public import Preliminaries.MoreOnAlgebra.SingularLocus
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The regular locus of a one-dimensional Nagata scheme is open, with discrete complement

Let `X` be a reduced Nagata scheme with `topologicalKrullDim X = 1`.  Then the regular locus
of `X` is open, every point outside it is closed, and the singular locus carries the discrete
induced topology.  These are the topological inputs to
[Stacks, Tag 0C1R](https://stacks.math.columbia.edu/tag/0C1R)(2).

## Main results

* `isJ2_of_isNagataRing_of_krullDimLE_one`: a Nagata ring of Krull dimension at most one is
  J-2, hence J-1, so its regular locus is open in its spectrum.
* `isRegularLocalRing_localization_primeIdealOf_iff` identifies the ring-theoretic and
  scheme-theoretic descriptions of the regular locus over an affine open.

## Implementation notes

Openness is proved locally rather than through a J-2 condition on the scheme: for each point
one takes a Nagata affine open neighbourhood, notes that its ring of sections has Krull
dimension at most one (because the dimension of a subspace does not exceed that of the
ambient space, and the spectrum of the sections is homeomorphic to the affine open), and
transports the ring-theoretic openness along the homeomorphism.  The stalk at a point of an
affine open is the localization of the sections at the corresponding prime
(`IsAffineOpen.isLocalization_stalk`), which is what identifies the two regular loci.

Discreteness then follows from finiteness of the singular locus on each affine open: the
singular locus is closed, a Noetherian sober space decomposes a closed set into finitely many
irreducible closed pieces, and each piece is a single point because its generic point is a
singular point and so closed.

The scheme-theoretic hypotheses are carried as plain arguments rather than as instances.

## References

* [Stacks Project, Section 33.41 (Tag 0C1Q)](https://stacks.math.columbia.edu/tag/0C1Q)
* [Stacks Project, Tag 07PJ](https://stacks.math.columbia.edu/tag/07PJ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.NormalizationQuotientDirectSum

/-! ### From the ring-theoretic regular locus to the scheme-theoretic one -/

/-- A point of an affine open is regular exactly when the localization of the ring of sections
at the corresponding prime is a regular local ring: the two descriptions of the regular locus
agree. -/
public theorem isRegularLocalRing_localization_primeIdealOf_iff (X : Scheme.{u})
    (U : X.affineOpens) (x : X) (hxU : x ∈ U.val) :
    IsRegularLocalRing (Localization.AtPrime (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal) ↔
      x ∈ regularLocus X := by
  let _ := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let _ := U.2.isLocalization_stalk ⟨x, hxU⟩
  have e := (IsLocalization.algEquiv (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    (Localization.AtPrime (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal)
    (X.presheaf.stalk x)).toRingEquiv
  exact ⟨fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e,
    fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.symm⟩

/-- If the ring of sections of an affine open is J-1, the regular locus of the scheme is open
over that affine open. -/
public theorem isOpen_regularLocus_inter_affineOpen (X : Scheme.{u}) (U : X.affineOpens)
    (hJ : IsJ1 Γ(X, U.val)) : IsOpen (regularLocus X ∩ (U.val : Set X)) := by
  have hpre : (Subtype.val : U.val → X) ⁻¹' regularLocus X =
      (fun y : U.val => U.2.primeIdealOf y) ⁻¹'
        {p : PrimeSpectrum Γ(X, U.val) |
          IsRegularLocalRing (Localization.AtPrime p.asIdeal)} := by
    ext y
    exact (isRegularLocalRing_localization_primeIdealOf_iff X U y.1 y.2).symm
  have hopen : IsOpen ((Subtype.val : U.val → X) ⁻¹' regularLocus X) := by
    rw [hpre]
    exact hJ.preimage U.2.isoSpec.hom.base.hom.continuous
  have hset : regularLocus X ∩ (U.val : Set X) =
      (Subtype.val : U.val → X) '' ((Subtype.val : U.val → X) ⁻¹' regularLocus X) := by
    rw [Set.inter_comm]
    exact (Subtype.image_preimage_coe _ _).symm
  rw [hset]
  exact U.val.isOpen.isOpenMap_subtype_val _ hopen

end DCAG.AlgebraicGeometry.NormalizationQuotientDirectSum

end
