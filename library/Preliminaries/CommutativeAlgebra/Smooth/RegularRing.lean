/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/RegularRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Smooth algebras over a regular ring

## Main results

* `Algebra.isRegularRing_of_smooth`: a smooth algebra over a regular ring is regular.

## References

* [Stacks Project, Tag 00OD](https://stacks.math.columbia.edu/tag/00OD)
* [Stacks Project, Tag 00TT](https://stacks.math.columbia.edu/tag/00TT)
* [Stacks Project, Tag 033A](https://stacks.math.columbia.edu/tag/033A)
* [Stacks Project, Tag 033B](https://stacks.math.columbia.edu/tag/033B)
* [Stacks Project, Tag 07NF](https://stacks.math.columbia.edu/tag/07NF)
-/

@[expose] public section

@[expose] public section

namespace DCAG.Smooth.RegularRingAscent

/-- A regular ring has Serre's property `(R_k)` for every `k`: the height bound is not needed,
every localization at a prime being regular. -/
public theorem hasPropertyRk_of_isRegularRing (A : Type*) [CommRing A] [IsRegularRing A] (k : ℕ) :
    HasPropertyRk A k :=
  fun p _ _ => IsRegularRing.isRegularLocalRing_localization p

/-- Conversely, a Noetherian ring with Serre's property `(R_k)` for every `k` is a regular ring:
a prime of a Noetherian ring has finite height, so `(R_k)` for `k = ht 𝔭` already covers `𝔭`. -/
public theorem isRegularRing_of_forall_hasPropertyRk (A : Type*) [CommRing A]
    [IsNoetherianRing A] (h : ∀ k : ℕ, HasPropertyRk A k) : IsRegularRing A :=
  ⟨fun p _ => h p.height.toNat p (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).ge⟩

/-- A finite type, formally smooth algebra over a field is a regular ring: it is Noetherian, being
of finite type over a field, and formal smoothness localizes to smoothness at each of its primes,
so each of its localizations is a regular local ring by Lemma 00TT. -/
public theorem isRegularRing_of_formallySmooth (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [Algebra.FormallySmooth K A] : IsRegularRing A :=
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  ⟨fun q _ => (Algebra.isSmoothAt_tfae_topologicalKrullDimAt_and_isRegularLocalRing (k := K)
    (S := A)
    ⟨q, ‹q.IsPrime›⟩ (Localization.AtPrime q)).2 inferInstance⟩

/-- The fibre ring `S ⊗_R κ(𝔭)` of a formally smooth algebra of finite type is a regular ring: it
is the transpose of Mathlib's fibre `κ(𝔭) ⊗_R S`, which inherits both hypotheses over the field
`κ(𝔭)` by base change. -/
public theorem isRegularRing_fibreRing (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] [Algebra.FormallySmooth R S] (p : Ideal R) [p.IsPrime] :
    IsRegularRing (fibreRing R S p) :=
  have : IsRegularRing (p.Fiber S) := isRegularRing_of_formallySmooth p.ResidueField (p.Fiber S)
  IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm R p.ResidueField S).toRingEquiv

/-- **Regularity ascends along smooth maps of rings** (Stacks Tag 07NF). Let `R → S` be a smooth
ring map. If `R` is a regular ring, then `S` is a regular ring. -/
@[stacks 07NF "The ring map is an `Algebra R S` instance and smoothness of it is Mathlib's \
  `Algebra.Smooth R S` (equivalently `(algebraMap R S).Smooth`, by `RingHom.smooth_algebraMap`), \
  as in the companion statements 033B and 033C; regularity is Mathlib's `IsRegularRing`, \
  Definition 00OD verbatim, which already contains Noetherianness, so the source's standing \
  convention that a regular ring is Noetherian is carried by the predicate on both sides. \
  Mathlib has the polynomial case and transport along ring equivalences, but no ascent along a \
  smooth map.", sga "1 II 3.1" "regular, O_y ⇒ O_x"]
public theorem _root_.Algebra.isRegularRing_of_smooth (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Smooth R S] [IsRegularRing R] : IsRegularRing S :=
  -- `S` is of finite presentation, hence of finite type, over the Noetherian ring `R`.
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  isRegularRing_of_forall_hasPropertyRk S fun k =>
    -- Lemma 033A: `(R_k)` ascends along the flat map `R → S` from `R` and its fibre rings.
    property_Rk_of_flat_of_fibre_of_base R S k
      (fun p _ => have := isRegularRing_fibreRing R S p; hasPropertyRk_of_isRegularRing _ k)
      (hasPropertyRk_of_isRegularRing R k)

end DCAG.Smooth.RegularRingAscent

end

@[expose] public section

end
