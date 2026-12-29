/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCoherence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjModelStructureMap.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.FieldExtension
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceNoetherian.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherence of the twisting sheaves on `Proj`

The dévissage of [Stacks, Tag 02O6] is applied on projective space with the family `𝒯` taken to
be the twists `𝒪(d)`, and every form of it asks for the members of `𝒯` to be coherent. This file
supplies that, for `Proj` of a Noetherian graded ring generated in degree one.

The argument is two steps and uses no tensor product. A twisting sheaf of a graded ring
generated in degree one is invertible, and `Proj` of a Noetherian graded ring is a Noetherian
scheme; an invertible module on a locally Noetherian scheme is coherent. Both inputs are proved
and public.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.isCoherent_twistingSheaf`: the twisting sheaves of
  a Noetherian graded ring generated in degree one are coherent.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.isCoherent_twistingSheaf_polyGrading`: the same on
  `Proj R[T₀, …, Tₙ]` for a Noetherian coefficient ring, which is the model the Čech machinery
  of [Stacks, Tag 01XT] lives on.
* `forall_finiteDimensional_cohomologyOverField_projModel_twistingSheaf`, in
  `DCAG.ProjectiveCohomology`: the dévissage of [Stacks, Tag 02O6] on `Proj k[T₀, …, Tₙ]`
  with the coherence hypothesis of the family discharged at the twists.

## Implementation notes

**No attribute is attached.** Coherence of an invertible module on a locally Noetherian scheme
is Tag 01XZ and is carried by
`DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible`. Everything here is a
specialisation of that theorem to a particular module on a particular scheme, so attaching the
tag again would put one tag on three constants — the same hazard as for the two
`SheafOfModules.IsCoherent` classes, which both carry 01BY.

**The route does not go through a tensor product, and an earlier pricing said it had to.** The
nearest neighbour,
`AlgebraicGeometry.isCoherent_projectiveTwist`, is about `ℱ ⊗ π^*𝒪(d)` for an already-coherent
`ℱ`, and reaching `𝒪(d)` from it at `ℱ = 𝒪` would need the left unitor `𝒪 ⊗ 𝒪(d) ≅ 𝒪(d)` at the
`Scheme.Modules` spelling. None of that is used: `isCoherent_of_isInvertible` takes the
invertible module directly.

**Which hypotheses do work.** Dropping `[IsNoetherianRing S]` makes
`IsLocallyNoetherian (AlgebraicGeometry.Proj 𝒮)` unsynthesizable, and dropping the invertibility
of the twisting sheaf — which is where `hgen` is used — makes the coherence criterion
inapplicable.

**Satisfiability.** `isCoherent_twistingSheaf_polyGrading` discharges every hypothesis of
`isCoherent_twistingSheaf` with no assumption beyond Noetherianness of the coefficient ring, so
the hypothesis set is not vacuous.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 0B5Q](https://stacks.math.columbia.edu/tag/0B5Q)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.ProjectiveCohomology (polyGrading projModelToSpec)

universe u w

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An invertible module, in the `AlgebraicGeometry` sense, on a locally Noetherian scheme is
coherent. -/
private theorem isCoherent_of_algebraicGeometry_isInvertible (X : AlgebraicGeometry.Scheme.{u})
    [AlgebraicGeometry.IsLocallyNoetherian X] (F : X.Modules)
    (h : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F) :
    _root_.SheafOfModules.IsCoherent F :=
  have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F :=
    (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr h
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X F

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

/-- **The twisting sheaves of a Noetherian graded ring generated in degree one are coherent.**
They are invertible, by
`AlgebraicGeometry.ProjectiveSpectrum.Proj.algebraicGeometry_isInvertible_twistingSheaf`, and
`AlgebraicGeometry.Proj` of a Noetherian graded ring is a Noetherian scheme by [Stacks, Tag
0B5Q], so an invertible module on it is coherent by [Stacks, Tag 01XZ]. -/
@[ega "III 2.3.4" "partial"]
public theorem isCoherent_twistingSheaf {S : Type u} {σ : Type w} [CommRing S]
    [IsNoetherianRing S] [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) (n : ℤ) :
    _root_.SheafOfModules.IsCoherent (twistingSheaf 𝒮 n) :=
  isCoherent_of_algebraicGeometry_isInvertible (AlgebraicGeometry.Proj 𝒮) _
    (algebraicGeometry_isInvertible_twistingSheaf 𝒮 hgen n)

/-- **The twisting sheaves on `Proj R[T₀, …, Tₙ]` are coherent** for a Noetherian coefficient
ring: a polynomial ring is generated in degree one and is Noetherian. -/
public theorem isCoherent_twistingSheaf_polyGrading (R : Type u) [CommRing R]
    [IsNoetherianRing R] (n : ℕ) (d : ℤ) :
    _root_.SheafOfModules.IsCoherent (twistingSheaf (polyGrading R n) d) :=
  isCoherent_twistingSheaf (polyGrading R n)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R) d

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
