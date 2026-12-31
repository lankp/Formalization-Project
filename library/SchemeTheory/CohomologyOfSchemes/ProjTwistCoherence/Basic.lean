/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCoherence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.CoverLifting
public import SchemeTheory.CohomologyOfSchemes.ProjModelStructureMap.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherence of the twisting sheaves

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.isCoherent_twistingSheaf`: the twisting sheaves of a
  Noetherian graded ring generated in degree one are coherent.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.isCoherent_twistingSheaf_polyGrading`: the case of a
  polynomial ring over a Noetherian ring.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 0B5Q](https://stacks.math.columbia.edu/tag/0B5Q)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.ProjectiveCohomology (polyGrading projModelToSpec)

universe u w

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An invertible module on a locally Noetherian scheme is coherent, for the notion of invertible
module of the namespace `AlgebraicGeometry`. -/
private theorem isCoherent_of_algebraicGeometry_isInvertible (X : AlgebraicGeometry.Scheme.{u})
    [AlgebraicGeometry.IsLocallyNoetherian X] (F : X.Modules)
    (h : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F) :
    _root_.SheafOfModules.IsCoherent F :=
  have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F := h
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X F

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

/-- The twisting sheaves of a Noetherian graded ring generated in degree one are coherent. -/
@[ega "III 2.3.4" "partial"]
public theorem isCoherent_twistingSheaf {S : Type u} {σ : Type w} [CommRing S]
    [IsNoetherianRing S] [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) (n : ℤ) :
    _root_.SheafOfModules.IsCoherent (twistingSheaf 𝒮 n) :=
  isCoherent_of_algebraicGeometry_isInvertible (AlgebraicGeometry.Proj 𝒮) _
    (isInvertible_twistingSheaf 𝒮 hgen n)

/-- The twisting sheaves on `Proj R[T₀, …, Tₙ]` are coherent if `R` is Noetherian. -/
public theorem isCoherent_twistingSheaf_polyGrading (R : Type u) [CommRing R]
    [IsNoetherianRing R] (n : ℕ) (d : ℤ) :
    _root_.SheafOfModules.IsCoherent (twistingSheaf (polyGrading R n) d) :=
  isCoherent_twistingSheaf (polyGrading R n)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R) d

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
