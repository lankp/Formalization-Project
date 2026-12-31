/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProEtale/Site/GeometricPointStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.Localization.Pi
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Preliminaries.CommutativeAlgebra.Flat.Localization
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.FormallyUnramified
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import SchemeTheory.ProEtaleCohomology.Morphisms.WeaklyEtale.IndEtale
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent

/-!
# The strict henselization is weakly étale

## Main results

* `AlgebraicGeometry.weaklyEtale_fromSpecStalk`: the morphism from the spectrum of a local ring of a
  scheme is weakly étale.
* `AlgebraicGeometry.weaklyEtale_strictHenselizationToBase`: so is the morphism from the strict
  henselization at a geometric point.

## References

* [Stacks Project, Tag 0993](https://stacks.math.columbia.edu/tag/0993)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite IsLocalRing

universe u

/-- A localization of a ring is a weakly étale algebra. -/
theorem Algebra.WeaklyEtale.of_isLocalization (R : Type u) (T : Type u) [CommRing R] [CommRing T]
    [Algebra R T] (M : Submonoid R) [IsLocalization M T] : Algebra.WeaklyEtale R T :=
  (Algebra.weaklyEtale_of_isLocalization_etale_filteredColimit.{u, u, u} R).1 T M

namespace AlgebraicGeometry

/-- The morphism of spectra of a weakly étale ring map is weakly étale. -/
theorem weaklyEtale_specMap {R T : CommRingCat.{u}} (f : R ⟶ T)
    (h : @Algebra.WeaklyEtale R T _ _ f.hom.toAlgebra) : WeaklyEtale (Spec.map f) := by
  let : Algebra R T := f.hom.toAlgebra
  refine (weaklyEtale_iff _).mpr ⟨Flat.SpecMap_iff.mpr ?_, ?_⟩
  · exact RingHom.flat_algebraMap_iff.mpr h.flat
  · rw [show f = CommRingCat.ofHom (algebraMap R T) from rfl, diagonal_SpecMap R T]
    refine MorphismProperty.comp_mem @Flat _ _ ?_ inferInstance
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact h.flat_lmul'

/-- For a point `x` of a scheme `X`, the morphism `Spec 𝒪_{X, x} ⟶ X` is weakly étale. -/
theorem weaklyEtale_fromSpecStalk (X : Scheme.{u}) (x : X) :
    WeaklyEtale (X.fromSpecStalk x) := by
  let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hx : x ∈ U := X.affineCover.covers x
  change WeaklyEtale (hU.fromSpecStalk hx)
  dsimp only [IsAffineOpen.fromSpecStalk]
  have hwe : WeaklyEtale (Spec.map (X.presheaf.germ U x hx)) := by
    refine weaklyEtale_specMap _ ?_
    let : Algebra Γ(X, U) ↥(X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    exact Algebra.WeaklyEtale.of_isLocalization _ _
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  infer_instance

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- For a geometric point `s` of `S`, the morphism `Spec 𝒪_{S, s}^{sh} ⟶ S` is weakly étale, so the
strict henselization is an object of the small pro-étale site of `S`. -/
@[stacks 0993 "the pro-étale object"]
theorem weaklyEtale_strictHenselizationToBase :
    WeaklyEtale (strictHenselizationToBase B S hS s) := by
  have halg : Algebra.WeaklyEtale ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      ↥(etaleLocalRing B S hS s) :=
    Algebra.weaklyEtale_of_ind_etale (indEtale_etaleLocalRing B S hS s)
  have hspec : WeaklyEtale (Spec.map (CommRingCat.ofHom
      (structureSheafStalkFromLocalRing B S hS s))) := by
    refine weaklyEtale_specMap _ ?_
    rwa [show (CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s)).hom.toAlgebra =
      etaleLocalRingAlgebra B S hS s from (algebraMap_etaleLocalRing B S hS s).symm ▸ rfl]
  have : WeaklyEtale (S.fromSpecStalk (s.hom (closedPoint s.residueField))) :=
    weaklyEtale_fromSpecStalk S _
  change WeaklyEtale (Spec.map (CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s)) ≫
    S.fromSpecStalk (s.hom (closedPoint s.residueField)))
  infer_instance

end AlgebraicGeometry
