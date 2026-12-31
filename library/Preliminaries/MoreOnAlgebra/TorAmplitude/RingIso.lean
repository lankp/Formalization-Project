/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/EtaleCohomology/ConstructibleComplexes/
StalkwiseFiniteTor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; moved; reduced to the declarations
that this library needs; shorter proof; docstrings.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate

/-!
# Tor amplitude and isomorphisms of rings

The Tor amplitude of an object of the derived category of a ring does not change under an
isomorphism of rings.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitudeCanonical_of_restrictScalars_iso`: this statement, for two
  objects over rings `R` and `S` that are isomorphic over a ring `Λ` with isomorphisms `Λ ≃ R` and
  `Λ ≃ S`.
-/

public section

open CategoryTheory

universe r w

namespace DCAG.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

/-- Restriction of scalars along an isomorphism of rings preserves the existence of a complex of
flat modules in the degrees from `a` to `b`. -/
private lemma hasFlatRepresentative_restrictScalars {R S : Type w} [CommRing R] [CommRing S]
    (e : R ≃+* S) {K : DerivedCategory (ModuleCat.{w} S)} {a b : ℤ}
    (h : HasFlatRepresentative.{w, w} K a b) :
    HasFlatRepresentative.{w, w}
      ((ModuleCat.restrictScalars.{w} e.toRingHom).mapDerivedCategory.obj K) a b := by
  obtain ⟨E, hflat, hGE, hLE, ⟨i⟩⟩ := h
  let G := ModuleCat.restrictScalars.{w} e.toRingHom
  refine ⟨(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj E, fun n ↦ ?_, ?_, ?_,
    ⟨G.mapDerivedCategory.mapIso i ≪≫ G.mapDerivedCategoryFactors.app E⟩⟩
  · let := e.toRingHom.toAlgebra
    have := hflat n
    have : Module.Flat R S := RingHom.Flat.of_bijective e.bijective
    let : Module R (E.X n) := Module.compHom (E.X n) e.toRingHom
    have : IsScalarTower R S (E.X n) := IsScalarTower.restrictScalars R S (E.X n)
    exact Module.Flat.trans R S (E.X n)
  · exact (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn ↦
      G.map_isZero (E.isZero_of_isStrictlyGE a n hn)
  · exact (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn ↦
      G.map_isZero (E.isZero_of_isStrictlyLE b n hn)

/-- Let `Λ ≃ R` and `Λ ≃ S` be isomorphisms of rings, and let `A` in `D(R)` and `A'` in `D(S)` be
isomorphic in `D(Λ)`.  If `A'` has Tor amplitude in `[a, b]`, then so does `A`. -/
theorem hasTorAmplitudeCanonical_of_restrictScalars_iso {Λ : Type r} [CommRing Λ] {R S : Type w}
    [CommRing R] [CommRing S] (eR : Λ ≃+* R) (eS : Λ ≃+* S) {A : DerivedCategory (ModuleCat.{w} R)}
    {A' : DerivedCategory (ModuleCat.{w} S)}
    (iso : (ModuleCat.restrictScalars.{w} eR.toRingHom).mapDerivedCategory.obj A ≅
      (ModuleCat.restrictScalars.{w} eS.toRingHom).mapDerivedCategory.obj A')
    (a b : ℤ) (h : HasTorAmplitudeCanonical S A' a b) :
    HasTorAmplitudeCanonical R A a b := by
  let F := ModuleCat.restrictScalars.{w} eR.toRingHom
  let F' := ModuleCat.restrictScalars.{w} eR.symm.toRingHom
  let G := ModuleCat.restrictScalars.{w} eS.toRingHom
  let e := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{r, w, w} eR).unitIso
  let i : A ≅ (G ⋙ F').mapDerivedCategory.obj A' :=
    ((Functor.mapDerivedCategoryIdIso _).symm ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ (F ⋙ F') e ≪≫
        DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso F F').app A ≪≫
      F'.mapDerivedCategory.mapIso iso ≪≫
        (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso G F').symm.app A'
  refine (hasTorAmplitudeCanonical_iff_hasFlatRepresentative R A a b).2
    (hasFlatRepresentative_of_iso i.symm ?_)
  exact hasFlatRepresentative_restrictScalars (eR.symm.trans eS)
    ((hasTorAmplitudeCanonical_iff_hasFlatRepresentative S A' a b).1 h)

end DCAG.TorAmplitude

end
