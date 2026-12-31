/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/AffineLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical

/-!
# Ring homomorphisms of finite Tor dimension

A ring homomorphism `R → S` has finite Tor dimension if `S` has finite Tor dimension as an
`R`-module. This property is stable under composition and flat base change, descends along
faithfully flat homomorphisms, and is local on the source and the target.

## Main definitions

* `AlgebraicGeometry.HasFiniteTorDimensionRingHom`

## Main results

* `DCAG.TorAmplitude.hasTorAmplitudeCanonical_restrictScalars_of_hasTorAmplitudeCanonical`: if `B`
  has Tor amplitude in `[c, d]` over `A` and `K` has Tor amplitude in `[a, b]` over `B`, then `K`
  has Tor amplitude in `[a + c, b + d]` over `A`.
* `AlgebraicGeometry.HasFiniteTorDimensionRingHom.comp`
* `AlgebraicGeometry.HasFiniteTorDimensionRingHom.of_isPushout_of_flat`
* `AlgebraicGeometry.finiteTorDimensionRingHom_of_faithfullyFlat`: if `A → B` is faithfully flat and
  `R → B` has finite Tor dimension, so has `R → A`.
* `AlgebraicGeometry.finiteTorDimensionRingHom_propertyIsLocal`

## References

* [Stacks Project, Lemma 15.68.10 (Tag 0B66)](https://stacks.math.columbia.edu/tag/0B66)
* [Stacks Project, Lemma 15.68.12 (Tag 066K)](https://stacks.math.columbia.edu/tag/066K)
* [Stacks Project, Lemma 15.68.14 (Tag 066M)](https://stacks.math.columbia.edu/tag/066M)
* [Stacks Project, Lemma 15.68.16 (Tag 066N)](https://stacks.math.columbia.edu/tag/066N)
* [Stacks Project, Lemma 15.68.18 (Tag 0DJF)](https://stacks.math.columbia.edu/tag/0DJF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.BaseChangeTorAmplitude (hasTorAmplitudeCanonical_of_iso)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.TorAmplitude

/-- Tor amplitude for the chosen derived tensor product, in terms of its comparison morphism. -/
private theorem hasTorAmplitude_canonicalTensorComparison_iff (R : Type u) [CommRing R]
    (K : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) :
    HasTorAmplitude (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor
        (canonicalTensorComparison R) (canonicalTensorIsLeftDerived R) K a b ↔
      HasTorAmplitudeCanonical R K a b :=
  (hasTorAmplitude_iff_hasFlatRepresentative _ _ K a b).trans
    (hasTorAmplitudeCanonical_iff_hasFlatRepresentative R K a b).symm

/-- If `B` placed in degree zero has Tor amplitude in `[c, d]` over `A` and `K` has Tor amplitude in
`[a, b]` over `B`, then `K`, after restriction of scalars, has Tor amplitude in `[a + c, b + d]`
over `A`. -/
theorem hasTorAmplitudeCanonical_restrictScalars_of_hasTorAmplitudeCanonical
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (a b c d : ℤ)
    (hB : HasTorAmplitudeCanonical A
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B))) c d)
    (hK : HasTorAmplitudeCanonical B (DerivedCategory.Q.obj K) a b) :
    HasTorAmplitudeCanonical A
      ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj K)) (a + c) (b + d) := by
  let F := ModuleCat.restrictScalars (algebraMap A B)
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct B
  let L := (CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)
  let e : (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B) ≅
      DerivedCategory.Q.obj L :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} B) 0).app (ModuleCat.of B B)
  have hL : HasTorAmplitudeCanonical A (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) c d :=
    hasTorAmplitudeCanonical_of_iso (((F.mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of B B)).symm ≪≫ F.mapDerivedCategory.mapIso e) c d hB
  -- The complex `L` is the unit of the derived tensor product.
  let e' : (T.tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj K :=
    ((T.tensor.obj (DerivedCategory.Q.obj K)).mapIso e).symm ≪≫
      T.rightUnitor.app (DerivedCategory.Q.obj K)
  exact hasTorAmplitudeCanonical_of_iso (F.mapDerivedCategory.mapIso e') _ _
    (hasTorAmplitudeCanonical_derivedTensorProduct A B K L a b c d hK hL)

end DCAG.TorAmplitude

open DCAG.TorAmplitude

namespace AlgebraicGeometry

/-- A ring homomorphism `f : R → S` has finite Tor dimension when `S`, as a module over `R` through
`f`, has Tor amplitude in some bounded interval. -/
def HasFiniteTorDimensionRingHom {R : Type u} {S : Type u}
    [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  let := f.toAlgebra
  ∃ a b : ℤ, HasTorAmplitudeCanonical R
    (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R S))) a b

/-- The structure map of an algebra has finite Tor dimension if and only if the algebra has. -/
private theorem hasFiniteTorDimensionRingHom_algebraMap_iff {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] :
    HasFiniteTorDimensionRingHom (algebraMap R S) ↔ ∃ a b : ℤ, HasTorAmplitudeCanonical R
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R S))) a b := by
  rw [HasFiniteTorDimensionRingHom, toAlgebra_algebraMap]

/-- Finite Tor dimension of a ring homomorphism: the target, as a module over the source, has finite
Tor dimension computed against every certified derived tensor product on the source. -/
theorem hasFiniteTorDimensionRingHom_iff_forall {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) :
    HasFiniteTorDimensionRingHom f ↔
      letI := f.toAlgebra
      ∀ D : CertifiedDerivedTensoring.{u, u} R,
        ModuleHasFiniteTorDimension D.tensor D.comparison D.isLeftDerived
          (ModuleCat.of R S) := by
  let := f.toAlgebra
  set K := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R S)
  constructor
  · rintro ⟨a, b, htor⟩ D
    exact ⟨a, b, (hasTorAmplitude_iff_hasFlatRepresentative D.comparison D.isLeftDerived K a
      b).mpr ((hasTorAmplitudeCanonical_iff_hasFlatRepresentative R K a b).mp htor)⟩
  · intro h
    obtain ⟨a, b, hamp⟩ := h (canonicalCertifiedDerivedTensoring R)
    exact ⟨a, b, (hasTorAmplitudeIn_canonicalCertified_iff R K a b).mp hamp⟩

/-! ### Composition and flat base change -/

/-- A flat ring homomorphism has finite Tor dimension. -/
theorem HasFiniteTorDimensionRingHom.of_flat {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.Flat) : HasFiniteTorDimensionRingHom f := by
  let := f.toAlgebra
  exact ⟨0, 0, hasTorAmplitudeCanonical_of_iso
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app _) 0 0
    ((hasTorDimensionLECanonical_iff_hasFlatRepresentative R (ModuleCat.of R S) 0).2.2 hf)⟩

/-- For algebras `R → S → T`, the restriction to `R` of the `S`-module `T` is `T`. -/
private noncomputable def restrictScalarsTowerIso (R S T : Type u) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S T) ≅ ModuleCat.of R T :=
  LinearEquiv.toModuleIso
    (show (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S T) ≃ₗ[R] T from
      { AddEquiv.refl T with map_smul' := fun r (t : T) ↦ algebraMap_smul S r t })

/-- A composition of ring homomorphisms of finite Tor dimension has finite Tor dimension. -/
@[stacks 066K]
theorem HasFiniteTorDimensionRingHom.comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hg : HasFiniteTorDimensionRingHom g)
    (hf : HasFiniteTorDimensionRingHom f) : HasFiniteTorDimensionRingHom (g.comp f) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  let F := ModuleCat.restrictScalars (algebraMap R S)
  let sR := CochainComplex.singleFunctor (ModuleCat.{u} R) 0
  obtain ⟨a, b, hg⟩ := hg
  obtain ⟨c, d, hf⟩ := hf
  let eS : DerivedCategory.Q.obj (sR.obj (ModuleCat.of R S)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (F.obj (ModuleCat.of S S)) :=
    DerivedCategory.Q.mapIso (sR.mapIso (restrictScalarsTowerIso R S S).symm) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app _).symm
  let eT : F.mapDerivedCategory.obj (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S T))) ≅
        DerivedCategory.Q.obj (sR.obj (ModuleCat.of R T)) :=
    F.mapDerivedCategoryFactors.app _ ≪≫ DerivedCategory.Q.mapIso
      ((F.mapCochainComplexSingleFunctor 0).app _ ≪≫ sR.mapIso (restrictScalarsTowerIso R S T))
  exact ⟨a + c, b + d, hasTorAmplitudeCanonical_of_iso eT _ _
    (hasTorAmplitudeCanonical_restrictScalars_of_hasTorAmplitudeCanonical R S _ a b c d
      (hasTorAmplitudeCanonical_of_iso eS _ _ hf) hg)⟩

/-- Finite Tor dimension is stable under flat base change. -/
@[stacks 066M]
theorem HasFiniteTorDimensionRingHom.of_isPushout_of_flat (R R' S S' : Type u) [CommRing R]
    [CommRing R'] [CommRing S] [CommRing S'] [Algebra R R'] [Algebra R S] [Algebra R S']
    [Algebra S S'] [Algebra R' S'] [IsScalarTower R S S'] [IsScalarTower R R' S']
    [Algebra.IsPushout R R' S S'] [Module.Flat R R']
    (h : HasFiniteTorDimensionRingHom (algebraMap R S)) :
    HasFiniteTorDimensionRingHom (algebraMap R' S') := by
  obtain ⟨a, b, h⟩ := hasFiniteTorDimensionRingHom_algebraMap_iff.1 h
  have hflat : (algebraMap R R').Flat := RingHom.flat_algebraMap_iff.2 ‹_›
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R R')
  have : PreservesFiniteLimits F := preservesFiniteLimits_extendScalars hflat
  have : F.Additive := additive_extendScalars hflat
  let e : F.obj (ModuleCat.of R S) ≅ ModuleCat.of R' S' :=
    ((FaithfullyFlat.extendScalarsCarrierEquiv R R' (ModuleCat.of R S)).trans
      (Algebra.IsPushout.equiv R R' S S').toLinearEquiv).toModuleIso
  refine hasFiniteTorDimensionRingHom_algebraMap_iff.2 ⟨a, b,
    (hasTorAmplitudeCanonical_iff_hasFlatRepresentative R' _ a b).2 (hasFlatRepresentative_of_iso
      (F.mapDerivedCategoryFactors.app _ ≪≫ DerivedCategory.Q.mapIso ?_)
      (hasFlatRepresentative_extendScalars hflat _ a b
        ((hasTorAmplitudeCanonical_iff_hasFlatRepresentative R _ a b).1 h)))⟩
  exact (F.mapCochainComplexSingleFunctor 0).app _ ≪≫
    (CochainComplex.singleFunctor (ModuleCat.{u} R') 0).mapIso e

/-! ### Descent along flat ring homomorphisms -/

/-- For a module in degree zero, the Tor amplitude computed with projective resolutions agrees with
the Tor amplitude for the chosen derived tensor product. -/
private theorem hasTorAmplitude_single_iff_canonical {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (a b : ℤ) :
    FaithfullyFlat.HasTorAmplitude ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) a b ↔
      HasTorAmplitudeCanonical R
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)) a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasTorAmplitude0DJF_single_of_canonical R M a b
    ((hasTorAmplitude_canonicalTensorComparison_iff R _ a b).2 h)⟩
  let P := FaithfullyFlat.projResComplex M
  have : P.IsStrictlyLE 0 := by
    change CochainComplex.IsStrictlyLE
      ((ProjectiveResolution.of M).complex.extend ComplexShape.embeddingDownNat) 0
    infer_instance
  let q : P ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M :=
    (ProjectiveResolution.of M).π'
  have hq : QuasiIso q := by
    change QuasiIso (HomologicalComplex.extendMap (ProjectiveResolution.of M).π
      ComplexShape.embeddingDownNat ≫ _)
    have : QuasiIso (HomologicalComplex.extendMap (ProjectiveResolution.of M).π
        ComplexShape.embeddingDownNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).2 (ProjectiveResolution.quasiIso _)
    infer_instance
  have hP : FaithfullyFlat.HasTorAmplitude P a b := fun N i hi ↦ by
    have := quasiIso_tensorRight_map (FaithfullyFlat.projResComplex_kFlat N) q
    exact (isoOfQuasiIsoAt ((tensorRight (FaithfullyFlat.projResComplex N)).map q) i).isZero_iff.2
      (h N i hi)
  have hP' := (hasTorAmplitude_iff_hasTorAmplitude0DJF (canonicalTensorComparison R)
    (canonicalTensorIsLeftDerived R) P (FaithfullyFlat.projResComplex_kFlat M)
    ⟨0, fun i hi ↦ P.isZero_of_isStrictlyLE 0 i hi⟩ (FaithfullyFlat.projResComplex_flat_X M)
    a b).2 hP
  exact hasTorAmplitudeCanonical_of_iso (asIso (DerivedCategory.Q.map q)) a b
    ((hasTorAmplitude_canonicalTensorComparison_iff R _ a b).1 hP')

/-- Finite Tor dimension of a ring homomorphism, computed with projective resolutions. -/
private theorem hasFiniteTorDimensionRingHom_iff_exists_hasTorAmplitude {R S : Type u} [CommRing R]
    [CommRing S] (f : R →+* S) :
    letI := f.toAlgebra
    HasFiniteTorDimensionRingHom f ↔ ∃ a b : ℤ, FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R S)) a b :=
  letI := f.toAlgebra
  exists₂_congr fun a b ↦ (hasTorAmplitude_single_iff_canonical (ModuleCat.of R S) a b).symm

/-- Tor amplitude computed with projective resolutions is invariant under isomorphism. -/
private theorem hasTorAmplitude_of_isoComplex {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (e : K ≅ L) {a b : ℤ}
    (h : FaithfullyFlat.HasTorAmplitude K a b) : FaithfullyFlat.HasTorAmplitude L a b :=
  fun M i hi ↦ (h M i hi).of_iso
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
      ((tensorRight (FaithfullyFlat.projResComplex M)).mapIso e.symm))

/-- The restriction to `R` of the complex `S[0]` of `S`-modules is `S[0]`. -/
private noncomputable def restrictScalarsSingleIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] :
    (CochainComplex.restrictScalars (algebraMap R S)).obj
        ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S)) ≅
      (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R S) :=
  ((ModuleCat.restrictScalars (algebraMap R S)).mapCochainComplexSingleFunctor 0).app _ ≪≫
    (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).mapIso (restrictScalarsTowerIso R S S)

/-- The base change to `B` of the complex `S[0]` of `S`-modules is `B[0]`. -/
private noncomputable def extendScalarsSingleIso (S B : Type u) [CommRing S] [CommRing B]
    [Algebra S B] :
    (CochainComplex.extendScalars (algebraMap S B)).obj
        ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S)) ≅
      (CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B) :=
  have : (ModuleCat.extendScalars (algebraMap S B)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap S B)).left_adjoint_additive
  ((ModuleCat.extendScalars (algebraMap S B)).mapCochainComplexSingleFunctor 0).app _ ≪≫
    (CochainComplex.singleFunctor (ModuleCat.{u} B) 0).mapIso
      ((FaithfullyFlat.extendScalarsCarrierEquiv S B (ModuleCat.of S S)).trans
        (TensorProduct.AlgebraTensorModule.rid S B B)).toModuleIso

/-- Let `R → S → B` be ring homomorphisms with `S → B` flat and `R → B` of finite Tor dimension.
Then the `S`-modules `Torᵢᴿ(S, M)` vanish after base change to `B` for `i` outside a bounded
interval. -/
private theorem exists_isZero_extendScalars_derivedTensorHomologyA {R S B : Type u} [CommRing R]
    [CommRing S] [CommRing B] [Algebra R S] [Algebra S B] [Module.Flat S B]
    (h : HasFiniteTorDimensionRingHom ((algebraMap S B).comp (algebraMap R S))) :
    ∃ a b : ℤ, ∀ (M : ModuleCat.{u} R) (i : ℤ), i < a ∨ b < i →
      IsZero ((ModuleCat.extendScalars (algebraMap S B)).obj (FaithfullyFlat.derivedTensorHomologyA
        R S ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S)) M i)) := by
  let := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := .of_algebraMap_eq' rfl
  obtain ⟨a, b, h⟩ := (hasFiniteTorDimensionRingHom_iff_exists_hasTorAmplitude _).1 h
  have h' := hasTorAmplitude_of_isoComplex
    ((CochainComplex.restrictScalars (algebraMap R B)).mapIso (extendScalarsSingleIso S B) ≪≫
      restrictScalarsSingleIso R B).symm h
  exact ⟨a, b, fun M i hi ↦ (FaithfullyFlat.isZero_restrictScalars_iff (algebraMap R B) _).1
    ((FaithfullyFlat.derivedTensorHomologyBIso R S B _ M i).isZero_iff.1 (h' M i hi))⟩

/-- An `R`-algebra `S` has Tor amplitude in `[a, b]` if the `S`-modules `Torᵢᴿ(S, M)` vanish for `i`
outside of it. -/
private theorem hasTorAmplitude_single_of_isZero {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {a b : ℤ}
    (h : ∀ (M : ModuleCat.{u} R) (i : ℤ), i < a ∨ b < i →
      IsZero (FaithfullyFlat.derivedTensorHomologyA R S
        ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S)) M i)) :
    FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R S)) a b :=
  hasTorAmplitude_of_isoComplex (restrictScalarsSingleIso R S) fun M i hi ↦
    (FaithfullyFlat.derivedTensorHomologyARestrictIso R S _ M i).isZero_iff.1
      ((FaithfullyFlat.isZero_restrictScalars_iff (algebraMap R S) _).2 (h M i hi))

/-- Let `f : R →+* A` and `g : A →+* B` be ring maps with `g` faithfully flat. If the composite
`g.comp f` has finite Tor dimension, then so has `f`. -/
theorem finiteTorDimensionRingHom_of_faithfullyFlat {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] (f : R →+* A) (g : A →+* B) (hg : g.FaithfullyFlat)
    (h : HasFiniteTorDimensionRingHom (g.comp f)) : HasFiniteTorDimensionRingHom f := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Module.FaithfullyFlat A B := hg
  obtain ⟨a, b, h⟩ := exists_isZero_extendScalars_derivedTensorHomologyA (R := R) (S := A)
    (B := B) h
  exact (hasFiniteTorDimensionRingHom_iff_exists_hasTorAmplitude f).2 ⟨a, b,
    hasTorAmplitude_single_of_isZero fun M i hi ↦
      (FaithfullyFlat.isZero_extendScalars_iff _).1 (h M i hi)⟩

/-! ### Locality -/

/-- A module over `R` is zero if its localizations at elements generating the unit ideal are. -/
private theorem isZero_of_isZero_localizationAway {R : Type u} [CommRing R] {s : Finset R}
    (hs : Ideal.span (s : Set R) = ⊤) (N : ModuleCat.{u} R)
    (hN : ∀ r : s, IsZero
      ((ModuleCat.extendScalars (algebraMap R (Localization.Away (r : R)))).obj N)) :
    IsZero N := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun x ↦ Module.eq_zero_of_isLocalized_span (s : Set R) hs
    (fun r : s ↦ TensorProduct R (Localization.Away (r : R)) N)
    (fun r ↦ TensorProduct.mk R (Localization.Away (r : R)) N 1) x fun r ↦ ?_
  have : Subsingleton (TensorProduct R (Localization.Away (r : R)) N) :=
    (FaithfullyFlat.extendScalarsCarrierEquiv R (Localization.Away (r : R)) N).toEquiv
      |>.subsingleton_congr.1 (ModuleCat.isZero_iff_subsingleton.1 (hN r))
  exact Subsingleton.elim _ _

/-- A ring homomorphism `R → S` has finite Tor dimension if the homomorphisms `R → S_r` have, for
finitely many `r` generating the unit ideal of `S`. -/
private theorem hasFiniteTorDimensionRingHom_of_span_eq_top {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {s : Finset S} (hs : Ideal.span (s : Set S) = ⊤)
    (h : ∀ r : s, HasFiniteTorDimensionRingHom
      ((algebraMap S (Localization.Away (r : S))).comp f)) :
    HasFiniteTorDimensionRingHom f := by
  let := f.toAlgebra
  have (r : s) : Module.Flat S (Localization.Away (r : S)) :=
    IsLocalization.flat _ (Submonoid.powers (r : S))
  choose a b h using fun r ↦
    exists_isZero_extendScalars_derivedTensorHomologyA (R := R) (S := S) (h r)
  obtain ⟨c, hc⟩ := (Set.finite_range a).bddBelow
  obtain ⟨d, hd⟩ := (Set.finite_range b).bddAbove
  exact (hasFiniteTorDimensionRingHom_iff_exists_hasTorAmplitude f).2 ⟨c, d,
    hasTorAmplitude_single_of_isZero fun M i hi ↦ isZero_of_isZero_localizationAway hs _ fun r ↦
      h r M i (hi.imp (·.trans_le (hc ⟨r, rfl⟩)) ((hd ⟨r, rfl⟩).trans_lt ·))⟩

/-- Finite Tor dimension passes to the principal localizations of a ring homomorphism. -/
private theorem hasFiniteTorDimensionRingHom_awayMap {R S R' S' : Type u} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] (f : R →+* S) (r : R) [Algebra R R'] [Algebra S S']
    [IsLocalization.Away r R'] [IsLocalization.Away (f r) S']
    (h : HasFiniteTorDimensionRingHom f) :
    HasFiniteTorDimensionRingHom (IsLocalization.Away.map R' S' f r) := by
  let := f.toAlgebra
  let := (IsLocalization.Away.map R' S' f r).toAlgebra
  let := ((algebraMap S S').comp f).toAlgebra
  have : IsScalarTower R S S' := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' S' := .of_algebraMap_eq fun x ↦ by
    simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map]
  have : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers r)) S' := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact ‹IsLocalization.Away (f r) S'›
  have : Algebra.IsPushout R S R' S' :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers r) R').1 this
  have : Algebra.IsPushout R R' S S' := this.symm
  have : Module.Flat R R' := IsLocalization.flat R' (Submonoid.powers r)
  exact .of_isPushout_of_flat R R' S S' h

/-- Finite Tor dimension of a ring homomorphism is a local property of ring maps. -/
theorem finiteTorDimensionRingHom_propertyIsLocal :
    RingHom.PropertyIsLocal HasFiniteTorDimensionRingHom.{u} := by
  have flat {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S] (r : R)
      [IsLocalization.Away r S] : HasFiniteTorDimensionRingHom (algebraMap R S) :=
    .of_flat (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat S (Submonoid.powers r)))
  constructor
  · intro R S _ _ f r R' S' _ _ _ _ _ _ hf
    exact hasFiniteTorDimensionRingHom_awayMap f r hf
  · refine (RingHom.ofLocalizationSpanTarget_iff_finite HasFiniteTorDimensionRingHom).2 ?_
    exact fun R S _ _ f s hs h ↦ hasFiniteTorDimensionRingHom_of_span_eq_top f hs h
  · classical
    refine (RingHom.ofLocalizationSpan_iff_finite HasFiniteTorDimensionRingHom).2 ?_
    intro R S _ _ f s hs h
    refine hasFiniteTorDimensionRingHom_of_span_eq_top f (s := s.image f)
      (by rw [Finset.coe_image, ← Ideal.map_span, hs, Ideal.map_top]) ?_
    rintro ⟨_, hy⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    have h' := (h ⟨r, hr⟩).comp (flat (Localization.Away r) r)
    rwa [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp] at h'
  · intro R S T _ _ _ _ s _ f hf
    exact (flat T s).comp hf

end AlgebraicGeometry
