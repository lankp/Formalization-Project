/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineEssentialSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectObjects
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectTriangulated
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.ColimitHom

/-!
# Relatively perfect objects come from a stage: the affine case

Let `i ↦ Rᵢ` be a filtered diagram of `R₀`-algebras with colimit `R`, and `A₀` a flat `R₀`-algebra
of finite presentation.  Every object of `D(𝒪_{Spec(R ⊗_{R₀} A₀)})` perfect relative to `Spec R` is,
for some `i`, the derived pullback of an object of `D(𝒪_{Spec(Rᵢ ⊗_{R₀} A₀)})` perfect relative to
`Spec Rᵢ`.  This is essential surjectivity in [Stacks, Tag 0DI8], in the affine case.  For `R → A`
flat and of finite presentation, `M̃` is perfect relative to `Spec R` if and only if the complex `M`
of `A`-modules is perfect relative to `R`.

## Main definitions

* `AlgebraicGeometry.AffinePerfectDescent.tildeObj`: the sheafification of a complex of `A`-modules,
  as an object of `D(𝒪_{Spec A})`.
* `AlgebraicGeometry.AffinePerfectDescent.derivedScalarRestrictionTildeIso`: this object over the
  inverse image of `𝒪_{Spec R}`.
* `AlgebraicGeometry.AffinePerfectDescent.derivedPullbackTildeObjIso`: its derived pullback along
  `Spec C ⟶ Spec B`.

## Main results

* `AlgebraicGeometry.AffinePerfectDescent.locallyHasFiniteTorDimension_tildeObj_iff`: `M̃` has
  locally finite Tor dimension over `Spec R` if and only if `M` has finite Tor dimension over `R`.
* `AlgebraicGeometry.AffinePerfectDescent.isPerfectRelativeTo_tildeObj_iff`: `M̃` is perfect
  relative to `Spec R` if and only if `M` is perfect relative to `R`.
* `AlgebraicGeometry.AffinePerfectDescent.exists_isPerfectRelativeTo_stage`: a relatively perfect
  object comes from some `Spec(Rᵢ ⊗_{R₀} A₀)`.

## References

* [Stacks Project, Tag 0DI8](https://stacks.math.columbia.edu/tag/0DI8)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 0DHS](https://stacks.math.columbia.edu/tag/0DHS)
* [Stacks Project, Tag 0DHY](https://stacks.math.columbia.edu/tag/0DHY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry StrictlyPerfect RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.AffinePerfectDescent

open AlgebraicGeometry.AffineRelativeTorAmplitude

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- For a flat `R`-algebra `A`, the morphism `Spec A ⟶ Spec R` is flat. -/
instance flat_specMap [Module.Flat R A] : Flat (specMap R A) :=
  (Flat.SpecMap_iff).2 (RingHom.flat_algebraMap_iff.2 inferInstance)

/-- For an `R`-algebra `A` of finite presentation, the morphism `Spec A ⟶ Spec R` is locally of
finite presentation. -/
instance locallyOfFinitePresentation_specMap [Algebra.FinitePresentation R A] :
    LocallyOfFinitePresentation (specMap R A) :=
  (LocallyOfFinitePresentation.SpecMap_iff _).2
    (RingHom.finitePresentation_algebraMap.2 inferInstance)

/-- The sheafification `M̃` of a complex `M` of `A`-modules, as an object of `D(𝒪_{Spec A})`. -/
abbrev tildeObj (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    DerivedCategory (OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace) :=
  DerivedCategory.Q.obj
    (((tilde.functor (CommRingCat.of A) :
        ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace
      ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)

/-- Restriction of scalars along `f⁻¹𝒪_{Spec R} ⟶ 𝒪_{Spec A}` carries `M̃` to the associated complex
of sheaves of `M` as a complex of `f⁻¹𝒪_{Spec R}`-modules, `relativeComplex`. -/
def derivedScalarRestrictionTildeIso (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    (Scheme.Hom.derivedScalarRestriction (specMap R A)).obj (tildeObj A M) ≅
      DerivedCategory.Q.obj (relativeComplex R A M) :=
  (Scheme.Hom.derivedScalarRestrictionFactors (specMap R A)).app _

section Iso

open DCAG.Cohomology.TorAmplitude

variable {Y : RingedSpace.{u, u}}

/-- Tor amplitude is invariant under isomorphism. -/
private theorem hasTorAmplitude_of_iso
    {E E' : DerivedCategory (OXMod.{u, u} Y)} (e : E ≅ E') {a b : ℤ}
    (h : HasTorAmplitude Y E a b) : HasTorAmplitude Y E' a b := fun F i hi ↦
  (h F i hi).of_iso ((DerivedCategory.homologyFunctor (OXMod.{u, u} Y) i).mapIso
    (((derTensor Y).tensor.mapIso e).symm.app _))

/-- Local finiteness of the Tor dimension is invariant under isomorphism. -/
private theorem locallyHasFiniteTorDimension_of_iso
    {E E' : DerivedCategory (OXMod.{u, u} Y)} (e : E ≅ E')
    (h : LocallyHasFiniteTorDimension Y E) : LocallyHasFiniteTorDimension Y E' := by
  obtain ⟨J, U, hU, hfin⟩ := h
  refine ⟨J, U, hU, fun i ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hfin i
  exact ⟨a, b, hasTorAmplitude_of_iso
    ((RingedSpace.restrictModules Y (U i)).mapDerivedCategory.mapIso e) hab⟩

/-- Finiteness of the Tor dimension of an object of `D(S)`, for a ring `S`, is invariant under
isomorphism. -/
theorem hasFiniteTorDimensionCanonical_iff_of_iso {S : Type u} [CommRing S]
    {K K' : DerivedCategory (ModuleCat.{u} S)} (e : K ≅ K') :
    HasFiniteTorDimensionCanonical S K ↔ HasFiniteTorDimensionCanonical S K' := by
  rw [hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical,
    hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical]
  exact ⟨fun ⟨a, b, hab⟩ ↦
      ⟨a, b, BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b hab⟩,
    fun ⟨a, b, hab⟩ ↦
      ⟨a, b, BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b hab⟩⟩

end Iso

/-- **`M̃` has locally finite Tor dimension over `f⁻¹𝒪_{Spec R}` if and only if `M` has finite Tor
dimension over `R`**, for a complex `M` of `A`-modules.  See also [Stacks, Tag 0DHY]. -/
theorem locallyHasFiniteTorDimension_tildeObj_iff (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    RingedSpace.LocallyHasFiniteTorDimension
        (RingedSpace.inverseImage (Spec (CommRingCat.of R)).toRingedSpace (specMap R A).base)
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((Scheme.Hom.derivedScalarRestriction (specMap R A)).obj (tildeObj A M)) ↔
      HasFiniteTorDimensionCanonical R (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) := by
  refine Iff.trans
    (RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iff.{u + 1, u + 1, u} _ _) ?_
  refine Iff.trans ⟨fun h ↦ locallyHasFiniteTorDimension_of_iso
      (derivedScalarRestrictionTildeIso R A M) h,
    fun h ↦ locallyHasFiniteTorDimension_of_iso
      (derivedScalarRestrictionTildeIso R A M).symm h⟩ ?_
  exact locallyHasFiniteTorDimension_relativeComplex_iff R A M

/-- **`M̃` is perfect relative to `Spec R` if and only if `M` is perfect relative to `R`**
([Stacks, Tag 0DHS]), for a flat ring map `R → A` of finite presentation and a complex `M` of
`A`-modules.  See also [Stacks, Tag 08E7] and [Stacks, Tag 0DHY]. -/
theorem isPerfectRelativeTo_tildeObj_iff [Module.Flat R A] [Algebra.FinitePresentation R A]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    (specMap R A).IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) (tildeObj A M) ↔
      PseudoCoherence.IsRelativelyPerfect.{u, u, u}
        (PseudoCoherence.canonicalDerivedTensoringDatum R).tensor
        (PseudoCoherence.canonicalDerivedTensoringDatum R).comparison
        (PseudoCoherence.canonicalDerivedTensoringDatum R).isLeftDerived
        (DerivedCategory.Q.obj M) := by
  have hpc := RingedSpace.isPseudoCoherent_tilde_iff M
  have htor := locallyHasFiniteTorDimension_tildeObj_iff R A M
  have hres : ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.obj
      (DerivedCategory.Q.obj M)) ≅ DerivedCategory.Q.obj
      (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M) :=
    (ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategoryFactors.app M
  have hdatum := PseudoCoherence.hasFiniteTorDimension_canonicalDerivedTensoringDatum_iff R
    ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.obj
      (DerivedCategory.Q.obj M))
  refine and_congr hpc (htor.trans (Iff.trans ?_ hdatum.symm))
  exact (hasFiniteTorDimensionCanonical_iff_of_iso hres).symm

/-- Relative perfectness of an object of `D(A)` is invariant under isomorphism. -/
private theorem isRelativelyPerfect_of_iso [Module.Flat R A] [Algebra.FinitePresentation R A]
    {dT : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R)}
    {cmp : ∀ N : ModuleCat.{u} R,
      DerivedCategory.Q ⋙ dT.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N) ⟶
        (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {ild : ∀ N : ModuleCat.{u} R,
      (dT.flip.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)
        ).IsLeftDerivedFunctor (cmp N)
        (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))}
    {K K' : DerivedCategory (ModuleCat.{u} A)} (e : K ≅ K')
    (h : PseudoCoherence.IsRelativelyPerfect.{u, u, u} dT cmp ild K) :
    PseudoCoherence.IsRelativelyPerfect.{u, u, u} dT cmp ild K' :=
  ⟨h.1.ofIso e, (hasFiniteTorDimension_iff_hasFiniteTorDimensionCanonical cmp ild _).2
    ((hasFiniteTorDimensionCanonical_iff_of_iso
      ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.mapIso e)).1
      ((hasFiniteTorDimension_iff_hasFiniteTorDimensionCanonical cmp ild _).1 h.2))⟩

/-- A pseudo-coherent object of `D(𝒪_{Spec A})` is the sheafification of a complex of
`A`-modules. -/
private theorem exists_tildeObj_iso_of_isPseudoCoherent
    (E : DerivedCategory (OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace))
    (hE : RingedSpace.IsPseudoCoherent (X := (Spec (CommRingCat.of A)).toRingedSpace) E) :
    ∃ M : CochainComplex (ModuleCat.{u} A) ℤ, Nonempty (tildeObj A M ≅ E) := by
  have hqc : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (Spec (CommRingCat.of A)).Modules n).obj E).IsQuasicoherent :=
    isQuasicoherentDerived_of_isPseudoCoherent (Spec (CommRingCat.of A)) E hE
  obtain ⟨K, ⟨eK⟩⟩ := exists_iso_tilde_mapDerivedCategory (CommRingCat.of A) E hqc
  obtain ⟨M, ⟨eM⟩⟩ : (DerivedCategory.Q (C := ModuleCat.{u} A)).essImage K :=
    Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) K
  exact ⟨M, ⟨((tilde.functor (CommRingCat.of A)).mapDerivedCategoryFactors.app M).symm ≪≫
    (tilde.functor (CommRingCat.of A)).mapDerivedCategory.mapIso eM ≪≫ eK⟩⟩

section AffineComparison

variable {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C)

/-- The derived pullback along `Spec φ` of `M̃`, for a complex `M` of `B`-modules, is the
sheafification of the derived extension of scalars of `M` along `φ : B → C`.  See also
[Stacks, Tag 08DW]. -/
def derivedPullbackTildeObjIso (Mi : CochainComplex (ModuleCat.{u} B) ℤ)
    (Ki : DerivedCategory (ModuleCat.{u} B)) (eMi : DerivedCategory.Q.obj Mi ≅ Ki) :
    (derivedPullback (Spec.map (CommRingCat.ofHom φ)).toLRSHom.toShHom).obj (tildeObj B Mi) ≅
      (tilde.functor (CommRingCat.of C)).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj Ki) :=
  (specDerivedPullback (CommRingCat.ofHom φ)).mapIso
      (((tilde.functor (CommRingCat.of B)).mapDerivedCategoryFactors.app Mi).symm ≪≫
        (tilde.functor (CommRingCat.of B)).mapDerivedCategory.mapIso eMi) ≪≫
    (affinePullbackComparison (CommRingCat.of B) (CommRingCat.of C)
      (CommRingCat.ofHom φ)).app Ki

end AffineComparison

section Descent

variable {R₀ : Type u} [CommRing R₀] {I : Type u} [Category.{u} I] [IsFiltered I]
  (F : I ⥤ CommAlgCat.{u} R₀) (c : Cocone F)
  (hc : IsColimit ((CommAlgCat.uliftFunctor.{u, u, u} R₀).mapCocone c))
  (A₀ : Type u) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
  [Algebra.FinitePresentation R₀ A₀]

include hc in
/-- **A relatively perfect object comes from a stage, affine case** ([Stacks, Tag 0DI8], essential
surjectivity in the affine case).  Let `i ↦ Rᵢ` be a filtered diagram of `R₀`-algebras with colimit
`R`, and `A₀` a flat `R₀`-algebra of finite presentation.  Every object of
`D(𝒪_{Spec(R ⊗_{R₀} A₀)})` perfect relative to `Spec R` is, for some `i`, the derived pullback of an
object of `D(𝒪_{Spec(Rᵢ ⊗_{R₀} A₀)})` perfect relative to `Spec Rᵢ`. -/
@[stacks 0DI8 "essential surjectivity, affine case"]
theorem exists_isPerfectRelativeTo_stage
    (E : DerivedCategory (OXMod.{u, u}
      (Spec (CommRingCat.of (c.pt ⊗[R₀] A₀))).toRingedSpace))
    (hE : (specMap c.pt (c.pt ⊗[R₀] A₀)).IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E) :
    ∃ (i : I) (Ei : DerivedCategory (OXMod.{u, u}
        (Spec (CommRingCat.of (PseudoCoherence.stageAlgebra F A₀ i))).toRingedSpace)),
      (specMap (F.obj i) (PseudoCoherence.stageAlgebra F A₀ i)).IsPerfectRelativeTo
          (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) Ei ∧
        Nonempty ((derivedPullback (Spec.map (CommRingCat.ofHom
          (PseudoCoherence.stageToLimitMap c A₀ i))).toLRSHom.toShHom).obj Ei ≅ E) := by
  obtain ⟨M, ⟨eE⟩⟩ := exists_tildeObj_iso_of_isPseudoCoherent (c.pt ⊗[R₀] A₀) E hE.1
  have := Scheme.Hom.isClosedUnderIsomorphisms_isPerfectRelativeTo
    (specMap c.pt (c.pt ⊗[R₀] A₀))
    (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
  have hEtilde := (Scheme.Hom.isPerfectRelativeTo (specMap c.pt (c.pt ⊗[R₀] A₀))
    (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)).prop_of_iso eE.symm hE
  obtain ⟨i, Ki, hKi, ⟨eKi⟩⟩ := PseudoCoherence.exists_relativelyPerfect_stage F c hc A₀
    (DerivedCategory.Q.obj M)
    ((isPerfectRelativeTo_tildeObj_iff c.pt (c.pt ⊗[R₀] A₀) M).1 hEtilde)
  obtain ⟨Mi, ⟨eMi⟩⟩ : (DerivedCategory.Q
      (C := ModuleCat.{u} (PseudoCoherence.stageAlgebra F A₀ i))).essImage Ki :=
    Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) Ki
  refine ⟨i, tildeObj (PseudoCoherence.stageAlgebra F A₀ i) Mi, ?_, ⟨?_⟩⟩
  · exact (isPerfectRelativeTo_tildeObj_iff (F.obj i)
      (PseudoCoherence.stageAlgebra F A₀ i) Mi).2
      (isRelativelyPerfect_of_iso (F.obj i) (PseudoCoherence.stageAlgebra F A₀ i) eMi.symm hKi)
  · exact derivedPullbackTildeObjIso (PseudoCoherence.stageToLimitMap c A₀ i) Mi Ki eMi ≪≫
      (tilde.functor (CommRingCat.of (c.pt ⊗[R₀] A₀))).mapDerivedCategory.mapIso eKi ≪≫
      (tilde.functor (CommRingCat.of (c.pt ⊗[R₀] A₀))).mapDerivedCategoryFactors.app M ≪≫ eE

end Descent

end AlgebraicGeometry.AffinePerfectDescent

end
