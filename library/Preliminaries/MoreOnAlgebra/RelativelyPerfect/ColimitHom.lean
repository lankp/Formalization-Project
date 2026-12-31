/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/ColimitHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.FilteredColimit
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local

/-!
# Relatively perfect objects over a filtered colimit of rings

Let `R` be the colimit of a filtered diagram of `R₀`-algebras `R_i`, and `R₀ → A₀` flat of finite
presentation. Put `A_i = R_i ⊗ A₀` and `A = R ⊗ A₀`.

An object of `D(A)` that is perfect relative to `R` comes from an object of some `D(A_i)` that is
perfect relative to `R_i`. For a pseudo-coherent `K₀` and an `L₀` of finite Tor dimension over `R₀`,
the morphisms between their extensions of scalars to `A` are the colimit of those between the
extensions to the `A_i`.

## Main definitions

* `PseudoCoherence.canonicalDerivedTensoringDatum`: the canonical derived tensor product, as a datum
  of derived tensor products with modules
* `PseudoCoherence.stageDerivedObj`, `PseudoCoherence.limitDerivedObj`: the extensions of scalars to
  `A_i` and to `A`
* `PseudoCoherence.stageDerivedHomTransition`, `PseudoCoherence.stageDerivedHomComparison`: the maps
  between the groups of morphisms

## Main results

* `PseudoCoherence.derivedExtensionScalarsCompHom_eq`: the isomorphism for a composition is unique
* `PseudoCoherence.stageDerivedHom_descent`: the statement on morphisms; its halves are
  `PseudoCoherence.exists_stageDerivedHom` and `PseudoCoherence.exists_stageDerivedHomTransition_eq`
* `PseudoCoherence.exists_relativelyPerfect_stage`: the statement on objects

## Implementation notes

The rings and the modules have one universe, that of the canonical derived tensor product.

## References

* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
* [Stacks Project, Tag 0655](https://stacks.math.columbia.edu/tag/0655)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open DCAG.TorAmplitude
open scoped TensorProduct

namespace PseudoCoherence

universe uI uJ uR

attribute [local instance] HasDerivedCategory.standard

/-- The canonical derived tensor product as a datum of derived tensor products with modules. -/
def canonicalDerivedTensoringDatum (R : Type uR) [CommRing R] :
    DerivedTensoringDatum.{uR, uR} R where
  tensor := (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor
  comparison := canonicalTensorComparison R
  isLeftDerived := canonicalTensorIsLeftDerived R
  commShift _ :=
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).commShift_left _
  triangulated _ :=
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).exact_left _

/-- The finite Tor dimension for this datum is that for the canonical derived tensor product. -/
theorem hasFiniteTorDimension_canonicalDerivedTensoringDatum_iff (R : Type uR)
    [CommRing R] (K : DerivedCategory (ModuleCat.{uR} R)) :
    HasFiniteTorDimension (canonicalDerivedTensoringDatum R).tensor
        (canonicalDerivedTensoringDatum R).comparison
        (canonicalDerivedTensoringDatum R).isLeftDerived K ↔
      HasFiniteTorDimensionCanonical R K :=
  (exists₂_congr fun a b ↦ (hasTorAmplitude_iff_hasFlatRepresentative
    (canonicalDerivedTensoringDatum R).comparison
      (canonicalDerivedTensoringDatum R).isLeftDerived K a b).trans
        (hasTorAmplitudeCanonical_iff_hasFlatRepresentative R K a b).symm).trans
    (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical R K).symm

/-- Every algebra is isomorphic to its lift to its own universe. -/
theorem essSurj_commAlgCat_uliftFunctor (R : Type uR) [CommRing R] :
    (CommAlgCat.uliftFunctor.{uR, uR, uR} R).EssSurj where
  mem_essImage A := ⟨A, ⟨CommAlgCat.isoMk ULift.algEquiv⟩⟩

/-- The lift of algebras to their own universe is an equivalence. -/
theorem isEquivalence_commAlgCat_uliftFunctor (R : Type uR) [CommRing R] :
    (CommAlgCat.uliftFunctor.{uR, uR, uR} R).IsEquivalence :=
  let := essSurj_commAlgCat_uliftFunctor R
  Functor.IsEquivalence.mk

/-- A colimit of algebras is a colimit after the lift to their own universe. -/
def isColimitMapCoconeUliftFunctor {R₀ : Type uR} [CommRing R₀]
    {I : Type uR} [Category.{uR} I] {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit c) :
    IsColimit ((CommAlgCat.uliftFunctor.{uR, uR, uR} R₀).mapCocone c) :=
  letI := isEquivalence_commAlgCat_uliftFunctor R₀
  isColimitOfPreserves _ hc

section Composition

universe u v

/-- The morphism from the composition of two derived extensions of scalars to that along the
composition is unique. -/
theorem derivedExtensionScalarsCompHom_eq {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (f : A →+* B) (g : B →+* C)
    (τ : (totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, v} g).functor ⟶
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor)
    (hτ : ∀ P : CochainComplex (ModuleCat.{max u v} A) ℤ,
      τ.app (DerivedCategory.Q.obj P) ≫
          (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P =
        (derivedExtensionScalarsCompComparison.{u, v} f g).app P) :
    τ = derivedExtensionScalarsCompHom.{u, v} f g := by
  refine Functor.leftDerived_ext (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (ComplexShape.up ℤ)) _ τ _ ?_
  ext P
  exact (hτ P).trans (derivedExtensionScalarsCompHom_fac.{u, v} f g P).symm

end Composition

section Stages

variable {R₀ : Type uR} [CommRing R₀] {I : Type uI} [Category.{uJ} I]

/-- The isomorphism `ULift A₀ → A₀`. It is an abbreviation, since it is a map of Mathlib. -/
abbrev liftBaseRingHom (A₀ : Type uR) [CommRing A₀] : ULift.{uR} A₀ →+* A₀ :=
  ULift.ringEquiv.toRingHom

/-- The restriction of scalars from `D(A₀)` to `D(ULift A₀)`. It is an abbreviation, since it is a
functor of Mathlib. -/
abbrev baseLiftRestriction (A₀ : Type uR) [CommRing A₀] :
    DerivedCategory (ModuleCat.{uR} A₀) ⥤
      DerivedCategory (ModuleCat.{uR} (ULift.{uR} A₀)) :=
  (ModuleCat.restrictScalars.{uR} (liftBaseRingHom A₀)).mapDerivedCategory

/-- The homomorphism `ULift A₀ → A_i`. It is an abbreviation, since it is a composition of maps of
the library. -/
abbrev liftBaseToStageMap (F : I ⥤ CommAlgCat.{uR} R₀) (A₀ : Type uR) [CommRing A₀]
    [Algebra R₀ A₀] (i : I) : ULift.{uR} A₀ →+* stageAlgebra F A₀ i :=
  (baseToStageMap F A₀ i).comp (liftBaseRingHom A₀)

/-- The homomorphism `ULift A₀ → A`. It is an abbreviation, since it is a composition of maps of the
library. -/
abbrev liftBaseToLimitMap {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F) (A₀ : Type uR)
    [CommRing A₀] [Algebra R₀ A₀] : ULift.{uR} A₀ →+* c.pt ⊗[R₀] A₀ :=
  (baseToLimitMap c A₀).comp (liftBaseRingHom A₀)

/-- The extension of scalars of an object of `D(A₀)` to `A_i = R_i ⊗ A₀`. It is an abbreviation,
since it is a value of a functor of the library. -/
abbrev stageDerivedObj (F : I ⥤ CommAlgCat.{uR} R₀) (A₀ : Type uR) [CommRing A₀]
    [Algebra R₀ A₀] (i : I) (K : DerivedCategory (ModuleCat.{uR} A₀)) :
    DerivedCategory (ModuleCat.{uR} (stageAlgebra F A₀ i)) :=
  (totalDerivedExtensionScalars.{uR, uR, uR} (liftBaseToStageMap F A₀ i)).functor.obj
    ((baseLiftRestriction A₀).obj K)

/-- The extension of scalars of an object of `D(A₀)` to `A = R ⊗ A₀`. It is an abbreviation, since
it is a value of a functor of the library. -/
abbrev limitDerivedObj {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F) (A₀ : Type uR)
    [CommRing A₀] [Algebra R₀ A₀] (K : DerivedCategory (ModuleCat.{uR} A₀)) :
    DerivedCategory (ModuleCat.{uR} (c.pt ⊗[R₀] A₀)) :=
  (totalDerivedExtensionScalars.{uR, uR, uR} (liftBaseToLimitMap c A₀)).functor.obj
    ((baseLiftRestriction A₀).obj K)

/-- The composition `ULift A₀ → A_i → A_j` is `ULift A₀ → A_j`. -/
theorem stageMap_comp_liftBaseToStageMap (F : I ⥤ CommAlgCat.{uR} R₀) (A₀ : Type uR)
    [CommRing A₀] [Algebra R₀ A₀] {i j : I} (f : i ⟶ j) :
    (stageMap F A₀ f).comp (liftBaseToStageMap F A₀ i) = liftBaseToStageMap F A₀ j := by
  ext a
  simp [stageMap, baseToStageMap, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.map_tmul]

/-- The composition `ULift A₀ → A_i → A` is `ULift A₀ → A`. -/
theorem stageToLimitMap_comp_liftBaseToStageMap {F : I ⥤ CommAlgCat.{uR} R₀}
    (c : Cocone F) (A₀ : Type uR) [CommRing A₀] [Algebra R₀ A₀] (i : I) :
    (stageToLimitMap c A₀ i).comp (liftBaseToStageMap F A₀ i) = liftBaseToLimitMap c A₀ := by
  ext a
  simp [stageToLimitMap, baseToStageMap, baseToLimitMap,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul]

/-- The extension of scalars to `A_i` and then to `A_j` is that to `A_j`. -/
def stageDerivedExtensionIso (F : I ⥤ CommAlgCat.{uR} R₀) (A₀ : Type uR) [CommRing A₀]
    [Algebra R₀ A₀] {i j : I} (f : i ⟶ j) :
    (totalDerivedExtensionScalars.{uR, uR, uR} (liftBaseToStageMap F A₀ i)).functor ⋙
        (totalDerivedExtensionScalars.{uR, uR, uR} (stageMap F A₀ f)).functor ≅
      (totalDerivedExtensionScalars.{uR, uR, uR} (liftBaseToStageMap F A₀ j)).functor :=
  derivedExtensionScalarsComp.{uR, uR} (liftBaseToStageMap F A₀ i) (stageMap F A₀ f) ≪≫
    derivedExtensionScalarsCongr.{uR, uR} (stageMap_comp_liftBaseToStageMap F A₀ f)

/-- The extension of scalars to `A_i` and then to `A` is that to `A`. -/
def limitDerivedExtensionIso {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F) (A₀ : Type uR)
    [CommRing A₀] [Algebra R₀ A₀] (i : I) :
    (totalDerivedExtensionScalars.{uR, uR, uR} (liftBaseToStageMap F A₀ i)).functor ⋙
        (totalDerivedExtensionScalars.{uR, uR, uR} (stageToLimitMap c A₀ i)).functor ≅
      (totalDerivedExtensionScalars.{uR, uR, uR} (liftBaseToLimitMap c A₀)).functor :=
  derivedExtensionScalarsComp.{uR, uR} (liftBaseToStageMap F A₀ i) (stageToLimitMap c A₀ i) ≪≫
    derivedExtensionScalarsCongr.{uR, uR} (stageToLimitMap_comp_liftBaseToStageMap c A₀ i)

/-- The map from the morphisms over `A_i` to those over `A_j`, by extension of scalars. -/
def stageDerivedHomTransition (F : I ⥤ CommAlgCat.{uR} R₀) (A₀ : Type uR) [CommRing A₀]
    [Algebra R₀ A₀] {i j : I} (f : i ⟶ j) (K L : DerivedCategory (ModuleCat.{uR} A₀))
    (φ : stageDerivedObj F A₀ i K ⟶ stageDerivedObj F A₀ i L) :
    stageDerivedObj F A₀ j K ⟶ stageDerivedObj F A₀ j L :=
  (stageDerivedExtensionIso F A₀ f).inv.app ((baseLiftRestriction A₀).obj K) ≫
    (totalDerivedExtensionScalars.{uR, uR, uR} (stageMap F A₀ f)).functor.map φ ≫
    (stageDerivedExtensionIso F A₀ f).hom.app ((baseLiftRestriction A₀).obj L)

/-- The map from the morphisms over `A_i` to those over `A`, by extension of scalars. -/
def stageDerivedHomComparison {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F)
    (A₀ : Type uR) [CommRing A₀] [Algebra R₀ A₀] (i : I)
    (K L : DerivedCategory (ModuleCat.{uR} A₀))
    (φ : stageDerivedObj F A₀ i K ⟶ stageDerivedObj F A₀ i L) :
    limitDerivedObj c A₀ K ⟶ limitDerivedObj c A₀ L :=
  (limitDerivedExtensionIso c A₀ i).inv.app ((baseLiftRestriction A₀).obj K) ≫
    (totalDerivedExtensionScalars.{uR, uR, uR} (stageToLimitMap c A₀ i)).functor.map φ ≫
    (limitDerivedExtensionIso c A₀ i).hom.app ((baseLiftRestriction A₀).obj L)

end Stages

section HomDescent

variable {R₀ : Type uR} [CommRing R₀] {I : Type uI} [Category.{uJ} I] [IsFiltered I]
  (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
  (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
  (A₀ : Type uR) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
  [Algebra.FinitePresentation R₀ A₀]
  (K₀ L₀ : DerivedCategory (ModuleCat.{uR} A₀))

include hc in
/-- Let `K₀` be pseudo-coherent and `L₀` of finite Tor dimension over `R₀`. Every morphism between
their extensions of scalars to `A` comes from some `A_i`. Two morphisms over `A_i` that agree over
`A` agree over some `A_j`. -/
theorem stageDerivedHom_descent
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K₀)
    (hL : HasFiniteTorDimensionCanonical R₀
      ((ModuleCat.restrictScalars (algebraMap R₀ A₀)).mapDerivedCategory.obj L₀)) :
    (∀ ψ : limitDerivedObj c A₀ K₀ ⟶ limitDerivedObj c A₀ L₀,
        ∃ (i : I) (φ : stageDerivedObj F A₀ i K₀ ⟶ stageDerivedObj F A₀ i L₀),
          stageDerivedHomComparison c A₀ i K₀ L₀ φ = ψ) ∧
      ∀ (i : I) (φ φ' : stageDerivedObj F A₀ i K₀ ⟶ stageDerivedObj F A₀ i L₀),
        stageDerivedHomComparison c A₀ i K₀ L₀ φ =
            stageDerivedHomComparison c A₀ i K₀ L₀ φ' →
          ∃ (j : I) (f : i ⟶ j),
            stageDerivedHomTransition F A₀ f K₀ L₀ φ =
              stageDerivedHomTransition F A₀ f K₀ L₀ φ' := by
  obtain ⟨comp, -, hcomp, -, -, -, -, hhom, -, -, -⟩ :=
    relativelyPerfectComplexes_filteredColimit.{uI, uJ, uR, uR, uR} F c hc A₀
      (canonicalDerivedTensoringDatum R₀) (fun i ↦ canonicalDerivedTensoringDatum (F.obj i))
      (canonicalDerivedTensoringDatum c.pt)
  have hcompeq : ∀ {A B C : Type uR} [CommRing A] [CommRing B] [CommRing C]
      (f : A →+* B) (g : B →+* C),
      comp f g = derivedExtensionScalarsComp.{uR, uR} f g := fun f g ↦
    Iso.ext (derivedExtensionScalarsCompHom_eq.{uR, uR} f g _ fun P ↦ (hcomp f g P).symm)
  obtain ⟨H, eH, s, eTarget, hs, hstage, hlimit⟩ := hhom K₀ L₀ hK
    ((hasFiniteTorDimension_canonicalDerivedTensoringDatum_iff R₀ _).2 hL)
  have hstage' : ∀ {i j : I} (f : i ⟶ j)
      (φ : stageDerivedObj F A₀ i K₀ ⟶ stageDerivedObj F A₀ i L₀),
      eH j (H.map f ((eH i).symm φ)) = stageDerivedHomTransition F A₀ f K₀ L₀ φ := by
    intro i j f φ
    rw [hstage f, Equiv.apply_symm_apply]
    simp only [stageDerivedHomTransition, stageDerivedExtensionIso, hcompeq]
  have hlimit' : ∀ (i : I) (φ : stageDerivedObj F A₀ i K₀ ⟶ stageDerivedObj F A₀ i L₀),
      eTarget (s.ι.app i ((eH i).symm φ)) = stageDerivedHomComparison c A₀ i K₀ L₀ φ := by
    intro i φ
    rw [hlimit i φ]
    simp only [stageDerivedHomComparison, limitDerivedExtensionIso, hcompeq]
  refine ⟨fun ψ ↦ ?_, fun i φ φ' hφ ↦ ?_⟩
  · obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit hs (eTarget.symm ψ)
    refine ⟨i, eH i x, ?_⟩
    rw [← hlimit' i (eH i x), Equiv.symm_apply_apply, hx, Equiv.apply_symm_apply]
  · rw [← hlimit' i φ, ← hlimit' i φ'] at hφ
    obtain ⟨j, f, hf⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff' hs ((eH i).symm φ) ((eH i).symm φ')).1
        (eTarget.injective hφ)
    exact ⟨j, f, by rw [← hstage' f φ, ← hstage' f φ', hf]⟩

include hc in
/-- Let `K₀` be pseudo-coherent and `L₀` of finite Tor dimension over `R₀`. Every morphism between
their extensions of scalars to `A` comes from some `A_i`. -/
theorem exists_stageDerivedHom
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K₀)
    (hL : HasFiniteTorDimensionCanonical R₀
      ((ModuleCat.restrictScalars (algebraMap R₀ A₀)).mapDerivedCategory.obj L₀))
    (ψ : limitDerivedObj c A₀ K₀ ⟶ limitDerivedObj c A₀ L₀) :
    ∃ (i : I) (φ : stageDerivedObj F A₀ i K₀ ⟶ stageDerivedObj F A₀ i L₀),
      stageDerivedHomComparison c A₀ i K₀ L₀ φ = ψ :=
  (stageDerivedHom_descent F c hc A₀ K₀ L₀ hK hL).1 ψ

include hc in
/-- Let `K₀` be pseudo-coherent and `L₀` of finite Tor dimension over `R₀`. Two morphisms between
their extensions of scalars to `A_i` that agree over `A` agree over some `A_j`. -/
theorem exists_stageDerivedHomTransition_eq
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K₀)
    (hL : HasFiniteTorDimensionCanonical R₀
      ((ModuleCat.restrictScalars (algebraMap R₀ A₀)).mapDerivedCategory.obj L₀))
    (i : I) (φ φ' : stageDerivedObj F A₀ i K₀ ⟶ stageDerivedObj F A₀ i L₀)
    (hφ : stageDerivedHomComparison c A₀ i K₀ L₀ φ =
      stageDerivedHomComparison c A₀ i K₀ L₀ φ') :
    ∃ (j : I) (f : i ⟶ j),
      stageDerivedHomTransition F A₀ f K₀ L₀ φ =
        stageDerivedHomTransition F A₀ f K₀ L₀ φ' :=
  (stageDerivedHom_descent F c hc A₀ K₀ L₀ hK hL).2 i φ φ' hφ

end HomDescent

section ObjectDescent

variable {R₀ : Type uR} [CommRing R₀] {I : Type uI} [Category.{uJ} I] [IsFiltered I]
  (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
  (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
  (A₀ : Type uR) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
  [Algebra.FinitePresentation R₀ A₀]

include hc in
/-- An object of `D(A)` that is perfect relative to `R` is the extension of scalars of an object of
some `D(A_i)` that is perfect relative to `R_i`. -/
theorem exists_relativelyPerfect_stage
    (K : DerivedCategory (ModuleCat.{uR} (c.pt ⊗[R₀] A₀)))
    (hK : IsRelativelyPerfect.{uR, uR, uR}
      (canonicalDerivedTensoringDatum c.pt).tensor
      (canonicalDerivedTensoringDatum c.pt).comparison
      (canonicalDerivedTensoringDatum c.pt).isLeftDerived K) :
    ∃ (i : I) (Kᵢ : DerivedCategory (ModuleCat.{uR} (stageAlgebra F A₀ i))),
      IsRelativelyPerfect.{uR, uR, uR}
          (canonicalDerivedTensoringDatum (F.obj i)).tensor
          (canonicalDerivedTensoringDatum (F.obj i)).comparison
          (canonicalDerivedTensoringDatum (F.obj i)).isLeftDerived Kᵢ ∧
        Nonempty ((totalDerivedExtensionScalars.{uR, uR, uR}
          (stageToLimitMap c A₀ i)).functor.obj Kᵢ ≅ K) := by
  obtain ⟨-, -, -, -, -, -, hsurj, -, -, -, -⟩ :=
    relativelyPerfectComplexes_filteredColimit.{uI, uJ, uR, uR, uR} F c hc A₀
      (canonicalDerivedTensoringDatum R₀) (fun i ↦ canonicalDerivedTensoringDatum (F.obj i))
      (canonicalDerivedTensoringDatum c.pt)
  exact hsurj K hK

end ObjectDescent

end PseudoCoherence
