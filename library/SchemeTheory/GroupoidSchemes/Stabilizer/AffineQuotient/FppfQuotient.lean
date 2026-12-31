/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/AffineQuotient/FppfQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.FiniteFreeResidueExtension
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.Representability
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import Mathlib.RingTheory.Finiteness.Descent
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.Stabilizer.AffineQuotient.LocalInvariants
public import SchemeTheory.TopologiesOnSchemes.Fppf.PointsLocallySurjective
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Finite flat equivalence relations on affine schemes

Let `G` be a groupoid scheme over `S` with affine object and arrow schemes and finite locally free
source and target, such that the arrows are an equivalence relation on the objects. Then the
spectrum of the ring of invariant functions is the fppf quotient of the object scheme: the
canonical morphism to it is finite locally free, the relation is its kernel pair, and it
represents the quotient sheaf on a big fppf site.

## Main definitions

* `AlgebraicGeometry.quotientBaseMap`: the structure morphism of the invariant spectrum over `S`.
* `AlgebraicGeometry.quotientOver` and `AlgebraicGeometry.quotientProjection`: the invariant
  spectrum over `S` and the canonical morphism to it.

## Main results

* `AlgebraicGeometry.GroupoidScheme.isFiniteLocallyFree_objectsToInvariantSpectrum`: the quotient
  map is finite locally free.
* `AlgebraicGeometry.GroupoidScheme.isPullback_objectsToInvariantSpectrum`: the arrow scheme is its
  kernel pair.
* `AlgebraicGeometry.GroupoidScheme.isIso_quotientSheafToPoints_of_isPullback`: a surjective finite
  locally free morphism with this kernel pair represents the fppf quotient sheaf.
* `AlgebraicGeometry.quotientSheaf_isRepresented`: the invariant spectrum represents the fppf
  quotient sheaf.

## References

* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids DCAG.Morphisms
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-! ### The quotient over a local invariant ring -/

/-- A finite basis of the object ring over the invariant ring makes the quotient map finite
locally free. -/
private theorem isFiniteLocallyFree_objectsToInvariantSpectrum_of_basis
    {S : Scheme.{u}} (G : GroupoidScheme S) [IsAffine G.objects.left]
    {n : ℕ} (b : Module.Basis (Fin n) (invariantRing G) Γ(G.objects.left, ⊤)) :
    IsFiniteLocallyFree (objectsToInvariantSpectrum G) := by
  have : Module.Free (invariantRing G) Γ(G.objects.left, ⊤) := Module.Free.of_basis b
  have hfin : Module.Finite (invariantRing G) Γ(G.objects.left, ⊤) := Module.Finite.of_basis b
  have : Module.FinitePresentation (invariantRing G) Γ(G.objects.left, ⊤) :=
    Module.finitePresentation_of_projective _ _
  have hfp : Algebra.FinitePresentation (invariantRing G) Γ(G.objects.left, ⊤) :=
    (Module.FinitePresentation.iff_finitePresentation_of_finite _ _).mp ‹_›
  have hflat : Module.Flat (invariantRing G) Γ(G.objects.left, ⊤) := inferInstance
  refine (MorphismProperty.cancel_left_of_respectsIso @IsFiniteLocallyFree
    G.objects.left.isoSpec.hom _).mpr
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr ?_)
  rw [IsFinite.SpecMap_iff, Flat.SpecMap_iff, LocallyOfFinitePresentation.SpecMap_iff]
  exact ⟨hfin, hflat, hfp⟩

/-- If the arrow ring is the tensor square of the object ring over the invariant ring, then the
arrow scheme is the kernel pair of the quotient map. -/
private theorem isPullback_objectsToInvariantSpectrum_of_tensorEquiv {S : Scheme.{u}}
    (G : GroupoidScheme S) [IsAffine G.objects.left] [IsAffine G.arrows.left]
    (e : Γ(G.objects.left, ⊤) ⊗[invariantRing G] Γ(G.objects.left, ⊤) ≃+*
      Γ(G.arrows.left, ⊤))
    (he : ∀ a a', e (a ⊗ₜ[invariantRing G] a') = sourceMap G a * targetMap G a') :
    IsPullback G.target.left G.source.left (objectsToInvariantSpectrum G)
      (objectsToInvariantSpectrum G) := by
  have hpush : IsPushout (CommRingCat.ofHom (Subring.subtype (invariantRing G)))
      (CommRingCat.ofHom (Subring.subtype (invariantRing G)))
      G.source.left.appTop G.target.left.appTop := by
    refine (CommRingCat.isPushout_tensorProduct (invariantRing G) Γ(G.objects.left, ⊤)
      Γ(G.objects.left, ⊤)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toCommRingCatIso
      rfl rfl (CommRingCat.hom_ext ?_) (CommRingCat.hom_ext ?_)
    · ext a
      change e (a ⊗ₜ[invariantRing G] 1) = sourceMap G a
      rw [he, map_one, mul_one]
    · ext a
      change e (1 ⊗ₜ[invariantRing G] a) = targetMap G a
      rw [he, map_one, one_mul]
  refine IsPullback.flip ?_
  refine (isPullback_SpecMap_of_isPushout _ _ _ _ hpush).of_iso' G.arrows.left.isoSpec
    G.objects.left.isoSpec G.objects.left.isoSpec (Iso.refl _)
    (Scheme.isoSpec_hom_naturality G.source.left)
    (Scheme.isoSpec_hom_naturality G.target.left) (Category.comp_id _).symm
    (Category.comp_id _).symm

/-- Over a local invariant ring with infinite residue field, the quotient map of an
equivalence relation is finite locally free and the arrow scheme is its kernel pair. -/
private theorem finiteLocallyFree_and_isPullback_of_local_invariants {S : Scheme.{u}}
    (G : GroupoidScheme S) [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] [IsLocalRing (invariantRing G)]
    [Infinite (IsLocalRing.ResidueField (invariantRing G))] :
    IsFiniteLocallyFree (objectsToInvariantSpectrum G) ∧
      IsPullback G.target.left G.source.left (objectsToInvariantSpectrum G)
        (objectsToInvariantSpectrum G) := by
  obtain ⟨n, b, e, he⟩ := exists_basis_tensorEquiv_of_local_invariants G
  exact ⟨isFiniteLocallyFree_objectsToInvariantSpectrum_of_basis G b,
    isPullback_objectsToInvariantSpectrum_of_tensorEquiv G e he⟩

/-! ### Descending to an arbitrary invariant ring -/

/-- Base changing an equivalence relation along an extension of the invariant ring gives an
equivalence relation. -/
private theorem baseChange_isEquivalenceRelation {S : Scheme.{u}} {G : GroupoidScheme S}
    [IsEquivalenceRelation G.target G.source] {C' : Type u} [CommRing C']
    [Algebra (invariantRing G) C'] (H : AffineInvariantBaseChange G C') :
    IsEquivalenceRelation H.groupoid.target H.groupoid.source := by
  have hm {T : Over (Spec (.of C'))} (f g : T ⟶ H.groupoid.arrows)
      (ht : f ≫ H.groupoid.target = g ≫ H.groupoid.target)
      (hs : f ≫ H.groupoid.source = g ≫ H.groupoid.source) : f = g := by
    refine Over.OverMorphism.ext (H.arrows_isPullback.hom_ext ?_ ((Over.w f).trans (Over.w g).symm))
    refine arrows_hom_ext G _ _ ?_ ?_
    · simpa only [Over.comp_left, Category.assoc, ← H.projection_target] using
        congrArg (fun k : T ⟶ H.groupoid.objects ↦ k.left ≫ H.objectsProjection) ht
    · simpa only [Over.comp_left, Category.assoc, ← H.projection_source] using
        congrArg (fun k : T ⟶ H.groupoid.objects ↦ k.left ≫ H.objectsProjection) hs
  exact ⟨⟨{
    right_cancellation := fun {_} f g ht hs ↦ hm f g ht hs
    r := H.groupoid.identity
    reflexivity₁ := H.groupoid.target_identity
    reflexivity₂ := H.groupoid.source_identity
    s := H.groupoid.inverse
    symmetry₁ := H.groupoid.target_inverse
    symmetry₂ := H.groupoid.source_inverse
    c := PullbackCone.mk (pullback.fst _ _) (pullback.snd _ _) pullback.condition
    isLimit := (IsPullback.of_hasPullback _ _).isLimit
    t := H.groupoid.comp
    transitivity₁ := H.groupoid.target_comp
    transitivity₂ := H.groupoid.source_comp }⟩⟩

/-- The structure morphism of the object scheme of a base-changed groupoid factors through its
own invariant spectrum by the canonical map to the invariant functions. -/
private theorem objectsToInvariantSpectrum_comp_specMap_canonicalMap {S : Scheme.{u}}
    {G : GroupoidScheme S} {C' : Type u} [CommRing C'] [Algebra (invariantRing G) C']
    (H : AffineInvariantBaseChange G C') :
    objectsToInvariantSpectrum H.groupoid ≫
        Spec.map (CommRingCat.ofHom H.canonicalMapToInvariantFunctions) =
      H.groupoid.objects.hom := by
  rw [objectsToInvariantSpectrum, Category.assoc, ← Spec.map_comp]
  change H.groupoid.objects.left.toSpecΓ ≫
    Spec.map ((Scheme.ΓSpecIso (.of C')).inv ≫ H.groupoid.objects.hom.appTop) = _
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  simp

/-- Base changing an equivalence relation along a flat local extension of the invariant ring
with infinite residue field makes its structure morphism finite locally free and exhibits its
arrow scheme as the kernel pair. -/
private theorem baseChange_finiteLocallyFree_and_isPullback {S : Scheme.{u}}
    {G : GroupoidScheme S} [IsEquivalenceRelation G.target G.source] {C' : Type u}
    [CommRing C'] [Algebra (invariantRing G) C'] [Module.Flat (invariantRing G) C']
    [IsLocalRing C'] [Infinite (IsLocalRing.ResidueField C')]
    (H : AffineInvariantBaseChange G C') :
    IsFiniteLocallyFree H.groupoid.objects.hom ∧
      IsPullback H.groupoid.target.left H.groupoid.source.left H.groupoid.objects.hom
        H.groupoid.objects.hom := by
  have : IsAffine H.groupoid.objects.left := IsAffine.of_isIso H.objectsIso.hom
  have : IsAffine H.groupoid.arrows.left := IsAffine.of_isIso H.arrowsIso.hom
  have : IsFiniteLocallyFree H.groupoid.source.left := H.source_isFiniteLocallyFree
  have : IsFiniteLocallyFree H.groupoid.target.left := H.target_isFiniteLocallyFree
  have : IsEquivalenceRelation H.groupoid.target H.groupoid.source :=
    baseChange_isEquivalenceRelation H
  let e := RingEquiv.ofBijective H.canonicalMapToInvariantFunctions
    (canonicalMapToInvariantFunctions_bijective_of_flat H)
  have : IsLocalRing (invariantRing H.groupoid) := e.isLocalRing
  have : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
  have : Infinite (IsLocalRing.ResidueField (invariantRing H.groupoid)) :=
    Infinite.of_injective (IsLocalRing.ResidueField.map e.toRingHom) (RingHom.injective _)
  obtain ⟨hf, hp⟩ := finiteLocallyFree_and_isPullback_of_local_invariants H.groupoid
  have : IsIso (Spec.map (CommRingCat.ofHom H.canonicalMapToInvariantFunctions)) := by
    change IsIso (Spec.map e.toCommRingCatIso.hom)
    infer_instance
  have hcomp := objectsToInvariantSpectrum_comp_specMap_canonicalMap H
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _⟩ := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp hf
    refine (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr ?_
    rw [← hcomp]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · refine hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso (Spec.map (CommRingCat.ofHom H.canonicalMapToInvariantFunctions))) (by simp)
      (by simp) ?_ ?_ <;> simpa using hcomp

/-- Base changing an equivalence relation along a flat local extension of the invariant ring
with infinite residue field makes the object ring flat over that extension. -/
private theorem baseChange_module_flat {S : Scheme.{u}} {G : GroupoidScheme S}
    [IsEquivalenceRelation G.target G.source] {C' : Type u} [CommRing C']
    [Algebra (invariantRing G) C'] [Module.Flat (invariantRing G) C'] [IsLocalRing C']
    [Infinite (IsLocalRing.ResidueField C')] (H : AffineInvariantBaseChange G C') :
    Module.Flat C' (C' ⊗[invariantRing G] Γ(G.objects.left, ⊤)) := by
  obtain ⟨hf, -⟩ := baseChange_finiteLocallyFree_and_isPullback H
  have : Flat H.groupoid.objects.hom := IsFiniteLocallyFree.flat _
  have : Flat (objectSchemeBaseChange G C').hom := by
    rw [show (objectSchemeBaseChange G C').hom =
      H.objectsIso.inv ≫ H.groupoid.objects.hom from by
        rw [← H.objectsIso_over, Iso.inv_hom_id_assoc]]
    infer_instance
  have hflat : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap C' (C' ⊗[invariantRing G] Γ(G.objects.left, ⊤))))) := by
    rw [show Spec.map (CommRingCat.ofHom
        (algebraMap C' (C' ⊗[invariantRing G] Γ(G.objects.left, ⊤)))) =
      Spec.map (Algebra.TensorProduct.comm (invariantRing G) Γ(G.objects.left, ⊤)
        C').toRingEquiv.toCommRingCatIso.hom ≫ (objectSchemeBaseChange G C').hom from by
          change _ = _ ≫ Spec.map _
          rw [← Spec.map_comp]
          congr 1]
    infer_instance
  exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hflat)

/-- Every local ring has a flat local extension with infinite residue field. -/
private theorem exists_flat_localRing_infinite_residueField (R : Type u) [CommRing R]
    [IsLocalRing R] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : IsLocalRing R')
      (_ : IsLocalHom (algebraMap R R')) (_ : Module.Flat R R'),
      Infinite (IsLocalRing.ResidueField R') := by
  have : Infinite (Polynomial (IsLocalRing.ResidueField R)) :=
    Infinite.of_injective (fun n ↦ (Polynomial.X : Polynomial _) ^ n) fun m n h ↦ by
      simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree h
  have : Infinite (RatFunc (IsLocalRing.ResidueField R)) :=
    Infinite.of_injective (algebraMap (Polynomial (IsLocalRing.ResidueField R)) _)
      (RatFunc.algebraMap_injective (IsLocalRing.ResidueField R))
  obtain ⟨R', hComm, hAlg, hLocal, hLocalHom, hflat, -, ⟨e⟩⟩ :=
    IsLocalRing.exists_flat_residueField_algEquiv R (RatFunc (IsLocalRing.ResidueField R))
  exact ⟨R', hComm, hAlg, hLocal, hLocalHom, hflat,
    Infinite.of_injective e.symm e.symm.injective⟩

/-- At any prime of the invariant ring there is a flat local base change `C'` of the invariant
ring with infinite residue field, faithfully flat over the localization, carrying a base change
of the groupoid. -/
private theorem exists_local_baseChange_over_localization
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    (p : Ideal (invariantRing G)) [p.IsPrime] :
    ∃ (C' : Type u) (_ : CommRing C') (_ : Algebra (invariantRing G) C')
      (_ : Algebra (Localization.AtPrime p) C')
      (_ : IsScalarTower (invariantRing G) (Localization.AtPrime p) C')
      (_ : Module.Flat (invariantRing G) C') (_ : IsLocalRing C')
      (_ : Infinite (IsLocalRing.ResidueField C'))
      (_ : Module.FaithfullyFlat (Localization.AtPrime p) C'),
      Nonempty (AffineInvariantBaseChange G C') := by
  obtain ⟨C', _, _, _, _, _, hinf⟩ :=
    exists_flat_localRing_infinite_residueField (Localization.AtPrime p)
  let : Algebra (invariantRing G) C' :=
    ((algebraMap (Localization.AtPrime p) C').comp (algebraMap (invariantRing G) _)).toAlgebra
  have : IsScalarTower (invariantRing G) (Localization.AtPrime p) C' :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨C', _, _, _, inferInstance, Module.Flat.trans _ (Localization.AtPrime p) C', _, hinf,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, exists_affineInvariantBaseChange G C'⟩

/-- For an equivalence relation with affine object and arrow schemes and finite locally free
source and target, the object ring is flat over the invariant ring. -/
private theorem module_flat_invariantRing {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    Module.Flat (invariantRing G) Γ(G.objects.left, ⊤) := by
  rw [flat_iff_flat_localizedModule_atMaximal]
  intro p _
  obtain ⟨C', _, _, _, _, _, _, _, _, ⟨H⟩⟩ := exists_local_baseChange_over_localization G p
  have : Module.Flat C' (C' ⊗[invariantRing G] Γ(G.objects.left, ⊤)) := baseChange_module_flat H
  have hbc : Module.Flat C' (C' ⊗[Localization.AtPrime p]
      (Localization.AtPrime p ⊗[invariantRing G] Γ(G.objects.left, ⊤))) :=
    (Module.Flat.equiv_iff (TensorProduct.AlgebraTensorModule.cancelBaseChange
      (invariantRing G) (Localization.AtPrime p) C' C' Γ(G.objects.left, ⊤))).mpr inferInstance
  exact (Module.Flat.equiv_iff
    (LocalizedModule.equivTensorProduct p.primeCompl Γ(G.objects.left, ⊤))).mpr
    ((Module.Flat.iff_flat_tensorProduct (Localization.AtPrime p) _ C').mp hbc)

/-! ### The arrow ring is the tensor square -/

/-- The two maps `D → A ⊗ D → (A ⊗ A) ⊗ D` agree. -/
private theorem includeRight_comp_map_includeLeft (C A D : Type u) [CommRing C] [CommRing A]
    [CommRing D] [Algebra C A] [Algebra C D] :
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight : D →ₐ[C] A ⊗[C] D).toRingHom ≫
        CommRingCat.ofHom (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : A →ₐ[C] A ⊗[C] A) (AlgHom.id C D)).toRingHom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight : D →ₐ[C] A ⊗[C] D).toRingHom ≫
        CommRingCat.ofHom (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : A →ₐ[C] A ⊗[C] A) (AlgHom.id C D)).toRingHom := by
  ext c
  simp

/-- If the two scalar extensions of a pair of algebra maps form a cocartesian square, then the
scalar extension of the canonical map out of the tensor square is injective. -/
private theorem injective_map_lift_of_isPushout {C A B D : Type u} [CommRing C] [CommRing A]
    [CommRing B] [CommRing D] [Algebra C A] [Algebra C B] [Algebra C D] (f g : A →ₐ[C] B)
    (hp : IsPushout
      (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : D →ₐ[C] A ⊗[C] D).toRingHom)
      (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : D →ₐ[C] A ⊗[C] D).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map f (AlgHom.id C D)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map g (AlgHom.id C D)).toRingHom)) :
    Function.Injective (Algebra.TensorProduct.map
      (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) (AlgHom.id C D)) := by
  have hw := includeRight_comp_map_includeLeft C A D
  refine Function.LeftInverse.injective (g := hp.desc _ _ hw) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul d c =>
      induction d using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b =>
          have hab : Algebra.TensorProduct.map
              (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) (AlgHom.id C D)
              ((a ⊗ₜ[C] b) ⊗ₜ[C] c) =
              (Algebra.TensorProduct.map f (AlgHom.id C D)).toRingHom (a ⊗ₜ[C] c) *
                (Algebra.TensorProduct.map g (AlgHom.id C D)).toRingHom (b ⊗ₜ[C] 1) := by
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            exact congrArg (fun z : B ↦ z ⊗ₜ[C] c)
              (Algebra.TensorProduct.lift_tmul f g (fun _ _ ↦ Commute.all _ _) a b)
          have hinl := congrArg (fun k : CommRingCat.of (A ⊗[C] D) ⟶
            CommRingCat.of ((A ⊗[C] A) ⊗[C] D) ↦ k.hom (a ⊗ₜ[C] c)) (hp.inl_desc _ _ hw)
          have hinr := congrArg (fun k : CommRingCat.of (A ⊗[C] D) ⟶
            CommRingCat.of ((A ⊗[C] A) ⊗[C] D) ↦ k.hom (b ⊗ₜ[C] 1)) (hp.inr_desc _ _ hw)
          simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
            CommRingCat.hom_ofHom] at hinl hinr
          rw [hab, map_mul, hinl, hinr]
          simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- After base change along a flat local extension with infinite residue field, the two scalar
extensions of the source and the target map form a cocartesian square. -/
private theorem isPushout_baseChange_sourceTarget {S : Scheme.{u}} {G : GroupoidScheme S}
    [IsEquivalenceRelation G.target G.source] {C' : Type u} [CommRing C']
    [Algebra (invariantRing G) C'] [Module.Flat (invariantRing G) C'] [IsLocalRing C']
    [Infinite (IsLocalRing.ResidueField C')] (H : AffineInvariantBaseChange G C') :
    letI := invariantRingAlgebraArrow G
    IsPushout
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        C' →ₐ[invariantRing G] objectRingBaseChange G C').toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        C' →ₐ[invariantRing G] objectRingBaseChange G C').toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (sourceAlgHom G)
        (AlgHom.id (invariantRing G) C')).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (targetAlgHom G)
        (AlgHom.id (invariantRing G) C')).toRingHom) := by
  let := invariantRingAlgebraArrow G
  refine IsPullback.unop (IsPullback.of_map_of_faithful Scheme.Spec ?_)
  refine (baseChange_finiteLocallyFree_and_isPullback H).2.of_iso H.arrowsIso H.objectsIso
    H.objectsIso (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [H.target_eq]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    congr 2
  · rw [H.source_eq]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    congr 2
  · simpa [objectSchemeBaseChange] using H.objectsIso_over.symm
  · simpa [objectSchemeBaseChange] using H.objectsIso_over.symm

/-- After base change along a flat local extension with infinite residue field, the canonical
map from the tensor square of the object ring to the arrow ring stays injective. -/
private theorem baseChange_tensorMap_injective {S : Scheme.{u}} {G : GroupoidScheme S}
    [IsEquivalenceRelation G.target G.source] {C' : Type u} [CommRing C']
    [Algebra (invariantRing G) C'] [Module.Flat (invariantRing G) C'] [IsLocalRing C']
    [Infinite (IsLocalRing.ResidueField C')] (H : AffineInvariantBaseChange G C') :
    letI := invariantRingAlgebraArrow G
    Function.Injective (Algebra.TensorProduct.map
      (Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G) fun _ _ ↦ Commute.all _ _)
      (AlgHom.id (invariantRing G) C')) := by
  let := invariantRingAlgebraArrow G
  exact injective_map_lift_of_isPushout (sourceAlgHom G) (targetAlgHom G)
    (isPushout_baseChange_sourceTarget H)

/-- If `1 ⊗ x` vanishes in `B ⊗[R] M`, then `1 ⊗ (1 ⊗ x)` vanishes in `B ⊗[A] (A ⊗[R] M)`. -/
private theorem one_tmul_one_tmul_eq_zero {R A B M : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [AddCommGroup M] [Module R M] (x : M) (h : (1 : B) ⊗ₜ[R] x = 0) :
    (1 : B) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] x) = 0 := by
  refine (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).injective ?_
  rwa [map_zero, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- An element of the tensor square of the object ring killed by the canonical map to the
arrow ring dies in every localization of the invariant ring at a maximal ideal. -/
private theorem one_tmul_eq_zero_of_lift_eq_zero {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source]
    (x : Γ(G.objects.left, ⊤) ⊗[invariantRing G] Γ(G.objects.left, ⊤))
    (hx : letI := invariantRingAlgebraArrow G
      Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G)
        (fun _ _ ↦ Commute.all _ _) x = 0)
    (p : Ideal (invariantRing G)) [p.IsMaximal] :
    (1 : Localization.AtPrime p) ⊗ₜ[invariantRing G] x = 0 := by
  let := invariantRingAlgebraArrow G
  obtain ⟨C', _, _, _, _, _, _, _, _, ⟨H⟩⟩ := exists_local_baseChange_over_localization G p
  have hz : x ⊗ₜ[invariantRing G] (1 : C') = 0 := by
    refine baseChange_tensorMap_injective H ?_
    rw [map_zero]
    change Algebra.TensorProduct.map _ (AlgHom.id (invariantRing G) C')
      (x ⊗ₜ[invariantRing G] 1) = 0
    rw [Algebra.TensorProduct.map_tmul, hx, AlgHom.id_apply, TensorProduct.zero_tmul]
  have hz' : (1 : C') ⊗ₜ[invariantRing G] x = 0 := by
    simpa using congrArg (TensorProduct.comm (invariantRing G) _ C') hz
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff (Localization.AtPrime p)
    (Localization.AtPrime p ⊗[invariantRing G]
      (Γ(G.objects.left, ⊤) ⊗[invariantRing G] Γ(G.objects.left, ⊤))) _).mp
    (one_tmul_one_tmul_eq_zero x hz')

/-- For an equivalence relation with affine object and arrow schemes and finite locally free
source and target, the canonical map from the tensor square of the object ring to the arrow
ring is injective. -/
private theorem tensorMap_injective {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    letI := invariantRingAlgebraArrow G
    Function.Injective (Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G)
      fun _ _ ↦ Commute.all _ _) := by
  let := invariantRingAlgebraArrow G
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  exact Module.eq_zero_of_localization_maximal
    (fun p _ ↦ Localization.AtPrime p ⊗[invariantRing G]
      (Γ(G.objects.left, ⊤) ⊗[invariantRing G] Γ(G.objects.left, ⊤)))
    (fun p _ ↦ TensorProduct.mk (invariantRing G) (Localization.AtPrime p) _ 1) x
    fun p hp ↦ one_tmul_eq_zero_of_lift_eq_zero G x hx p

/-! ### The quotient map is finite locally free and the relation is its kernel pair -/

/-- The source and target maps exhibit the arrow scheme as the kernel pair of the morphism to
the spectrum of the invariant functions. -/
@[stacks 03BM "the relation is the kernel pair"]
theorem isPullback_objectsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    IsPullback G.target.left G.source.left (objectsToInvariantSpectrum G)
      (objectsToInvariantSpectrum G) := by
  let := invariantRingAlgebraArrow G
  refine isPullback_objectsToInvariantSpectrum_of_tensorEquiv G
    (RingEquiv.ofBijective (Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G)
      fun _ _ ↦ Commute.all _ _).toRingHom
      ⟨tensorMap_injective G, tensorMap_surjective G⟩) fun a b ↦ ?_
  exact Algebra.TensorProduct.lift_tmul (sourceAlgHom G) (targetAlgHom G)
    (fun _ _ ↦ Commute.all _ _) a b

/-- The map of spectra induced by the inclusion of the invariant ring is flat. -/
private theorem flat_specMap_invariantRing {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    Flat (Spec.map (CommRingCat.ofHom (Subring.subtype (invariantRing G)))) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (module_flat_invariantRing G))

/-- The quotient map of an equivalence relation is flat. -/
private theorem flat_objectsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    Flat (objectsToInvariantSpectrum G) := by
  have := flat_specMap_invariantRing G
  change Flat (G.objects.left.isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (Subring.subtype (invariantRing G))))
  infer_instance

/-- The object ring of an equivalence relation is faithfully flat over the invariant ring. -/
private theorem faithfullyFlat_invariantRing {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    Module.FaithfullyFlat (invariantRing G) Γ(G.objects.left, ⊤) := by
  have := flat_specMap_invariantRing G
  have : Surjective (Spec.map (CommRingCat.ofHom (Subring.subtype (invariantRing G)))) :=
    ⟨fun x ↦ by
      obtain ⟨y, hy⟩ := surjective_objectsToInvariantSpectrum G x
      exact ⟨G.objects.left.isoSpec.hom y, hy⟩⟩
  exact RingHom.faithfullyFlat_algebraMap_iff.mp ((flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (Subring.subtype (invariantRing G)))).mp ⟨inferInstance, inferInstance⟩)

/-- The quotient map of an equivalence relation is finite. -/
private theorem isFinite_objectsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    IsFinite (objectsToInvariantSpectrum G) := by
  let : Algebra Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := (sourceMap G).toAlgebra
  let := invariantRingAlgebraArrow G
  let φ : (Γ(G.objects.left, ⊤) ⊗[invariantRing G] Γ(G.objects.left, ⊤)) →ₐ[Γ(G.objects.left, ⊤)]
      Γ(G.arrows.left, ⊤) :=
    { toRingHom := (Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G)
        fun _ _ ↦ Commute.all _ _).toRingHom
      commutes' a := (congrArg (sourceMap G a * ·) (map_one (targetMap G))).trans (mul_one _) }
  have : IsFinite G.source.left := IsFiniteLocallyFree.isFinite _
  have : Module.Finite Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := G.source.left.finite_appTop
  have : Module.Finite Γ(G.objects.left, ⊤)
      (Γ(G.objects.left, ⊤) ⊗[invariantRing G] Γ(G.objects.left, ⊤)) :=
    Module.Finite.equiv (AlgEquiv.ofBijective φ
      ⟨tensorMap_injective G, tensorMap_surjective G⟩).symm.toLinearEquiv
  have := faithfullyFlat_invariantRing G
  have : Module.Finite (invariantRing G) Γ(G.objects.left, ⊤) :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat Γ(G.objects.left, ⊤)
  have : IsFinite (Spec.map (CommRingCat.ofHom (Subring.subtype (invariantRing G)))) :=
    (IsFinite.SpecMap_iff _).mpr (show Module.Finite (invariantRing G) Γ(G.objects.left, ⊤) from
      inferInstance)
  change IsFinite (G.objects.left.isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (Subring.subtype (invariantRing G))))
  infer_instance

/-- The morphism from the object scheme to the spectrum of the invariant functions is finite
locally free. -/
@[stacks 03BM "finite locally free quotient map", sga "3 V 4.1" "affine case, (iv)"]
instance isFiniteLocallyFree_objectsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    IsFiniteLocallyFree (objectsToInvariantSpectrum G) := by
  have : Flat (objectsToInvariantSpectrum G) := flat_objectsToInvariantSpectrum G
  have : IsFinite (objectsToInvariantSpectrum G) := isFinite_objectsToInvariantSpectrum G
  have : Surjective (objectsToInvariantSpectrum G) :=
    ⟨surjective_objectsToInvariantSpectrum G⟩
  have : LocallyOfFinitePresentation G.target.left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp
      inferInstance |>.2.2
  refine (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
    ⟨inferInstance, inferInstance, ?_⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @LocallyOfFinitePresentation) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (isPullback_objectsToInvariantSpectrum G) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    inferInstance

/-! ### Representation of the quotient sheaf by a finite locally free kernel-pair quotient -/

/-- Let `K` be a groupoid scheme over `S` and let `π` be a morphism from its object scheme which is
finite locally free and surjective and which exhibits the target and the source of `K` as its
kernel pair. Then the canonical map from the fppf quotient sheaf of `K` to the functor of points of
the target of `π` is an isomorphism. -/
theorem isIso_quotientSheafToPoints_of_isPullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (K : GroupoidScheme S) {M : Over S} (π : K.objects ⟶ M)
    (hflf : IsFiniteLocallyFree π.left) (hsurj : Surjective π.left)
    (hpb : IsPullback K.target K.source π π)
    (hw : (groupoidPreRelation K).target ≫ π = (groupoidPreRelation K).source ≫ π) :
    IsIso (quotientSheafToPoints (BigFppfOver.topology B S hS) (Over.post B.inclusion)
      (groupoidPreRelation K) π hw
        (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS M)) := by
  have := hflf
  have := hsurj
  have : Flat π.left := IsFiniteLocallyFree.flat π.left
  have : LocallyOfFinitePresentation π.left :=
    IsFiniteLocallyFree.locallyOfFinitePresentation π.left
  have hk : IsIso (pullback.lift (groupoidPreRelation K).target
      (groupoidPreRelation K).source hw) := by
    have he : pullback.lift (groupoidPreRelation K).target (groupoidPreRelation K).source hw =
        hpb.isoPullback.hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, hpb.isoPullback_hom_fst, groupoidPreRelation_target]
      · rw [pullback.lift_snd, hpb.isoPullback_hom_snd, groupoidPreRelation_source]
    rw [he]
    infer_instance
  have := hk
  exact isIso_quotientSheafToPoints _ _ (groupoidPreRelation K) π hw _
    (isLocallySurjective_points_map_of_fppf B S hS π)
    inferInstance

end AlgebraicGeometry.GroupoidScheme

namespace AlgebraicGeometry

open GroupoidScheme

/-! ### The quotient over the base -/

/-- The structure morphism of the object scheme descends along the morphism to the spectrum of
the invariant functions. -/
@[stacks 03BM "descent of the quotient over the base"]
def quotientBaseMap {S : Scheme.{u}} (G : GroupoidScheme S) [IsAffine G.objects.left]
    [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    { f : Spec (.of (invariantRing G)) ⟶ S //
      objectsToInvariantSpectrum G ≫ f = G.objects.hom } := by
  obtain ⟨_, _, -⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      (objectsToInvariantSpectrum G)).mp inferInstance
  have : Surjective (objectsToInvariantSpectrum G) :=
    (surjective_iff _).2 (surjective_objectsToInvariantSpectrum G)
  have : EffectiveEpi (objectsToInvariantSpectrum G) := inferInstance
  have hcompat : ∀ {W : Scheme.{u}} (g₁ g₂ : W ⟶ G.objects.left),
      g₁ ≫ objectsToInvariantSpectrum G = g₂ ≫ objectsToInvariantSpectrum G →
      g₁ ≫ G.objects.hom = g₂ ≫ G.objects.hom := by
    intro W g₁ g₂ hg
    calc
      g₁ ≫ G.objects.hom =
          ((isPullback_objectsToInvariantSpectrum G).lift g₁ g₂ hg ≫ G.target.left) ≫
            G.objects.hom := by
        rw [(isPullback_objectsToInvariantSpectrum G).lift_fst g₁ g₂ hg]
      _ = (isPullback_objectsToInvariantSpectrum G).lift g₁ g₂ hg ≫ G.arrows.hom := by
        rw [Category.assoc, ← G.target.w]
      _ = ((isPullback_objectsToInvariantSpectrum G).lift g₁ g₂ hg ≫ G.source.left) ≫
            G.objects.hom := by
        rw [Category.assoc, ← G.source.w]
      _ = g₂ ≫ G.objects.hom := by
        rw [(isPullback_objectsToInvariantSpectrum G).lift_snd g₁ g₂ hg]
  exact ⟨EffectiveEpi.desc _ G.objects.hom hcompat, EffectiveEpi.fac _ G.objects.hom hcompat⟩

/-- The spectrum of the invariant functions, as a scheme over the base. -/
def quotientOver {S : Scheme.{u}} (G : GroupoidScheme S) [IsAffine G.objects.left]
    [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] : Over S :=
  Over.mk (quotientBaseMap G).val

/-- The canonical projection from the object scheme to the invariant quotient over the base. -/
def quotientProjection {S : Scheme.{u}} (G : GroupoidScheme S) [IsAffine G.objects.left]
    [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    G.objects ⟶ quotientOver G :=
  Over.homMk (objectsToInvariantSpectrum G) (quotientBaseMap G).property

/-- The scheme underlying the invariant quotient over the base is the spectrum of the invariant
functions. -/
@[simp]
theorem quotientOver_left {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    (quotientOver G).left = Spec (.of (invariantRing G)) := rfl

/-- The morphism of schemes underlying the projection to the invariant quotient over the base
is the morphism to the spectrum of the invariant functions. -/
@[simp]
theorem quotientProjection_left {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    (quotientProjection G).left = objectsToInvariantSpectrum G := rfl

/-- Over the base scheme, the arrow scheme is the kernel pair of the projection to the
invariant quotient. -/
theorem isPullback_quotientProjection {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    IsPullback G.target G.source (quotientProjection G) (quotientProjection G) :=
  (isPullback_objectsToInvariantSpectrum G).of_map (Over.forget S) (Over.OverMorphism.ext
    (show G.target.left ≫ objectsToInvariantSpectrum G =
      G.source.left ≫ objectsToInvariantSpectrum G from
      (source_comp_objectsToInvariantSpectrum G).symm))

/-- The spectrum of invariant functions represents the fppf quotient sheaf, with the
representing isomorphism compatible with the canonical projection from the objects. -/
@[stacks 03BM "representation of the fppf quotient sheaf"]
theorem quotientSheaf_isRepresented {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source]
    (B : BigFppfSite.{u}) (hS : B.Contains S) :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    let j : PreRelation G.arrows G.objects := prod.lift G.target G.source
    ∃ hM : Presheaf.IsSheaf J (points F (quotientOver G)),
      ∃ q : quotientSheaf J F j ⟶ (⟨points F (quotientOver G), hM⟩ : Sheaf J (Type u)),
        IsIso q ∧
          toQuotientSheaf J F j ≫ q.hom = F.op.whiskerLeft (yoneda.map (quotientProjection G)) := by
  have hw : (groupoidPreRelation G).target ≫ quotientProjection G =
      (groupoidPreRelation G).source ≫ quotientProjection G := by
    rw [groupoidPreRelation_target, groupoidPreRelation_source, (isPullback_quotientProjection G).w]
  exact ⟨BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS _,
    quotientSheafToPoints _ _ (groupoidPreRelation G) _ hw _,
    isIso_quotientSheafToPoints_of_isPullback B S hS G (quotientProjection G)
      (isFiniteLocallyFree_objectsToInvariantSpectrum G)
      ⟨surjective_objectsToInvariantSpectrum G⟩ (isPullback_quotientProjection G) hw,
    toQuotientSheaf_comp_quotientSheafToPoints _ _ _ _ hw _⟩

end AlgebraicGeometry

end

end
