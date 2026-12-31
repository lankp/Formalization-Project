/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/Homothety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.HomothetyOverRing

/-!
# Biduality for a dualizing complex

Let `A` be a Noetherian ring, `ω` a dualizing complex and `K` an object of `D(A)` with finite
cohomology. Then the canonical morphism `K ⟶ RHom_A(RHom_A(K, ω), ω)` is an isomorphism.

## Main results

* `Dualizing.isIso_dualizingBidualityMor_of_isDualizingComplex`: the statement for `K` whose
  truncations are pseudo-coherent.
* `Dualizing.isIso_dualizingBidualityMor_of_finiteCohomology`: the statement above.
* `Dualizing.isPseudoCoherent_truncLEObj`: the truncations of an object with finite cohomology are
  pseudo-coherent.

## Implementation notes

The adjunction of derived tensor product and derived Hom over `A` is that over `ULift A`. So the
conditions of the criterion for biduality are proved for the restriction of scalars to `ULift A`.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 064Q](https://stacks.math.columbia.edu/tag/064Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex

namespace Dualizing

open DCAG.DerivedHom

universe u

section Final

universe v

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]

/-- The restriction of scalars from `A` to `ULift A`. It is an abbreviation, since it is a case of
`ModuleCat.restrictScalars`. -/
abbrev uliftRestrict : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} (ULift.{v} A) :=
  ModuleCat.restrictScalars.{max u v} (ULift.ringEquiv : ULift.{v} A ≃+* A).toRingHom

/-- The homothety of the restriction of scalars of a dualizing complex to `ULift A` is an
isomorphism. -/
theorem isIso_derivedHomothety_ulift_of_isDualizingComplex [IsNoetherianRing A]
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    IsIso (derivedHomothety
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} A))))
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).tensorUnitLeft
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω)) :=
  isIso_derivedHomothety_of_restrictScalars_isDualizingComplex
    (ULift.ringEquiv : ULift.{v} A ≃+* A)
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)) ω hω

/-- If `ω` has injective amplitude in `[a, b]`, so has its restriction of scalars to `ULift A`. -/
theorem hasInjectiveAmplitude_scalarPreimage (ω : DerivedCategory (ModuleCat.{max u v} A))
    (a b : ℤ) (hω : DCAG.InjectiveDimension.HasInjectiveAmplitude ω a b) :
    DCAG.InjectiveDimension.HasInjectiveAmplitude
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω) a b := by
  obtain ⟨I, hge, hle, hinj, ⟨eI⟩⟩ := hω
  have hF : (uliftRestrict.{u, v} A).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
      (ULift.ringEquiv : ULift.{v} A ≃+* A)
  refine ⟨((uliftRestrict.{u, v} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj I,
    isStrictlyGE_mapHomologicalComplex (uliftRestrict.{u, v} A) I a hge,
    isStrictlyLE_mapHomologicalComplex (uliftRestrict.{u, v} A) I b hle,
    fun i ↦ (uliftRestrict.{u, v} A).injective_obj_of_injective (hinj i), ⟨?_⟩⟩
  exact (uliftRestrict.{u, v} A).mapDerivedCategory.mapIso eI ≪≫
    (Functor.mapDerivedCategoryFactors (uliftRestrict.{u, v} A)).app I

/-- If `ω` has finite injective dimension, so has its restriction of scalars to `ULift A`. -/
theorem hasFiniteInjectiveDimension_scalarPreimage
    (ω : DerivedCategory (ModuleCat.{max u v} A))
    (hω : DCAG.InjectiveDimension.HasFiniteInjectiveDimension ω) :
    DCAG.InjectiveDimension.HasFiniteInjectiveDimension
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω) := by
  obtain ⟨a, b, hamp⟩ := hω
  exact ⟨a, b, hasInjectiveAmplitude_scalarPreimage.{u, v} A ω a b hamp⟩

/-- The derived endomorphisms of a dualizing complex are the unit of the derived tensor product. -/
def derivedHomSelfIsoUnit [IsNoetherianRing A]
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} A))) ≅
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).hom.obj
        (Opposite.op ((derivedScalarEquivalence.{u, v} A).inverse.obj ω),
          (derivedScalarEquivalence.{u, v} A).inverse.obj ω) :=
  have := isIso_derivedHomothety_ulift_of_isDualizingComplex.{u, v} A ω hω
  asIso (derivedHomothety
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).toDerivedHomAdjunction
    (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} A))))
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).tensorUnitLeft
    ((derivedScalarEquivalence.{u, v} A).inverse.obj ω))

/-- The derived endomorphisms of a dualizing complex have finite Tor amplitude. -/
theorem torAmplitude_derivedHomSelf [IsNoetherianRing A]
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    let D := derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)
    ∃ a b : ℤ, ∀ (N : ModuleCat.{max u v} (ULift.{v} A)) (i : ℤ), i ∉ Set.Icc a b →
      Limits.IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{max u v} (ULift.{v} A)) i).obj
        (D.tensor.obj
          (D.hom.obj
            (Opposite.op ((derivedScalarEquivalence.{u, v} A).inverse.obj ω),
              (derivedScalarEquivalence.{u, v} A).inverse.obj ω),
            (DerivedCategory.singleFunctor (ModuleCat.{max u v} (ULift.{v} A)) 0).obj N))) := by
  intro D
  refine ⟨0, 0, fun N i hi ↦ ?_⟩
  have hi' : i ≠ 0 := fun h ↦ hi (by simp [h])
  let e := derivedHomSelfIsoUnit.{u, v} A ω hω
  refine Limits.IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor
    (ModuleCat.{max u v} (ULift.{v} A)) i).mapIso
    (D.tensor.mapIso (Iso.prod e.symm (Iso.refl _)) ≪≫ D.tensorUnitLeft _))
  rcases lt_or_gt_of_ne hi' with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- Let `ω` be a dualizing complex and `K` an object whose truncations, over `ULift A`, are
pseudo-coherent. Then `K ⟶ RHom_A(RHom_A(K, ω), ω)` is an isomorphism. See also [SGA, 6 III 4.9.2].
-/
@[sga "6 III 4.9.2" "special case"]
theorem isIso_dualizingBidualityMor_of_isDualizingComplex [IsNoetherianRing A]
    (ω K : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω)
    (hK : ∀ n : ℤ, DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.TStructure.t.truncLE n).obj
        ((derivedScalarEquivalence.{u, v} A).inverse.obj K))) :
    IsIso (dualizingBidualityMor.{u, v} A ω K) :=
  isIso_dualizingBidualityMor_of_truncLE_pseudoCoherent A ω K
    (isIso_derivedHomothety_ulift_of_isDualizingComplex.{u, v} A ω hω)
    (hasFiniteInjectiveDimension_scalarPreimage.{u, v} A ω hω.finiteInjectiveDimension)
    (torAmplitude_derivedHomSelf.{u, v} A ω hω) hK

end Final

section Coherence

universe u₂ u₃ v₂

open DCAG.PseudoCoherence CategoryTheory.Pretriangulated

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The identity of a module, as a semilinear isomorphism with its restriction of scalars along an
isomorphism of rings. It is an abbreviation, since it is the identity. -/
abbrev restrictScalarsSemilinearEquiv {T : Type u₂} {S : Type u₃} [Ring T] [Ring S]
    (e : S ≃+* T) (M : ModuleCat.{v₂} T) :
    LinearEquiv (σ' := (e : S →+* T)) (e.symm : T →+* S) M
      ((ModuleCat.restrictScalars.{v₂} e.toRingHom).obj M) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change r • x = e (e.symm r) • x
    rw [e.apply_symm_apply]

/-- The restriction of scalars of a finite module along an isomorphism of rings is finite. -/
theorem finite_restrictScalars_ringEquiv {T : Type u₂} {S : Type u₃} [Ring T] [Ring S]
    (e : S ≃+* T) (M : ModuleCat.{v₂} T) [Module.Finite T M] :
    Module.Finite S ((ModuleCat.restrictScalars.{v₂} e.toRingHom).obj M) :=
  Module.Finite.of_surjective (restrictScalarsSemilinearEquiv e M).toLinearMap
    (restrictScalarsSemilinearEquiv e M).surjective

variable {T : Type u₂} [CommRing T] [IsNoetherianRing T]

/-- Over a Noetherian ring, the truncations of an object with finite cohomology have finite
cohomology. -/
theorem finite_homology_truncLEObj (L : DerivedCategory (ModuleCat.{v₂} T))
    (hL : ∀ k : ℤ, Module.Finite T
      ((DerivedCategory.homologyFunctor (ModuleCat.{v₂} T) k).obj L)) (m k : ℤ) :
    Module.Finite T ((DerivedCategory.homologyFunctor (ModuleCat.{v₂} T) k).obj
      ((DerivedCategory.TStructure.t.truncLE m).obj L)) := by
  by_cases hk : k ≤ m
  · let Tr := (DerivedCategory.TStructure.t.triangleLEGE m (m + 1) rfl).obj L
    have hTr : Tr ∈ distTriang (DerivedCategory (ModuleCat.{v₂} T)) :=
      DerivedCategory.TStructure.t.triangleLEGE_distinguished m (m + 1) rfl L
    have h3 : DerivedCategory.TStructure.t.IsGE
        ((DerivedCategory.TStructure.t.truncGE (m + 1)).obj L) (m + 1) := inferInstance
    have hmono : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{v₂} T) k).map Tr.mor₁) := by
      rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff Tr hTr (k - 1) k (by lia)]
      exact (DerivedCategory.isZero_of_isGE (hX := h3) _ (m + 1) (k - 1) (by lia)).eq_of_src _ _
    have : Module.Finite T
        ((DerivedCategory.homologyFunctor (ModuleCat.{v₂} T) k).obj Tr.obj₂) := hL k
    exact Module.Finite.of_injective
      ((DerivedCategory.homologyFunctor (ModuleCat.{v₂} T) k).map Tr.mor₁).hom
      ((ModuleCat.mono_iff_injective _).1 hmono)
  · have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{v₂} T) k).obj
        ((DerivedCategory.TStructure.t.truncLE m).obj L)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (DerivedCategory.isZero_of_isLE _ m k (by lia))
    infer_instance

/-- Over a Noetherian ring, the truncations of an object with finite cohomology are pseudo-coherent.
-/
theorem isPseudoCoherent_truncLEObj [Small.{v₂} T] (L : DerivedCategory (ModuleCat.{v₂} T))
    (hL : ∀ k : ℤ, Module.Finite T
      ((DerivedCategory.homologyFunctor (ModuleCat.{v₂} T) k).obj L)) (m : ℤ) :
    IsPseudoCoherent ((DerivedCategory.TStructure.t.truncLE m).obj L) :=
  ((pseudoCoherent_iff_boundedAbove_finite_homology
      ((DerivedCategory.TStructure.t.truncLE m).obj L) 0 PUnit).2.1).mpr
    ⟨⟨m, fun i hi ↦ DerivedCategory.isZero_of_isLE _ m i hi⟩,
      fun k ↦ finite_homology_truncLEObj L hL m k⟩

end Coherence

section Capstone

universe v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open DCAG.PseudoCoherence

variable (A : Type u) [CommRing A]

/-- The restriction of scalars to `ULift A` commutes with cohomology. -/
def uliftRestrictHomologyIso (K : DerivedCategory (ModuleCat.{max u v} A)) (k : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} A)) k).obj
        ((derivedScalarEquivalence.{u, v} A).inverse.obj K) ≅
      (uliftRestrict.{u, v} A).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) k).obj K) :=
  (DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso (uliftRestrict.{u, v} A) k).app K

/-- If `K` has finite cohomology, so has its restriction of scalars to `ULift A`. -/
theorem finite_homology_scalarPreimage (K : DerivedCategory (ModuleCat.{max u v} A))
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K)) (k : ℤ) :
    Module.Finite (ULift.{v} A)
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} A)) k).obj
        ((derivedScalarEquivalence.{u, v} A).inverse.obj K)) := by
  have _ := hK k
  have hfin : Module.Finite (ULift.{v} A) ((uliftRestrict.{u, v} A).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) k).obj K)) :=
    finite_restrictScalars_ringEquiv (ULift.ringEquiv : ULift.{v} A ≃+* A) _
  exact Module.Finite.equiv (uliftRestrictHomologyIso.{u, v} A K k).symm.toLinearEquiv

/-- If `K` has finite cohomology, the truncations of its restriction of scalars to `ULift A` are
pseudo-coherent. -/
theorem isPseudoCoherent_truncLE_scalarPreimage [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max u v} A))
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K)) (n : ℤ) :
    IsPseudoCoherent ((DerivedCategory.TStructure.t.truncLE n).obj
      ((derivedScalarEquivalence.{u, v} A).inverse.obj K)) := by
  have _ : IsNoetherianRing (ULift.{v} A) :=
    isNoetherianRing_of_ringEquiv A ULift.ringEquiv.symm
  exact isPseudoCoherent_truncLEObj _
    (fun k ↦ finite_homology_scalarPreimage.{u, v} A K hK k) n

/-- Let `ω` be a dualizing complex over a Noetherian ring `A` and `K` an object with finite
cohomology. Then `K ⟶ RHom_A(RHom_A(K, ω), ω)` is an isomorphism. See also [SGA, 5 I App.7.3], [SGA,
6 III 4.9.2]. -/
@[sga "5 I App.7.3" "special case", sga "6 III 4.9.2" "special case"]
theorem isIso_dualizingBidualityMor_of_finiteCohomology [IsNoetherianRing A]
    (ω K : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω)
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K)) :
    IsIso (dualizingBidualityMor.{u, v} A ω K) :=
  isIso_dualizingBidualityMor_of_isDualizingComplex.{u, v} A ω K hω
    (isPseudoCoherent_truncLE_scalarPreimage.{u, v} A K hK)

end Capstone

end Dualizing
