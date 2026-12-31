/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/Openness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# Semicontinuity of the fibre dimension

* `AlgebraicGeometry.isOpen_setOf_fiberDimensionAt_le`: for a morphism of schemes locally of finite
  type, the points where the local dimension of the fibre is at most `n` form an open subset.

## References

* [Stacks Project, Tag 02FZ](https://stacks.math.columbia.edu/tag/02FZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- For a morphism of affine schemes, the local dimension of the fibre at a point is the relative
dimension of the ring map at the prime. -/
public lemma affine_fiberDimensionAt_eq {R T : CommRingCat.{u}}
    (φ : R ⟶ T) (x : Spec T) :
    topologicalKrullDimAt ((Spec.map φ).fiber (Spec.map φ x))
        ((Spec.map φ).asFiber x) =
      @Algebra.relativeDimensionAt R T _ _ φ.hom.toAlgebra x.asIdeal x.isPrime := by
  let _ := φ.hom.toAlgebra
  rw [topologicalKrullDimAt_eq_of_homeomorph ((Spec.map φ).fiberHomeo _) _,
    Algebra.relativeDimensionAt]
  congr 1
  exact Subtype.ext ((Spec.map φ).fiberι_asFiber x)

/-- A subset whose preimages under the members of an open cover are open is open. -/
private lemma isOpen_of_forall_isOpen_preimage_cover {X : Scheme.{u}} (𝒰 : X.OpenCover)
    [∀ i, IsOpenImmersion (𝒰.f i)] {s : Set X} (h : ∀ i, IsOpen (𝒰.f i ⁻¹' s)) : IsOpen s := by
  refine (isOpen_iff_of_cover (fun i ↦ IsOpenImmersion.isOpen_range (𝒰.f i))
    (Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨𝒰.idx x, 𝒰.covers x⟩)).2 fun i ↦ ?_
  rw [(𝒰.f i).isOpenEmbedding.isOpen_iff_preimage_isOpen Set.inter_subset_left,
    Set.preimage_inter, Set.preimage_range, Set.univ_inter]
  exact h i

/-- **Stacks 02FZ.** For a morphism of schemes locally of finite type, the points where the local
dimension of the fibre is at most `n` form an open subset. -/
@[stacks 02FZ, ega "IV 13.1.3"]
public lemma isOpen_setOf_fiberDimensionAt_le {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (n : ℕ) :
    IsOpen {x : X |
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ (n : WithBot ℕ∞)} := by
  wlog hS : ∃ R, S = Spec R generalizing X S
  · let Υ : Scheme.OpenCover X := S.affineCover.pullback₁ f
    refine isOpen_of_forall_isOpen_preimage_cover Υ fun i ↦ ?_
    dsimp only [Υ] at i ⊢
    have hopenTarget : IsOpenImmersion (S.affineCover.f i) := S.affineCover.map_prop i
    have hftPull : LocallyOfFiniteType (S.affineCover.pullbackHom f i) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd f (S.affineCover.f i)))
    convert this (S.affineCover.pullbackHom f i) ⟨_, rfl⟩ using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [fiberDimensionAt_eq_of_open_square (Υ.f i) f (S.affineCover.pullbackHom f i)
      (S.affineCover.f i) (IsPullback.of_hasPullback f (S.affineCover.f i)).w x]
  obtain ⟨R, rfl⟩ := hS
  wlog hX : ∃ T, X = Spec T generalizing X f
  · refine isOpen_of_forall_isOpen_preimage_cover X.affineCover fun i ↦ ?_
    convert this (X.affineCover.f i ≫ f) ⟨_, rfl⟩ using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, fiberDimensionAt_eq_of_open_square
      (X.affineCover.f i) f (X.affineCover.f i ≫ f) (𝟙 _) (by simp) x]
  obtain ⟨T, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have : RingHom.FiniteType φ.hom :=
    HasRingHomProperty.Spec_iff.mp (show LocallyOfFiniteType (Spec.map φ) from inferInstance)
  algebraize [φ.hom]
  change @IsOpen (PrimeSpectrum T) PrimeSpectrum.zariskiTopology {x : PrimeSpectrum T |
    topologicalKrullDimAt ((Spec.map φ).fiber (Spec.map φ x))
      ((Spec.map φ).asFiber x) ≤ (n : WithBot ℕ∞)}
  convert (Algebra.isOpen_setOf_relativeDimensionAt_le (R := R) (S := T) n) using 1
  ext x
  exact (congrArg (· ≤ (n : WithBot ℕ∞)) (affine_fiberDimensionAt_eq φ x)).to_iff

end AlgebraicGeometry
