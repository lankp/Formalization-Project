/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseCoveringSieveDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ZariskiCoverSizeBound

/-!
# Descent along covering sieves: reduction to an affine base

Let `P` be a property of morphisms of schemes.  Effective descent for `P` along the covering
sieves of the big fppf site of `S` holds if it holds over affine objects `a`, provided that the size
of the source of a morphism with `P` is bounded by the size of its target, or that `P` implies
monomorphism.

## Main results

* `AlgebraicGeometry.Space.isEffectiveDescentAlongCoveringSieve_of_affineBase_of_size_le`
* `AlgebraicGeometry.Space.isEffectiveDescentAlongCoveringSieve_of_affineBase_of_le_monomorphisms`

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Assume effective descent for `P` along the covering sieves of affine objects.  Let `f : X ⟶ Y`,
`h : h_a ⟶ Y` and a covering sieve of `a` be a descent problem.  Then for every affine `V` over `a`
the base change of `X ×[Y] h_a ⟶ h_a` along `h_V ⟶ h_a` is `h_W ⟶ h_V` for a morphism `W ⟶ V` with
`P`. -/
theorem exists_isPullback_restrict_of_affineBase {P : MorphismProperty Scheme.{u}}
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (T : Sieve a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        T ∈ BigFppfOver.topology B S hS a →
        (∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.snd f (yoneda.map q ≫ h))) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h))
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    {a : BigFppfOver B S hS} (h : yoneda.obj a ⟶ Y) {T : Sieve a}
    (hTmem : T ∈ BigFppfOver.topology B S hS a)
    (hall : ∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
        (pullback.snd f (yoneda.map q ≫ h)))
    {V : BigFppfOver B S hS} (u : V ⟶ a)
    (hVaff : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) :
    ∃ (W : BigFppfOver B S hS) (pr : W ⟶ V) (k : yoneda.obj W ⟶ pullback f h),
      IsPullback k (yoneda.map pr) (pullback.snd f h) (yoneda.map u) ∧
        P ((BigFppfOver.toScheme B S hS).map pr) :=
  exists_isPullback_restrict_of_presheaf f h u <| H f hX hY (yoneda.map u ≫ h) (T.pullback u) hVaff
    ((BigFppfOver.topology B S hS).pullback_stable u hTmem) fun _ q hq ↦
      presheaf_pullback_snd_of_eq (by rw [Functor.map_comp, Category.assoc]) (hall (q ≫ u) hq)

/-- Let `P` be a property such that a morphism `W ⟶ Z` with `P` has `size W ≤ 2 ^ 2 ^ size Z`.  If
effective descent for `P` holds along the covering sieves of affine objects, then it holds along all
covering sieves. -/
theorem isEffectiveDescentAlongCoveringSieve_of_affineBase_of_size_le
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hsize : ∀ {Z W : Scheme.{u}} (g : W ⟶ Z), P g →
      W.size ≤ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ Z.size)
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (T : Sieve a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        T ∈ BigFppfOver.topology B S hS a →
        (∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.snd f (yoneda.map q ≫ h))) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h)) :
    IsEffectiveDescentAlongCoveringSieve B S hS P := by
  refine isEffectiveDescentAlongCoveringSieve_of_zariskiCover_of_size_le ?_
  intro X Y f hX hY a h T hTmem hall
  obtain ⟨W, k, hk, hsurj, hW⟩ :=
    exists_affineOpen_cover_isPullback (pullback.snd f h)
      (exists_isPullback_restrict_of_affineBase H f hX hY h hTmem hall)
  refine ⟨_, (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ ((BigFppfOver.toScheme B S hS).obj a).size,
    ((BigFppfOver.toScheme B S hS).obj a).mk_affineOpens_le_size.trans_lt a.left.property,
    B.cutoff_isStrongPrelimit (B.cutoff_isStrongPrelimit a.left.property), W, k, fun U ↦ ?_,
    hk, hsurj⟩
  obtain ⟨V, u, pr, hu, hP⟩ := hW U
  exact (hsize _ hP).trans (power_le_power_left two_ne_zero
    (power_le_power_left two_ne_zero
      (Scheme.size_le_of_isOpenImmersion ((BigFppfOver.toScheme B S hS).map u))))

/-- Let `P` be a property that implies monomorphism.  If effective descent for `P` holds along the
covering sieves of affine objects, then it holds along all covering sieves. -/
theorem isEffectiveDescentAlongCoveringSieve_of_affineBase_of_le_monomorphisms
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hPmono : P ≤ MorphismProperty.monomorphisms Scheme.{u})
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (T : Sieve a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        T ∈ BigFppfOver.topology B S hS a →
        (∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.snd f (yoneda.map q ≫ h))) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h)) :
    IsEffectiveDescentAlongCoveringSieve B S hS P := by
  refine isEffectiveDescentAlongCoveringSieve_of_affineBase_of_size_le (fun g hg ↦ ?_) H
  have _ : Mono g := hPmono _ hg
  refine (Scheme.size_le_of_mono g).trans (max_le
    (power_le_power_left two_ne_zero (Scheme.mk_le_two_pow_size _)) ?_)
  exact (Cardinal.cantor _).le.trans (power_le_power_left two_ne_zero (Cardinal.cantor _).le)

end AlgebraicGeometry.Space
