/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/UniversallyBoundedFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFromBasis
public import SchemeTheory.MorphismsOfSchemes.Affine.Artinian
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded

/-!
# Bounded degrees of fibres and flat surjective morphisms

* `AlgebraicGeometry.boundsFiberDegrees_of_comp_of_surjective_flat`: if `f` is flat and surjective,
  a bound for the degrees of the fibres of `f ≫ h` is one for those of `h`.

## References

* [Stacks Project, Tag 03JB](https://stacks.math.columbia.edu/tag/03JB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The target of a flat, surjective and quasi-compact morphism from a finite discrete scheme is
affine. -/
private theorem isAffine_of_flat_surjective_of_finite_discrete {A B : Scheme.{u}} (p : A ⟶ B)
    [Flat p] [Surjective p] [QuasiCompact p] [Finite A] [DiscreteTopology A] : IsAffine B := by
  have : Finite B := .of_surjective p p.surjective
  have hq : Topology.IsQuotientMap p := Flat.isQuotientMap_of_surjective p
  have : DiscreteTopology B :=
    discreteTopology_iff_forall_isOpen.mpr fun s ↦
      hq.isCoinducing.isOpen_preimage.mp (isOpen_discrete _)
  infer_instance

/-- Let `A ⟶ B` be a flat and surjective morphism of schemes over a field. If `A` is finite locally
free of degree `r` over the field, `B` is finite locally free of degree at most `r`. -/
private theorem exists_rank_le_of_flat_surjective_of_field {K : Type u} [Field K]
    {A B : Scheme.{u}} (gA : A ⟶ Spec (.of K)) (gB : B ⟶ Spec (.of K)) (p : A ⟶ B)
    (hpg : p ≫ gB = gA) [Flat p] [Surjective p] (r : ℕ)
    [DCAG.Morphisms.IsFiniteLocallyFreeOfRank gA r] :
    ∃ t : ℕ, t ≤ r ∧ DCAG.Morphisms.IsFiniteLocallyFreeOfRank gB t := by
  have : IsAffine A := isAffine_of_isAffineHom gA
  let _ : Algebra K Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ gA.appTop).hom.toAlgebra
  obtain ⟨hAfin, hAdim⟩ := finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank (k := K) gA r
  have : IsArtinianRing Γ(A, ⊤) := IsArtinianRing.of_finite K _
  have : IsLocallyArtinian A := IsLocallyArtinian.of_isImmersion A.isoSpec.hom
  have : IsArtinianScheme A :=
    { toIsLocallyArtinian := inferInstance, toCompactSpace := inferInstance }
  have : IsAffineHom p := by
    have : IsAffineHom (A.isoSpec.inv ≫ p) := isAffineHom_of_isArtinianRing (A.isoSpec.inv ≫ p)
    have hid : A.isoSpec.hom ≫ A.isoSpec.inv ≫ p = p := by simp
    exact hid ▸ (inferInstance : IsAffineHom (A.isoSpec.hom ≫ A.isoSpec.inv ≫ p))
  have : IsAffine B := isAffine_of_flat_surjective_of_finite_discrete p
  have hcomm : gB.appTop ≫ p.appTop = gA.appTop := by rw [← Scheme.Hom.comp_appTop, hpg]
  let _ : Algebra K Γ(B, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ gB.appTop).hom.toAlgebra
  let sect : Γ(B, ⊤) →ₗ[K] Γ(A, ⊤) :=
    { toFun := p.appTop.hom
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun k x ↦ by
        change p.appTop.hom (((Scheme.ΓSpecIso (.of K)).inv ≫ gB.appTop).hom k * x) =
          ((Scheme.ΓSpecIso (.of K)).inv ≫ gA.appTop).hom k * p.appTop.hom x
        rw [map_mul, ← hcomm]
        rfl }
  have hinj : Function.Injective sect :=
    ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := p)).mp
      ⟨inferInstance, inferInstance⟩).injective
  have : Module.Finite K Γ(B, ⊤) := Module.Finite.of_injective sect hinj
  exact ⟨Module.finrank K Γ(B, ⊤), hAdim ▸ LinearMap.finrank_le_finrank_of_injective hinj,
    DCAG.Morphisms.isFiniteLocallyFreeOfRank_of_basis gB _
      ⟨Module.finBasisOfFinrankEq K Γ(B, ⊤) rfl⟩⟩

/-- **Stacks 03JB.** Let `f` be surjective and flat. If the degrees of the fibres of `f ≫ h` are at
most `n`, so are those of the fibres of `h`. -/
@[stacks 03JB "specified bound"]
public theorem boundsFiberDegrees_of_comp_of_surjective_flat {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (h : Y ⟶ Z) [Surjective f] [Flat f] (n : ℤ)
    (hbound : BoundsFiberDegrees (f ≫ h) n) :
    BoundsFiberDegrees h n := by
  intro z
  obtain ⟨r, hr, hsource⟩ := hbound z
  have : DCAG.Morphisms.IsFiniteLocallyFreeOfRank
    ((f ≫ h).fiberToSpecResidueField z) r := hsource
  -- The fibre of `f ≫ h` over `z` is the base change of `f` along the fibre of `h` over `z`.
  let e := pullbackRightPullbackFstIso h (Z.fromSpecResidueField z) f
  let bc := pullback.snd f (pullback.fst h (Z.fromSpecResidueField z))
  let p : (f ≫ h).fiber z ⟶ h.fiber z := e.inv ≫ bc
  have hsq : IsPullback (pullback.fst f (pullback.fst h (Z.fromSpecResidueField z))) bc f
      (pullback.fst h (Z.fromSpecResidueField z)) :=
    IsPullback.of_hasPullback f (pullback.fst h (Z.fromSpecResidueField z))
  have hflate : Flat e.inv :=
    HasRingHomProperty.of_isOpenImmersion RingHom.Flat.containsIdentities
  have hflatbc : Flat bc := Flat.isStableUnderBaseChange.of_isPullback hsq inferInstance
  have hsurjbc : Surjective bc :=
    Surjective.instIsStableUnderBaseChangeScheme.of_isPullback hsq inferInstance
  have hflatp : Flat p := Flat.comp e.inv bc (hf := hflate) (hg := hflatbc)
  have hsurjp : Surjective p := ⟨bc.surjective.comp e.inv.surjective⟩
  have hpg : p ≫ h.fiberToSpecResidueField z = (f ≫ h).fiberToSpecResidueField z := by
    simpa only [p, e, bc, Scheme.Hom.fiberToSpecResidueField, Scheme.Hom.fiber,
      Category.assoc] using
      pullbackRightPullbackFstIso_inv_snd_snd h (Z.fromSpecResidueField z) f
  obtain ⟨t, ht, hrank⟩ := exists_rank_le_of_flat_surjective_of_field
    (K := ↑(Z.residueField z)) ((f ≫ h).fiberToSpecResidueField z)
    (h.fiberToSpecResidueField z) p hpg r
  exact ⟨t, by lia, hrank⟩

end AlgebraicGeometry

end
