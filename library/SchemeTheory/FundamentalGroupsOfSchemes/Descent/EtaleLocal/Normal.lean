/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Normal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.PropertiesOfSchemes.Normal
import Preliminaries.CommutativeAlgebra.Smooth.Normal
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.Varieties.Geometrically.NormalTFAE

/-!
# Normality is local in the étale topology

## Main results

* `AlgebraicGeometry.isNormal_of_smooth`: a scheme that is smooth over a normal scheme is normal.
* `AlgebraicGeometry.isNormal_of_forall_exists_flat`: a scheme is normal if normal schemes, flat
  over it, cover it.
* `AlgebraicGeometry.isLocal_isNormal_etalePrecoverage`: normality is local in the étale topology.

## References

* [Stacks Project, Tag 033C](https://stacks.math.columbia.edu/tag/033C)
* [Stacks Project, Tag 033G](https://stacks.math.columbia.edu/tag/033G)
* [Stacks Project, Tag 034F](https://stacks.math.columbia.edu/tag/034F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-- Let `A → B` be a faithfully flat ring map from a local ring to an integrally closed domain. Then
`A` is an integrally closed domain. -/
@[ega "IV 7.5.3" "(vi)"]
theorem isDomain_and_isIntegrallyClosed_of_faithfullyFlat (A B : Type*) [CommRing A]
    [IsLocalRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] [IsDomain B]
    [IsIntegrallyClosed B] : IsDomain A ∧ IsIntegrallyClosed A := by
  have hA : IsNormalRing A := isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat
    (IsNormalRing.of_isIntegrallyClosed B)
  exact hA.of_isLocalRing

namespace AlgebraicGeometry

/-- The global sections of a normal affine scheme form a normal ring. -/
theorem isNormalRing_appTop_of_isNormal (X : Scheme.{u}) [IsAffine X] [IsNormal X] :
    IsNormalRing Γ(X, ⊤) := by
  have h : IsNormal X ↔ ∀ U : X.affineOpens, IsNormalRing Γ(X, U) :=
    (isNormal_tfae X).out 1 2
  exact h.mp ‹IsNormal X› ⟨⊤, isAffineOpen_top X⟩

/-- An affine scheme is normal if its global sections form a normal ring. -/
theorem isNormal_of_isNormalRing_appTop {X : Scheme.{u}} [IsAffine X]
    (hX : IsNormalRing Γ(X, ⊤)) : IsNormal X := by
  have h : IsNormal X ↔
      ∃ (I : Type u) (U : I → X.affineOpens),
        IsOpenCover (fun i ↦ (U i : X.Opens)) ∧ ∀ i, IsNormalRing Γ(X, U i) :=
    (isNormal_tfae X).out 1 3
  exact h.mpr ⟨PUnit, fun _ ↦ ⟨⊤, isAffineOpen_top X⟩, IsOpenCover.mk (by simp), fun _ ↦ hX⟩

/-- A scheme isomorphic to a normal scheme is normal. -/
instance isClosedUnderIsomorphisms_isNormal :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X : Scheme.{u} ↦ IsNormal X) where
  of_iso e hX := @isNormal_of_iso _ _ e.symm hX

/-- A scheme that is smooth over a normal affine scheme is normal. -/
theorem isNormal_of_smooth_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsAffine Y]
    [IsNormal Y] : IsNormal X := by
  refine isNormal_of_openCover X.affineCover fun i ↦ ?_
  let : Algebra Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤) := (X.affineCover.f i ≫ f).appTop.hom.toAlgebra
  have : Algebra.Smooth Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤) :=
    (HasRingHomProperty.appTop @Smooth (X.affineCover.f i ≫ f)
      (HasRingHomProperty.comp_of_isOpenImmersion @Smooth (X.affineCover.f i) f ‹_›)).toAlgebra
  exact isNormal_of_isNormalRing_appTop
    (Algebra.isNormalRing_of_smooth Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤)
      (isNormalRing_appTop_of_isNormal Y))

/-- A scheme that is smooth over a normal scheme is normal. -/
@[sga "3 X 8.9"]
theorem isNormal_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsNormal Y] :
    IsNormal X := by
  let 𝒰 := Y.affineOpenCover.openCover
  refine isNormal_of_openCover (𝒰.pullback₁ f) fun i ↦ ?_
  have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  have hnorm : IsNormal (𝒰.X i) := isNormal_of_iso (𝒰.f i).isoOpensRange
  have hs : Smooth (pullback.snd f (𝒰.f i)) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback f (𝒰.f i))
      ‹Smooth f›
  exact @isNormal_of_smooth_of_isAffine _ _ (pullback.snd f (𝒰.f i)) hs
    (inferInstanceAs (IsAffine (Spec _))) hnorm

/-- A scheme that is étale over a normal scheme is normal. -/
@[stacks 0BQL "normality"]
theorem isNormal_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [IsNormal Y] :
    IsNormal X :=
  isNormal_of_smooth f

/-- A scheme is normal if each of its points is in the image of a flat morphism from a normal
scheme. -/
theorem isNormal_of_forall_exists_flat {X : Scheme.{u}}
    (H : ∀ x : X, ∃ (Y : Scheme.{u}) (f : Y ⟶ X), Flat f ∧ IsNormal Y ∧
      x ∈ Set.range f.base) :
    IsNormal X := by
  rw [isNormal_iff_stalk_normal]
  intro x
  obtain ⟨Y, f, hflat, hnorm, y, rfl⟩ := H x
  let : Algebra (X.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    (f.stalkMap y).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.FaithfullyFlat (X.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsDomain (Y.presheaf.stalk y) := hnorm.stalk_isDomain y
  have : IsIntegrallyClosed (Y.presheaf.stalk y) := hnorm.stalk_normal y
  obtain ⟨h₁, h₂⟩ := isDomain_and_isIntegrallyClosed_of_faithfullyFlat
    (X.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)
  exact ⟨h₁, h₂⟩

/-- Normality is local in the étale topology: a scheme étale over a normal scheme is normal, and a
scheme with an étale covering by normal schemes is normal. -/
@[stacks 034F "for the étale topology"]
instance isLocal_isNormal_etalePrecoverage :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsNormal X) Scheme.etalePrecoverage where
  component {X R} hR Y f hf hX := by
    have : Etale f := hR.2 hf
    have : IsNormal X := hX
    exact isNormal_of_etale f
  of_presieve {X R} hR H := by
    refine isNormal_of_forall_exists_flat fun x ↦ ?_
    obtain ⟨Y, f, hf, hx⟩ :=
      (Presieve.mem_comap_jointlySurjectivePrecoverage_iff Scheme.forget).1 hR.1 x
    have : Etale f := hR.2 hf
    exact ⟨Y, f, inferInstance, H hf, hx⟩

end AlgebraicGeometry
