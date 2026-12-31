/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/AffineLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.Perfect.Morphism
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FiniteTorDimension
import Preliminaries.MoreOnAlgebra.Locality
import Preliminaries.MoreOnAlgebra.PerfectPresentation

/-!
# Perfectness of a morphism of schemes is local

Perfectness of a morphism locally of finite type can be checked on an affine open covering of the
target and affine open coverings of the inverse images of its members.

## Main results

* `RingHom.perfect_iff_pseudoCoherent_and_hasFiniteTorDimension`: a ring homomorphism is perfect if
  and only if it is pseudo-coherent and of finite Tor dimension.
* `RingHom.Perfect.propertyIsLocal`: perfectness is a local property of ring homomorphisms.
* `AlgebraicGeometry.hasRingHomProperty_perfect`: perfectness is the property of morphisms attached
  to `RingHom.Perfect`, hence local on the source and the target.
* `AlgebraicGeometry.exists_affine_openCover_perfect_iff_forall`: perfectness on affine open
  coverings and on all compatible pairs of affine opens (Tag 0686).

## References

* [Stacks Project, Lemma 37.61.1 (Tag 0686)](https://stacks.math.columbia.edu/tag/0686)
* [Stacks Project, Definition 15.84.1 (Tag 067H)](https://stacks.math.columbia.edu/tag/067H)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open DCAG.TorAmplitude AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Perfect ring homomorphisms -/

/-- An algebra is perfect if and only if its structure map is a perfect ring map for every certified
derived tensor product. -/
theorem Algebra.perfect_iff_forall_isPerfectRingMap {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] :
    Algebra.Perfect A B ↔ ∀ D : CertifiedDerivedTensoring.{u, u} A,
      RingHom.IsPerfectRingMap A B D.tensor D.comparison D.isLeftDerived :=
  ⟨fun h D ↦ (Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension D.comparison
      D.isLeftDerived).1 h,
    fun h ↦ let D := canonicalCertifiedDerivedTensoring A
      (Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension D.comparison
        D.isLeftDerived).2 (h D)⟩

namespace RingHom

/-- A ring homomorphism is perfect if and only if it is pseudo-coherent and has finite Tor
dimension. -/
@[stacks 067H]
theorem perfect_iff_pseudoCoherent_and_hasFiniteTorDimension {A B : Type u} [CommRing A]
    [CommRing B] (f : A →+* B) :
    f.Perfect ↔ f.PseudoCoherent ∧ HasFiniteTorDimensionRingHom f := by
  let := f.toAlgebra
  refine Algebra.perfect_iff_forall_isPerfectRingMap.trans ⟨fun h ↦
    ⟨(h (canonicalCertifiedDerivedTensoring A)).1,
      (hasFiniteTorDimensionRingHom_iff_forall f).2 fun D ↦ (h D).2⟩,
    fun h D ↦ ⟨h.1, (hasFiniteTorDimensionRingHom_iff_forall f).1 h.2 D⟩⟩

/-- A composition of perfect ring homomorphisms is perfect. -/
theorem Perfect.comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B}
    {g : B →+* C} (hg : g.Perfect) (hf : f.Perfect) : (g.comp f).Perfect := by
  rw [perfect_iff_pseudoCoherent_and_hasFiniteTorDimension] at hf hg ⊢
  refine ⟨?_, hg.2.comp hf.2⟩
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  exact Algebra.PseudoCoherent.trans hf.1 hg.1

/-- Perfectness of ring homomorphisms is stable under composition. -/
theorem Perfect.stableUnderComposition : StableUnderComposition @Perfect.{u, u} :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hg.comp hf

/-- A localization at one element is perfect. -/
theorem Perfect.holdsForLocalizationAway : HoldsForLocalizationAway @Perfect.{u, u} := by
  intro R S _ _ _ r _
  have : Module.Flat R S := IsLocalization.flat S (Submonoid.powers r)
  have : Algebra.FinitePresentation R S := IsLocalization.Away.finitePresentation r
  exact perfect_algebraMap.2 (.of_flat_of_finitePresentation R S)

/-- Perfectness of a ring homomorphism is a local property of ring maps. -/
theorem Perfect.propertyIsLocal : PropertyIsLocal @Perfect.{u, u} := by
  convert pseudoCoherent_isLocal.and finiteTorDimensionRingHom_propertyIsLocal using 1
  funext A B _ _ f
  exact propext (perfect_iff_pseudoCoherent_and_hasFiniteTorDimension f)

end RingHom

namespace AlgebraicGeometry

/-! ### Perfect morphisms of schemes -/

/-- Perfectness of a morphism of schemes is the affine-local property attached to perfectness of
ring homomorphisms. -/
private theorem perfect_eq_affineLocally :
    (@Perfect.{u} : MorphismProperty Scheme.{u}) = affineLocally @RingHom.Perfect.{u, u} := by
  ext X S f
  rw [affineLocally_iff_forall_isAffineOpen]
  refine ⟨fun hf U hU V hV e ↦ ?_, fun h ↦ ?_⟩
  · algebraize [(f.appLE U V e).hom]
    exact Algebra.perfect_iff_forall_isPerfectRingMap.2 (Perfect.perfect_appLE f V hV U hU e)
  · have hft : LocallyOfFiniteType f := by
      rw [HasRingHomProperty.eq_affineLocally (P := @LocallyOfFiniteType),
        affineLocally_iff_forall_isAffineOpen]
      intro U hU V hV e
      have := h hU hV e
      algebraize [(f.appLE U V e).hom]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    refine { toLocallyOfFiniteType := hft, perfect_appLE := fun U hU V hV e ↦ ?_ }
    algebraize [(f.appLE V U e).hom]
    exact Algebra.perfect_iff_forall_isPerfectRingMap.1 (h hV hU e)

/-- Perfectness of a morphism of schemes is the affine-local property attached to perfectness of
ring homomorphisms, in the form `AlgebraicGeometry.HasRingHomProperty`. -/
instance hasRingHomProperty_perfect :
    HasRingHomProperty (@Perfect.{u}) @RingHom.Perfect.{u, u} where
  isLocal_ringHomProperty := RingHom.Perfect.propertyIsLocal
  eq_affineLocally' := perfect_eq_affineLocally

/-- Perfectness of a morphism of schemes is Zariski local on the source. -/
instance perfect_isZariskiLocalAtSource :
    IsZariskiLocalAtSource (@Perfect.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Perfect.{u, u})

/-- Perfectness of a morphism of schemes is Zariski local on the target. -/
instance perfect_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@Perfect.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Perfect.{u, u})

/-- Perfectness of a morphism of schemes is invariant under isomorphisms of the source and of the
target. -/
instance perfect_respectsIso :
    MorphismProperty.RespectsIso (@Perfect.{u}) :=
  perfect_isZariskiLocalAtTarget.{u}.toRespects

/-- A morphism of schemes is perfect if and only if every point of the source has an affine open
neighbourhood mapping into an affine open of the target such that the map on sections is perfect. -/
theorem perfect_iff_exists_appLE {X S : Scheme.{u}} (f : X ⟶ S) :
    Perfect f ↔ ∀ x : X, ∃ (V : S.affineOpens) (U : X.affineOpens) (_ : x ∈ U.1)
      (e : U.1 ≤ f ⁻¹ᵁ V.1), (f.appLE V U e).hom.Perfect :=
  HasRingHomProperty.iff_exists_appLE (P := @Perfect) (Q := @RingHom.Perfect)
    (RingHom.Perfect.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Perfect.holdsForLocalizationAway).left

/-- For a locally finite type morphism of schemes, perfectness on some affine open covering of the
target and affine open coverings of its preimages is equivalent to perfectness on every pair of
affine opens for which the source open maps into the target open. -/
@[stacks 0686]
theorem exists_affine_openCover_perfect_iff_forall
    {X S : Scheme.{u}} (f : X ⟶ S) :
    (∃ (J : Type u) (V : J → S.Opens),
      IsOpenCover V ∧
        (∀ j, IsAffineOpen (V j)) ∧
        ∀ j, ∃ (I : Type u) (U : I → X.Opens)
          (hU : (⨆ i, U i) = f ⁻¹ᵁ (V j)),
          (∀ i, IsAffineOpen (U i)) ∧
            ∀ i,
              let g := (f.appLE (V j) (U i) ((le_iSup U i).trans hU.le)).hom
              letI := g.toAlgebra
              ∀ D : CertifiedDerivedTensoring Γ(S, V j),
                RingHom.IsPerfectRingMap Γ(S, V j) Γ(X, U i)
                  D.tensor D.comparison D.isLeftDerived) ↔
      ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
        (hUV : U ≤ f ⁻¹ᵁ V),
          let g := (f.appLE V U hUV).hom
          letI := g.toAlgebra
          ∀ D : CertifiedDerivedTensoring Γ(S, V),
            RingHom.IsPerfectRingMap Γ(S, V) Γ(X, U)
              D.tensor D.comparison D.isLeftDerived := by
  constructor
  · rintro ⟨J, V, hV, hVaff, h⟩
    have : Perfect f := (perfect_iff_exists_appLE f).2 fun x ↦ by
      obtain ⟨j, hj⟩ := hV.exists_mem (f x)
      obtain ⟨I, U, hU, hUaff, hperf⟩ := h j
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge hj)
      exact ⟨⟨V j, hVaff j⟩, ⟨U i, hUaff i⟩, hi, (le_iSup U i).trans hU.le,
        letI := (f.appLE (V j) (U i) ((le_iSup U i).trans hU.le)).hom.toAlgebra
        Algebra.perfect_iff_forall_isPerfectRingMap.2 (hperf i)⟩
    exact Perfect.perfect_appLE f
  · refine fun h ↦ ⟨S.affineOpens, fun V ↦ V.1, .mk (iSup_affineOpens_eq_top S), fun V ↦ V.2,
      fun V ↦ ⟨{U : X.affineOpens // U.1 ≤ f ⁻¹ᵁ V.1}, fun U ↦ U.1.1, ?_, fun U ↦ U.1.2,
        fun U ↦ h _ U.1.2 _ V.2 _⟩⟩
    refine le_antisymm (iSup_le fun U ↦ U.2) fun x hx ↦ ?_
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
    exact Opens.mem_iSup.2 ⟨⟨⟨U, hU⟩, hUV⟩, hxU⟩

end AlgebraicGeometry
