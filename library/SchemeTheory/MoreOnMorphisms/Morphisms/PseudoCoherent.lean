/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/PseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Locality

/-!
# Pseudo-coherent morphisms of schemes

A morphism of schemes is pseudo-coherent if the map on sections over all compatible pairs of affine
opens is a pseudo-coherent ring map. This can be checked on affine open coverings.

## Main definitions

* `AlgebraicGeometry.PseudoCoherent`

## Main results

* `AlgebraicGeometry.hasRingHomProperty_pseudoCoherent`: the property of morphisms is the one
  attached to `RingHom.PseudoCoherent`.
* `AlgebraicGeometry.pseudoCoherent_tfae`: the characterization by affine open coverings (Tag 067Y).
* `AlgebraicGeometry.locallyOfFinitePresentation_of_pseudoCoherent`: a pseudo-coherent morphism is
  locally of finite presentation (Tag 0682).

## References

* [Stacks Project, Lemma 37.60.1 (Tag 067Y)](https://stacks.math.columbia.edu/tag/067Y)
* [Stacks Project, Definition 37.60.2 (Tag 067Z)](https://stacks.math.columbia.edu/tag/067Z)
* [Stacks Project, Lemma 37.60.5 (Tag 0682)](https://stacks.math.columbia.edu/tag/0682)
* [Stacks Project, Definition 29.14.1 (Tag 01SR)](https://stacks.math.columbia.edu/tag/01SR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

/-- A morphism of schemes `f : X ⟶ S` is pseudo-coherent if for every affine open `V ⊆ S` and every
affine open `U ⊆ X` with `U ⊆ f ⁻¹ᵁ V` the induced map on sections `Γ(S, V) ⟶ Γ(X, U)` is a
pseudo-coherent ring map. -/
@[mk_iff, stacks 067Z]
public class PseudoCoherent {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  pseudoCoherent_appLE (f) :
    ∀ {V : S.Opens} (_ : IsAffineOpen V) {U : X.Opens} (_ : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V),
      (f.appLE V U e).hom.PseudoCoherent

/-- `AlgebraicGeometry.PseudoCoherent` is the morphism property induced by the local property
`RingHom.PseudoCoherent` of ring maps through `AlgebraicGeometry.affineLocally`. -/
instance hasRingHomProperty_pseudoCoherent :
    HasRingHomProperty @PseudoCoherent @RingHom.PseudoCoherent where
  isLocal_ringHomProperty := RingHom.pseudoCoherent_isLocal
  eq_affineLocally' := by
    ext X S f
    rw [pseudoCoherent_iff, affineLocally_iff_forall_isAffineOpen]

/-- Pseudo-coherence is Zariski-local on the target. -/
instance pseudoCoherent_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget @PseudoCoherent :=
  HasRingHomProperty.instIsZariskiLocalAtTarget @PseudoCoherent

/-- The affine opens of a scheme contained in a given open `U` cover `U`. -/
lemma iSup_affineOpens_subtype_eq {X : Scheme.{u}} (U : X.Opens) :
    (⨆ i : {V : X.affineOpens // V.1 ≤ U}, (i.1.1 : X.Opens)) = U := by
  refine le_antisymm (iSup_le fun i ↦ i.2) fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVU⟩, hxV⟩

/-- For a morphism of schemes the following are equivalent: there is an affine open cover of the
base and, over each of its members, an affine open cover of its inverse image on which the maps on
sections are pseudo-coherent ring maps; and every compatible pair of affine opens has
pseudo-coherent map on sections. -/
@[stacks 067Y]
theorem pseudoCoherent_tfae {X S : Scheme.{u}} (f : X ⟶ S) :
    let pseudoCoherentOn := fun (V : S.Opens) (U : X.Opens)
        (h : U ≤ f ⁻¹ᵁ V) ↦
      letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U h).hom.toAlgebra
      Algebra.PseudoCoherent Γ(S, V) Γ(X, U)
    List.TFAE [
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          (∀ j, IsAffineOpen (V j)) ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ (V j)),
            (∀ i, IsAffineOpen (U i)) ∧
              ∀ i, pseudoCoherentOn (V j) (U i)
                ((le_iSup U i).trans hU.le),
      ∀ (U : X.Opens), IsAffineOpen U →
        ∀ (V : S.Opens), IsAffineOpen V →
          ∀ (h : U ≤ f ⁻¹ᵁ V), pseudoCoherentOn V U h] := by
  intro pseudoCoherentOn
  tfae_have 1 → 2 := by
    rintro ⟨J, V, hVcover, hVaff, hVpre⟩
    have hf : PseudoCoherent f := by
      refine (HasRingHomProperty.iff_exists_appLE (P := @PseudoCoherent)
        RingHom.pseudoCoherent_stableUnderCompositionWithLocalizationAway.left).mpr fun x ↦ ?_
      obtain ⟨j, hj⟩ := hVcover.exists_mem (f.base x)
      obtain ⟨I, U, hU, hUaff, hUpc⟩ := hVpre j
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU ▸ hj : x ∈ ⨆ i, U i)
      exact ⟨⟨V j, hVaff j⟩, ⟨U i, hUaff i⟩, hi, (le_iSup U i).trans hU.le, hUpc i⟩
    intro U hU V hV h
    exact hf.pseudoCoherent_appLE hV hU h
  tfae_have 2 → 1 := by
    intro h
    refine ⟨S.affineOpens, fun V ↦ V.1, iSup_affineOpens_eq_top S, fun V ↦ V.2, fun V ↦ ?_⟩
    refine ⟨{U : X.affineOpens // U.1 ≤ f ⁻¹ᵁ (V : S.Opens)}, fun U ↦ U.1.1,
      iSup_affineOpens_subtype_eq _, fun U ↦ U.1.2, fun U ↦ ?_⟩
    exact h U.1.1 U.1.2 V.1 V.2 _
  tfae_finish

-- See note [lower instance priority]
/-- A pseudo-coherent morphism of schemes is locally of finite presentation. -/
@[stacks 0682, stacks 067Y]
instance (priority := 100) locallyOfFinitePresentation_of_pseudoCoherent {X S : Scheme.{u}}
    (f : X ⟶ S) [hf : PseudoCoherent f] : LocallyOfFinitePresentation f := by
  rw [HasRingHomProperty.eq_affineLocally @LocallyOfFinitePresentation]
  rw [HasRingHomProperty.eq_affineLocally @PseudoCoherent] at hf
  exact affineLocally_le (fun hf ↦ hf.finitePresentation) f hf

end AlgebraicGeometry
