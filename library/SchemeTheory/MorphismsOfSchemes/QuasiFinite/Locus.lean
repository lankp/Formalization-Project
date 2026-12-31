/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/Locus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs

/-!
# The quasi-finite locus

## Main definitions

* `AlgebraicGeometry.quasiFiniteLocus`: the open of points at which a morphism is quasi-finite.

## Main results

* `AlgebraicGeometry.mem_quasiFiniteLocus_iff`: a point lies in the locus if and only if the
  morphism is quasi-finite there.
* `AlgebraicGeometry.locallyOfFiniteType_quasiFiniteLocus`,
  `AlgebraicGeometry.locallyQuasiFinite_quasiFiniteLocus`: the restriction to the locus is locally
  quasi-finite.

## References

* [Stacks Project, Tag 01TI](https://stacks.math.columbia.edu/tag/01TI)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A restriction of `f` to opens of source and target is quasi-finite at a point if and only if `f`
is. -/
private lemma resLE_quasiFiniteAt_iff {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens)
    (V : X.Opens) (hVU : V ≤ f ⁻¹ᵁ U) (z : V.toScheme) :
    (f.resLE U V hVU).QuasiFiniteAt z ↔ f.QuasiFiniteAt (V.ι z) := by
  rw [← Scheme.Hom.quasiFiniteAt_comp_iff (g := U.ι),
    Scheme.Hom.resLE_comp_ι, Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion]

/-- The open of points at which a morphism is quasi-finite. -/
public def quasiFiniteLocus {X S : Scheme.{u}} (f : X ⟶ S) : X.Opens :=
  ⟨interior {x | quasiFiniteAt f x}, isOpen_interior⟩

/-- **Stacks 01TI.** A point lies in `quasiFiniteLocus f` if and only if `f` is quasi-finite there.
So the set of these points is open. -/
@[simp, stacks 01TI "openness of the quasi-finite locus"]
public theorem mem_quasiFiniteLocus_iff {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    x ∈ quasiFiniteLocus f ↔ quasiFiniteAt f x := by
  have hopen : IsOpen {x | quasiFiniteAt f x} := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨U, V, hxV, hVU, hft, hqf⟩ :=
      (quasiFiniteAt_iff_exists_affineOpens f x).mp hx
    have hgft : LocallyOfFiniteType (f.resLE U.1 V.1 hVU) :=
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).2
        ((RingHom.finiteType_respectsIso.arrow_mk_iso_iff
          (arrowResLEAppIso f U.1 V.1 hVU)).mpr hft)
    have hgopen : IsOpen {z | (f.resLE U.1 V.1 hVU).QuasiFiniteAt z} :=
      (f.resLE U.1 V.1 hVU).isOpen_quasiFiniteAt
    refine ⟨(fun z : V.1.toScheme ↦ V.1.ι z) ''
        {z | (f.resLE U.1 V.1 hVU).QuasiFiniteAt z}, ?_,
      V.1.2.isOpenEmbedding_subtypeVal.isOpenMap _ hgopen, ?_⟩
    · rintro y ⟨z, hz, rfl⟩
      exact ⟨⟨U, V, z.property, hVU, hft⟩,
        (resLE_quasiFiniteAt_iff f U.1 V.1 hVU z).mp hz⟩
    · exact ⟨⟨x, hxV⟩, (resLE_quasiFiniteAt_iff f U.1 V.1 hVU _).mpr hx.2, rfl⟩
  change x ∈ interior {x | quasiFiniteAt f x} ↔
    x ∈ {x | quasiFiniteAt f x}
  rw [hopen.interior_eq]

/-- The restriction of a morphism to its quasi-finite locus is locally of finite type. -/
@[stacks 01TI "the induced morphism, local finite type"]
public instance locallyOfFiniteType_quasiFiniteLocus {X S : Scheme.{u}} (f : X ⟶ S) :
    LocallyOfFiniteType ((quasiFiniteLocus f).ι ≫ f) := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
    (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finiteType_holdsForLocalizationAway).left]
  intro x
  have hx := (mem_quasiFiniteLocus_iff f _).mp x.property
  obtain ⟨U, V, hxV, hVU, hft, -⟩ :=
    (quasiFiniteAt_iff_exists_affineOpens f _).mp hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    (quasiFiniteLocus f).toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (show (quasiFiniteLocus f).ι x ∈ V.1 from hxV)
      (((quasiFiniteLocus f).ι ⁻¹ᵁ V.1).2)
  have hgft : LocallyOfFiniteType (f.resLE U.1 V.1 hVU) :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).2
      ((RingHom.finiteType_respectsIso.arrow_mk_iso_iff
        (arrowResLEAppIso f U.1 V.1 hVU)).mpr hft)
  have hWU : W ≤ ((quasiFiniteLocus f).ι ≫ f) ⁻¹ᵁ U.1 := fun y hy => hVU (hWV hy)
  refine ⟨U, ⟨W, hW⟩, hxW, hWU, ?_⟩
  let _ : IsAffine (↑W) := hW
  have hjft : LocallyOfFiniteType ((quasiFiniteLocus f).ι.resLE V.1 W hWV) :=
    instLocallyOfFiniteTypeResLE (quasiFiniteLocus f).ι W V.1 hWV
  exact (RingHom.finiteType_respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso ((quasiFiniteLocus f).ι ≫ f) U.1 W hWU)).mp
      (by
        rw [← HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType),
          ← Scheme.Hom.resLE_comp_resLE (quasiFiniteLocus f).ι hWV f hVU]
        exact MorphismProperty.comp_mem _ _ _ hjft hgft)

/-- The restriction of a morphism to its quasi-finite locus is locally quasi-finite. -/
@[stacks 01TI "the induced morphism, fiber isolation"]
public instance locallyQuasiFinite_quasiFiniteLocus {X S : Scheme.{u}} (f : X ⟶ S) :
    LocallyQuasiFinite ((quasiFiniteLocus f).ι ≫ f) := by
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  ext x
  constructor
  · intro; trivial
  · intro
    change ((quasiFiniteLocus f).ι ≫ f).QuasiFiniteAt x
    rw [Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion]
    exact ((mem_quasiFiniteLocus_iff f _).mp x.property).2

end AlgebraicGeometry
