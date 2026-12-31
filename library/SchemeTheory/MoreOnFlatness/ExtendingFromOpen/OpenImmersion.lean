/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/ExtendingFromOpen/OpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.LimitsOfSchemes.FiniteTypeClosedInFinitePresentation.Glueing
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.FinitePresentationFromDenseOpen

/-!
# Flat morphisms that are an isomorphism over a dense open

Let `f : X ⟶ S` be a separated flat morphism of schemes, locally of finite type, and `U` a
retrocompact and scheme-theoretically dense open of `S`.  If `f` is an isomorphism over `U`, then
`f` is an open immersion.

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_isIso_morphismRestrict`

## References

* [Stacks Project, Tag 081M](https://stacks.math.columbia.edu/tag/081M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- The inclusion of a scheme-theoretically dense open is scheme-theoretically dominant. -/
private theorem isSchemeTheoreticallyDominant_of_isSchemeTheoreticallyDense {S : Scheme.{u}}
    (U : S.Opens) (hU : Scheme.Opens.IsSchemeTheoreticallyDense U) :
    IsSchemeTheoreticallyDominant U.ι := by
  let topInclusion : (⊤ : S.Opens).toScheme ⟶ S := (⊤ : S.Opens).ι
  have : IsIso topInclusion := by change IsIso (Scheme.topIso S).hom; infer_instance
  have hq : IsSchemeTheoreticallyDominant ((⊤ : S.Opens).ι ⁻¹ᵁ U).ι := hU ⊤
  apply IsSchemeTheoreticallyDominant.mk
  rw [← Scheme.Hom.ker_comp_of_isIso (topInclusion.preimageIso U).hom U.ι,
    Scheme.Hom.preimageIso_hom_ι, Scheme.Hom.ker_comp, hq.ker_eq_bot,
    Scheme.IdealSheafData.map_bot]
  exact topInclusion.ker_eq_bot

/-- The inclusion of a retrocompact open is quasi-compact.  See also [EGA, IV 1.2.7]. -/
private theorem quasiCompact_ι_of_isRetrocompact {S : Scheme.{u}} (U : S.Opens)
    (hU : IsRetrocompact (U : Set S)) : QuasiCompact U.ι := by
  rw [quasiCompact_iff_isSpectralMap]
  change IsSpectralMap (Subtype.val : ↑U → S)
  exact IsRetrocompact_iff_isSpectralMap_subtypeVal.mp hU

/-- If `f` is an isomorphism over `U`, then morphisms to `X` that agree after `f` and factor there
through `U` are equal. -/
private theorem eq_of_comp_eq_of_isIso_morphismRestrict {T X S : Scheme.{u}} (f : X ⟶ S)
    (U : S.Opens) [IsIso (f ∣_ U)] (t : T ⟶ U.toScheme) {g g' : T ⟶ X} (h : t ≫ U.ι = g ≫ f)
    (h' : t ≫ U.ι = g' ≫ f) : g = g' := by
  have key (k : T ⟶ X) (hk : t ≫ U.ι = k ≫ f) : k = t ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι := by
    rw [← (isPullback_morphismRestrict f U).lift_snd t k hk, ← Category.assoc]
    congr 1
    rw [IsIso.eq_comp_inv, (isPullback_morphismRestrict f U).lift_fst]
  exact (key g h).trans (key g' h').symm

/-- A separated flat morphism that is an isomorphism over a retrocompact and scheme-theoretically
dense open is a monomorphism. -/
private theorem mono_of_isIso_morphismRestrict {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [Flat f] (U : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : Scheme.Opens.IsSchemeTheoreticallyDense U)
    [IsIso (f ∣_ U)] : Mono f := by
  have := isSchemeTheoreticallyDominant_of_isSchemeTheoreticallyDense U hUdense
  have := quasiCompact_ι_of_isRetrocompact U hUretro
  let toBase : pullback f f ⟶ S := pullback.fst f f ≫ f
  let base : pullback toBase U.ι ⟶ pullback f f := pullback.fst toBase U.ι
  have hdom : IsSchemeTheoreticallyDominant base := inferInstance
  have hagree : base ≫ pullback.fst f f = base ≫ pullback.snd f f := by
    refine eq_of_comp_eq_of_isIso_morphismRestrict f U (pullback.snd toBase U.ι) ?_ ?_
    · rw [← pullback.condition, Category.assoc]
    · rw [← pullback.condition, Category.assoc, ← pullback.condition (f := f) (g := f)]
  have hfactor : base = (base ≫ pullback.fst f f) ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;> simp [hagree]
  have : IsIso (pullback.diagonal f) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    (bot_unique (by simpa only [← hfactor, hdom.ker_eq_bot]
      using Scheme.Hom.le_ker_comp (base ≫ pullback.fst f f) (pullback.diagonal f)))
  exact (pullback.isIso_diagonal_iff f).mp inferInstance

/-- A separated flat morphism locally of finite type that is an isomorphism over a retrocompact and
scheme-theoretically dense open of the target is an open immersion. -/
@[stacks 081M]
theorem isOpenImmersion_of_isIso_morphismRestrict {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [Flat f] (U : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : Scheme.Opens.IsSchemeTheoreticallyDense U)
    [IsIso (f ∣_ U)] : IsOpenImmersion f := by
  have : LocallyOfFinitePresentation (f ∣_ U) := inferInstance
  have : LocallyOfFinitePresentation f :=
    FinitePresentationFromDenseOpen.locallyOfFinitePresentation_of_flat_of_retrocompact_dense_open
      f U hUretro hUdense
  have : Mono f := mono_of_isIso_morphismRestrict f U hUretro hUdense
  exact IsOpenImmersion.of_flat_of_mono f

end AlgebraicGeometry
