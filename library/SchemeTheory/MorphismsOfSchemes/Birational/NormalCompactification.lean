/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ConstructionsOfSchemes.Nagata
import SchemeTheory.Divisors.GenericFunctions.GenericPoints
import SchemeTheory.LimitsOfSchemes.GenericPoints
import SchemeTheory.MoreOnFlatness.NagataCompactification.Basic
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.Birational.Domination
import SchemeTheory.MorphismsOfSchemes.Birational.Stability
import SchemeTheory.MorphismsOfSchemes.NagataNormalization.FiniteType
import SchemeTheory.MorphismsOfSchemes.Properties.ExcellentCriteria
public import SchemeTheory.PropertiesOfSchemes.Normal
import SchemeTheory.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChain

/-!
# Normal compactifications of birational models

A normal scheme which is separated, birational and of finite type over a Noetherian Nagata scheme
`W` is a dense open subscheme of a normal scheme which is proper and birational over `W`.

## Main results

* `AlgebraicGeometry.IsBirational.of_isOpenImmersion_comp`: a morphism is birational if its
  restriction to a dense open subscheme is.
* `AlgebraicGeometry.exists_isNormal_isProper_isBirational_comp_eq`: the normal compactification.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.12.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0F41, 0HAC, 07QV, 035S.

## Tags

compactification, normalization, birational morphism
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {W Y Z : Scheme.{u}}

/-- A dominant open immersion into a Noetherian scheme is birational. -/
theorem isBirational_of_isOpenImmersion [IsNoetherian Z] (j : Y ⟶ Z) [IsOpenImmersion j]
    [IsDominant j] : IsBirational j := by
  have h1 : Mono (j ∣_ j.opensRange) := inferInstance
  have h2 : IsSplitEpi (j ∣_ j.opensRange) :=
    ⟨⟨_, (isPullback_morphismRestrict j j.opensRange).lift_fst (𝟙 _) j.isoOpensRange.inv
      (by simp)⟩⟩
  exact isBirational_of_isIso_morphismRestrict j j.opensRange (isIso_of_mono_of_isSplitEpi _)
    (fun y _ ↦ ⟨y, rfl⟩) fun z hz ↦ genericPoints_mem_of_dense j.opensRange j.denseRange ⟨z, hz⟩

/-- A morphism `h` is birational if its restriction `j ≫ h` to a dense open subscheme is. -/
theorem IsBirational.of_isOpenImmersion_comp [IsNoetherian Z] (j : Y ⟶ Z) [IsOpenImmersion j]
    [IsDominant j] {h : Z ⟶ W} (hh : IsBirational (j ≫ h)) : IsBirational h := by
  have hb := (isBirational_of_isOpenImmersion j).1
  refine ⟨⟨fun z hz ↦ ?_, fun z hz z' hz' e ↦ ?_, fun w hw ↦ ?_⟩, fun z hz ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hb.surjOn hz
    exact hh.1.mapsTo hy
  · obtain ⟨y, hy, rfl⟩ := hb.surjOn hz
    obtain ⟨y', hy', rfl⟩ := hb.surjOn hz'
    exact congrArg j (hh.1.injOn hy hy' e)
  · obtain ⟨y, hy, rfl⟩ := hh.1.surjOn hw
    exact ⟨j y, hb.mapsTo hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := hb.surjOn hz
    have h1 := hh.2 y hy
    rw [Scheme.Hom.stalkMap_comp] at h1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (j.stalkMap y) _ h1

/-- **Remark 9.12** (`rem:vanishing-comparison`), the compactification of a model of finite type.

Source statement: "Let $G$ be a prime divisor on a normal integral scheme $Y$ which is separated,
birational, and of finite type over $W$. […] Indeed, by Nagata's theorem, $Y$ is an open subscheme
of a scheme proper over $W$ […].  Endow the closure of $Y$ in this scheme with its reduced
structure.  Consider its normalization.  It is finite over this closure and an isomorphism over $Y$.
[…] Hence, it is a normal integral scheme $\overline{Y}$ which is proper and birational over $W$ and
contains $Y$ as a dense open subscheme."

The compactification is AxiomMath's
`AlgebraicGeometry.hasCompactification_of_compactSpace_quasiSeparatedSpace` ([Stacks, Tag 0F41]);
the normalization is finite since schemes of finite type over a Nagata scheme are Nagata schemes
([Stacks, Tag 035S]), and an excellent scheme is one ([Stacks, Tag 07QV]).  The schemes need not be
irreducible; if `Y` is irreducible, then so is `Z`, in which `Y` is dense. -/
@[paper Lan26m "rem:vanishing-comparison" "(compactification of a model of finite type)"]
theorem exists_isNormal_isProper_isBirational_comp_eq [IsNoetherian W] (hW : IsNagataScheme W)
    [IsNormal Y] (f : Y ⟶ W) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hf : IsBirational f) :
    ∃ (Z : Scheme.{u}) (_ : IsNoetherian Z) (_ : IsNormal Z) (j : Y ⟶ Z) (h : Z ⟶ W),
      IsOpenImmersion j ∧ IsDominant j ∧ IsProper h ∧ IsBirational h ∧ j ≫ h = f := by
  obtain ⟨c, -⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  have : IsNoetherian c.space :=
    DCAG.ResolutionOfSurfaces.isNoetherian_of_isProper_over_noetherian c.toBase
  let i : Y ⟶ c.space := c.immersion
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion c.immersion)
  have : IsNormal i.opensRange.toScheme := isNormal_of_isOpenImmersion i.isoOpensRange.inv
  obtain ⟨Z, hZ, r, _, hr, hgen⟩ := exists_isNormal_isFinite_isIso_morphismRestrict
    (isNagataScheme_of_locallyOfFiniteType c.toBase hW) i.opensRange
  let j : Y ⟶ Z := i.isoOpensRange.hom ≫ inv (r ∣_ i.opensRange) ≫ (r ⁻¹ᵁ i.opensRange).ι
  have hj : j ≫ r = i := by
    simp only [j, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      Scheme.Hom.isoOpensRange_hom_ι]
  have hrange : Set.range j = r ⁻¹' Set.range i := by
    have h1 : Function.Surjective (i.isoOpensRange.hom ≫ inv (r ∣_ i.opensRange)) :=
      (i.isoOpensRange.hom ≫ inv (r ∣_ i.opensRange)).surjective
    refine Eq.trans ?_ (Scheme.Opens.range_ι (r ⁻¹ᵁ i.opensRange))
    rw [← h1.range_comp]
    exact congrArg (fun g : Y ⟶ Z ↦ Set.range g) (Category.assoc _ _ _).symm
  have hf' : j ≫ r ≫ c.toBase = f := by
    rw [reassoc_of% hj]
    exact Over.w c.obj.hom
  have : IsDominant j := ⟨dense_iff_closure_eq.2 <| Set.eq_univ_of_forall fun z ↦
    closure_mono (Set.singleton_subset_iff.2 (hrange ▸ hgen _ (Z.componentGenericPoint z).2))
      (specializes_iff_mem_closure.1 (Z.componentGenericPoint_specializes z))⟩
  have : IsNoetherian Z :=
    DCAG.ResolutionOfSurfaces.isNoetherian_of_isProper_over_noetherian (r ≫ c.toBase)
  exact ⟨Z, this, hZ, j, r ≫ c.toBase, inferInstance, inferInstance, inferInstance,
    .of_isOpenImmersion_comp j (hf'.symm ▸ hf), hf'⟩

end AlgebraicGeometry
