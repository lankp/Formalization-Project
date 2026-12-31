/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineFpqcFamilyEffective.lean
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityOverAffineOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.AffineBaseFamilyEffectivity
public import SchemeTheory.Descent.FamilyEffectivityGluingCompat

/-!
# Effectivity of fpqc descent for affine morphisms

Let `D` be a descent datum for an fpqc covering family of a scheme `S`.  If the restrictions of `D`
to the affine opens of `S` are effective, so is `D`.  In particular `D` is effective if the
structure morphisms of its components are affine.

## Main results

* `AlgebraicGeometry.DescentData.nonempty_chart_of_restrictBase_isFamilyEffective`: effectivity is
  local on the base.
* `AlgebraicGeometry.DescentData.isFamilyEffective_of_isAffineHom`: effectivity for affine
  morphisms.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits MorphismOfSchemeFamilies

namespace DescentData

variable {S : Scheme.{u}} {𝒰 : PreZeroHypercover.{u} S}
  (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) (D : DescentData 𝒰.f)

section

variable (hD : ∀ U : S.affineOpens, ((MorphismOfSchemeFamilies.pullbackFunctor
  (MorphismOfSchemeFamilies.ofRestrictBase 𝒰 U.1)).functor.obj D).IsFamilyEffective)

include h𝒰 hD in
/-- A descent datum for an fpqc covering family whose restrictions to the affine opens of the
base are effective has a chart. -/
theorem nonempty_chart_of_restrictBase_isFamilyEffective : Nonempty D.Chart := by
  obtain ⟨Y, p, c, hc, hcres⟩ := exists_glued_chart h𝒰 D hD
  exact ⟨{ base := Over.mk p
           proj := globalProj h𝒰 D hD c hcres
           isPullback := isPullback_globalProj h𝒰 D hD p c hcres hc
           compat := compat_globalProj h𝒰 D hD c hcres }⟩

end

/-- Let `D` be a descent datum with affine structure morphisms for an fpqc covering family of
`S`. The restriction of `D` to an affine open of `S` is effective. -/
theorem isFamilyEffective_restrictBase_of_isAffineHom {S : Scheme.{u}}
    {𝒰 : PreZeroHypercover.{u} S}
    (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData 𝒰.f) (hD : ∀ i, IsAffineHom (D.obj i).hom)
    (U : S.Opens) (hU : IsAffineOpen U) :
    ((MorphismOfSchemeFamilies.pullbackFunctor
      (MorphismOfSchemeFamilies.ofRestrictBase 𝒰 U)).functor.obj D).IsFamilyEffective :=
  have : IsAffine U.toScheme := hU
  isFamilyEffective_of_isAffineHom_of_affineBase
    (PreZeroHypercover.restrictBase 𝒰 U).f
    (PreZeroHypercover.mem_fpqcPrecoverage_restrictBase 𝒰 U h𝒰) _
    fun i ↦ DescentData.restrictBase_prop_obj 𝒰 U D i (hD i)

variable (hD : ∀ i, IsAffineHom (D.obj i).hom)

include h𝒰 hD in
/-- A descent datum with affine structure morphisms for an fpqc covering family has a chart. -/
theorem nonempty_chart_of_isAffineHom : Nonempty D.Chart :=
  nonempty_chart_of_restrictBase_isFamilyEffective h𝒰 D
    fun U ↦ isFamilyEffective_restrictBase_of_isAffineHom h𝒰 D hD U.1 U.2

end DescentData

/-- A descent datum with affine structure morphisms for an fpqc covering family is effective. -/
@[stacks 0245 "small covering family",
  sga "3 IX 2.3" "partial",
  sga "3 VIII 1.7.2" "more general",
  sga "3 X 5.4" "special case",
  sga "3 XXIV 3.11.2" "partial"]
theorem DescentData.isFamilyEffective_of_isAffineHom {S : Scheme.{u}} {I : Type u}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S) (D : DescentData f)
    (hD : ∀ i, IsAffineHom (D.obj i).hom) :
    D.IsFamilyEffective :=
  (DescentData.nonempty_chart_of_isAffineHom (𝒰 := ⟨I, X, f⟩) hf D hD).elim
    fun C ↦ C.isFamilyEffective

end AlgebraicGeometry

end

end
