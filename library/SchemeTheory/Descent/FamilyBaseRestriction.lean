/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyBaseRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.Descent.Scheme.PullbackFunctor

/-!
# Restriction of a family of morphisms to an open of the base

Let `f i : X i ⟶ S` be a family of morphisms of schemes and `U` an open subscheme of `S`.  The
restrictions of the `f i` over `U` form a family with target `U`, with a morphism to the given
family over the inclusion of `U`.

## Main definitions

* `AlgebraicGeometry.PreZeroHypercover.restrictBase`: the restricted family.
* `AlgebraicGeometry.MorphismOfSchemeFamilies.ofRestrictBase`: its morphism to the given family.

## Main results

* `AlgebraicGeometry.PreZeroHypercover.mem_fpqcPrecoverage_restrictBase`: the restriction of an fpqc
  covering is an fpqc covering.

## References

* [Stacks Project, Tag 02VS](https://stacks.math.columbia.edu/tag/02VS)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

/-- The restriction of a family with target `S` to an open `U` of `S`. Its members are the
morphisms `f i ⁻¹ᵁ U ⟶ U`. -/
def PreZeroHypercover.restrictBase {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{u} S)
    (U : S.Opens) : PreZeroHypercover.{u} U.toScheme where
  I₀ := 𝒰.I₀
  X i := ((𝒰.f i) ⁻¹ᵁ U).toScheme
  f i := (𝒰.f i) ∣_ U

/-- The morphism from the restriction of a family to the family, over the inclusion of the open. -/
def MorphismOfSchemeFamilies.ofRestrictBase {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{u} S)
    (U : S.Opens) : MorphismOfSchemeFamilies.{u} where
  sourceBase := U.toScheme
  targetBase := S
  sourceFamily := PreZeroHypercover.restrictBase 𝒰 U
  targetFamily := 𝒰
  baseHom := U.ι
  familyHom :=
    { s₀ := id
      h₀ := fun i ↦ ((𝒰.f i) ⁻¹ᵁ U).ι
      w₀ := fun i ↦ (morphismRestrict_ι (𝒰.f i) U).symm }

/-- The members of the restricted family are base changes of the members of the family. -/
lemma PreZeroHypercover.isPullback_restrictBase {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{u} S)
    (U : S.Opens) (i : 𝒰.I₀) :
    IsPullback ((PreZeroHypercover.restrictBase 𝒰 U).f i) ((𝒰.f i ⁻¹ᵁ U).ι) U.ι (𝒰.f i) :=
  isPullback_morphismRestrict (𝒰.f i) U

/-- A property of morphisms stable under base change passes from a component of a descent datum
to that of its restriction to an open of the base. -/
lemma DescentData.restrictBase_prop_obj {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{u} S)
    (U : S.Opens) {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (D : DescentData 𝒰.f) (i : 𝒰.I₀) (h : P (D.obj i).hom) :
    P ((((MorphismOfSchemeFamilies.pullbackFunctor
      (MorphismOfSchemeFamilies.ofRestrictBase 𝒰 U)).functor.obj D).obj i).hom) := by
  rw [(MorphismOfSchemeFamilies.pullbackFunctor
    (MorphismOfSchemeFamilies.ofRestrictBase 𝒰 U)).obj_eq D]
  exact MorphismProperty.baseChange_obj ((𝒰.f i ⁻¹ᵁ U).ι) (D.obj i) h

/-- The restriction of an fpqc covering family to an open of the base is an fpqc covering family. -/
lemma PreZeroHypercover.mem_fpqcPrecoverage_restrictBase {S : Scheme.{u}}
    (𝒰 : PreZeroHypercover.{u} S) (U : S.Opens)
    (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) :
    Presieve.ofArrows (PreZeroHypercover.restrictBase 𝒰 U).X
        (PreZeroHypercover.restrictBase 𝒰 U).f ∈ Scheme.fpqcPrecoverage U.toScheme :=
  Precoverage.mem_coverings_of_isPullback 𝒰.f h𝒰 U.ι _ (fun i ↦ (𝒰.f i ⁻¹ᵁ U).ι)
    (PreZeroHypercover.isPullback_restrictBase 𝒰 U)

end AlgebraicGeometry

end

end
