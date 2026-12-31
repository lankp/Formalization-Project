/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductCountable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Countable coproducts of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.algebraicSpacesToSheaf`: the inclusion of the algebraic spaces over `S`
  into the sheaves of sets on the big fppf site of `S`. It is fully faithful and preserves fibre
  products.

## Main results

* `AlgebraicGeometry.Space.instCreatesColimitsOfShapeDiscreteAlgebraicSpacesToSheaf`: the inclusion
  creates countable coproducts, so that the algebraic spaces over `S` have them.

## References

* [Stacks Project, Tag 02WQ](https://stacks.math.columbia.edu/tag/02WQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry

/-- A big fppf site has countable coproducts, which are those of schemes. -/
noncomputable instance BigFppfSite.hasColimitsOfShape_discrete (B : BigFppfSite.{u})
    {I : Type v} [Small.{u} I] [Countable I] :
    HasColimitsOfShape (Discrete I) B.Schemes := by
  have : Countable (Shrink.{u} I) := Countable.of_equiv I (equivShrink.{u} I)
  have : (schemeSizeBelow B.cutoff).IsClosedUnderColimitsOfShape
      (Discrete (Shrink.{u} I)) :=
    schemeSizeBelow_isClosedUnderColimitsOfShape_discrete B.aleph0_lt_cutoff
      B.aleph0_lt_cutoff_cof Cardinal.mk_le_aleph0
  have : (schemeSizeBelow B.cutoff).IsClosedUnderColimitsOfShape (Discrete I) :=
    ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
      (Discrete.equivalence (equivShrink.{u} I).symm)
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape B.inclusion

/-- The big fppf site of `S` has countable coproducts, which are those of schemes. -/
noncomputable instance BigFppfOver.hasColimitsOfShape_discrete (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) {I : Type v} [Small.{u} I] [Countable I] :
    HasColimitsOfShape (Discrete I) (BigFppfOver B S hS) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Over.forget (B.obj hS))

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Sheaves of sets on the big fppf site of `S` have coproducts. -/
noncomputable instance hasColimitsOfShape_discrete_sheaf {I : Type v} [Small.{u} I] :
    HasColimitsOfShape (Discrete I)
      (Sheaf (BigFppfOver.topology B S hS) (Type u)) :=
  ⟨fun _ ↦ HasColimit.mk ⟨Sheaf.sheafifyCocone (colimit.cocone _),
    Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩

/-- The inclusion of the algebraic spaces over `S` into the sheaves of sets on the big fppf site of
`S`. -/
def algebraicSpacesToSheaf :
    AlgebraicSpaces B S hS ⥤ Sheaf (BigFppfOver.topology B S hS) (Type u) where
  obj X := ⟨X.obj, X.property.isSheaf⟩
  map f := ObjectProperty.homMk f.hom

/-- The inclusion of the algebraic spaces over `S` into the sheaves is fully faithful. -/
def algebraicSpacesToSheafFullyFaithful :
    (algebraicSpacesToSheaf B S hS).FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom

instance : (algebraicSpacesToSheaf B S hS).Full :=
  (algebraicSpacesToSheafFullyFaithful B S hS).full

instance : (algebraicSpacesToSheaf B S hS).Faithful :=
  (algebraicSpacesToSheafFullyFaithful B S hS).faithful

/-- The inclusion of the algebraic spaces over `S` into the sheaves preserves fibre products. -/
noncomputable instance preservesLimitsOfShape_walkingCospan_algebraicSpacesToSheaf :
    PreservesLimitsOfShape WalkingCospan (algebraicSpacesToSheaf B S hS) := by
  refine preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun X Y Z f g _ ↦ ?_
  refine ⟨_, _, _, AlgebraicSpaces.isPullback_fiberProduct B S hS f g, ?_⟩
  exact IsPullback.of_map_of_faithful (sheafToPresheaf _ (Type u))
    (IsPullback.of_hasPullback f.hom g.hom)

/-- The inclusion of the algebraic spaces over `S` into the sheaves creates countable coproducts: a
countable coproduct of algebraic spaces is an algebraic space. -/
noncomputable instance instCreatesColimitsOfShapeDiscreteAlgebraicSpacesToSheaf
    {I : Type v} [Small.{u} I] [Countable I] :
    CreatesColimitsOfShape (Discrete I) (algebraicSpacesToSheaf B S hS) := by
  classical
  refine ⟨fun {K} ↦ ?_⟩
  let A := algebraicSpacesToSheaf B S hS
  let l := colimit.cocone (K ⋙ A)
  have hl : IsColimit l := colimit.isColimit (K ⋙ A)
  have hfan : IsColimit (Cofan.mk l.pt (fun i ↦ l.ι.app ⟨i⟩) :
      Cofan (fun i ↦ A.obj (K.obj ⟨i⟩))) := by
    refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv
      (Discrete.natIsoFunctor (F := K ⋙ A)).symm l).symm hl) (Cocone.ext (Iso.refl _) ?_)
    rintro ⟨i⟩
    simp
  choose U a hsurj hetale using fun i : I ↦ (K.obj ⟨i⟩).property.exists_atlas
  have halg : IsAlgebraicSpace B S hS l.pt.obj :=
    isAlgebraicSpace_coproduct B S hS (fun i ↦ (K.obj ⟨i⟩).obj)
      (fun i ↦ (K.obj ⟨i⟩).property) l.pt (fun i ↦ l.ι.app ⟨i⟩) hfan
      U a hsurj hetale (∐ U) (Sigma.ι U) (coproductIsCoproduct U)
  exact createsColimitOfFullyFaithfulOfIso' hl ⟨l.pt.obj, halg⟩ (Iso.refl _)

/-- The algebraic spaces over `S` have countable coproducts. -/
noncomputable instance hasColimitsOfShape_discrete_algebraicSpaces
    {I : Type v} [Small.{u} I] [Countable I] :
    HasColimitsOfShape (Discrete I) (AlgebraicSpaces B S hS) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (algebraicSpacesToSheaf B S hS)

/-- The algebraic spaces over an algebraic space `Z` have countable coproducts. -/
noncomputable instance hasColimitsOfShape_discrete_over {I : Type v} [Small.{u} I] [Countable I]
    (Z : AlgebraicSpaces B S hS) : HasColimitsOfShape (Discrete I) (Over Z) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Over.forget Z)

end Space

end AlgebraicGeometry
