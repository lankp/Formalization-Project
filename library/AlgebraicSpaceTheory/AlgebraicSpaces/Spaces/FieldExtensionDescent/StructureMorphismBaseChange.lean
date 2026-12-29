/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldExtensionDescent/StructureMorphismBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType

/-!
# Separatedness and local finite type over the base under a change of base scheme

Let `g : S ⟶ S'` be a morphism of base schemes of a big fppf site. If the structure morphism of an
algebraic space over `S'` is separated, or locally of finite type, then so is the structure
morphism of its base change along `g`, over `S`.

## References

* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S S' : Scheme.{u}) (hS : B.Contains S) (hS' : B.Contains S')
  (g : B.obj hS ⟶ B.obj hS')

/-- The identity of a representable presheaf has, relatively, every property of morphisms of
schemes that holds for all isomorphisms. -/
theorem presheaf_inverseImage_id_yoneda (P : MorphismProperty Scheme.{u})
    (hP : ∀ {V W : Scheme.{u}} (q : V ⟶ W), IsIso q → P q) (U : BigFppfOver B S hS) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf
      (𝟙 (yoneda.obj U)) := by
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro a b q fst snd hpb
  have : IsIso (yoneda.map snd) := hpb.isIso_snd_of_isIso
  have : IsIso snd := Yoneda.fullyFaithful.isIso_of_isIso_map snd
  exact hP _ (Functor.map_isIso (BigFppfOver.toScheme B S hS) snd)

namespace Space

/-- Pullbacks of presheaves on a big fppf site (instance search times out without this
shortcut). -/
private instance (priority := high) hasPullback_presheaf_structureMorphismBaseChange
    {T : Scheme.{u}} {hT : B.Contains T} {X Y Z : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Z) (g : Y ⟶ Z) : HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end Space

end AlgebraicGeometry

end
