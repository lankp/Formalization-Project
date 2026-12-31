/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionDirectImageOffSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact

/-!
# The direct image over charts with empty preimage

## Main results

* `AlgebraicGeometry.Space.subsingleton_smallEtaleDirectImage_sections_of_isEmpty`: for a
  representable morphism `i : Z ⟶ X`, the direct image of a sheaf of sets has at most one section
  over a chart with empty preimage in `Z`.
* `AlgebraicGeometry.Space.subsingleton_structureRingSheafDirectImage_of_isEmpty`: the sections of
  `i_* 𝒪_Z` over such a chart form the zero ring.

## References

* [Stacks Project, Tag 04CA](https://stacks.math.columbia.edu/tag/04CA)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] isContinuous_smallBaseChange

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- For a representable morphism `i : Z ⟶ X`, the direct image of a sheaf of sets has at most one
section over an étale chart of `X` with empty preimage in `Z`. -/
theorem subsingleton_smallEtaleDirectImage_sections_of_isEmpty (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom)
    (F : Sheaf (SmallEtale.topology B S hS Z.1) (Type u)) (V : SmallEtale B S hS X.1)
    (hV : IsEmpty ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Z.1).obj ((smallBaseChange B S hS i hi).obj V)))) :
    Subsingleton (((smallEtaleDirectImage B S hS i).obj F).obj.obj (op V)) := by
  have hemp : SheafTheoreticallyEmptySite (SmallEtale.topology B S hS Z.1)
      ((smallBaseChange B S hS i hi).obj V) :=
    SmallEtale.bot_mem_topology B S hS Z.1 _ hV
  have e := (smallEtaleDirectImageIsoSheafPushforward B S hS i hi).app F
  obtain ⟨t, ht⟩ := Presheaf.exists_eq_section_of_sheafTheoreticallyEmptySite
    (A := Type u) (SmallEtale.topology B S hS Z.1) F.property hemp
  have hbij : Function.Bijective ((Sheaf.sectionsFunctor _ (op V)).map e.hom) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  exact ⟨fun a b ↦ hbij.1 ((ht _).trans (ht _).symm)⟩

/-- For a representable morphism `i : Z ⟶ X`, the sections of `i_* 𝒪_Z` over an étale chart of `X`
with empty preimage in `Z` form the zero ring. -/
theorem subsingleton_structureRingSheafDirectImage_of_isEmpty (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (V : SmallEtale B S hS X.1)
    (hV : IsEmpty ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Z.1).obj ((smallBaseChange B S hS i hi).obj V)))) :
    Subsingleton ((structureRingSheafDirectImage B S hS i).obj.obj (op V)) :=
  subsingleton_smallEtaleDirectImage_sections_of_isEmpty B S hS i hi
    ((sheafCompose (SmallEtale.topology B S hS Z.1) (forget RingCat.{u})).obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))) V hV

end AlgebraicGeometry.Space
