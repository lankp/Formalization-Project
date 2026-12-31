/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BigEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits

/-!
# Base change on the spaces-étale sites

Base change along a morphism `f : X ⟶ Y` of algebraic spaces over `S` is a morphism of sites from
the spaces-étale site of `X` to that of `Y`.  Base change along a composite is the iterated base
change.

## Main definitions

* `AlgebraicGeometry.Space.SpacesBaseChange`: a base-change functor with its projection.
* `AlgebraicGeometry.Space.spacesBaseChange`: base change by the chosen fibre products.
* `AlgebraicGeometry.Space.spacesBaseChangeComp`: the isomorphism for a composite.

## Main results

* `AlgebraicGeometry.Space.spacesBaseChange_isMorphismOfSites`: base change is a morphism of sites.
* `AlgebraicGeometry.Space.spacesBaseChange_comp_projection`: the isomorphism for a composite
  respects the projections.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Base change in a slice -/

/-- The base change along `f : X ⟶ Y` of a morphism `a` over `Y` forms a cartesian square with the
projections. -/
theorem isPullback_overPullback_map {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] {A V : Over Y} (a : A ⟶ V) :
    IsPullback (((Over.pullback f).map a).left) (pullback.fst A.hom f)
      (pullback.fst V.hom f) a.left := by
  refine IsPullback.of_right ?_ (by simp)
    (IsPullback.of_hasPullback V.hom f).flip
  have hA : A.hom = a.left ≫ V.hom := (Over.w a).symm
  have hsnd : ((Over.pullback f).map a).left ≫ pullback.snd V.hom f =
      pullback.snd A.hom f := by simp
  rw [hsnd, ← hA]
  exact (IsPullback.of_hasPullback A.hom f).flip

/-! ### The terminal object -/

namespace SpacesEtale

variable {X : AlgebraicSpaces B S hS}

/-- An object of the spaces-étale site of `X` whose structure morphism is an isomorphism is
terminal. -/
noncomputable def isTerminalOfIsIso (U : SpacesEtale B S hS X) (hU : IsIso U.1.hom) :
    IsTerminal U :=
  letI := hU
  IsTerminal.ofUniqueHom
    (fun A ↦ ObjectProperty.homMk (Over.homMk (A.1.hom ≫ inv U.1.hom) (by simp)))
    (fun A m ↦ by
      refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
      exact (IsIso.eq_comp_inv U.1.hom).2 (Over.w m.hom))

end SpacesEtale

/-! ### The base-change functor -/

/-- A base-change functor along `f : X ⟶ Y` between the spaces-étale sites, with its projection.
The projection is part of the datum since it determines the isomorphisms between base changes. -/
structure SpacesBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) where
  /-- The functor from the spaces-étale site of `Y` to that of `X`. -/
  functor : SpacesEtale B S hS Y ⥤ SpacesEtale B S hS X
  /-- The projection of the base change of an object to the object. -/
  projection : functor ⋙ SpacesEtale.toSpaces B S hS X ⟶ SpacesEtale.toSpaces B S hS Y
  /-- The base change of an object is a fibre product. -/
  isPullback (V : SpacesEtale B S hS Y) :
    IsPullback (projection.app V) (functor.obj V).1.hom V.1.hom f

/-- The base change along `f : X ⟶ Y` of an object étale over `Y` is étale over `X`. -/
theorem isEtaleOver_overPullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (V : Over Y)
    (hV : IsEtaleOver B S hS Y V) :
    IsEtaleOver B S hS X ((Over.pullback f).obj V) :=
  isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback V.hom f) hV

/-- Base change along `f` between the spaces-étale sites, by the chosen fibre products. -/
@[stacks 03G2 "part (1), the cartesian base-change functor"]
noncomputable def spacesBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    SpacesBaseChange B S hS f where
  functor := (IsEtaleOver B S hS X).lift (SpacesEtale.inclusion B S hS Y ⋙ Over.pullback f)
    (fun V ↦ isEtaleOver_overPullback B S hS f _ V.property)
  projection :=
    { app := fun V ↦ pullback.fst V.1.hom f
      naturality := fun _ _ _ ↦ by simp }
  isPullback V := IsPullback.of_hasPullback V.1.hom f

/-! ### Base change is a morphism of sites -/

/-- Base change preserves fibre products. -/
instance preservesPullbacks_spacesBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    PreservesLimitsOfShape WalkingCospan (spacesBaseChange B S hS f).functor := by
  have h₀ : PreservesLimitsOfShape WalkingCospan
      (SpacesEtale.inclusion B S hS Y ⋙ Over.pullback f) := comp_preservesLimitsOfShape _ _
  have h₁ : PreservesLimitsOfShape WalkingCospan
      ((spacesBaseChange B S hS f).functor ⋙ SpacesEtale.inclusion B S hS X) :=
    preservesLimitsOfShape_of_natIso (J := WalkingCospan)
      (ObjectProperty.liftCompιIso (IsEtaleOver B S hS X)
        (SpacesEtale.inclusion B S hS Y ⋙ Over.pullback f)
        (fun V ↦ isEtaleOver_overPullback B S hS f _ V.property)).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (SpacesEtale.inclusion B S hS X)

/-- The base change of the identity of `Y` is terminal. -/
noncomputable def isTerminalSpacesBaseChangeIdObj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    IsTerminal ((spacesBaseChange B S hS f).functor.obj (SpacesEtale.final B S hS Y)) :=
  SpacesEtale.isTerminalOfIsIso B S hS _
    ((IsPullback.of_hasPullback (𝟙 Y) f).isIso_snd_of_isIso)

/-- Base change maps coverings of the spaces-étale site of `Y` to coverings of that of `X`. -/
theorem precoverage_le_comap_spacesBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    SpacesEtale.precoverage B S hS Y ≤
      (SpacesEtale.topology B S hS X).toPrecoverage.comap
        (spacesBaseChange B S hS f).functor := by
  intro V R hR
  obtain ⟨E, rfl, hE⟩ := hR
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
    ← PreZeroHypercover.presieve₀_map]
  refine Precoverage.generate_mem_toGrothendieck
    ⟨E.map (spacesBaseChange B S hS f).functor, rfl, fun x ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hE (pointsMap B S hS _
    ((spacesBaseChange B S hS f).projection.app V).hom x)
  obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS
    (AlgebraicSpaces.isPullback_hom B S hS
      (isPullback_overPullback_map f ((SpacesEtale.inclusion B S hS Y).map (E.f i))))
    x y hy.symm
  exact ⟨i, w, hw⟩

/-- Base change between the spaces-étale sites is continuous. -/
instance isContinuous_spacesBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (spacesBaseChange B S hS f).functor.IsContinuous
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) :=
  DCAG.Sites.isContinuous_toGrothendieck_of_le_comap _ _ _
    (precoverage_le_comap_spacesBaseChange B S hS f)

/-- Base change along `f : X ⟶ Y` is a morphism of sites from the spaces-étale site of `X` to that
of `Y`. -/
@[stacks 03G2 "part (1), morphism of sites"]
theorem spacesBaseChange_isMorphismOfSites {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (spacesBaseChange B S hS f).functor.IsMorphismOfSites
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) :=
  Functor.isMorphismOfSites_of_isTerminal _ _ _ (SpacesEtale.isTerminalFinal B S hS Y)
    (isTerminalSpacesBaseChangeIdObj B S hS f)

/-! ### Compatibility with composition -/

/-- Base change along a composite is isomorphic to the iterated base change. -/
@[stacks 03G2 "part (2), canonical composition isomorphism"]
noncomputable def spacesBaseChangeComp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (spacesBaseChange B S hS g).functor ⋙ (spacesBaseChange B S hS f).functor ≅
      (spacesBaseChange B S hS (f ≫ g)).functor :=
  NatIso.ofComponents
    (fun V ↦ (IsEtaleOver B S hS X).isoMk
      ((Over.pullbackComp f g).symm.app ((SpacesEtale.inclusion B S hS Z).obj V)))
    (fun k ↦ ObjectProperty.hom_ext _ (by
      simpa [spacesBaseChange, SpacesEtale.inclusion, IsEtaleOver] using
        (Over.pullbackComp f g).symm.hom.naturality
          ((SpacesEtale.inclusion B S hS Z).map k)))

/-- The isomorphism for a composite respects the projections. -/
@[stacks 03G2 "part (2), compatibility with cartesian projections"]
theorem spacesBaseChange_comp_projection {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) (V : SpacesEtale B S hS Z) :
    ((spacesBaseChangeComp B S hS f g).hom.app V).hom.left ≫
        (spacesBaseChange B S hS (f ≫ g)).projection.app V =
      (spacesBaseChange B S hS f).projection.app
          ((spacesBaseChange B S hS g).functor.obj V) ≫
        (spacesBaseChange B S hS g).projection.app V := by
  have h := CategoryTheory.conjugateEquiv_counit
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g))
    (Over.mapPullbackAdj (f ≫ g)) (Over.mapComp f g).hom V.1
  refine ObjectProperty.hom_ext _ ?_
  simp [spacesBaseChangeComp, spacesBaseChange, SpacesEtale.toSpaces,
    SpacesEtale.inclusion, Over.pullbackComp,
    Over.mapPullbackAdj_counit_app, ObjectProperty.homMk_hom]

end AlgebraicGeometry.Space

end
