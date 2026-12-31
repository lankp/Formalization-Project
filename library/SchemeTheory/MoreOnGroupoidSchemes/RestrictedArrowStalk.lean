/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/RestrictedArrowStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.GroupoidSchemes.Stabilizer.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionStabilizer
public import SchemeTheory.MoreOnGroupoidSchemes.Groupoids.OverField.Morphisms.StabilizerDimension
public import SchemeTheory.MoreOnGroupoidSchemes.RestrictionProperties
public import SchemeTheory.MoreOnGroupoidSchemes.SourceFiberIdentity
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint
public import SchemeTheory.MorphismsOfSchemes.JacobsonPoints.Basic

/-!
# The restriction of a groupoid scheme to a point

Let `(U, R, s, t, c)` be a groupoid scheme and `u` a point of `U`.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.restrictedArrowsIsoSourceFiberTargetCut`: the scheme of arrows
  of the restriction to `Spec κ(u)` is the fibre at `u` of `t : s⁻¹(u) ⟶ U`.

## Main results

* `AlgebraicGeometry.GroupoidScheme.restrictedArrows_dimension_eq_stabilizerFiber`: it has the
  dimension of the fibre of the stabilizer at `u`.

## References

* [Stacks Project, Tag 0461](https://stacks.math.columbia.edu/tag/0461)
* [Stacks Project, Tag 04MQ](https://stacks.math.columbia.edu/tag/04MQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

namespace GroupoidScheme

variable {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.objects.left)

/-- The morphism `Spec κ(u) ⟶ U`, over the base. -/
noncomputable def residueChart :
    Over.mk (G.objects.left.fromSpecResidueField u ≫ G.objects.hom) ⟶ G.objects :=
  Over.homMk (G.objects.left.fromSpecResidueField u)

/-- The morphism `t : s⁻¹(u) ⟶ U`. -/
noncomputable def targetOnSourceFiber : G.source.left.fiber u ⟶ G.objects.left :=
  G.source.left.fiberι u ≫ G.target.left

/-- The target of the identity of `u` is `u`. -/
theorem targetOnSourceFiber_sourceFiberIdentity :
    targetOnSourceFiber G u (sourceFiberIdentity G u) = u := by
  change G.target.left (G.source.left.fiberι u (sourceFiberIdentity G u)) = u
  rw [fiberι_sourceFiberIdentity]
  simpa using congrArg (fun f : G.objects.left ⟶ G.objects.left ↦ f u)
    (identity_left_comp_target_left G)

end GroupoidScheme

open GroupoidScheme

/-- The isomorphism `(R ×_U K) ×_U K ≅ (K ×_U R) ×_U K`. -/
noncomputable def pullbackFstSymmIso {R U K : Scheme.{u}} (s t : R ⟶ U) (p : K ⟶ U) :
    pullback (pullback.fst s p ≫ t) p ≅ pullback (pullback.snd p s ≫ t) p :=
  asIso (pullback.map (pullback.fst s p ≫ t) p (pullback.snd p s ≫ t) p
    (pullbackSymmetry s p).hom (𝟙 K) (𝟙 U) (by simp) (by simp))

/-- The isomorphism `(R ×_{s, U} K) ×_{t, U} K ≅ (K ×_{U, t} R) ×_{s, U} K`. -/
noncomputable def sourceTargetDoubleFiberIso {R U K : Scheme.{u}} (s t : R ⟶ U) (p : K ⟶ U) :
    pullback (pullback.fst s p ≫ t) p ≅ pullback (pullback.snd p t ≫ s) p :=
  pullbackFstSymmIso s t p ≪≫ pullbackAssoc p s t p ≪≫
    pullbackSymmetry p (pullback.fst t p ≫ s) ≪≫ pullbackFstSymmIso t s p

/-- The stabilizer of the restriction to `Spec κ(u)` has the dimension of the fibre of the
stabilizer at `u`. -/
theorem restrictedStabilizer_fiber_dimension {S : Scheme.{u}}
    (G : GroupoidScheme S) (u : G.objects.left) :
    topologicalKrullDim (stabilizer (GroupoidScheme.restrict G (residueChart G u)).groupoid).left =
      topologicalKrullDim ((stabilizer G).hom.fiber u) := by
  have eSt : Over.mk ((stabilizer (GroupoidScheme.restrict G (residueChart G u)).groupoid).hom ≫
        eqToHom (congrArg Over.left
          (GroupoidScheme.restrict G (residueChart G u)).objects_eq)) ≅
      Over.mk (pullback.fst (G.objects.left.fromSpecResidueField u) (stabilizer G).hom) :=
    restrictStabilizerIso G (G.objects.left.fromSpecResidueField u)
  exact (IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso eSt).hom.homeomorph.isHomeomorph).trans
    (IsHomeomorph.topologicalKrullDim_eq _
      (pullbackSymmetry (G.objects.left.fromSpecResidueField u)
        (stabilizer G).hom).hom.homeomorph.isHomeomorph)

/-- Let `s` and `t` be locally of finite presentation and `u` a finite type point. Then the scheme
of arrows of the restriction to `Spec κ(u)` has the dimension of the fibre of the stabilizer at `u`.
-/
theorem restrictedArrows_dimension_eq_stabilizerFiber {S : Scheme.{u}}
    (G : GroupoidScheme S) (u : G.objects.left) (hu : IsFiniteTypePoint u)
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    topologicalKrullDim (GroupoidScheme.restrict G (residueChart G u)).groupoid.arrows.left =
      topologicalKrullDim ((stabilizer G).hom.fiber u) := by
  have hp : LocallyOfFiniteType (G.objects.left.fromSpecResidueField u) := hu.1
  have hs : LocallyOfFiniteType
      (GroupoidScheme.restrict G (residueChart G u)).groupoid.source.left :=
    restrictionSource_locallyOfFiniteType G (G.objects.left.fromSpecResidueField u)
  have ht : LocallyOfFiniteType
      (GroupoidScheme.restrict G (residueChart G u)).groupoid.target.left :=
    restrictionTarget_locallyOfFiniteType G (G.objects.left.fromSpecResidueField u)
  let e : (GroupoidScheme.restrict G (residueChart G u)).groupoid.objects.left ≅
      Spec (.of (G.objects.left.residueField u)) :=
    eqToIso (congrArg Over.left (GroupoidScheme.restrict G (residueChart G u)).objects_eq)
  exact (GroupoidScheme.topologicalKrullDim_arrows_eq_stabilizer _ e).trans
    (restrictedStabilizer_fiber_dimension G u)

/-- The scheme of arrows of the restriction to `Spec κ(u)` is the fibre at `u` of `t : s⁻¹(u) ⟶ U`.
-/
noncomputable def restrictedArrowsIsoSourceFiberTargetCut {S : Scheme.{u}}
    (G : GroupoidScheme S) (u : G.objects.left) :
    (GroupoidScheme.restrict G (residueChart G u)).groupoid.arrows.left ≅
      (targetOnSourceFiber G u).fiber
        ((targetOnSourceFiber G u) (sourceFiberIdentity G u)) := by
  let g := residueChart G u
  let R := GroupoidScheme.restrict G g
  let eR : R.groupoid.arrows.left ≅ (restrictionArrows G g).left :=
    eqToIso (congrArg Over.left R.arrows_eq)
  let eA : (restrictionArrows G g).left ≅
      (pullback (pullback.snd g G.target ≫ G.source) g).left :=
    (Over.forget S).mapIso
      (pullbackRightPullbackFstIso G.source g (pullback.snd g G.target))
  let eF : (pullback (pullback.snd g G.target ≫ G.source) g).left ≅
      pullback (pullback.snd g G.target ≫ G.source).left g.left :=
    overPullbackLeftIso _ _
  let eT : (pullback g G.target).left ≅ pullback g.left G.target.left :=
    overPullbackLeftIso g G.target
  have heT : eT.hom ≫ (pullback.snd g.left G.target.left ≫ G.source.left) =
      (pullback.snd g G.target ≫ G.source).left := by
    rw [Over.comp_left, ← Category.assoc, overPullbackLeftIso_hom_snd]
  let eH : pullback (pullback.snd g G.target ≫ G.source).left g.left ≅
      pullback (pullback.snd g.left G.target.left ≫ G.source.left) g.left :=
    asIso (pullback.map (pullback.snd g G.target ≫ G.source).left g.left
      (pullback.snd g.left G.target.left ≫ G.source.left) g.left eT.hom
      (𝟙 _) (𝟙 _) (by simpa using heT.symm) (by simp))
  let eD : pullback (pullback.snd g.left G.target.left ≫ G.source.left) g.left ≅
      (targetOnSourceFiber G u).fiber u :=
    (sourceTargetDoubleFiberIso G.source.left G.target.left g.left).symm
  let eY : (targetOnSourceFiber G u).fiber u ≅
      (targetOnSourceFiber G u).fiber
        ((targetOnSourceFiber G u) (sourceFiberIdentity G u)) :=
    fiberIsoOfEq (targetOnSourceFiber G u) (targetOnSourceFiber_sourceFiberIdentity G u).symm
  exact eR ≪≫ eA ≪≫ eF ≪≫ eH ≪≫ eD ≪≫ eY

end AlgebraicGeometry
