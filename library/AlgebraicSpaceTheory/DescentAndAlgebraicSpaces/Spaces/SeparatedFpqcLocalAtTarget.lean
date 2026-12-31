/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Fpqc.QuasiSeparated
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ClosedImmersionFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange

/-!
# Separated morphisms are fpqc local on the base

## Main results

* `AlgebraicGeometry.Space.separated_isLocalAtTarget_fpqc`: being separated is fpqc local on the
  base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

open DCAG.SeparationLocal

/-- The diagonal of the base change of `f : X ⟶ Y` along `g : Z ⟶ Y` is the base change of the
diagonal of `f` along `Z ×[Y] (X ×[Y] X) ⟶ X ×[Y] X`. -/
private theorem exists_isPullback_diagonal {C : Type*} [Category* C] [HasPullbacks C] {X Y Z : C}
    (f : X ⟶ Y) (g : Z ⟶ Y) :
    ∃ e : pullback.diagonalObj (pullback.snd f g) ≅ pullback g (pullback.fst f f ≫ f),
      IsPullback (pullback.fst f g) (pullback.diagonal (pullback.snd f g) ≫ e.hom)
        (pullback.diagonal f) (pullback.snd g (pullback.fst f f ≫ f)) := by
  have sq := isPullback_diagonalObjMap f g
  have hq := IsPullback.of_hasPullback g (pullback.fst f f ≫ f)
  exact ⟨sq.isoIsPullback _ _ hq, (isPullback_diagonal_pullbackSnd f g).of_iso (Iso.refl _)
    (Iso.refl _) (sq.isoIsPullback _ _ hq) (Iso.refl _) (by simp) (by simp) (by simp)
    ((Category.comp_id _).trans (sq.isoIsPullback_hom_snd _ _ hq).symm)⟩

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0421.** Being separated is local on the base for the fpqc topology on the algebraic
spaces over `S`. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 0421]
instance separated_isLocalAtTarget_fpqc :
    (separatedProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fpqc B S hS) := by
  refine MorphismProperty.IsLocalAtTarget.mk_of_iff (P := separatedProperty B S hS) ?_
  rintro X Y f _ ⟨I, Yi, gi, rfl, hcover⟩
  refine ⟨fun hf _ g _ _ ↦ (separatedProperty B S hS).pullback_snd f g hf, fun hlocal ↦ ?_⟩
  have : (closedImmersionProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fpqc B S hS) :=
    isClosedImmersion_isLocalAtTarget_fpqc B S hS
  let Q := (MorphismProperty.inverseImage (@AlgebraicGeometry.IsClosedImmersion.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  have : Q.RespectsIso := MorphismProperty.relative_respectsIso _
  let Z : AlgebraicSpaces B S hS := AlgebraicSpaces.fiberProduct B S hS f f
  let d : X ⟶ Z := ObjectProperty.homMk (pullback.diagonal f.hom)
  let q : Z ⟶ Y := ObjectProperty.homMk (pullback.fst f.hom f.hom ≫ f.hom)
  let W (i : I) : AlgebraicSpaces B S hS := AlgebraicSpaces.fiberProduct B S hS (gi i) q
  let k (i : I) : W i ⟶ Z := ObjectProperty.homMk (pullback.snd (gi i).hom q.hom)
  have hmem : Presieve.ofArrows W k ∈ (Topology.precoverage.{u, v} .fpqc B S hS) Z :=
    ⟨I, W, k, rfl, Z.property, fun i ↦ (W i).property,
      isFpqcCovering_pullback B S hS gi q hcover.2.2⟩
  change closedImmersionProperty B S hS d
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (K := Topology.precoverage.{u, v} .fpqc B S hS) hmem ?_
  rintro U g _ ⟨i⟩
  obtain ⟨e, he⟩ := exists_isPullback_diagonal f.hom (gi i).hom
  exact (AlgebraicSpaces.hom_pullback_snd_iff B S hS Q d (k i)).2
    ((Q.pullback_snd_iff_of_isPullback he).2 (MorphismProperty.RespectsIso.postcomp Q e.hom _
      ((AlgebraicSpaces.hom_pullback_snd_iff B S hS Q.diagonal f (gi i)).1
        (hlocal (gi i) (.mk i)))))

end AlgebraicGeometry.Space

end
