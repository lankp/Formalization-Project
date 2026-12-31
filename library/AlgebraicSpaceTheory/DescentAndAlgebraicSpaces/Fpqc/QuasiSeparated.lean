/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/Fpqc/QuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import Preliminaries.Topology.Sober.Defs

/-!
# Base change of the diagonal of a morphism

## Main results

* `DCAG.SeparationLocal.isPullback_diagonalObjMap`: the source of the diagonal of a base change of
  `f` is the base change of the source `X ×[Y] X` of the diagonal of `f`.
* `AlgebraicGeometry.AlgebraicSpaces.hom_pullback_snd_iff`: fibre products of algebraic spaces are
  those of the underlying presheaves, stated for a property of the second projection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DCAG.SeparationLocal

open AlgebraicGeometry

variable {C : Type*} [Category* C] [HasPullbacks C]

/-- Two morphisms to `(X ×[Y] Z) ×[Z] (X ×[Y] Z)` are equal if their composites to `Z` and to
`X ×[Y] X` are. -/
private theorem diagonalObj_hom_ext {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ Y}
    {m m' : W ⟶ pullback (pullback.snd f g) (pullback.snd f g)}
    (h : m ≫ pullback.fst (pullback.snd f g) (pullback.snd f g) ≫ pullback.snd f g =
      m' ≫ pullback.fst (pullback.snd f g) (pullback.snd f g) ≫ pullback.snd f g)
    (h' : m ≫ diagonalObjMap f g = m' ≫ diagonalObjMap f g) : m = m' := by
  have h₁ := congrArg (· ≫ pullback.fst f f) h'
  have h₂ := congrArg (· ≫ pullback.snd f f) h'
  simp only [Category.assoc, diagonalObjMap_fst, diagonalObjMap_snd] at h₁ h₂
  ext <;> simp_all [← pullback.condition (f := pullback.snd f g) (g := pullback.snd f g)]

/-- For `f : X ⟶ Y` and `g : Z ⟶ Y` the square with corners `(X ×[Y] Z) ×[Z] (X ×[Y] Z)`,
`X ×[Y] X`, `Z` and `Y` is cartesian. -/
theorem isPullback_diagonalObjMap {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y) :
    IsPullback
      (pullback.fst (pullback.snd f g) (pullback.snd f g) ≫ pullback.snd f g)
      (diagonalObjMap f g) g (pullback.fst f f ≫ f) := by
  have hcomm : (pullback.fst (pullback.snd f g) (pullback.snd f g) ≫ pullback.snd f g) ≫ g =
      diagonalObjMap f g ≫ pullback.fst f f ≫ f := by
    rw [← Category.assoc, diagonalObjMap_fst, Category.assoc, Category.assoc,
      pullback.condition (f := f) (g := g)]
  let lft (s : PullbackCone g (pullback.fst f f ≫ f)) :
      s.pt ⟶ pullback (pullback.snd f g) (pullback.snd f g) :=
    pullback.lift
      (pullback.lift (s.snd ≫ pullback.fst f f) s.fst
        (by simpa only [Category.assoc] using s.condition.symm))
      (pullback.lift (s.snd ≫ pullback.snd f f) s.fst
        (by rw [Category.assoc, ← pullback.condition (f := f) (g := f)]
            exact s.condition.symm))
      (by rw [pullback.lift_snd, pullback.lift_snd])
  have hfac₁ (s : PullbackCone g (pullback.fst f f ≫ f)) :
      lft s ≫ pullback.fst (pullback.snd f g) (pullback.snd f g) ≫ pullback.snd f g = s.fst := by
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  have hfac₂ (s : PullbackCone g (pullback.fst f f ≫ f)) : lft s ≫ diagonalObjMap f g = s.snd := by
    refine pullback.hom_ext ?_ ?_ <;> simp only [Category.assoc, diagonalObjMap_fst,
      diagonalObjMap_snd, lft, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst]
  exact ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm lft hfac₁ hfac₂ fun s m hm₁ hm₂ ↦
    diagonalObj_hom_ext (hm₁.trans (hfac₁ s).symm) (hm₂.trans (hfac₂ s).symm)⟩⟩

end DCAG.SeparationLocal

namespace AlgebraicGeometry.AlgebraicSpaces

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `Q` be a property of morphisms of presheaves that respects isomorphisms. The second
projection of the fibre product of algebraic spaces over `S` has `Q` if and only if that of the
fibre product of presheaves has it. -/
theorem hom_pullback_snd_iff (Q : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u))
    [Q.RespectsIso] {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Q (pullback.snd f g).hom ↔ Q (pullback.snd f.hom g.hom) := by
  have sq := isPullback_hom B S hS (IsPullback.of_hasPullback f g)
  have he : (sq.isoIsPullback _ _ (IsPullback.of_hasPullback f.hom g.hom)).hom ≫
      pullback.snd f.hom g.hom = (pullback.snd f g).hom :=
    sq.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback f.hom g.hom)
  rw [← he, Q.cancel_left_of_respectsIso]

end AlgebraicGeometry.AlgebraicSpaces

end
