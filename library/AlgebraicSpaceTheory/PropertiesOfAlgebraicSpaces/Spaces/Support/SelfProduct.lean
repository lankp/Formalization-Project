/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Support/SelfProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties

/-!
# The morphism of self-products of a universally closed morphism

## Main definitions

* `AlgebraicGeometry.Space.selfProductMap`: the morphism `X ×_B X ⟶ Y ×_B Y` of a morphism `X ⟶ Y`
  over `B`.

## Main results

* `AlgebraicGeometry.Space.universallyClosed_of_isIso`: an isomorphism is universally closed.
* `AlgebraicGeometry.Space.universallyClosed_of_isPullback`: a base change of a universally closed
  morphism is universally closed.
* `AlgebraicGeometry.Space.universallyClosed_selfProductMap`: if `X ⟶ Y` is universally closed, then
  so is `X ×_B X ⟶ Y ×_B Y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An isomorphism is universally closed. -/
theorem universallyClosed_of_isIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G)
    [IsIso e] : UniversallyClosed B S hS e := fun Z _ g ↦
  have : IsIso (pullback.fst g e) :=
    (IsPullback.of_isLimit (pullback.isLimit g e)).isIso_fst_of_isIso
  isClosedMap_pointsMap_of_isIso B S hS (pullback.fst g e)

/-- A base change of a universally closed morphism is universally closed. -/
theorem universallyClosed_of_isPullback
    {A C Z T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hA : IsAlgebraicSpace B S hS A) (hC : IsAlgebraicSpace B S hS C)
    (hZ : IsAlgebraicSpace B S hS Z) (hT : IsAlgebraicSpace B S hS T)
    (f : C ⟶ T) (g : Z ⟶ T) (hf : UniversallyClosed B S hS f)
    {a : A ⟶ Z} {b : A ⟶ C} (hpb : IsPullback a b g f) :
    UniversallyClosed B S hS a := by
  have hP : IsAlgebraicSpace B S hS (pullback g f) :=
    isAlgebraicSpace_pullback B S hS g f hZ hC hT
  have hc := universallyClosed_comp B S hS hP hZ hpb.isoPullback.hom (pullback.fst g f)
    (universallyClosed_of_isIso B S hS hpb.isoPullback.hom)
    (universallyClosed_pullback B S hS f g hf)
  rwa [hpb.isoPullback_hom_fst] at hc

variable {B S hS}
variable {Bs X Y : AlgebraicSpaces B S hS}

/-- The morphism `X ×_B X ⟶ Y ×_B Y` of a morphism `X ⟶ Y` over `B`. -/
noncomputable def selfProductMap (g : Y ⟶ Bs) (f : X ⟶ Y) :
    AlgebraicSpaces.fiberProduct B S hS (f ≫ g) (f ≫ g) ⟶
      AlgebraicSpaces.fiberProduct B S hS g g :=
  ObjectProperty.homMk
    (pullback.map (f ≫ g).hom (f ≫ g).hom g.hom g.hom
      f.hom f.hom (𝟙 Bs.1) (by simp) (by simp))

/-- The square of `Z ×_B X ⟶ Z ×_B Y` over `X ⟶ Y` is cartesian. -/
private theorem isPullback_map_id_left {C : Type*} [Category* C] [HasPullbacks C] {X Y Z T : C}
    (h : Z ⟶ T) (f : X ⟶ Y) (g : Y ⟶ T) :
    IsPullback (pullback.map h (f ≫ g) h g (𝟙 Z) f (𝟙 T) (by simp) (by simp))
      (pullback.snd h (f ≫ g)) (pullback.snd h g) f :=
  IsPullback.of_right (by
    rw [pullback.lift_fst, Category.comp_id]
    exact IsPullback.of_hasPullback h (f ≫ g)) (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback h g)

/-- If `X ⟶ Y` is universally closed, then so is `X ×_B X ⟶ Y ×_B Y`. -/
theorem universallyClosed_selfProductMap (g : Y ⟶ Bs) (f : X ⟶ Y)
    (hf : UniversallyClosed B S hS f.hom) :
    UniversallyClosed B S hS (selfProductMap g f).hom := by
  let fg := f.hom ≫ g.hom
  let pxx := pullback fg fg
  let pxy := pullback fg g.hom
  let pyy := pullback g.hom g.hom
  let a : pxx ⟶ pxy :=
    pullback.map fg fg fg g.hom (𝟙 X.1) f.hom (𝟙 Bs.1) (by simp [fg]) (by simp [fg])
  let b : pxy ⟶ pyy :=
    pullback.map fg g.hom g.hom g.hom f.hom (𝟙 Y.1) (𝟙 Bs.1) (by simp [fg]) (by simp)
  have hb₁ : b ≫ pullback.fst g.hom g.hom = pullback.fst fg g.hom ≫ f.hom :=
    pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd g.hom g.hom = pullback.snd fg g.hom := pullback.lift_snd _ _ _
  have hpbB : IsPullback b (pullback.fst fg g.hom) (pullback.fst g.hom g.hom) f.hom :=
    IsPullback.of_right (by rw [hb₂]; exact (IsPullback.of_hasPullback fg g.hom).flip) hb₁
      (IsPullback.of_hasPullback g.hom g.hom).flip
  have hpXY : IsAlgebraicSpace B S hS pxy :=
    isAlgebraicSpace_pullback B S hS fg g.hom X.property Y.property Bs.property
  have hpYY : IsAlgebraicSpace B S hS pyy :=
    isAlgebraicSpace_pullback B S hS g.hom g.hom Y.property Y.property Bs.property
  have hcomp := universallyClosed_comp B S hS hpXY hpYY a b
    (universallyClosed_of_isPullback B S hS
      (isAlgebraicSpace_pullback B S hS fg fg X.property X.property Bs.property) X.property hpXY
      Y.property f.hom (pullback.snd fg g.hom) hf (isPullback_map_id_left fg f.hom g.hom))
    (universallyClosed_of_isPullback B S hS hpXY X.property hpYY Y.property
      f.hom (pullback.fst g.hom g.hom) hf hpbB)
  have hab : a ≫ b = pullback.map (f.hom ≫ g.hom) (f.hom ≫ g.hom) g.hom g.hom
      f.hom f.hom (𝟙 Bs.1) (by simp) (by simp) := by
    simpa [a, b, fg] using
      pullback.map_comp (𝟙 X.1) f.hom f.hom (𝟙 Y.1) (𝟙 Bs.1) (𝟙 Bs.1)
        (by simp) (by simp) (by simp) (by simp)
  rwa [hab] at hcomp

end AlgebraicGeometry.Space

end
