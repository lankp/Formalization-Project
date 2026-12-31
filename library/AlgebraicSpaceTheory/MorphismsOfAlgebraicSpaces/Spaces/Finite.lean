/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Finite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Finite and integral morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsFinite`: finite morphisms.
* `AlgebraicGeometry.Space.IsIntegralHom`: integral morphisms.

## Main results

* `AlgebraicGeometry.Space.exists_affine_pullback_comp_of_isFinite`: the two successive base changes
  of a composition of finite morphisms to an affine scheme.
* `AlgebraicGeometry.Space.isFinite_comp`: a composition of finite morphisms is finite.

## References

* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 03ZR](https://stacks.math.columbia.edu/tag/03ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A morphism of algebraic spaces over `S` is finite if its base change to each affine scheme `U`
is an affine scheme that is finite over `U`. -/
@[stacks 03ZP "finite_morphism"]
abbrev IsFinite (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  ∀ (U : BigFppfOver B S hS),
    IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
    ∀ (ξ : yoneda.obj U ⟶ Y),
      ∃ (V : BigFppfOver B S hS) (p : V ⟶ U)
        (i : yoneda.obj V ⟶ X),
        IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
        _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p) ∧
        IsPullback i (yoneda.map p) f ξ

/-- A morphism of algebraic spaces over `S` is integral if its base change to each affine scheme `Z`
is an affine scheme that is integral over `Z`. -/
@[stacks 03ZP "integral_morphism"]
abbrev IsIntegralHom (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) : Prop :=
  ∀ (Z : BigFppfOver B S hS),
    IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
    ∀ (g : yoneda.obj Z ⟶ G),
      ∃ (W : BigFppfOver B S hS) (p : W ⟶ Z)
        (q : yoneda.obj W ⟶ F),
        IsPullback q (yoneda.map p) f g ∧
          IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
          _root_.AlgebraicGeometry.IsIntegralHom
            ((BigFppfOver.toScheme B S hS).map p)

/-- A representable morphism is finite if its base changes along schemes are finite. -/
theorem isFinite_of_presheaf_isFinite {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hf : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsFinite B S hS f := by
  intro U hU ξ
  obtain ⟨V, p, i, hpb⟩ := hf.rep ξ
  have hp : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p) :=
    hf.property ξ i p hpb
  have := hU
  exact ⟨V, p, i, isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map p), hp, hpb⟩

/-! ### Composition -/

section Comp

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be finite and let `T` be an affine scheme over `Z`. Then `T ×_Z
Y` is an affine scheme `V` finite over `T`, and `V ×_Y X` is an affine scheme `W` finite over `V`
that is also `T ×_Z X`. -/
theorem exists_affine_pullback_comp_of_isFinite (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsFinite B S hS f) (hg : IsFinite B S hS g)
    (T : BigFppfOver B S hS) (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (ξ : yoneda.obj T ⟶ Z) :
    ∃ (V : BigFppfOver B S hS) (p : V ⟶ T) (j : yoneda.obj V ⟶ Y),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
        _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p) ∧
        IsPullback j (yoneda.map p) g ξ ∧
        ∃ (W : BigFppfOver B S hS) (q : W ⟶ V) (i : yoneda.obj W ⟶ X),
          IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
            _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map q) ∧
            IsPullback i (yoneda.map q) f j ∧
            IsPullback i (yoneda.map (q ≫ p)) (f ≫ g) ξ := by
  obtain ⟨V, p, j, hVaff, hp, hVpb⟩ := hg T hT ξ
  obtain ⟨W, q, i, hWaff, hq, hWpb⟩ := hf V hVaff j
  refine ⟨V, p, j, hVaff, hp, hVpb, W, q, i, hWaff, hq, hWpb, ?_⟩
  simpa [Category.assoc] using hWpb.paste_vert hVpb

/-- A composition of finite morphisms of algebraic spaces over `S` is finite. -/
@[stacks 03ZR "finite", ega "II 6.1.5" "(ii) finite"]
theorem isFinite_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsFinite B S hS f) (hg : IsFinite B S hS g) :
    IsFinite B S hS (f ≫ g) := by
  intro T hT ξ
  obtain ⟨V, p, j, _, hp, _, W, q, i, hWaff, hq, _, hpb⟩ :=
    exists_affine_pullback_comp_of_isFinite B S hS f g hf hg T hT ξ
  refine ⟨W, q ≫ p, i, hWaff, ?_, hpb⟩
  rw [Functor.map_comp]
  exact MorphismProperty.comp_mem _ _ _ hq hp

end Comp

end AlgebraicGeometry.Space

end
