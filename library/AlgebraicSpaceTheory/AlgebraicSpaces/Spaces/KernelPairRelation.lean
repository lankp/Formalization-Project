/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelPairRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

/-!
# The kernel pair of a surjective étale chart

Let `f : yoneda.obj U ⟶ F` be a morphism of presheaves on the big fppf site of a scheme `S`, and
let `s, t : R ⟶ U` represent its kernel pair.  Then `R` is an equivalence relation on `U` over `S`.
If `f` is a surjective étale chart of an algebraic space, then `F` is the coequalizer of `s` and
`t` in the category of sheaves of sets.

## Main results

* `AlgebraicGeometry.Space.isEquivalenceRelation_of_isPullback`: `R` is an equivalence relation.
* `AlgebraicGeometry.Space.isCoequalizer_of_surjectiveEtale`: `F` is the coequalizer.

## References

* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory

/-- A functor that preserves binary products and monomorphisms preserves jointly monic pairs. -/
theorem JointlyMono₂.map {C D : Type*} [Category* C] [Category* D] [HasBinaryProducts C] {R X Y : C}
    {p₁ : R ⟶ X} {p₂ : R ⟶ Y} (h : JointlyMono₂ p₁ p₂) (F : C ⥤ D)
    [PreservesLimitsOfShape (Discrete WalkingPair) F] [F.PreservesMonomorphisms] :
    JointlyMono₂ (F.map p₁) (F.map p₂) := by
  have : Mono (prod.lift p₁ p₂) := ⟨fun a b hab ↦ h.right_cancellation a b
    (by simpa using hab =≫ prod.fst) (by simpa using hab =≫ prod.snd)⟩
  refine ⟨fun Y a b h₁ h₂ ↦ (cancel_mono (F.map (prod.lift p₁ p₂))).1 ?_⟩
  refine BinaryFan.IsLimit.hom_ext (mapIsLimitOfPreservesOfIsLimit F _ _ (prodIsProd _ _)) ?_ ?_ <;>
  simpa only [BinaryFan.mk_fst, BinaryFan.mk_snd, Category.assoc, ← F.map_comp, prod.lift_fst,
    prod.lift_snd]

end CategoryTheory

namespace AlgebraicGeometry.Space

/-- Let `s, t : R ⟶ U` represent the kernel pair of `f`. Two morphisms `x, y : T ⟶ U` with the same
composite with `f` factor through `R`. -/
private theorem exists_lift {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : BigFppfOver B S hS} {f : yoneda.obj U ⟶ F}
    {s t : R ⟶ U} (hR : IsPullback (yoneda.map s) (yoneda.map t) f f) {T : BigFppfOver B S hS}
    (x y : T ⟶ U) (hxy : yoneda.map x ≫ f = yoneda.map y ≫ f) :
    ∃ r : T ⟶ R, r ≫ s = x ∧ r ≫ t = y := by
  obtain ⟨r, hr⟩ := yoneda.map_surjective (hR.lift _ _ hxy)
  exact ⟨r, yoneda.map_injective (by rw [Functor.map_comp, hr, hR.lift_fst]),
    yoneda.map_injective (by rw [Functor.map_comp, hr, hR.lift_snd])⟩

/-- Let `s, t : R ⟶ U` represent the kernel pair of a morphism `f` from a representable presheaf.
Then `s` and `t` form an equivalence relation in the category of `S`-schemes. -/
@[stacks 0262 "part (1)"]
theorem isEquivalenceRelation_of_isPullback (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : BigFppfOver B S hS}
    (f : yoneda.obj U ⟶ F) (s t : R ⟶ U)
    (hR : IsPullback (yoneda.map s) (yoneda.map t) f f) :
    IsEquivalenceRelation ((Over.post B.inclusion).map s)
      ((Over.post B.inclusion).map t) := by
  have hw {T : BigFppfOver B S hS} (g : T ⟶ R) :
      yoneda.map (g ≫ s) ≫ f = yoneda.map (g ≫ t) ≫ f := by
    simp only [Functor.map_comp, Category.assoc, hR.w]
  have hmono : JointlyMono₂ s t := ⟨fun T a b h₁ h₂ ↦ yoneda.map_injective
    (hR.hom_ext (by simp only [← Functor.map_comp, h₁]) (by simp only [← Functor.map_comp, h₂]))⟩
  obtain ⟨r, hr₁, hr₂⟩ := exists_lift hR (𝟙 U) (𝟙 U) rfl
  obtain ⟨i, hi₁, hi₂⟩ := exists_lift hR t s hR.w.symm
  obtain ⟨c, hc₁, hc₂⟩ := exists_lift hR (pullback.fst t s ≫ s) (pullback.snd t s ≫ t)
    ((hw _).trans (by rw [pullback.condition, hw]))
  let e : EquivalenceRelation s t :=
    { hmono with
      r := r, reflexivity₁ := hr₁, reflexivity₂ := hr₂
      s := i, symmetry₁ := hi₁, symmetry₂ := hi₂
      c := pullback.cone t s, isLimit := pullback.isLimit t s
      t := c, transitivity₁ := hc₁, transitivity₂ := hc₂ }
  have : HasFiniteLimits B.Schemes := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesFiniteLimits B.inclusion :=
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks B.inclusion
  have : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  let G : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : PreservesFiniteLimits G :=
    PreservesFiniteLimits.overPost (F := B.inclusion) (X := B.obj hS)
  have : JointlyMono₂ (G.map s) (G.map t) := hmono.map G
  exact EquivalenceRelation.isEquivalenceRelation
    { __ := e.toReflexiveRelation.map G
      __ := e.toSymmetricRelation.map G
      __ := e.toTransitiveRelation.map G }

add_to_stacks 0262 "part (2), étale projections" CategoryTheory.MorphismProperty.relative.property

/-- **[Stacks, Tag 0262], part (3).** Let `f : yoneda.obj U ⟶ F` be a surjective étale chart of an
algebraic space, and let `s, t : R ⟶ U` represent its kernel pair. Then `f` is the coequalizer of
`s` and `t` in the category of sheaves of sets on the big fppf site of `S`. -/
@[stacks 0262 "part (3)"]
theorem isCoequalizer_of_surjectiveEtale
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : BigFppfOver B S hS}
    (f : yoneda.obj U ⟶ F) (s t : R ⟶ U)
    (hR : IsPullback (yoneda.map s) (yoneda.map t) f f)
    (hF : IsAlgebraicSpace B S hS F)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f) :
    let J := BigFppfOver.topology B S hS
    ∃ (hRsh : Presheaf.IsSheaf J (yoneda.obj R))
      (hUsh : Presheaf.IsSheaf J (yoneda.obj U)),
      let RF : Sheaf J (Type u) := ⟨yoneda.obj R, hRsh⟩
      let UF : Sheaf J (Type u) := ⟨yoneda.obj U, hUsh⟩
      let FF : Sheaf J (Type u) := ⟨F, hF.isSheaf⟩
      let sf : RF ⟶ UF := ⟨yoneda.map s⟩
      let tf : RF ⟶ UF := ⟨yoneda.map t⟩
      let ff : UF ⟶ FF := ⟨f⟩
      let w : sf ≫ ff = tf ≫ ff := by
        apply Sheaf.hom_ext
        exact hR.w
      Nonempty (IsColimit (Cofork.ofπ ff w)) := by
  refine ⟨(isAlgebraicSpace_yoneda B S hS R).isSheaf, (isAlgebraicSpace_yoneda B S hS U).isSheaf,
    Sheaf.nonempty_isColimitCoforkOfKernelPair _ _ _ _ (fun T x y hxy ↦ ?_)
      (isLocallySurjective_of_surjective_etale B S hS f hsurj hetale)⟩
  exact exists_lift hR x y (yonedaEquiv.injective
    (by simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using hxy))

end AlgebraicGeometry.Space
