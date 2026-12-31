/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleAffinePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtalePushforwardRestriction

/-!
# The direct image along an affine morphism on small étale sites

Let `a : X ⟶ Y` be an affine morphism of schemes of a big étale site and `ε_a` the morphism of
ringed sites from the small étale site of `X` to that of `Y`. The direct image along `ε_a` of a
quasi-coherent module is quasi-coherent.

## Main results

* `DCAG.PresheafOfModules.bijective_restrictionBaseChange_pushforward`: the pushforward of a
  cartesian presheaf of modules is cartesian over a pushout square of rings.
* `AlgebraicGeometry.SmallEtale.isCartesianOnAffines_pushforward`: the direct image along `ε_a` of a
  quasi-coherent module is cartesian on affine objects.
* `AlgebraicGeometry.SmallEtale.isIso_counit_pushforward`: the direct image is the associated module
  of its restriction to the small Zariski site of `Y`.
* `AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_pushforward`: the direct image is
  quasi-coherent.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe v₁ v₂ u₁ u₂ r m

namespace DCAG.PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}
  {RD : Cᵒᵖ ⥤ CommRingCat.{r}} {RC : Dᵒᵖ ⥤ CommRingCat.{r}}

/-- A comparison of presheaves of commutative rings along `F`, as a morphism of presheaves of
rings. -/
abbrev ringMap (ψ : RD ⟶ F.op ⋙ RC) :
    (RD ⋙ forget₂ CommRingCat RingCat.{r}) ⟶
      F.op ⋙ (RC ⋙ forget₂ CommRingCat RingCat.{r}) :=
  Functor.whiskerRight ψ (forget₂ CommRingCat RingCat.{r})

/-- Let `B'` be the pushout of `A'` and `B` over `A`, and `g : M ⟶ N` the base change of a
`B`-module `M` along `B ⟶ B'`. The map `A' ⊗[A] M ⟶ N` with `s ⊗ x ↦ s • g x` is bijective. -/
private theorem bijective_of_isPushout {A A' B B' M N : Type*} [CommRing A] [CommRing A']
    [CommRing B] [CommRing B'] [Algebra A A'] [Algebra A B] [Algebra A' B'] [Algebra B B']
    [Algebra A B'] [IsScalarTower A B B'] [IsScalarTower A A' B'] [Algebra.IsPushout A A' B B']
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [AddCommGroup N] [Module B N]
    [Module B' N] [IsScalarTower B B' N] {g : M →ₗ[B] N} (hg : IsBaseChange B' g)
    (φ : A' ⊗[A] M →+ N) (hφ : ∀ s x, φ (s ⊗ₜ x) = algebraMap A' B' s • g x) :
    Function.Bijective φ := by
  let e := Algebra.IsPushout.cancelBaseChange A A' B B' M
  have h : ⇑φ = ⇑hg.equiv ∘ ⇑e.symm := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul s x =>
      rw [hφ, Function.comp_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul, hg.equiv_tmul]
    | add x y hx hy =>
      rw [map_add, hx, hy, Function.comp_apply, Function.comp_apply, Function.comp_apply,
        map_add, map_add]
  rw [h]
  exact hg.equiv.bijective.comp e.symm.bijective

/-- Let `X ⟶ Y` be a morphism such that the square of rings with sides `R_D X ⟶ R_D Y` and
`R_C (F X) ⟶ R_C (F Y)` is a pushout. If a presheaf of modules is cartesian over `F X ⟶ F Y`, then
its pushforward is cartesian over `X ⟶ Y`. -/
theorem bijective_restrictionBaseChange_pushforward
    (ψ : RD ⟶ F.op ⋙ RC)
    (M : PresheafOfModules.{max m r} (RC ⋙ forget₂ CommRingCat RingCat.{r}))
    {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (hpo : IsPushout (ψ.app X) (RD.map f) (RC.map (F.op.map f)) (ψ.app Y))
    (hM : Function.Bijective (restrictionBaseChange (R := RC) M (F.op.map f))) :
    Function.Bijective (restrictionBaseChange (R := RD)
      ((PresheafOfModules.pushforward (ringMap ψ)).obj M) f) := by
  let : Algebra (RD.obj X) (RD.obj Y) := (RD.map f).hom.toAlgebra
  let : Algebra (RD.obj X) (RC.obj (F.op.obj X)) := (ψ.app X).hom.toAlgebra
  let : Algebra (RC.obj (F.op.obj X)) (RC.obj (F.op.obj Y)) := (RC.map (F.op.map f)).hom.toAlgebra
  let : Algebra (RD.obj Y) (RC.obj (F.op.obj Y)) := (ψ.app Y).hom.toAlgebra
  let : Algebra (RD.obj X) (RC.obj (F.op.obj Y)) := (ψ.app X ≫ RC.map (F.op.map f)).hom.toAlgebra
  have : IsScalarTower (RD.obj X) (RC.obj (F.op.obj X)) (RC.obj (F.op.obj Y)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (RD.obj X) (RD.obj Y) (RC.obj (F.op.obj Y)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      congrArg (fun g : RD.obj X ⟶ RC.obj (F.op.obj Y) ↦ g.hom x) (ψ.naturality f).symm
  have : Algebra.IsPushout (RD.obj X) (RD.obj Y) (RC.obj (F.op.obj X)) (RC.obj (F.op.obj Y)) :=
    (CommRingCat.isPushout_iff_isPushout.1 hpo).symm
  let : Module (RD.obj X) (M.obj (F.op.obj X)) := inferInstanceAs
    (Module (RD.obj X) (((PresheafOfModules.pushforward (ringMap ψ)).obj M).obj X))
  let : Module (RC.obj (F.op.obj X)) (M.obj (F.op.obj Y)) := inferInstanceAs
    (Module (RC.obj (F.op.obj X))
      ((ModuleCat.restrictScalars (RC.map (F.op.map f)).hom).obj (M.obj (F.op.obj Y))))
  have : IsScalarTower (RD.obj X) (RC.obj (F.op.obj X)) (M.obj (F.op.obj X)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower (RC.obj (F.op.obj X)) (RC.obj (F.op.obj Y)) (M.obj (F.op.obj Y)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let g : M.obj (F.op.obj X) →ₗ[RC.obj (F.op.obj X)] M.obj (F.op.obj Y) :=
    (M.map (F.op.map f)).hom
  have hbc : IsBaseChange (RC.obj (F.op.obj Y)) g :=
    .of_equiv (LinearEquiv.ofBijective (restrictionBaseChange (R := RC) M (F.op.map f)).hom hM)
      (restrictionBaseChange_one_tmul M (F.op.map f))
  let φ : RD.obj Y ⊗[RD.obj X] M.obj (F.op.obj X) →+ M.obj (F.op.obj Y) := (restrictionBaseChange
    (R := RD) ((PresheafOfModules.pushforward (ringMap ψ)).obj M) f).hom.toAddMonoidHom
  exact bijective_of_isPushout hbc φ (restrictionBaseChange_tmul (R := RD)
    ((PresheafOfModules.pushforward (ringMap ψ)).obj M) f)

end DCAG.PresheafOfModules

namespace AlgebraicGeometry.SmallEtale

open DCAG.PresheafOfModules

universe u

section BaseChange

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (a : X ⟶ Y)

/-- The base change along an affine morphism `a` of an affine object of the small étale site of
`Y` is affine. -/
theorem isAffine_toScheme_smallEtaleBaseChange [IsAffineHom (schemeHom B a)]
    (T : SmallEtale B Y.obj Y.property)
    (hT : AlgebraicGeometry.IsAffine ((toScheme B Y.obj Y.property).obj T)) :
    AlgebraicGeometry.IsAffine
      ((toScheme B X.obj X.property).obj ((smallEtaleBaseChange B a).obj T)) := by
  have : AlgebraicGeometry.IsAffine (B.inclusion.obj T.obj.left) := hT
  exact AlgebraicGeometry.IsAffine.of_isPullback
    ((IsPullback.of_hasPullback T.obj.hom a).map B.inclusion)

/-- For a morphism `T ⟶ T'` of the small étale site of `Y`, the square of the base changes
`X ×_Y T ⟶ X ×_Y T'` over `T ⟶ T'` is cartesian. -/
theorem isPullback_toScheme_smallEtaleBaseChange
    {T T' : SmallEtale B Y.obj Y.property} (f : T ⟶ T') :
    IsPullback
      ((toScheme B X.obj X.property).map ((smallEtaleBaseChange B a).map f))
      (show (toScheme B X.obj X.property).obj ((smallEtaleBaseChange B a).obj T) ⟶
          (toScheme B Y.obj Y.property).obj T from
        B.inclusion.map (pullback.fst T.obj.hom a))
      (show (toScheme B X.obj X.property).obj ((smallEtaleBaseChange B a).obj T') ⟶
          (toScheme B Y.obj Y.property).obj T' from
        B.inclusion.map (pullback.fst T'.obj.hom a))
      ((toScheme B Y.obj Y.property).map f) :=
  (CategoryTheory.baseChange_square (C := B.Scheme)
    ((inclusion B Y.obj Y.property).map f).left T'.obj.hom T.obj.hom a
    (Over.w ((inclusion B Y.obj Y.property).map f))).map B.inclusion

/-- Let `a` be affine and `T ⟶ T'` a morphism of affine objects of the small étale site of `Y`. The
base change to `T` of the sections over `T'` of the direct image of a quasi-coherent module is its
module of sections over `T`. -/
theorem bijective_restrictionBaseChange_pushforward [IsAffineHom (schemeHom B a)]
    (𝓜 : SheafOfModules.{u} (structureSheaf B X.obj X.property))
    (h𝓜 : 𝓜.IsQuasicoherentOnSite)
    {T T' : SmallEtale B Y.obj Y.property} (f : T ⟶ T')
    (hT : AlgebraicGeometry.IsAffine ((toScheme B Y.obj Y.property).obj T))
    (hT' : AlgebraicGeometry.IsAffine ((toScheme B Y.obj Y.property).obj T')) :
    Function.Bijective (restrictionBaseChange (R := commStructurePresheaf B Y.obj Y.property)
      ((SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a)).obj 𝓜).val f.op) := by
  have hεT := isAffine_toScheme_smallEtaleBaseChange B a T hT
  have hεT' := isAffine_toScheme_smallEtaleBaseChange B a T' hT'
  refine DCAG.PresheafOfModules.bijective_restrictionBaseChange_pushforward
    (structureSharp B a).hom 𝓜.val f.op ?_
    (bijective_restrictionBaseChange_of_isQuasicoherentOnSite B X.obj X.property 𝓜 h𝓜
      hεT hεT' ((smallEtaleBaseChange B a).map f))
  have : AlgebraicGeometry.IsAffine
      (unop ((toScheme B Y.obj Y.property).op.obj (op T))) := hT
  have : AlgebraicGeometry.IsAffine
      (unop ((toScheme B Y.obj Y.property).op.obj (op T'))) := hT'
  have : AlgebraicGeometry.IsAffine
      (((𝟭 (Over Y)).obj ((inclusion B Y.obj Y.property).obj T)).left.obj) := hT
  have : AlgebraicGeometry.IsAffine
      (((𝟭 (Over Y)).obj ((inclusion B Y.obj Y.property).obj T')).left.obj) := hT'
  have : AlgebraicGeometry.IsAffine
      (((Over.map a).obj ((Over.pullback a).obj
        ((inclusion B Y.obj Y.property).obj T'))).left.obj) := hεT'
  exact AlgebraicGeometry.isPushout_appTop_of_isPullback
    (isPullback_toScheme_smallEtaleBaseChange B a f)

/-- The direct image along `ε_a` of a quasi-coherent module is cartesian on affine objects if `a`
is affine. -/
theorem isCartesianOnAffines_pushforward [IsAffineHom (schemeHom B a)]
    (𝓜 : SheafOfModules.{u} (structureSheaf B X.obj X.property))
    (h𝓜 : 𝓜.IsQuasicoherentOnSite) :
    IsCartesianOnAffines B Y.obj Y.property
      ((SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a)).obj 𝓜) :=
  fun f hT hT' ↦ bijective_restrictionBaseChange_pushforward B a 𝓜 h𝓜 f hT hT'

/-- The counit of the adjunction of the associated module is an isomorphism at the direct image
along `ε_a` of a quasi-coherent module if `a` is affine. -/
theorem isIso_counit_pushforward [IsAffineHom (schemeHom B a)]
    (𝓜 : SheafOfModules.{u} (structureSheaf B X.obj X.property))
    (h𝓜 : 𝓜.IsQuasicoherentOnSite) :
    IsIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app
      ((SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a)).obj 𝓜)) :=
  isIso_counit_of_isCartesianOnAffines B Y.obj Y.property _
    (isCartesianOnAffines_pushforward B a 𝓜 h𝓜)
    (isQuasicoherent_restrictModule_pushforward B a 𝓜 h𝓜)

/-- The direct image along `ε_a` of a quasi-coherent module is quasi-coherent if `a` is affine. -/
theorem isQuasicoherentOnSite_pushforward [IsAffineHom (schemeHom B a)]
    (𝓜 : SheafOfModules.{u} (structureSheaf B X.obj X.property))
    (h𝓜 : 𝓜.IsQuasicoherentOnSite) :
    ((SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a)).obj
      𝓜).IsQuasicoherentOnSite := by
  have := isIso_counit_pushforward B a 𝓜 h𝓜
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    (asIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app
      ((SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a)).obj 𝓜)))
    (isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B Y.obj Y.property _
      (isQuasicoherent_restrictModule_pushforward B a 𝓜 h𝓜))

end BaseChange

end AlgebraicGeometry.SmallEtale

end
