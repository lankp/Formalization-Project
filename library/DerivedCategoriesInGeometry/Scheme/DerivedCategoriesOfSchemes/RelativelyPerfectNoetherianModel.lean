/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectNoetherianModel.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectColimit
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Diagonal
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.EventuallyProperOverLimit
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion

/-!
# A Noetherian model of a relatively perfect object over an affine base

Let `S` be affine and `f : X ⟶ S` flat, proper and of finite presentation, and let `E` be an
`S`-perfect object of `D(𝒪_X)`. Then `f` and `E` are the base change of a flat proper morphism of
finite presentation `X' ⟶ S'` over a Noetherian scheme `S'` and of an `S'`-perfect object on `X'`.

## Main results

* `AlgebraicGeometry.exists_descentSituation_flat_proper_model`: a flat proper morphism of finite
  presentation over an affine base `S` is the base change of a flat proper morphism of finite
  presentation over the base stage of a directed system of Noetherian schemes with affine
  transition morphisms and limit `S`.
* `AlgebraicGeometry.exists_relativeDescentSituation_flat_proper_model`: the same, as a relative
  descent situation.
* `AlgebraicGeometry.exists_isPerfectRelativeTo_noetherianModel`: a flat proper morphism of finite
  presentation over an affine base and an `S`-perfect object on its source are the base change of
  such a morphism over a Noetherian scheme and of a relatively perfect object on it.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite StrictlyPerfect

universe u

namespace AlgebraicGeometry

/-- Let `S = lim S_j` be a limit of Noetherian schemes with affine transition morphisms, and `X_j`
of finite presentation over `S_j` with flat base change to `S`. Then the base change of `X_j` to
some `S_i`, `i ≥ j`, is flat. -/
theorem exists_flat_overPullback_of_limitNoetherianSituation {J : Type u} [Preorder J] [Nonempty J]
    [IsDirected J (· ≤ ·)] (D : LimitNoetherianSituation.{u, u} J) {j : Jᵒᵖ}
    (Y : Over (D.system.obj j)) (hY : FinitePresentation Y.hom)
    (h : Flat ((Over.pullback (D.limitCone.π.app j)).obj Y).hom) :
    ∃ (i : Jᵒᵖ) (g : i ⟶ j), Flat ((Over.pullback (D.system.map g)).obj Y).hom := by
  have : IsNoetherian (D.system.obj j) := D.noetherian j.unop
  have : ∀ {i j : Jᵒᵖ} (g : i ⟶ j), IsAffineHom (D.system.map g) := D.transition_affine
  have : QuasiCompact Y.hom := hY.2.1
  have : QuasiSeparated Y.hom := hY.2.2
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  let f₀ : Y ⟶ Over.mk (𝟙 (D.system.obj j)) := Over.homMk Y.hom
  have : LocallyOfFinitePresentation f₀.left := hY.1
  have : CompactSpace (Over.mk (𝟙 (D.system.obj j))).left :=
    (inferInstance : CompactSpace (D.system.obj j))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (D.system.obj j))).left :=
    (inferInstance : QuasiSeparatedSpace (D.system.obj j))
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Flat ((Over.pullback (D.limitCone.π.app j)).map f₀).left :=
    (overPullback_map_terminal_iff (@Flat) _ Y).2 h
  obtain ⟨i, g, hg⟩ := exists_flat_baseChange_of_limitBaseChange D.system D.limitCone j Y
    (Over.mk (𝟙 _)) f₀ D.isLimit
  exact ⟨i, g, (overPullback_map_terminal_iff (@Flat) _ Y).1 hg⟩

/-- A flat proper morphism of finite presentation `f : X ⟶ S` over an affine base has a
Noetherian approximation: a directed system of Noetherian schemes with affine transition
morphisms with limit `S`, and at its base stage a flat proper morphism of finite presentation
whose base change to `S` is `f`. -/
@[ega "IV 12.0.2" "special case"]
theorem exists_descentSituation_flat_proper_model {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    [Flat f] [IsProper f] [LocallyOfFinitePresentation f] :
    ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (D : DescentSituation.{u, u} J)
      (X₀ : Over (D.system.obj (op D.base))),
      (∀ j : J, IsNoetherian (D.system.obj (op j))) ∧ Flat X₀.hom ∧ IsProper X₀.hom ∧
        FinitePresentation X₀.hom ∧
        ∃ e : D.limitCone.pt ≅ S,
          Nonempty ((Over.pullback (D.limitCone.π.app (op D.base))).obj X₀ ≅
            Over.mk (f ≫ e.inv)) := by
  obtain ⟨J, _, _, _, D₀, hS, -, -⟩ := exists_limitNoetherianSituation_of_isAffine S
  let e : D₀.limitCone.pt ≅ S := eqToIso hS
  have (j : Jᵒᵖ) : IsNoetherian (D₀.system.obj j) := D₀.noetherian j.unop
  have (j : Jᵒᵖ) : CompactSpace (D₀.system.obj j) := inferInstance
  have (j : Jᵒᵖ) : QuasiSeparatedSpace (D₀.system.obj j) := inferInstance
  have : ∀ {i j : Jᵒᵖ} (g : i ⟶ j), IsAffineHom (D₀.system.map g) := D₀.transition_affine
  let XS : Over D₀.limitCone.pt := Over.mk (f ≫ e.inv)
  have : IsProper XS.hom := by dsimp [XS]; infer_instance
  have hXfp : FinitePresentation (f ≫ e.inv) := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨j, Xj, hXjfp, hXjp, ⟨ej⟩⟩ :=
    exists_isProper_finitePresentation_overPullbackObj_of_isLimit D₀.system D₀.limitCone
      D₀.isLimit XS hXfp
  have hri : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hflat := prop_of_overIso (@Flat) ej (show Flat (f ≫ e.inv) from inferInstance)
  obtain ⟨i, g, hg⟩ := exists_flat_overPullback_of_limitNoetherianSituation D₀ Xj hXjfp hflat
  let D : DescentSituation.{u, u} J :=
    { system := D₀.system
      transition_affine := D₀.transition_affine
      quasiCompact := fun _ ↦ inferInstance
      quasiSeparated := fun _ ↦ inferInstance
      limitCone := D₀.limitCone
      isLimit := D₀.isLimit
      base := i.unop }
  refine ⟨J, inferInstance, inferInstance, D, (Over.pullback (D₀.system.map g)).obj Xj,
    fun k ↦ D₀.noetherian k, hg, ?_, finitePresentation_overPullbackObj _ _ hXjfp, e,
    ⟨overPullbackCompIso _ _ _ (D₀.limitCone.w g) Xj ≪≫ ej.symm⟩⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback Xj.hom (D₀.system.map g)) hXjp

/-- A flat proper morphism of finite presentation `f : X ⟶ S` over an affine base is, up to
isomorphisms of source and target, the limit of a `RelativeDescentSituation` with Noetherian stages
and `X₀ ⟶ S₀` proper: `S` is the limit of the `Sⱼ`, and `X` the base change of `X₀` to `S`
([Stacks, Tag 0DI6]). -/
theorem exists_relativeDescentSituation_flat_proper_model {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) [Flat f] [IsProper f] [LocallyOfFinitePresentation f] :
    ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·))
      (R : RelativeDescentSituation.{u, u} J),
      (∀ j : J, IsNoetherian (R.descent.system.obj (op j))) ∧ IsProper R.X₀.hom ∧
        ∃ (eX : R.limitScheme ≅ X) (eS : R.descent.limitCone.pt ≅ S),
          eX.hom ≫ f = R.structureMapLimit ≫ eS.hom := by
  obtain ⟨J, _, _, D, X₀, hN, hfl, hpr, hfp, eS, ⟨eX⟩⟩ :=
    exists_descentSituation_flat_proper_model f
  refine ⟨J, inferInstance, inferInstance, ⟨D, X₀, hfl, hfp⟩, hN, hpr, (Over.forget _).mapIso eX,
    eS, ?_⟩
  have h := Over.w eX.hom
  dsimp at h ⊢
  rw [← cancel_mono eS.inv, Category.assoc, Category.assoc, eS.hom_inv_id, Category.comp_id, h]

section Object

attribute [local instance 10000] HasDerivedCategory.standard

/-- A commutative square of schemes with invertible horizontal arrows is an isomorphism of arrows
of ringed spaces. -/
private def ringedArrowIsoMk {X Y S T : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ T} (eX : Y ≅ X)
    (eS : T ≅ S) (h : eX.hom ≫ f = g ≫ eS.hom) :
    Scheme.Hom.ringedArrow g ≅ Scheme.Hom.ringedArrow f :=
  Arrow.isoMk (Scheme.forgetToRingedSpace.mapIso eX) (Scheme.forgetToRingedSpace.mapIso eS) (by
    change Scheme.forgetToRingedSpace.map eX.hom ≫ Scheme.forgetToRingedSpace.map f =
      Scheme.forgetToRingedSpace.map g ≫ Scheme.forgetToRingedSpace.map eS.hom
    rw [← Functor.map_comp, ← Functor.map_comp, h])

/-- In a relative descent situation with limit isomorphic to `f : X ⟶ S`, the morphism `f` is the
base change of each stage. -/
private theorem isPullback_structureMapAt {J : Type u} [Preorder J] [IsDirected J (· ≤ ·)]
    (R : RelativeDescentSituation.{u, u} J) {X S : Scheme.{u}} {f : X ⟶ S} (eX : R.limitScheme ≅ X)
    (eS : R.descent.limitCone.pt ≅ S) (h : eX.hom ≫ f = R.structureMapLimit ≫ eS.hom)
    (i : R.LaterIndex) :
    IsPullback (eX.inv ≫ R.projection i) f (R.structureMapAt i)
      (eS.inv ≫ R.descent.limitCone.π.app (op i.1)) := by
  refine (IsPullback.of_hasPullback (R.structureMapAt i)
    (R.descent.limitCone.π.app (op i.1))).of_iso (R.limitIsoPullback i ≪≫ eX) (Iso.refl _) eS
    (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [R.limitIsoPullback_hom_projection i]
  · rw [Iso.trans_hom, Category.assoc, h, ← Category.assoc,
      R.limitIsoPullback_hom_structureMapLimit i]

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback) in
/-- Let `S` be affine, `f : X ⟶ S` flat, proper and of finite presentation, and `E` an
`S`-perfect object of `D(𝒪_X)`. Then there are a cartesian square
```
X --g'--> X'
|f        |f'
S --g---> S'
```
with `S'` Noetherian and `f'` flat, proper and of finite presentation, and an `S'`-perfect `E'`
on `X'` with `L(g')^*E' ≅ E`. -/
theorem exists_isPerfectRelativeTo_noetherianModel {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    [Flat f] [IsProper f] [LocallyOfFinitePresentation f]
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (hE : f.IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E) :
    ∃ (S' X' : Scheme.{u}) (_ : IsNoetherian S') (f' : X' ⟶ S') (_ : Flat f') (_ : IsProper f')
      (_ : LocallyOfFinitePresentation f') (g : S ⟶ S') (g' : X ⟶ X'),
      IsPullback g' f f' g ∧ ∃ E' : DerivedCategory (OXMod.{u, u} X'.toRingedSpace),
        f'.IsPerfectRelativeTo
          (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E' ∧
          Nonempty ((derivedPullback g'.toLRSHom.toShHom).obj E' ≅ E) := by
  obtain ⟨J, _, _, R, hN, hpr, eX, eS, hw⟩ := exists_relativeDescentSituation_flat_proper_model f
  let : Flat R.X₀.hom := R.flat
  let : LocallyOfFinitePresentation R.X₀.hom := R.finitePresentation.locallyOfFinitePresentation
  have : IsProper R.X₀.hom := hpr
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace R.limitScheme := (Scheme.homeoOfIso eX.symm).compactSpace
  have hElim := (Scheme.Hom.isPerfectRelativeTo_arrowIso_iff R.structureMapLimit f
    (ringedArrowIsoMk eX eS hw) E).2 hE
  obtain ⟨i, Ei, hEi, ⟨eE⟩⟩ := R.perfectEssentiallySurjectiveCanonical _ hElim
  have : IsNoetherian (R.descent.system.obj (op i.1)) := hN i.1
  have : Flat (R.structureMapAt i) := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback R.X₀.hom (R.baseMap i)) inferInstance
  have : IsProper (R.structureMapAt i) := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback R.X₀.hom (R.baseMap i)) inferInstance
  have : LocallyOfFinitePresentation (R.structureMapAt i) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback R.X₀.hom (R.baseMap i)) inferInstance
  refine ⟨_, _, inferInstance, R.structureMapAt i, inferInstance, inferInstance, inferInstance,
    eS.inv ≫ R.descent.limitCone.π.app (op i.1), eX.inv ≫ R.projection i,
    isPullback_structureMapAt R eX eS hw i, Ei, hEi, ⟨?_⟩⟩
  exact ((DCAG.DerivedPullback.schemeFactorIso eX.inv (R.projection i) _ rfl).app Ei).symm ≪≫
    (derivedPullback eX.inv.toLRSHom.toShHom).mapIso eE ≪≫
    (DCAG.DerivedPullback.schemeFactorIso eX.inv eX.hom (𝟙 _) eX.inv_hom_id).app E ≪≫
    (DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackIdIso _).app E

end Object

end AlgebraicGeometry
