/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.FlatBaseChangeBoundedBelow

/-!
# Flat base change for the upper shriek functor

Let `S` be Noetherian, let `f : X ⟶ Y` and `g : Y' ⟶ Y` be morphisms of `FTS S` with `g` flat, and
let `f' : X' ⟶ Y'` and `g' : X' ⟶ X` be the base changes.  Then `L(g')^* ∘ f^! ≅ (f')^! ∘ Lg^*` on
`D⁺_QCoh(𝒪_Y)`.

## Main definitions

* `DCAG.Duality.baseChangeCompactification`: the base change of a compactification of `f`.
* `DCAG.Duality.upperShriekBaseChangeMap`: the base change map `L(g')^* ∘ f^! ⟶ (f')^! ∘ Lg^*`.

## Main results

* `DCAG.Duality.isIso_upperShriekBaseChangeMap_app`: it is an isomorphism on `D⁺_QCoh(𝒪_Y)`,
  [Stacks, Tag 0E9U].

## References

* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0E9U](https://stacks.math.columbia.edu/tag/0E9U)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} {X' X Y' Y : FTS S} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
  {g : Y' ⟶ Y} (sq : IsPullback g'.left f'.left f.left g.left)
  (c : CompactificationOf (Over.mk f.left))

/-! ### The base change of a compactification -/

include sq in
/-- The maps `X' ⟶ X ⟶ Z ⟶ Y` and `X' ⟶ Y' ⟶ Y` are equal, for a compactification `Z` of `f`. -/
theorem baseChangeCompactification_condition :
    (g'.left ≫ c.immersion) ≫ c.toBase = f'.left ≫ g.left := by
  rw [Category.assoc, immersion_comp_toBase f c, sq.w]

/-- The morphism `X' ⟶ Z ×_Y Y'`, for a compactification `Z` of `f`. -/
abbrev baseChangeCompactificationImmersion : X'.left ⟶ pullback c.toBase g.left :=
  pullback.lift (g'.left ≫ c.immersion) f'.left (baseChangeCompactification_condition sq c)

/-- The square of `X' ⟶ Z ×_Y Y'` over `X ⟶ Z` is cartesian. -/
theorem isPullback_baseChangeCompactificationImmersion :
    IsPullback (baseChangeCompactificationImmersion sq c) g'.left (pullback.fst c.toBase g.left)
      c.immersion :=
  IsPullback.of_right
    (by rw [pullback.lift_snd, immersion_comp_toBase f c]; exact sq.flip)
    (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback c.toBase g.left).flip

/-- The morphism `X' ⟶ Z ×_Y Y'` is an open immersion. -/
instance isOpenImmersion_baseChangeCompactificationImmersion :
    IsOpenImmersion (baseChangeCompactificationImmersion sq c) :=
  MorphismProperty.of_isPullback (isPullback_baseChangeCompactificationImmersion sq c).flip
    inferInstance

/-- The base change `Z ×_Y Y'` of a compactification `Z` of `f`, as a compactification of `f'`. -/
def baseChangeCompactification : CompactificationOf (Over.mk f'.left) :=
  ⟨StructuredArrow.mk (Y := Over.mk (pullback.snd c.toBase g.left))
      (Over.homMk (baseChangeCompactificationImmersion sq c) (pullback.lift_snd _ _ _)),
    ⟨(inferInstance : IsOpenImmersion (baseChangeCompactificationImmersion sq c)),
      (inferInstance : IsProper (pullback.snd c.toBase g.left))⟩⟩

/-- The proper morphism of the base change compactification is the projection `Z ×_Y Y' ⟶ Y'`. -/
@[simp]
theorem baseChangeCompactification_toBase :
    (baseChangeCompactification sq c).toBase = pullback.snd c.toBase g.left :=
  rfl

/-- The open immersion of the base change compactification is `X' ⟶ Z ×_Y Y'`. -/
@[simp]
theorem baseChangeCompactification_immersion :
    (baseChangeCompactification sq c).immersion = baseChangeCompactificationImmersion sq c :=
  rfl

/-! ### The base change map -/

/-- Let `β : A ⟶ B` be a natural transformation, `F ≅ A ⋙ H` and `B ⋙ H ≅ G`.  If `β` is an
isomorphism at `K`, then so is the induced transformation `F ⟶ G`. -/
theorem _root_.CategoryTheory.isIso_app_comp_whiskerRight_comp {C D E : Type*} [Category C]
    [Category D] [Category E] {F G : C ⥤ E} {A B : C ⥤ D} {H : D ⥤ E} (e : F ≅ A ⋙ H)
    (β : A ⟶ B) (e' : B ⋙ H ≅ G) (K : C) [IsIso (β.app K)] :
    IsIso ((e.hom ≫ Functor.whiskerRight β H ≫ e'.hom).app K) := by
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

section Map

variable [CompactSpace S] [QuasiSeparatedSpace S] [Flat g.left]

/-- The projection `Z ×_Y Y' ⟶ Z`. -/
abbrev baseChangeCompactificationFst : (baseChangeCompactification sq c).space ⟶ c.space :=
  pullback.fst c.toBase g.left

omit [CompactSpace S] [QuasiSeparatedSpace S] [Flat g.left] in
/-- The square of `Z ×_Y Y' ⟶ Z` over `Y' ⟶ Y` is cartesian. -/
theorem isPullback_baseChangeCompactification :
    IsPullback (baseChangeCompactificationFst sq c) (baseChangeCompactification sq c).toBase
      c.toBase g.left :=
  IsPullback.of_hasPullback c.toBase g.left

/-- The base change map `L(g')^* ∘ a ⟶ a' ∘ Lg^*` ([Stacks, Tag 0AA6]) for the right adjoints of
the derived direct images along `Z ⟶ Y` and `Z ×_Y Y' ⟶ Y'`. -/
def compactificationBaseChangeMap :
    twistedInverseImage c.toBase (isQuasicoherent_homology_derivedPushforward_of_qcqs c.toBase) ⋙
        quasiCoherentDerivedPullback' (baseChangeCompactificationFst sq c) ⟶
      quasiCoherentDerivedPullback' g.left ⋙
        twistedInverseImage (baseChangeCompactification sq c).toBase
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _) :=
  haveI := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent
    (isPullback_baseChangeCompactification sq c) (torIndependent_of_flat_right c.toBase g.left)
  twistedInverseImageBaseChangeMap _ _ _ _ _ _ _ _ (isPullback_baseChangeCompactification sq c)

omit [CompactSpace S] [QuasiSeparatedSpace S] [Flat g.left] in
/-- The composites `X' ⟶ Z ×_Y Y' ⟶ Z` and `X' ⟶ X ⟶ Z` are equal. -/
theorem baseChangeCompactificationImmersion_comp_fst :
    baseChangeCompactificationImmersion sq c ≫ baseChangeCompactificationFst sq c =
      g'.left ≫ c.immersion :=
  pullback.lift_fst _ _ _

/-- `L(g')^* ∘ f^!` as the restriction to `X'` of the derived pullback to `Z ×_Y Y'` of the twisted
inverse image to `Z`. -/
def upperShriekBaseChangePullbackIso :
    schemeShriek f c ⋙ quasiCoherentDerivedPullback' g'.left ≅
      (twistedInverseImage c.toBase (isQuasicoherent_homology_derivedPushforward_of_qcqs c.toBase) ⋙
        quasiCoherentDerivedPullback' (baseChangeCompactificationFst sq c)) ⋙
        quasiCoherentDerivedPullback' (baseChangeCompactificationImmersion sq c) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (quasiCoherentDerivedPullbackCompIso g'.left c.immersion ≪≫
      quasiCoherentDerivedPullbackCongr
        (baseChangeCompactificationImmersion_comp_fst sq c).symm ≪≫
      (quasiCoherentDerivedPullbackCompIso (baseChangeCompactificationImmersion sq c)
        (baseChangeCompactificationFst sq c)).symm) ≪≫
    (Functor.associator _ _ _).symm

/-- The base change map `L(g')^* ∘ f^! ⟶ (f')^! ∘ Lg^*` ([Stacks, Tag 0E9U]), for a
compactification of `f` and its base change. -/
def upperShriekBaseChangeMap :
    schemeShriek f c ⋙ quasiCoherentDerivedPullback' g'.left ⟶
      quasiCoherentDerivedPullback' g.left ⋙ schemeShriek f' (baseChangeCompactification sq c) :=
  (upperShriekBaseChangePullbackIso sq c).hom ≫
    Functor.whiskerRight (compactificationBaseChangeMap sq c)
      (quasiCoherentDerivedPullback' (baseChangeCompactificationImmersion sq c)) ≫
    (Functor.associator _ _ _).hom

/-- **Stacks Project, Tag 0E9U.**  Let `S` be Noetherian and let `X' ⟶ X` over `Y' ⟶ Y` be a
cartesian square of `FTS S` with `Y' ⟶ Y` flat.  For every compactification of `f : X ⟶ Y`, the base
change map `L(g')^* ∘ f^! ⟶ (f')^! ∘ Lg^*` is an isomorphism on `D⁺_QCoh(𝒪_Y)`. -/
@[stacks 0E9U]
theorem isIso_upperShriekBaseChangeMap_app [IsNoetherian S]
    (K : quasiCoherentDerivedCategory Y.left) (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    IsIso ((upperShriekBaseChangeMap sq c).app K) := by
  have : IsIso ((compactificationBaseChangeMap sq c).app K) :=
    isIso_twistedInverseImageBaseChangeMap_app_of_isProper_of_flat_right
      (isPullback_baseChangeCompactification sq c) K hK
  exact isIso_app_comp_whiskerRight_comp (upperShriekBaseChangePullbackIso sq c)
    (compactificationBaseChangeMap sq c) (Functor.associator _ _ _) K

end Map

end DCAG.Duality

end
