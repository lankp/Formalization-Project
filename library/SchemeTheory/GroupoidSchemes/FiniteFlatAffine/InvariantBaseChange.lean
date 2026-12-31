/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/InvariantBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.BaseChangeComparison
public import SchemeTheory.GroupoidSchemes.InvariantSpectrum
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange

/-!
# Base change of an affine groupoid scheme along an extension of its invariant ring

Let `G` be a groupoid scheme with affine object and arrow schemes and with finite locally free
source and target. Its object and arrow schemes are then schemes over the spectrum of the ring
`C` of invariant functions, and the whole groupoid is a groupoid scheme over `Spec C`. Base
changing it along `Spec C' ⟶ Spec C` for an extension `C ⟶ C'` therefore produces a groupoid
scheme over `Spec C'` whose object and arrow rings are `A ⊗[C] C'` and `B ⊗[C] C'`, and whose
source and target maps are the scalar extensions of those of `G`.

## Main results

* `AlgebraicGeometry.GroupoidScheme.source_comp_objectsToInvariantSpectrum`: the structure
  morphism to the invariant spectrum coequalizes the source and the target map.
* `AlgebraicGeometry.GroupoidScheme.exists_affineInvariantBaseChange`: the base change exists.

## References

* [Stacks Project, Tag 03BK](https://stacks.math.columbia.edu/tag/03BK)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids DCAG.Morphisms
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-! ### Compatibility of the structure maps with the invariant spectrum -/

/-- The morphism to the spectrum of the invariant ring coequalizes the source and the target
map. -/
theorem source_comp_objectsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.source.left ≫ objectsToInvariantSpectrum G =
      G.target.left ≫ objectsToInvariantSpectrum G := by
  apply AlgebraicGeometry.ext_of_isAffine
  apply CommRingCat.hom_ext
  ext c
  simp only [Scheme.Hom.comp_appTop, objectsToInvariantSpectrum, Scheme.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality]
  change (sourceMap G) ((Scheme.ΓSpecIso (.of (invariantRing G))).hom c).val =
    (targetMap G) ((Scheme.ΓSpecIso (.of (invariantRing G))).hom c).val
  exact ((Scheme.ΓSpecIso (.of (invariantRing G))).hom c).property

private theorem identity_comp_arrowsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.identity.left ≫ arrowsToInvariantSpectrum G = objectsToInvariantSpectrum G := by
  change (G.identity ≫ G.source).left ≫ objectsToInvariantSpectrum G = _
  rw [G.source_identity]
  simp

private theorem inverse_comp_arrowsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.inverse.left ≫ arrowsToInvariantSpectrum G = arrowsToInvariantSpectrum G := by
  change (G.inverse ≫ G.source).left ≫ objectsToInvariantSpectrum G = _
  rw [G.source_inverse]
  exact (source_comp_objectsToInvariantSpectrum G).symm

private theorem comp_comp_arrowsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.comp.left ≫ arrowsToInvariantSpectrum G =
      (pullback.snd G.source G.target).left ≫ arrowsToInvariantSpectrum G := by
  change (G.comp ≫ G.source).left ≫ objectsToInvariantSpectrum G = _
  rw [G.source_comp, Over.comp_left, Category.assoc, arrowsToInvariantSpectrum]

/-! ### The groupoid structure over the invariant spectrum -/

section InvariantBase

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/-- The source map, read in schemes over the spectrum of the invariant ring. -/
private def invariantBaseSource :
    Over.mk (arrowsToInvariantSpectrum G) ⟶ Over.mk (objectsToInvariantSpectrum G) :=
  Over.homMk G.source.left rfl

/-- The target map, read in schemes over the spectrum of the invariant ring. -/
private def invariantBaseTarget :
    Over.mk (arrowsToInvariantSpectrum G) ⟶ Over.mk (objectsToInvariantSpectrum G) :=
  Over.homMk G.target.left (source_comp_objectsToInvariantSpectrum G).symm

private theorem invariantBaseComposables_condition :
    (pullback.fst (invariantBaseSource G) (invariantBaseTarget G)).left ≫ G.source.left =
      (pullback.snd (invariantBaseSource G) (invariantBaseTarget G)).left ≫ G.target.left := by
  change (pullback.fst (invariantBaseSource G) (invariantBaseTarget G) ≫
      invariantBaseSource G).left =
    (pullback.snd (invariantBaseSource G) (invariantBaseTarget G) ≫
      invariantBaseTarget G).left
  exact congrArg Over.Hom.left (pullback.condition :
    pullback.fst (invariantBaseSource G) (invariantBaseTarget G) ≫ invariantBaseSource G =
      pullback.snd (invariantBaseSource G) (invariantBaseTarget G) ≫ invariantBaseTarget G)

/-- The comparison from the composable arrows over the invariant spectrum to the composable
arrows over `S`. -/
private def invariantBaseComposables :
    (pullback (invariantBaseSource G) (invariantBaseTarget G)).left ⟶
      (pullback G.source G.target).left :=
  (overFibreProduct_isPullback G.source G.target).lift
    (pullback.fst (invariantBaseSource G) (invariantBaseTarget G)).left
    (pullback.snd (invariantBaseSource G) (invariantBaseTarget G)).left
    (invariantBaseComposables_condition G)

@[reassoc]
private theorem invariantBaseComposables_fst :
    invariantBaseComposables G ≫ (pullback.fst G.source G.target).left =
      (pullback.fst (invariantBaseSource G) (invariantBaseTarget G)).left :=
  (overFibreProduct_isPullback G.source G.target).lift_fst _ _
    (invariantBaseComposables_condition G)

@[reassoc]
private theorem invariantBaseComposables_snd :
    invariantBaseComposables G ≫ (pullback.snd G.source G.target).left =
      (pullback.snd (invariantBaseSource G) (invariantBaseTarget G)).left :=
  (overFibreProduct_isPullback G.source G.target).lift_snd _ _
    (invariantBaseComposables_condition G)

/-- Composition, read on underlying schemes. -/
private def invariantBaseCompMap :
    (pullback (invariantBaseSource G) (invariantBaseTarget G)).left ⟶ G.arrows.left :=
  invariantBaseComposables G ≫ G.comp.left

private theorem invariantBaseCompMap_over :
    invariantBaseCompMap G ≫ arrowsToInvariantSpectrum G =
      (pullback (invariantBaseSource G) (invariantBaseTarget G)).hom := by
  calc
    invariantBaseCompMap G ≫ arrowsToInvariantSpectrum G =
        invariantBaseComposables G ≫ G.comp.left ≫ arrowsToInvariantSpectrum G := by
      rw [invariantBaseCompMap, Category.assoc]
    _ = invariantBaseComposables G ≫
          (pullback.snd G.source G.target).left ≫ arrowsToInvariantSpectrum G := by
      rw [comp_comp_arrowsToInvariantSpectrum]
    _ = (pullback.snd (invariantBaseSource G) (invariantBaseTarget G)).left ≫
          arrowsToInvariantSpectrum G := by
      rw [← Category.assoc, invariantBaseComposables_snd G]
    _ = (pullback (invariantBaseSource G) (invariantBaseTarget G)).hom :=
      Over.w (pullback.snd (invariantBaseSource G) (invariantBaseTarget G))

/-- A test object over the invariant spectrum, re-read as a test object over `S`. -/
private abbrev invariantBaseTestObject {G : GroupoidScheme S}
    {T : Over (Spec (.of (invariantRing G)))}
    (f : T ⟶ Over.mk (arrowsToInvariantSpectrum G)) : Over S :=
  Over.mk (f.left ≫ G.arrows.hom)

/-- A generalized arrow over the invariant spectrum, re-read as a generalized arrow over `S`. -/
private def invariantBaseTestArrow {G : GroupoidScheme S}
    {T : Over (Spec (.of (invariantRing G)))}
    (f : T ⟶ Over.mk (arrowsToInvariantSpectrum G)) : invariantBaseTestObject f ⟶ G.arrows :=
  Over.homMk f.left rfl

variable {G}

private theorem invariantBaseCompatibleArrow_over {T : Over (Spec (.of (invariantRing G)))}
    (f g : T ⟶ Over.mk (arrowsToInvariantSpectrum G))
    (w : f ≫ invariantBaseSource G = g ≫ invariantBaseTarget G) :
    g.left ≫ G.arrows.hom = f.left ≫ G.arrows.hom := by
  have hw : f.left ≫ G.source.left = g.left ≫ G.target.left := by
    change (f ≫ invariantBaseSource G).left = (g ≫ invariantBaseTarget G).left
    exact congrArg Over.Hom.left w
  simpa using (hw =≫ G.objects.hom).symm

/-- The second of two composable generalized arrows over the invariant spectrum, re-read as a
generalized arrow over `S` with the same test object as the first. -/
private def invariantBaseCompatibleArrow {T : Over (Spec (.of (invariantRing G)))}
    (f g : T ⟶ Over.mk (arrowsToInvariantSpectrum G))
    (w : f ≫ invariantBaseSource G = g ≫ invariantBaseTarget G) :
    invariantBaseTestObject f ⟶ G.arrows :=
  Over.homMk g.left (invariantBaseCompatibleArrow_over f g w)

private theorem invariantBaseTestArrows_composable {T : Over (Spec (.of (invariantRing G)))}
    (f g : T ⟶ Over.mk (arrowsToInvariantSpectrum G))
    (w : f ≫ invariantBaseSource G = g ≫ invariantBaseTarget G) :
    f.left ≫ G.source.left = g.left ≫ G.target.left :=
  congrArg Over.Hom.left w

private theorem invariantBaseCompatibleArrow_source_target
    {T : Over (Spec (.of (invariantRing G)))}
    (f g : T ⟶ Over.mk (arrowsToInvariantSpectrum G))
    (w : f ≫ invariantBaseSource G = g ≫ invariantBaseTarget G) :
    invariantBaseTestArrow f ≫ G.source = invariantBaseCompatibleArrow f g w ≫ G.target :=
  Over.OverMorphism.ext (invariantBaseTestArrows_composable f g w)

private theorem invariantBaseLift_comp_composables {T : Over (Spec (.of (invariantRing G)))}
    (f g : T ⟶ Over.mk (arrowsToInvariantSpectrum G))
    (w : f ≫ invariantBaseSource G = g ≫ invariantBaseTarget G) :
    (pullback.lift f g w).left ≫ invariantBaseComposables G =
      (overFibreProduct_isPullback G.source G.target).lift f.left g.left
        (invariantBaseTestArrows_composable f g w) := by
  refine (overFibreProduct_isPullback G.source G.target).hom_ext ?_ ?_
  · calc
      (pullback.lift f g w).left ≫ invariantBaseComposables G ≫
            (pullback.fst G.source G.target).left =
          (pullback.lift f g w).left ≫
            (pullback.fst (invariantBaseSource G) (invariantBaseTarget G)).left := by
        rw [invariantBaseComposables_fst G]
      _ = f.left := by
        simpa only [Over.comp_left] using congrArg Over.Hom.left (pullback.lift_fst f g w)
      _ = _ := ((overFibreProduct_isPullback G.source G.target).lift_fst _ _ _).symm
  · calc
      (pullback.lift f g w).left ≫ invariantBaseComposables G ≫
            (pullback.snd G.source G.target).left =
          (pullback.lift f g w).left ≫
            (pullback.snd (invariantBaseSource G) (invariantBaseTarget G)).left := by
        rw [invariantBaseComposables_snd G]
      _ = g.left := by
        simpa only [Over.comp_left] using congrArg Over.Hom.left (pullback.lift_snd f g w)
      _ = _ := ((overFibreProduct_isPullback G.source G.target).lift_snd _ _ _).symm

/-- Composition over the invariant spectrum is computed by composition over `S`. -/
private theorem invariantBaseLift_comp_compMap {T : Over (Spec (.of (invariantRing G)))}
    (a b r : T ⟶ Over.mk (arrowsToInvariantSpectrum G))
    (w : a ≫ invariantBaseSource G = b ≫ invariantBaseTarget G)
    (p q : invariantBaseTestObject r ⟶ G.arrows) (hp : p.left = a.left) (hq : q.left = b.left)
    (hw : p ≫ G.source = q ≫ G.target) :
    (pullback.lift a b w).left ≫ invariantBaseCompMap G =
      (pullback.lift p q hw).left ≫ G.comp.left := by
  rw [invariantBaseCompMap, ← Category.assoc, invariantBaseLift_comp_composables]
  simpa [hp, hq] using
    congrArg (fun k ↦ k ≫ G.comp.left) (overFibreProduct_lift_left G.source G.target p q hw).symm

/-- Composition over the invariant spectrum, computed through any equation satisfied by
composition over `S`. -/
private theorem invariantBaseLift_comp_compMap_eq {T : Over (Spec (.of (invariantRing G)))}
    (a b r : T ⟶ Over.mk (arrowsToInvariantSpectrum G))
    (w : a ≫ invariantBaseSource G = b ≫ invariantBaseTarget G)
    (p q : invariantBaseTestObject r ⟶ G.arrows) (hp : p.left = a.left) (hq : q.left = b.left)
    (hw : p ≫ G.source = q ≫ G.target) {x : invariantBaseTestObject r ⟶ G.arrows}
    (hx : pullback.lift p q hw ≫ G.comp = x) :
    (pullback.lift a b w).left ≫ invariantBaseCompMap G = x.left :=
  (invariantBaseLift_comp_compMap a b r w p q hp hq hw).trans (congrArg Over.Hom.left hx)

variable (G)

/-- The identity section, read in schemes over the spectrum of the invariant ring. -/
private def invariantBaseIdentity :
    Over.mk (objectsToInvariantSpectrum G) ⟶ Over.mk (arrowsToInvariantSpectrum G) :=
  Over.homMk G.identity.left (identity_comp_arrowsToInvariantSpectrum G)

/-- The inverse, read in schemes over the spectrum of the invariant ring. -/
private def invariantBaseInverse :
    Over.mk (arrowsToInvariantSpectrum G) ⟶ Over.mk (arrowsToInvariantSpectrum G) :=
  Over.homMk G.inverse.left (inverse_comp_arrowsToInvariantSpectrum G)

/-- Composition, read in schemes over the spectrum of the invariant ring. -/
private def invariantBaseComp :
    pullback (invariantBaseSource G) (invariantBaseTarget G) ⟶
      Over.mk (arrowsToInvariantSpectrum G) :=
  Over.homMk (invariantBaseCompMap G) (invariantBaseCompMap_over G)

/-- The source of a composite over the invariant spectrum is the source of its second member. -/
private theorem invariantBaseCompMap_source :
    invariantBaseCompMap G ≫ G.source.left =
      (pullback.snd (invariantBaseSource G) (invariantBaseTarget G)).left ≫ G.source.left := by
  rw [invariantBaseCompMap, Category.assoc, ← invariantBaseComposables_snd G, Category.assoc]
  exact congrArg (invariantBaseComposables G ≫ ·) (congrArg Over.Hom.left G.source_comp)

/-- The target of a composite over the invariant spectrum is the target of its first member. -/
private theorem invariantBaseCompMap_target :
    invariantBaseCompMap G ≫ G.target.left =
      (pullback.fst (invariantBaseSource G) (invariantBaseTarget G)).left ≫ G.target.left := by
  rw [invariantBaseCompMap, Category.assoc, ← invariantBaseComposables_fst G, Category.assoc]
  exact congrArg (invariantBaseComposables G ≫ ·) (congrArg Over.Hom.left G.target_comp)

/-- Composition over the invariant spectrum is associative. -/
private theorem invariantBaseGroupoid_assoc {T : Over (Spec (.of (invariantRing G)))}
    (f g h : T ⟶ Over.mk (arrowsToInvariantSpectrum G))
    (wfg : f ≫ invariantBaseSource G = g ≫ invariantBaseTarget G)
    (wgh : g ≫ invariantBaseSource G = h ≫ invariantBaseTarget G)
    (w₁ : (pullback.lift f g wfg ≫ invariantBaseComp G) ≫ invariantBaseSource G =
      h ≫ invariantBaseTarget G)
    (w₂ : f ≫ invariantBaseSource G =
      (pullback.lift g h wgh ≫ invariantBaseComp G) ≫ invariantBaseTarget G) :
    pullback.lift (pullback.lift f g wfg ≫ invariantBaseComp G) h w₁ ≫ invariantBaseComp G =
      pullback.lift f (pullback.lift g h wgh ≫ invariantBaseComp G) w₂ ≫ invariantBaseComp G := by
  let f₀ := invariantBaseTestArrow f
  let g₀ := invariantBaseCompatibleArrow f g wfg
  let h₀ : invariantBaseTestObject f ⟶ G.arrows :=
    Over.homMk h.left ((invariantBaseCompatibleArrow_over g h wgh).trans
      (invariantBaseCompatibleArrow_over f g wfg))
  have wfg₀ : f₀ ≫ G.source = g₀ ≫ G.target :=
    invariantBaseCompatibleArrow_source_target f g wfg
  have wgh₀ : g₀ ≫ G.source = h₀ ≫ G.target :=
    Over.OverMorphism.ext (invariantBaseTestArrows_composable g h wgh)
  have w₁₀ : (pullback.lift f₀ g₀ wfg₀ ≫ G.comp) ≫ G.source = h₀ ≫ G.target := by
    simpa only [Category.assoc, G.source_comp, pullback.lift_snd_assoc] using wgh₀
  have w₂₀ : f₀ ≫ G.source = (pullback.lift g₀ h₀ wgh₀ ≫ G.comp) ≫ G.target := by
    simpa only [Category.assoc, G.target_comp, pullback.lift_fst_assoc] using wfg₀
  have hfg := invariantBaseLift_comp_compMap f g f wfg f₀ g₀ rfl rfl wfg₀
  have hgh := invariantBaseLift_comp_compMap g h f wgh g₀ h₀ rfl rfl wgh₀
  refine Over.OverMorphism.ext ?_
  exact (invariantBaseLift_comp_compMap_eq _ h f w₁ _ h₀ hfg.symm rfl w₁₀
    (G.assoc _ f₀ g₀ h₀ wfg₀ wgh₀ w₁₀ w₂₀)).trans
    (invariantBaseLift_comp_compMap f _ f w₂ f₀ _ rfl hgh.symm w₂₀).symm

/-- The object and arrow schemes of an affine groupoid scheme, read as schemes over the spectrum
of the invariant ring, form a groupoid scheme with the same structure maps. -/
private def invariantBaseGroupoid : GroupoidScheme (Spec (.of (invariantRing G))) where
  objects := Over.mk (objectsToInvariantSpectrum G)
  arrows := Over.mk (arrowsToInvariantSpectrum G)
  source := invariantBaseSource G
  target := invariantBaseTarget G
  comp := invariantBaseComp G
  identity := invariantBaseIdentity G
  inverse := invariantBaseInverse G
  source_identity := Over.OverMorphism.ext (congrArg Over.Hom.left G.source_identity :)
  target_identity := Over.OverMorphism.ext (congrArg Over.Hom.left G.target_identity :)
  source_inverse := Over.OverMorphism.ext (congrArg Over.Hom.left G.source_inverse :)
  target_inverse := Over.OverMorphism.ext (congrArg Over.Hom.left G.target_inverse :)
  source_comp := Over.OverMorphism.ext (invariantBaseCompMap_source G)
  target_comp := Over.OverMorphism.ext (invariantBaseCompMap_target G)
  left_identity _ f w := Over.OverMorphism.ext <|
    invariantBaseLift_comp_compMap_eq _ f f w (invariantBaseTestArrow f ≫ G.target ≫ G.identity)
      _ rfl rfl (by simp [G.source_identity]) (G.left_identity _ (invariantBaseTestArrow f) _)
  right_identity _ f w := Over.OverMorphism.ext <|
    invariantBaseLift_comp_compMap_eq f _ f w _ (invariantBaseTestArrow f ≫ G.source ≫ G.identity)
      rfl rfl (by simp [G.target_identity]) (G.right_identity _ (invariantBaseTestArrow f) _)
  left_inverse _ f w := Over.OverMorphism.ext <|
    invariantBaseLift_comp_compMap_eq _ f f w (invariantBaseTestArrow f ≫ G.inverse) _ rfl rfl
      (by simp [G.source_inverse]) (G.left_inverse _ (invariantBaseTestArrow f) _)
  right_inverse _ f w := Over.OverMorphism.ext <|
    invariantBaseLift_comp_compMap_eq f _ f w _ (invariantBaseTestArrow f ≫ G.inverse) rfl rfl
      (by simp [G.target_inverse]) (G.right_inverse _ (invariantBaseTestArrow f) _)
  assoc := fun _ f g h wfg wgh w₁ w₂ ↦ invariantBaseGroupoid_assoc G f g h wfg wgh w₁ w₂

end InvariantBase

/-! ### The affine comparison -/

section Comparison

/-- For an affine scheme `X` over `Spec C`, the spectrum of `Γ(X) ⊗[C] C'` is the fibre product of
`X` with `Spec C'` over `Spec C`. -/
private theorem isPullback_spec_tensorProduct {C : Type u} [CommRing C] (C' : Type u) [CommRing C']
    [Algebra C C'] {X : Scheme.{u}} [IsAffine X] [Algebra C Γ(X, ⊤)] (p : X ⟶ Spec (.of C))
    (hp : p = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap C Γ(X, ⊤)))) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : Γ(X, ⊤) →ₐ[C] Γ(X, ⊤) ⊗[C] C').toRingHom) ≫
          X.isoSpec.inv)
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : C' →ₐ[C] Γ(X, ⊤) ⊗[C] C').toRingHom))
      p (Spec.map (CommRingCat.ofHom (algebraMap C C'))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct C Γ(X, ⊤) C')).of_iso
      (Iso.refl _) X.isoSpec.symm (Iso.refl _) (Iso.refl _) (Category.id_comp _).symm (by simp)
    (by simp [hp]) (by simp)

/-- The spectrum of `A ⊗[C] C'` is the base change of the object scheme. -/
private theorem isPullback_objectSchemeBaseChange {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] (C' : Type u) [CommRing C'] [Algebra (invariantRing G) C'] :
    IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      Γ(G.objects.left, ⊤) →ₐ[invariantRing G] objectRingBaseChange G C').toRingHom) ≫
        G.objects.left.isoSpec.inv) (objectSchemeBaseChange G C').hom
      (objectsToInvariantSpectrum G) (invariantSpectrumMap G C') :=
  isPullback_spec_tensorProduct C' _ rfl

/-- The spectrum of `B ⊗[C] C'` is the base change of the arrow scheme. -/
private theorem isPullback_arrowSchemeBaseChange {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.arrows.left] (C' : Type u) [CommRing C'] [Algebra (invariantRing G) C'] :
    letI := invariantRingAlgebraArrow G
    IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      Γ(G.arrows.left, ⊤) →ₐ[invariantRing G] arrowRingBaseChange G C').toRingHom) ≫
        G.arrows.left.isoSpec.inv) (arrowSchemeBaseChange G C').hom
      (arrowsToInvariantSpectrum G) (invariantSpectrumMap G C') := by
  let := invariantRingAlgebraArrow G
  refine isPullback_spec_tensorProduct C' _ ?_
  change G.source.left ≫ G.objects.left.toSpecΓ ≫ Spec.map _ = _
  exact (Scheme.toSpecΓ_naturality_assoc _ _).trans
    (congrArg (G.arrows.left.toSpecΓ ≫ ·) (Spec.map_comp _ _).symm)

/-- In coordinates, a morphism `k'` over `Spec C'` which is the base change of a morphism
`k : R ⟶ U` of groupoid structure maps is the scalar extension of `k`. -/
private theorem baseChange_eq_specMap {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] (C' : Type u) [CommRing C']
    [Algebra (invariantRing G) C'] {U' R' : Over (Spec (.of C'))} {pU : U'.left ⟶ G.objects.left}
    {pR : R'.left ⟶ G.arrows.left}
    (hU : IsPullback pU U'.hom (objectsToInvariantSpectrum G) (invariantSpectrumMap G C'))
    (hR : IsPullback pR R'.hom (arrowsToInvariantSpectrum G) (invariantSpectrumMap G C'))
    (k : G.arrows ⟶ G.objects) (k' : R' ⟶ U') (hk : pR ≫ k.left = k'.left ≫ pU) :
    letI := invariantRingAlgebraArrow G
    ∀ φ : Γ(G.objects.left, ⊤) →ₐ[invariantRing G] Γ(G.arrows.left, ⊤),
      φ.toRingHom = k.left.appTop.hom →
      k'.left = (hR.isoIsPullback _ _ (isPullback_arrowSchemeBaseChange G C')).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.map φ (AlgHom.id (invariantRing G) C')).toRingHom) ≫
        (hU.isoIsPullback _ _ (isPullback_objectSchemeBaseChange G C')).inv := by
  intro φ hφ
  let := invariantRingAlgebraArrow G
  have hφ' : CommRingCat.ofHom φ.toRingHom = k.left.appTop := CommRingCat.hom_ext hφ
  refine hU.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_inv_fst]
    refine (hk.symm.trans (congrArg (· ≫ k.left)
      (hR.isoIsPullback_hom_fst _ _ (isPullback_arrowSchemeBaseChange G C')).symm)).trans ?_
    rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality, ← hφ',
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 4
  · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_inv_snd]
    refine ((Over.w k').trans
      (hR.isoIsPullback_hom_snd _ _ (isPullback_arrowSchemeBaseChange G C')).symm).trans ?_
    refine congrArg (_ ≫ ·) ?_
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp

end Comparison

/-! ### Existence of the base change -/

/-- Extending the coordinate rings of an affine groupoid scheme from its invariant ring produces a
groupoid scheme with finite locally free source and target. -/
@[stacks 03BK "base_changed_groupoid"]
theorem exists_affineInvariantBaseChange {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    (C' : Type u) [CommRing C'] [Algebra (invariantRing G) C'] :
    Nonempty (AffineInvariantBaseChange G C') := by
  obtain ⟨bc⟩ := exists_baseChange (invariantSpectrumMap G C') (invariantBaseGroupoid G)
  exact ⟨{
    groupoid := bc.groupoid
    objectsIso := bc.isPullback_objects.isoIsPullback _ _ (isPullback_objectSchemeBaseChange G C')
    arrowsIso := bc.isPullback_arrows.isoIsPullback _ _ (isPullback_arrowSchemeBaseChange G C')
    objectsIso_over := bc.isPullback_objects.isoIsPullback_hom_snd _ _ _
    arrowsIso_over := bc.isPullback_arrows.isoIsPullback_hom_snd _ _ _
    objectsProjection := bc.projection.mapObjects.left
    arrowsProjection := bc.projection.mapArrows.left
    objects_isPullback := bc.isPullback_objects
    arrows_isPullback := bc.isPullback_arrows
    projection_source := congrArg Over.Hom.left bc.projection.map_source
    projection_target := congrArg Over.Hom.left bc.projection.map_target
    projection_identity := congrArg Over.Hom.left bc.projection.map_identity
    projection_inverse := (congrArg Over.Hom.left bc.projection.map_inverse).symm
    composableProjection := bc.projection.composablesMap ≫ invariantBaseComposables G
    composableProjection_fst := (Category.assoc _ _ _).trans
      ((congrArg _ (invariantBaseComposables_fst G)).trans bc.projection.composablesMap_fst)
    composableProjection_snd := (Category.assoc _ _ _).trans
      ((congrArg _ (invariantBaseComposables_snd G)).trans bc.projection.composablesMap_snd)
    projection_comp := bc.projection.comp_left.trans (Category.assoc _ _ _).symm
    baseRingMap_invariant := fun x ↦ congrArg
      (fun k ↦ ((Scheme.ΓSpecIso (.of C')).inv ≫ Scheme.Hom.appTop k).hom x)
      ((Over.w bc.groupoid.source).trans (Over.w bc.groupoid.target).symm)
    source_eq := baseChange_eq_specMap G C' bc.isPullback_objects bc.isPullback_arrows G.source
      bc.groupoid.source (congrArg Over.Hom.left bc.projection.map_source) (sourceAlgHom G) rfl
    target_eq := baseChange_eq_specMap G C' bc.isPullback_objects bc.isPullback_arrows G.target
      bc.groupoid.target (congrArg Over.Hom.left bc.projection.map_target) (targetAlgHom G) rfl
    source_isFiniteLocallyFree := MorphismProperty.of_isPullback bc.source_isPullback ‹_›
    target_isFiniteLocallyFree := MorphismProperty.of_isPullback bc.target_isPullback ‹_› }⟩

end AlgebraicGeometry.GroupoidScheme

end

end
