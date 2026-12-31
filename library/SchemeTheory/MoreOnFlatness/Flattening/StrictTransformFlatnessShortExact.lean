/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/StrictTransformFlatnessShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.TorsionFree
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import SchemeTheory.Divisors.Transform.ShortExact
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessTransport
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction

/-!
# Flatness of strict transforms in short exact sequences and under direct images

## Main definitions

* `AlgebraicGeometry.schemeStalkMap`: the map of stalks of a homomorphism of modules.
* `AlgebraicGeometry.baseStalkLinearMap`: the same map, as a linear map over the local ring of the
  base.

## Main results

* `AlgebraicGeometry.shortExact_schemeStalkMaps`: a short exact sequence of modules is short exact
  on the stalks.
* `AlgebraicGeometry.isFlatOverAt_middle_of_shortExact`: in a short exact sequence with outer terms
  flat over `S` at `x`, the middle term is flat over `S` at `x`.
* `AlgebraicGeometry.isFlatOver_strictTransformSheaf_middle_of_shortExact`: let a sequence stay
  short exact after every base change, with first term flat over `S`. If the strict transform of the
  last term is flat, then so is that of the middle term.
* `AlgebraicGeometry.isFlatOver_strictTransformSheaf_iff_pushforward`: for an affine morphism `g`,
  the strict transform of `F` is flat if and only if that of `g_* F` is.

## References

* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 080W](https://stacks.math.columbia.edu/tag/080W)
* [Stacks Project, Tag 080G](https://stacks.math.columbia.edu/tag/080G)
* [Stacks Project, Tag 0FLM](https://stacks.math.columbia.edu/tag/0FLM)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
* [Stacks Project, Tag 00HM](https://stacks.math.columbia.edu/tag/00HM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The map of stalks of a homomorphism of modules, as a homomorphism of abelian groups. -/
def schemeStalkMap {X : Scheme.{u}} {F G : X.Modules} (α : F ⟶ G) (x : X) :
    F.presheaf.stalk x ⟶ G.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.mapPresheaf

/-- A short exact sequence of modules is short exact on the stalks [Stacks, Tag 01AG]. -/
theorem shortExact_schemeStalkMaps {X : Scheme.{u}} (C : ShortComplex X.Modules)
    (hC : C.ShortExact) (x : X) :
    Function.Injective (schemeStalkMap C.f x) ∧
      Function.Exact (schemeStalkMap C.f x) (schemeStalkMap C.g x) ∧
        Function.Surjective (schemeStalkMap C.g x) := by
  let A : X.Modules ⥤ AddCommGrpCat.{u} :=
    Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have : A.Additive := ⟨fun {F G a b} ↦ by
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (a.mapPresheaf + b.mapPresheaf) = _
    exact Functor.map_add _⟩
  have hA : ∀ D : ShortComplex X.Modules, D.ShortExact → (D.map A).ShortExact :=
    (A.exact_tfae.out 2 1).mp fun D hD ↦
      (SheafOfModules.exact_iff_stalkShortComplex_exact _ D).mp hD x
  have hCA := hA C hC
  exact ⟨(AddCommGrpCat.mono_iff_injective _).mp hCA.mono_f,
    (ShortComplex.ab_exact_iff_function_exact _).mp hCA.exact,
    (AddCommGrpCat.epi_iff_surjective _).mp hCA.epi_g⟩

/-- The map of stalks of a homomorphism of modules, as a linear map over the local ring of the base.
-/
def baseStalkLinearMap {X S : Scheme.{u}} (f : X ⟶ S) {F G : X.Modules} (α : F ⟶ G) (x : X) :
    letI : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    letI : Module (S.presheaf.stalk (f x)) (G.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    F.presheaf.stalk x →ₗ[S.presheaf.stalk (f x)] G.presheaf.stalk x := by
  letI : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  letI : Module (S.presheaf.stalk (f x)) (G.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  exact
    { toFun := schemeStalkMap α x
      map_add' := (schemeStalkMap α x).hom.map_add
      map_smul' := fun r m ↦
        (stalkLinearMap F G α x).map_smul ((f.stalkMap x).hom r) m }

/-- Let the outer terms of a short exact sequence of modules on `X` be flat over `S` at `x`.  Then
the middle term is flat over `S` at `x`. -/
theorem isFlatOverAt_middle_of_shortExact {X S : Scheme.{u}} (f : X ⟶ S)
    (C : ShortComplex X.Modules) (hC : C.ShortExact) (x : X)
    (h₁ : IsFlatOverAt f.toLRSHom.toShHom C.X₁ x)
    (h₃ : IsFlatOverAt f.toLRSHom.toShHom C.X₃ x) :
    IsFlatOverAt f.toLRSHom.toShHom C.X₂ x := by
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  let _ (F : X.Modules) : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  have _ (F : X.Modules) : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
      (F.presheaf.stalk x) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat (S.presheaf.stalk (f x)) (C.X₁.presheaf.stalk x) := h₁
  have : Module.Flat (S.presheaf.stalk (f x)) (C.X₃.presheaf.stalk x) := h₃
  obtain ⟨hi, he, hs⟩ := shortExact_schemeStalkMaps C hC x
  change Module.Flat (S.presheaf.stalk (f x)) (C.X₂.presheaf.stalk x)
  exact _root_.flat_of_flat_of_flat (baseStalkLinearMap f C.f x) (baseStalkLinearMap f C.g x)
    hi he hs

/-- Let `C` be a sequence of quasi-coherent modules on `X` that is short exact after every base
change of `S`, and let its first term be flat over `S`.  If the strict transform of the last term is
flat over the blowup, then so is that of the middle term. -/
theorem isFlatOver_strictTransformSheaf_middle_of_shortExact {X S : Scheme.{u}} (f : X ⟶ S)
    (I : S.IdealSheafData) (C : ShortComplex X.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent] [C.X₃.IsQuasicoherent]
    (hC : ∀ {T : Scheme.{u}} (g : T ⟶ S),
      (C.map (Scheme.Modules.pullback (pullback.fst f g))).ShortExact)
    (h₁ : IsFlatOver f.toLRSHom.toShHom C.X₁)
    (h₃ : IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) C.X₃)) :
    IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) C.X₂) := by
  obtain ⟨a, b, w, hE, -, -⟩ := strictTransformSheaf_shortExact f I C hC
  exact fun x ↦ isFlatOverAt_middle_of_shortExact _ (ShortComplex.mk a b w) hE x
    (isFlatOver_strictTransformSheaf_of_isFlatOver f I C.X₁ h₁ x) (h₃ x)

/-- Let `g : X ⟶ Y` be affine and `f : Y ⟶ S`.  The strict transform of a quasi-coherent module `F`
on `X` is flat over the blowup of `S` if and only if that of `g_* F` is. -/
theorem isFlatOver_strictTransformSheaf_iff_pushforward {X Y S : Scheme.{u}} (g : X ⟶ Y)
    (f : Y ⟶ S) [IsAffineHom g] (I : S.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent] :
    IsFlatOver (pullback.snd (g ≫ f) (blowUpToBase I)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf (g ≫ f) (blowUpToBase I) (exceptionalIdeal I) F) ↔
      IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I)
          ((Scheme.Modules.pushforward g).obj F)) := by
  set b := blowUpToBase I
  let g' : pullback (g ≫ f) b ⟶ pullback f b :=
    pullback.lift (pullback.fst (g ≫ f) b ≫ g) (pullback.snd (g ≫ f) b)
      (by rw [Category.assoc, pullback.condition])
  have hg' : g' ≫ pullback.snd f b = pullback.snd (g ≫ f) b := pullback.lift_snd _ _ _
  have houter : IsPullback (pullback.fst (g ≫ f) b) (g' ≫ pullback.snd f b) (g ≫ f) b := by
    rw [hg']
    exact IsPullback.of_hasPullback (g ≫ f) b
  have hsquare : IsPullback (pullback.fst (g ≫ f) b) g' g (pullback.fst f b) :=
    IsPullback.of_bot houter (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback f b)
  have : IsAffineHom g' := MorphismProperty.of_isPullback hsquare inferInstance
  have hpush := isFlatOver_pushforward_iff g' (pullback.snd f b)
    (DCAG.StrictTransform.sheaf (g ≫ f) b (exceptionalIdeal I) F)
  rw [hg'] at hpush
  exact hpush.trans (isFlatOver_iff_of_moduleIso (pullback.snd f b).toLRSHom.toShHom
    (strictTransformSheafPushforwardIso g f I F))

end AlgebraicGeometry
