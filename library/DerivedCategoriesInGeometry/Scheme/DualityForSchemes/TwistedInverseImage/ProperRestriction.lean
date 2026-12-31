/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/ProperRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.RestrictionSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectAnnihilator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentPushforwardLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpace.StructureSheafPullback
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The twisted inverse image of a proper morphism commutes with restriction to opens

Let `Y` be a Noetherian scheme, `f : X ⟶ Y` a proper morphism, `j : V ⟶ Y` an open immersion with
base change `j' : U ⟶ X`, and `a`, `a'` the right adjoints of `Rf_*`, `Rf'_*` on `D_QCoh`.  The map
`(j')^* ∘ a ⟶ a' ∘ j^*` ([Stacks, Tag 0A9L]) is invertible on `D⁺_QCoh(𝒪_Y)` ([Stacks, Tag 0A9P],
part (2)).  More generally this holds for `f` quasi-compact and quasi-separated if `Rf_*` maps
compact objects to pseudo-coherent ones.

## Main results

* `DCAG.Duality.isZero_restrict_twistedInverseImage_of_isPseudoCoherent`: `a` preserves the
  vanishing on `V` of bounded below objects.
* `DCAG.Duality.isIso_twistedInverseImageRestrictionMap_app_of_isPseudoCoherent`: the map is
  invertible on `D⁺_QCoh(𝒪_Y)` if `Rf_*` maps compact objects to pseudo-coherent ones.
* `DCAG.Duality.isIso_twistedInverseImageRestrictionMap_app_of_isProper`: the map is invertible on
  `D⁺_QCoh(𝒪_Y)` for `f` proper and `Y` Noetherian.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
-/

-- `D(R)` for a sheaf of rings and `D(𝒪_X)` in the locally small models, which are not global
-- instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory

universe u

namespace DCAG.Duality

open OpenImmersion

/-- Let `j : U ⟶ X` be a quasi-compact open immersion into a quasi-compact and quasi-separated
scheme.  If every morphism `g : c ⟶ E` from a compact object of `D_QCoh(𝒪_X)` has `φ ≫ g = 0` for
some `φ : M ⟶ c` invertible on `U`, then `E|_U = 0`. -/
theorem isZero_restrict_of_forall_exists_comp_eq_zero {X U : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (j : U ⟶ X) [IsOpenImmersion j] [AlgebraicGeometry.QuasiCompact j]
    (E : quasiCoherentDerivedCategory X)
    (h : ∀ c : quasiCoherentDerivedCategory X, IsCompactObject.{u} c → ∀ g : c ⟶ E,
      ∃ (M : quasiCoherentDerivedCategory X) (φ : M ⟶ c),
        IsIso ((restrictedDerivedRestrict j).map φ) ∧ φ ≫ g = 0) :
    IsZero ((restrictedDerivedRestrict j).obj E) := by
  refine SupportedGeneration.isZero_restrict_of_forall_isCompactObject j E fun c hc g ↦ ?_
  obtain ⟨M, φ, hφ, hφg⟩ := h c hc g
  rw [← cancel_epi ((restrictedDerivedRestrict j).map φ), ← Functor.map_comp, hφg,
    Functor.map_zero, comp_zero]

/-- Let `G ⊣ a`, let `π : Ψ ⟶ Φ ⋙ G` be a natural transformation invertible at `J`, and let
`u : J ⟶ I`, `θ : Φ I ⟶ M` and `g : M ⟶ a(Q)`.  If the composite
`Ψ J ⟶ Ψ I ⟶ G (Φ I) ⟶ G M ⟶ Q` with the transpose of `g` is zero, then so is
`Φ J ⟶ Φ I ⟶ M ⟶ a(Q)`. -/
theorem _root_.CategoryTheory.Adjunction.comp_eq_zero_of_natTrans {C D : Type*} [Category C]
    [Category D] [Preadditive C] [Preadditive D] {G : D ⥤ C} {a : C ⥤ D} (adj : G ⊣ a)
    {Ψ : C ⥤ C} {Φ : C ⥤ D} (π : Ψ ⟶ Φ ⋙ G) {J I : C} [IsIso (π.app J)] (u : J ⟶ I) {M : D}
    (θ : Φ.obj I ⟶ M) {Q : C} (g : M ⟶ a.obj Q)
    (h : Ψ.map u ≫ π.app I ≫ G.map θ ≫ (adj.homEquiv _ _).symm g = 0) :
    (Φ.map u ≫ θ) ≫ g = 0 := by
  have := adj.isLeftAdjoint
  have h0 : (adj.homEquiv (Φ.obj J) Q).symm 0 = 0 := by
    simp [Adjunction.homEquiv_counit]
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, h0, ← cancel_epi (π.app J), comp_zero,
    Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Functor.comp_map, ← π.naturality,
    Category.assoc, Category.assoc, h]

section Noetherian

/-- An open subscheme of a Noetherian scheme is Noetherian.  See also [EGA, I, 6.1.4]. -/
theorem isNoetherian_of_isOpenImmersion {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j]
    [IsNoetherian Y] : IsNoetherian V :=
  have := isLocallyNoetherian_of_isOpenImmersion j
  have : TopologicalSpace.NoetherianSpace V := (TopologicalSpace.noetherianSpace_iff_of_homeomorph
    j.isOpenEmbedding.isEmbedding.toHomeomorph).2 inferInstance
  ⟨⟩

/-- A scheme proper over a Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsNoetherian Y] :
    IsNoetherian X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  ⟨⟩

end Noetherian

section ProjectionFormula

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (c : quasiCoherentDerivedCategory X)

/-- The functor `J ↦ c ⊗ᴸ Lf^*J` from `D_QCoh(𝒪_Y)` to `D_QCoh(𝒪_X)`. -/
private def tensorPullback :
    quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPullback f ⋙ (derivedTensor X).obj c.obj)
    (fun J i ↦ isQuasicoherent_homology_derivedTensor X c
      ⟨_, isQuasicoherent_homology_derivedPullback' f J⟩ i)

/-- The isomorphism `c ⊗ᴸ Lf^*𝒪_Y ≅ c`. -/
private def tensorPullbackUnitIso : (tensorPullback f c).obj (𝟙_ _) ≅ c :=
  ObjectProperty.isoMk _ (((derivedTensor X).obj c.obj).mapIso
      ((derivedPullback f).mapIso (eqToIso (congrArg ObjectProperty.FullSubcategory.obj
        (tensorUnit_quasiCoherentDerivedCategory Y))) ≪≫ derivedPullbackStructureSheafIso f) ≪≫
    (ObjectProperty.ι _).mapIso ((quasiCoherentDerivedTensorRightUnitor X).app c))

/-- If `u` is invertible on `V`, then `c ⊗ᴸ Lf^*u` is invertible on the inverse image `U`. -/
private theorem isIso_restrictedDerivedRestrict_tensorPullback_map {U V : Scheme.{u}}
    {j' : U ⟶ X} {f' : U ⟶ V} {j : V ⟶ Y} (sq : IsPullback j' f' f j) [IsOpenImmersion j']
    [IsOpenImmersion j] {I J : quasiCoherentDerivedCategory Y} (u : I ⟶ J)
    (hu : IsIso ((derivedRestrict j).map ((ObjectProperty.ι _).map u))) :
    IsIso ((restrictedDerivedRestrict j').map ((tensorPullback f c).map u)) := by
  have : IsIso ((ObjectProperty.ι _).map
      ((restrictedDerivedRestrict j').map ((tensorPullback f c).map u))) :=
    ProjectionFormulaLocallySmall.isIso_derivedRestrict_tensor_pullback_map f sq c.obj
      ((ObjectProperty.ι _).map u) hu
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

variable [CompactSpace Y] [AlgebraicGeometry.QuasiCompact f] [QuasiSeparated f]

/-- The projection formula map `J ⊗ᴸ Rf_*c ⟶ Rf_*(c ⊗ᴸ Lf^*J)`, natural in `J ∈ D_QCoh(𝒪_Y)`. -/
private def tensorPushforwardNatTrans :
    MonoidalCategory.tensorRight ((quasiCoherentDerivedPushforward f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj c) ⟶
      tensorPullback f c ⋙ quasiCoherentDerivedPushforward f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f) where
  app J := ObjectProperty.homMk
    (((ProjectionFormulaLocallySmall.tensorSwapIso Y ((derivedPushforward f).obj c.obj)).inv ≫
      ProjectionFormulaLocallySmall.natTrans f c.obj).app J.obj)
  naturality _ _ h := ObjectProperty.hom_ext _
    (((ProjectionFormulaLocallySmall.tensorSwapIso Y ((derivedPushforward f).obj c.obj)).inv ≫
      ProjectionFormulaLocallySmall.natTrans f c.obj).naturality h.hom)

/-- The projection formula map `J ⊗ᴸ Rf_*c ⟶ Rf_*(c ⊗ᴸ Lf^*J)` is invertible
([Stacks, Tag 08EU]). -/
private theorem isIso_tensorPushforwardNatTrans_app (J : quasiCoherentDerivedCategory Y) :
    IsIso ((tensorPushforwardNatTrans f c).app J) := by
  have := ProjectionFormulaLocallySmall.isIso_natTrans_app f c.obj J.obj c.2 J.2
  have : IsIso ((ObjectProperty.ι _).map ((tensorPushforwardNatTrans f c).app J)) :=
    inferInstanceAs (IsIso
      ((ProjectionFormulaLocallySmall.tensorSwapIso Y ((derivedPushforward f).obj c.obj)).inv.app
          J.obj ≫ (ProjectionFormulaLocallySmall.natTrans f c.obj).app J.obj))
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

end ProjectionFormula

section PseudoCoherentPushforward

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j] [CompactSpace Y] [QuasiSeparatedSpace Y] [AlgebraicGeometry.QuasiCompact f]
  [QuasiSeparated f] [AlgebraicGeometry.QuasiCompact j]

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated over a quasi-compact and quasi-separated
`Y`, `j : V ⟶ Y` a quasi-compact open immersion with base change `U`, and `Q ∈ D⁺_QCoh(𝒪_Y)` with
`Q|_V = 0`.  If `Rf_*c` is pseudo-coherent for `c ∈ D_QCoh(𝒪_X)`, then every `g : c ⟶ a(Q)` has
`φ ≫ g = 0` for some `φ : M ⟶ c` invertible on `U`. -/
theorem exists_comp_eq_zero_twistedInverseImage_of_isPseudoCoherent (sq : IsPullback j' f' f j)
    (Q : quasiCoherentDerivedCategory Y) (hQb : DerivedCategoryB.IsBoundedBelow Q.obj)
    (hQ : IsZero ((derivedRestrict j).obj Q.obj)) (c : quasiCoherentDerivedCategory X)
    (hc : RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) ((derivedPushforward f).obj c.obj)) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    ∀ g : c ⟶ (twistedInverseImage f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj Q,
      ∃ (M : quasiCoherentDerivedCategory X) (φ : M ⟶ c),
        IsIso ((restrictedDerivedRestrict j').map φ) ∧ φ ≫ g = 0 := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  intro g
  let hpush := isQuasicoherent_homology_derivedPushforward_of_qcqs f
  let G := quasiCoherentDerivedPushforward f hpush
  let adj := twistedInverseImageAdjunction f hpush
  obtain ⟨I, u, -, hu, hz⟩ := exists_isPerfect_whiskerRight_comp_eq_zero j
    ((λ_ (G.obj c)).inv ≫ (tensorPushforwardNatTrans f c).app _ ≫
      G.map (tensorPullbackUnitIso f c).hom ≫ (adj.homEquiv _ _).symm g) hQ (Or.inr ⟨hc, hQb⟩)
  have := isIso_tensorPushforwardNatTrans_app f c I
  simp only [Iso.hom_inv_id_assoc] at hz
  refine ⟨_, (tensorPullback f c).map u ≫ (tensorPullbackUnitIso f c).hom, ?_,
    adj.comp_eq_zero_of_natTrans (tensorPushforwardNatTrans f c) u _ g hz⟩
  have := isIso_restrictedDerivedRestrict_tensorPullback_map f c sq u hu
  rw [Functor.map_comp]
  infer_instance

/-- Let `Y` be quasi-compact and quasi-separated, `f : X ⟶ Y` quasi-compact and quasi-separated
such that `Rf_*` maps compact objects of `D_QCoh(𝒪_X)` to pseudo-coherent ones, and `j : V ⟶ Y` a
quasi-compact open immersion with base change `U`.  If `Q ∈ D⁺_QCoh(𝒪_Y)` and `Q|_V = 0`, then
`a(Q)|_U = 0`. -/
theorem isZero_restrict_twistedInverseImage_of_isPseudoCoherent (sq : IsPullback j' f' f j)
    (hpc : ∀ c : quasiCoherentDerivedCategory X, IsCompactObject.{u} c →
      RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) ((derivedPushforward f).obj c.obj))
    (Q : quasiCoherentDerivedCategory Y) (hQb : DerivedCategoryB.IsBoundedBelow Q.obj)
    (hQ : IsZero ((derivedRestrict j).obj Q.obj)) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    IsZero ((derivedRestrict j').obj ((twistedInverseImage f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj Q).obj) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : AlgebraicGeometry.QuasiCompact j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  exact (ObjectProperty.ι _).map_isZero (isZero_restrict_of_forall_exists_comp_eq_zero j' _
    fun c hc ↦ exists_comp_eq_zero_twistedInverseImage_of_isPseudoCoherent j' f' f j sq Q hQb hQ c
      (hpc c hc))

/-- **Restriction of the twisted inverse image if `Rf_*` maps compact objects to pseudo-coherent
ones** ([Stacks, Tag 0A9P], in the proof). Let `Y` be quasi-compact and quasi-separated, `f : X ⟶ Y`
quasi-compact and quasi-separated with this property, and `j : V ⟶ Y` a quasi-compact open immersion
with base change `j' : U ⟶ X`. The map `(j')^* ∘ a ⟶ a' ∘ j^*` ([Stacks, Tag 0A9L]) is invertible
on `D⁺_QCoh(𝒪_Y)`. -/
theorem isIso_twistedInverseImageRestrictionMap_app_of_isPseudoCoherent
    (sq : IsPullback j' f' f j)
    (hpc : ∀ c : quasiCoherentDerivedCategory X, IsCompactObject.{u} c →
      RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) ((derivedPushforward f).obj c.obj))
    (K : quasiCoherentDerivedCategory Y) (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace j
    haveI : CompactSpace U := compactSpace_of_isPullback sq
    haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    haveI : QuasiSeparatedSpace V := j.isOpenEmbedding.quasiSeparatedSpace
    haveI : QuasiSeparatedSpace U := j'.isOpenEmbedding.quasiSeparatedSpace
    IsIso ((twistedInverseImageRestrictionMap j' f' f j
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j)
      (isQuasicoherent_homology_derivedRestrict j) (isQuasicoherent_homology_derivedRestrict j')
      sq).app K) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace j
  have : CompactSpace U := compactSpace_of_isPullback sq
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : QuasiSeparatedSpace V := j.isOpenEmbedding.quasiSeparatedSpace
  have : QuasiSeparatedSpace U := j'.isOpenEmbedding.quasiSeparatedSpace
  exact (isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap_of_isBoundedBelow j' f' f j
    (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs j) sq).1
    (isZero_restrict_twistedInverseImage_of_isPseudoCoherent j' f' f j sq hpc) K hK

end PseudoCoherentPushforward

section Proper

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j] [IsNoetherian Y] [IsProper f]

/-- For `f` proper over a Noetherian scheme, `Rf_*` maps compact objects to pseudo-coherent ones. -/
private theorem isPseudoCoherent_derivedPushforward_of_isCompactObject {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsNoetherian Y] [IsProper f] (c : quasiCoherentDerivedCategory X)
    (hc : IsCompactObject.{u} c) :
    RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) ((derivedPushforward f).obj c.obj) :=
  have := isNoetherian_of_isProper f
  DCAG.AlgebraicGeometry.ProperSupportCoherent.isPseudoCoherent_derivedPushforward_of_isProper
    f c.obj (isPseudoCoherent_of_isCompactObject c hc)

/-- **Restriction of the twisted inverse image of a proper morphism** ([Stacks, Tag 0A9P], part
(2)).  Let `Y` be Noetherian, `f : X ⟶ Y` proper and `j : V ⟶ Y` an open immersion with base change
`j' : U ⟶ X`.  The map `(j')^* ∘ a ⟶ a' ∘ j^*` ([Stacks, Tag 0A9L]) is invertible on
`D⁺_QCoh(𝒪_Y)`. -/
@[stacks 0A9P "part (2)"]
theorem isIso_twistedInverseImageRestrictionMap_app_of_isProper (sq : IsPullback j' f' f j)
    (K : quasiCoherentDerivedCategory Y) (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI := isNoetherian_of_isProper f
    haveI : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
    haveI := isNoetherian_of_isOpenImmersion j
    haveI := isNoetherian_of_isProper f'
    IsIso ((twistedInverseImageRestrictionMap j' f' f j
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j)
      (isQuasicoherent_homology_derivedRestrict j) (isQuasicoherent_homology_derivedRestrict j')
      sq).app K) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have := isNoetherian_of_isProper f
  have := isNoetherian_of_isOpenImmersion j
  exact isIso_twistedInverseImageRestrictionMap_app_of_isPseudoCoherent j' f' f j sq
    (isPseudoCoherent_derivedPushforward_of_isCompactObject f) K hK

end Proper

end DCAG.Duality

end
