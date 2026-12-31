/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleFieldAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.FiniteFreeResidueExtension
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Integral
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Unramified.Examples.OverField
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.IdempotentRank
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.PolynomialBaseChange
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.TensorPushout
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.KernelPair
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.Representability
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.AffineQuotient.FppfQuotient
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.TopologiesOnSchemes.Fppf.PointsLocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Algebraic spaces with the spectrum of a field as étale atlas

## Main results

* `AlgebraicGeometry.Space.pointsYonedaIso_inv_comp`: the isomorphisms
  `DCAG.Groupoids.pointsYonedaIso` are
  natural.
* `AlgebraicGeometry.Space.exists_iso_yoneda_of_isPullback`: an algebraic space with étale atlas `U`
  is represented by `U'` if `U ⟶ U'` is faithfully flat and locally of finite presentation with the
  same relation.
* `AlgebraicGeometry.Space.isEquivalenceRelation_eqToHom_conj`: an equivalence relation remains one
  under transport along equalities.
* `AlgebraicGeometry.Space.exists_quotient_of_isFiniteLocallyFree_relation`: a finite locally free
  equivalence relation on an affine scheme has an affine quotient.
* `AlgebraicGeometry.Space.exists_algebra_isField_of_isFinite_flat_surjective`: if `Spec k ⟶ Spec A`
  is finite, flat and surjective with `k` a field, then `A` is a field and `k` a finite extension of
  it.

## References

* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 03DZ](https://stacks.math.columbia.edu/tag/03DZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

/-- The isomorphisms `DCAG.Groupoids.pointsYonedaIso` are natural. -/
theorem pointsYonedaIso_inv_comp {C : Type v} [Category.{u} C] {S : Scheme.{u}} (Φ : C ⥤ Over S)
    [Φ.Full] [Φ.Faithful] {X Y : C} (φ : Φ.obj X ⟶ Φ.obj Y) :
    (DCAG.Groupoids.pointsYonedaIso Φ X).inv ≫ Φ.op.whiskerLeft (yoneda.map φ) ≫
      (DCAG.Groupoids.pointsYonedaIso Φ Y).hom =
      yoneda.map (Φ.preimage φ) := by
  ext V x
  refine Φ.map_injective ?_
  simp [DCAG.Groupoids.pointsYonedaIso, DCAG.Groupoids.points, Functor.FullyFaithful.homEquiv,
    Functor.FullyFaithful.ofFullyFaithful]

/-- The image of a cartesian square under a fully faithful functor gives lifts in the source. -/
private theorem exists_comp_eq_of_isPullback_map {C D : Type*} [Category C] [Category D]
    (G : C ⥤ D) [G.Full] [G.Faithful] {R U V : C} {Z : D} {t s : R ⟶ U} {π : G.obj U ⟶ Z}
    (h : IsPullback (G.map t) (G.map s) π π) {x y : V ⟶ U} (hxy : G.map x ≫ π = G.map y ≫ π) :
    ∃ r : V ⟶ R, r ≫ t = x ∧ r ≫ s = y :=
  ⟨G.preimage (h.lift _ _ hxy),
    G.map_injective (by rw [G.map_comp, G.map_preimage, h.lift_fst]),
    G.map_injective (by rw [G.map_comp, G.map_preimage, h.lift_snd])⟩

section Points

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {R U U' : BigFppfOver B S hS}

/-- The morphism from `U` to the sheaf of points of `U'` given by a morphism of schemes. -/
private noncomputable def yonedaToPoints
    (π : (Over.post B.inclusion).obj U ⟶ (Over.post B.inclusion).obj U') :
    yoneda.obj U ⟶
      DCAG.Groupoids.points (Over.post B.inclusion) ((Over.post B.inclusion).obj U') :=
  (DCAG.Groupoids.pointsYonedaIso (Over.post B.inclusion) U).inv ≫
    (Over.post B.inclusion).op.whiskerLeft (yoneda.map π)

/-- The value of `yonedaToPoints` on a section. -/
private theorem yonedaToPoints_app
    (π : (Over.post B.inclusion).obj U ⟶ (Over.post B.inclusion).obj U')
    {V : BigFppfOver B S hS} (g : V ⟶ U) :
    (yonedaToPoints B S hS π).app (op V) g = (Over.post B.inclusion).map g ≫ π := by
  simp [yonedaToPoints, DCAG.Groupoids.pointsYonedaIso, DCAG.Groupoids.points,
    Functor.FullyFaithful.homEquiv, Functor.FullyFaithful.ofFullyFaithful]

/-- For a faithfully flat morphism `U ⟶ U'` locally of finite presentation, the sheaf of points of
`U'` is the quotient of `U` by `U ×_{U'} U`. -/
private theorem nonempty_isColimit_yonedaToPoints {t s : R ⟶ U}
    (hR : Presheaf.IsSheaf (BigFppfOver.topology B S hS) (yoneda.obj R))
    (hU : Presheaf.IsSheaf (BigFppfOver.topology B S hS) (yoneda.obj U))
    (π : (Over.post B.inclusion).obj U ⟶ (Over.post B.inclusion).obj U')
    [Flat π.left] [LocallyOfFinitePresentation π.left] [Surjective π.left]
    (hπ : IsPullback ((Over.post B.inclusion).map t) ((Over.post B.inclusion).map s) π π) :
    let RF : Sheaf (BigFppfOver.topology B S hS) (Type u) := ⟨yoneda.obj R, hR⟩
    let UF : Sheaf (BigFppfOver.topology B S hS) (Type u) := ⟨yoneda.obj U, hU⟩
    let MF : Sheaf (BigFppfOver.topology B S hS) (Type u) :=
      ⟨DCAG.Groupoids.points (Over.post B.inclusion) ((Over.post B.inclusion).obj U'),
        AlgebraicGeometry.BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS
          ((Over.post B.inclusion).obj U')⟩
    let tf : RF ⟶ UF := ⟨yoneda.map t⟩
    let sf : RF ⟶ UF := ⟨yoneda.map s⟩
    let pf : UF ⟶ MF := ⟨yonedaToPoints B S hS π⟩
    ∃ hw : tf ≫ pf = sf ≫ pf, Nonempty (IsColimit (Cofork.ofπ pf hw)) := by
  intro RF UF MF tf sf pf
  have hw : tf ≫ pf = sf ≫ pf := by
    apply Sheaf.hom_ext
    ext ⟨V⟩ g
    change (yonedaToPoints B S hS π).app (op V) (g ≫ t) =
      (yonedaToPoints B S hS π).app (op V) (g ≫ s)
    rw [yonedaToPoints_app, yonedaToPoints_app, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, hπ.w]
  have h := isLocallySurjective_points_map_of_fppf B S hS π
  refine ⟨hw, Sheaf.nonempty_isColimitCoforkOfKernelPair tf sf pf hw (fun V x y hxy ↦ ?_) ?_⟩
  · exact exists_comp_eq_of_isPullback_map _ hπ
      ((yonedaToPoints_app B S hS π x).symm.trans (hxy.trans (yonedaToPoints_app B S hS π y)))
  · change Presheaf.IsLocallySurjective _ (yonedaToPoints B S hS π)
    rw [yonedaToPoints]
    infer_instance

end Points

/-- An algebraic space with étale atlas `U` is represented by `U'` if `U ⟶ U'` is faithfully flat
and locally of finite presentation with the same relation. -/
theorem exists_iso_yoneda_of_isPullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {U R U' : BigFppfOver B S hS} (f : yoneda.obj U ⟶ F) (t s : R ⟶ U)
    (hR : IsPullback (yoneda.map t) (yoneda.map s) f f)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f)
    (π : (Over.post B.inclusion).obj U ⟶ (Over.post B.inclusion).obj U')
    (hflat : Flat π.left) (hlfp : LocallyOfFinitePresentation π.left)
    (hsurjπ : Surjective π.left)
    (hπ : IsPullback ((Over.post B.inclusion).map t) ((Over.post B.inclusion).map s) π π) :
    ∃ (m : U ⟶ U') (e : F ≅ yoneda.obj U'),
      (Over.post B.inclusion).map m = π ∧ f ≫ e.hom = yoneda.map m := by
  obtain ⟨hR', hU', ⟨hF'⟩⟩ := isCoequalizer_of_surjectiveEtale B S hS f t s hR hF hsurj hetale
  obtain ⟨_, ⟨hM⟩⟩ := nonempty_isColimit_yonedaToPoints B S hS hR' hU' π hπ
  let e := IsColimit.coconePointUniqueUpToIso hF' hM
  have he : f ≫ ((sheafToPresheaf _ (Type u)).mapIso e).hom = yonedaToPoints B S hS π :=
    congrArg (fun h ↦ h.hom)
      (IsColimit.comp_coconePointUniqueUpToIso_hom hF' hM WalkingParallelPair.one)
  refine ⟨(Over.post B.inclusion).preimage π,
    (sheafToPresheaf _ (Type u)).mapIso e ≪≫ DCAG.Groupoids.pointsYonedaIso (Over.post B.inclusion)
      U',
    Functor.map_preimage _ _, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, he]
  exact (Category.assoc _ _ _).trans (pointsYonedaIso_inv_comp (Over.post B.inclusion) π)

/-- An equivalence relation remains one under transport along equalities. -/
theorem isEquivalenceRelation_eqToHom_conj {C : Type*} [Category C] {R U R' U' : C}
    (hR : R' = R) (hU : U = U') (p₁ p₂ : R ⟶ U) [IsEquivalenceRelation p₁ p₂] :
    IsEquivalenceRelation (eqToHom hR ≫ p₁ ≫ eqToHom hU) (eqToHom hR ≫ p₂ ≫ eqToHom hU) := by
  subst hR
  subst hU
  simpa using ‹IsEquivalenceRelation p₁ p₂›

/-- A finite locally free equivalence relation given by a groupoid of affine schemes has an affine
quotient. -/
private theorem exists_quotient_of_groupoidScheme {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [DCAG.Morphisms.IsFiniteLocallyFree G.source.left]
    [DCAG.Morphisms.IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] :
    ∃ (A : Type u) (_ : CommRing A) (g : Spec (.of A) ⟶ S) (π : G.objects ⟶ Over.mk g),
      (Spec (CommRingCat.of A)).size ≤ G.objects.left.size ∧
        DCAG.Morphisms.IsFiniteLocallyFree π.left ∧ Surjective π.left ∧
        IsPullback G.target G.source π π := by
  refine ⟨invariantRing G, inferInstance, (AlgebraicGeometry.quotientBaseMap G).val,
    AlgebraicGeometry.quotientProjection G, ?_,
    GroupoidScheme.isFiniteLocallyFree_objectsToInvariantSpectrum G,
    ⟨GroupoidScheme.surjective_objectsToInvariantSpectrum G⟩,
    AlgebraicGeometry.isPullback_quotientProjection G⟩
  rw [Scheme.size_Spec, Scheme.size_of_isAffine G.objects.left]
  exact max_le_max le_rfl (Cardinal.mk_le_of_injective Subtype.val_injective)

/-- A finite locally free equivalence relation on an affine scheme has an affine quotient. -/
@[sga "3 V 7.1" "special case"]
theorem exists_quotient_of_isFiniteLocallyFree_relation (S : Scheme.{u}) {R U : Over S}
    (t s : R ⟶ U) [IsAffine U.left] [IsAffine R.left]
    [DCAG.Morphisms.IsFiniteLocallyFree s.left]
    [DCAG.Morphisms.IsFiniteLocallyFree t.left]
    [IsEquivalenceRelation t s] :
    ∃ (A : Type u) (_ : CommRing A) (g : Spec (.of A) ⟶ S) (π : U ⟶ Over.mk g),
      (Spec (CommRingCat.of A)).size ≤ U.left.size ∧
        DCAG.Morphisms.IsFiniteLocallyFree π.left ∧ Surjective π.left ∧
        IsPullback t s π π := by
  let j : DCAG.Groupoids.PreRelation R U := prod.lift t s
  have ht : j.target = t := prod.lift_fst t s
  have hs : j.source = s := prod.lift_snd t s
  have : IsEquivalenceRelation j.target j.source := by rwa [ht, hs]
  obtain ⟨G, ⟨ho, ha, hsG, htG⟩, -⟩ := existsUnique_groupoidScheme_of_isEquivalenceRelation j
  rw [hs] at hsG
  rw [ht] at htG
  subst ho ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hsG htG
  subst hsG htG
  exact exists_quotient_of_groupoidScheme G

/-! ### Rings under a field along a faithfully flat finite morphism -/

/-- If `Spec k ⟶ Spec A` is finite, flat and surjective with `k` a field, then `A` is a field and
`k` a finite extension of it. -/
theorem exists_algebra_isField_of_isFinite_flat_surjective {A : Type u} [CommRing A]
    (k : Type u) [Field k] (ψ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hfin : _root_.AlgebraicGeometry.IsFinite ψ) (hflat : Flat ψ) (hsurj : Surjective ψ) :
    ∃ (_ : Algebra A k) (_ : Module.Finite A k), IsField A ∧
      ψ = Spec.map (CommRingCat.ofHom (algebraMap A k)) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ψ
  let instAlg : Algebra A k := φ.hom.toAlgebra
  have hφ' : φ = CommRingCat.ofHom (algebraMap A k) :=
    CommRingCat.hom_ext (RingHom.algebraMap_toAlgebra φ.hom).symm
  have hFin : _root_.AlgebraicGeometry.IsFinite (Spec.map φ) := by rw [hφ]; exact hfin
  let instFinite : Module.Finite A k :=
    (_root_.AlgebraicGeometry.IsFinite.SpecMap_iff φ).mp hFin
  let instFF : Module.FaithfullyFlat A k := by
    refine RingHom.faithfullyFlat_algebraMap_iff.mp ?_
    simpa [RingHom.algebraMap_toAlgebra] using
      (flat_and_surjective_SpecMap_iff φ).mp
        ⟨by rw [hφ]; exact hflat, by rw [hφ]; exact hsurj⟩
  have _ : Algebra.IsIntegral A k := Algebra.IsIntegral.of_finite A k
  refine ⟨instAlg, instFinite, isField_of_isIntegral_of_isField
    (FaithfulSMul.algebraMap_injective A k) (Field.toIsField k), ?_⟩
  rw [← hφ', hφ]

end AlgebraicGeometry.Space

end
