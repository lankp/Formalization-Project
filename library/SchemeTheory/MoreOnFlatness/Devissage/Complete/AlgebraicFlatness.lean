/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraicFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothLocusAffine
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.SpecTranslation
public import SchemeTheory.MoreOnFlatness.Flat.DevissageProjectiveStages
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.ModuleIsoFlatness
public import SchemeTheory.MorphismsOfSchemes.Flat.AffineComparison
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationExtension

/-!
# Finite presentation and flatness from a complete dévissage

Let $A$ be a local ring, let $X$ be an affine scheme locally of finite presentation over
$\operatorname{Spec} A$ and let $F$ be a quasi-coherent $\mathcal O_X$-module of finite type. If $F$
has a complete dévissage at a point over the closed point and is flat over $\operatorname{Spec} A$
there, then $F$ is of finite presentation and flat over $\operatorname{Spec} A$.

## Main results

* `AlgebraicGeometry.isFinitePresentation_isFlatOver_of_completeDevissageAt`: the statement above
* `AlgebraicGeometry.isFinitePresentation_isFlatOver_of_surjective_etale_pullback`: descent of
  finite presentation and flatness along a surjective étale morphism
* `AlgebraicGeometry.isAffine_source_of_devissageChain`: the source of a nonempty complete dévissage
  is affine
* `AlgebraicGeometry.isFinitePresentation_of_isZero`, `AlgebraicGeometry.isFlatOver_of_isZero`: a
  zero module is of finite presentation and flat

## References

* [Stacks Project, Tag 05I4](https://stacks.math.columbia.edu/tag/05I4)
* [Stacks Project, Tag 05B0](https://stacks.math.columbia.edu/tag/05B0)
* [Stacks Project, Tag 02JZ](https://stacks.math.columbia.edu/tag/02JZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Every section of a zero module is zero. -/
lemma eq_zero_of_isZero_apply {X : Scheme.{u}} {F : X.Modules} (h : IsZero F)
    (W : Opens X) (w : F.val.presheaf.obj (op W)) : w = 0 :=
  congrArg (fun φ : F ⟶ F ↦ (ModuleCat.Hom.hom (φ.val.app (op W))) w) (h.eq_of_src (𝟙 F) 0)

/-- The stalks of a zero module are zero. -/
lemma subsingleton_moduleStalk_of_isZero {X : Scheme.{u}} {F : X.Modules} (h : IsZero F)
    (x : X) :
    Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x) := by
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  obtain ⟨U, hU, s, hs⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) F.val.presheaf a
  rw [← hs, eq_zero_of_isZero_apply h U s, map_zero]

/-- A zero module is of finite presentation. -/
theorem isFinitePresentation_of_isZero {X : Scheme.{u}} (F : X.Modules) (h : IsZero F) :
    F.IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso h.isoZero.symm
    (isFinitePresentation_zero X)

/-- A zero module is flat. -/
private theorem flat_of_subsingleton (R M : Type*) [CommRing R] [AddCommGroup M] (m : Module R M)
    (h : Subsingleton M) : Module.Flat R M :=
  Module.Flat.of_free

/-- A module whose stalks are zero is flat over every base. -/
theorem isFlatOver_of_subsingleton_stalks {X Y : RingedSpace.{u}} (g : X ⟶ Y)
    (F : SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf))
    (h : ∀ x : X,
      Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x)) :
    IsFlatOver g F := fun x ↦ flat_of_subsingleton _ _ _ (h x)

/-- A zero module is flat over every base. -/
theorem isFlatOver_of_isZero {X Y : Scheme.{u}} (g : X ⟶ Y) (F : X.Modules) (h : IsZero F) :
    IsFlatOver g.toLRSHom.toShHom F :=
  isFlatOver_of_subsingleton_stalks _ F fun x ↦ subsingleton_moduleStalk_of_isZero h x

/-- The source of a nonempty complete dévissage is affine. -/
lemma isAffine_source_of_devissageChain {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType}
    (C : DevissageChain s X f F hl hq ht) : IsAffine X := by
  cases C with
  | last stage _ => exact stage.oneStep.affine_X
  | more stage _ _ _ _ => exact stage.oneStep.affine_X

/-- If the inverse image of a quasi-coherent module under a surjective étale morphism is of finite
presentation and flat over the base, then so is the module ([Stacks, Tag 05B0], [Stacks, Tag 02JZ]).
-/
theorem isFinitePresentation_isFlatOver_of_surjective_etale_pullback
    {Y X S : Scheme.{u}} (e : Y ⟶ X) [Etale e] [Surjective e] (g : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent]
    (hfp : ((Scheme.Modules.pullback e).obj F).IsFinitePresentation)
    (hflat : IsFlatOver (e ≫ g).toLRSHom.toShHom ((Scheme.Modules.pullback e).obj F)) :
    F.IsFinitePresentation ∧ IsFlatOver g.toLRSHom.toShHom F := by
  refine ⟨?_, (isFlatOver_iff_modulePullback_isFlatOver e g F).mpr hflat⟩
  let C : X.Cover.{u} Scheme.fpqcPrecoverage :=
    Precoverage.ZeroHypercover.singleton e
      (Scheme.fppfPrecoverage_le_fpqcPrecoverage _ e.singleton_mem_fppfPrecoverage)
  exact isFinitePresentation_of_pullback_fpqcCover F C fun _ ↦ hfp

/-- A complete dévissage along `f` is one along every morphism equal to `f`. -/
lemma nonempty_completeDevissageAt_of_eq {X S : Scheme.{u}} {f f' : X ⟶ S} (hf : f = f')
    (F : X.Modules) (x : X) (hl : LocallyOfFiniteType f) (hl' : LocallyOfFiniteType f')
    (hq : F.IsQuasicoherent) (ht : F.IsFiniteType)
    (h : Nonempty (@CompleteDevissageAt X S f F x hl hq ht)) :
    Nonempty (@CompleteDevissageAt X S f' F x hl' hq ht) := by
  subst hf
  exact h

/-- Let `A → B` be a ring map. The quasi-coherent module of a `B`-module that is flat over `A` is
flat over `Spec A`. -/
@[ega "IV 2.1.2" "Sufficiency"]
theorem isFlatOver_spec_tilde_of_flat {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (N : ModuleCat.{u} B) [Algebra (A : Type u) (B : Type u)]
    [Module (A : Type u) (N : Type u)] [IsScalarTower (A : Type u) (B : Type u) (N : Type u)]
    (hφ : φ.hom = algebraMap (A : Type u) (B : Type u)) (hN : Module.Flat (A : Type u) N) :
    IsFlatOver (Spec.map φ).toLRSHom.toShHom (tilde N) := fun q ↦
  (isFlatOverAt_spec_tilde_iff_flat_localizedModule φ N hφ q).mpr inferInstance

/-- Let `A` be a local ring and let `Spec B → Spec A` be locally of finite presentation. If `Ñ` is
of finite type, has a complete dévissage at a point over the closed point and is flat over `Spec A`
there, then `Ñ` is of finite presentation and flat over `Spec A`. -/
theorem isFinitePresentation_isFlatOver_spec_tilde_of_completeDevissageAt
    {A : Type u} [CommRing A] [IsLocalRing A] {B : CommRingCat.{u}} (φ : CommRingCat.of A ⟶ B)
    [LocallyOfFinitePresentation (Spec.map φ)] (N : ModuleCat.{u} B) [(tilde N).IsFiniteType]
    (z : Spec B) (hz : Spec.map φ z = IsLocalRing.closedPoint A)
    (hD : Nonempty (CompleteDevissageAt (Spec.map φ) (tilde N) z))
    (hflat : IsFlatOverAt (Spec.map φ).toLRSHom.toShHom (tilde N) z) :
    (tilde N).IsFinitePresentation ∧ IsFlatOver (Spec.map φ).toLRSHom.toShHom (tilde N) := by
  have : Module.Finite (B : Type u) (N : Type u) := (tilde_isFiniteType_iff N).mp ‹_›
  let : Algebra A (B : Type u) := φ.hom.toAlgebra
  have hφ : φ.hom = algebraMap A (B : Type u) := rfl
  have : Algebra.FinitePresentation A (B : Type u) :=
    RingHom.finitePresentation_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp ‹_›)
  let : Module A (N : Type u) := Module.compHom (N : Type u) φ.hom
  let : IsScalarTower A (B : Type u) (N : Type u) :=
    IsScalarTower.of_compHom A (B : Type u) (N : Type u)
  have hqA : (z.asIdeal).under A = IsLocalRing.maximalIdeal A :=
    congrArg PrimeSpectrum.asIdeal hz
  have : z.asIdeal.IsPrime := z.isPrime
  have hflatLoc : Module.Flat A (LocalizedModule z.asIdeal.primeCompl (N : Type u)) :=
    (isFlatOverAt_spec_tilde_iff_flat_localizedModule φ N hφ z).mp hflat
  obtain ⟨D⟩ := Module.nonempty_completeDevissageAt_of_tilde A B N z hD
  have : Module.FinitePresentation (B : Type u) (N : Type u) :=
    D.finitePresentation_of_flat hqA hflatLoc
  have : Module.Free A (N : Type u) := D.free_of_flat hqA hflatLoc
  exact ⟨(tilde_isFinitePresentation_iff N).mpr inferInstance,
    isFlatOver_spec_tilde_of_flat φ N hφ inferInstance⟩

/-- The preceding statement for a quasi-coherent module of finite type on a spectrum over `Spec A`.
-/
theorem isFinitePresentation_isFlatOver_spec_of_completeDevissageAt
    {A : Type u} [CommRing A] [IsLocalRing A] {R : CommRingCat.{u}}
    (g : Spec R ⟶ Spec (.of A)) [LocallyOfFinitePresentation g]
    (F : (Spec R).Modules) [F.IsQuasicoherent] [F.IsFiniteType] (z : Spec R)
    (hz : g z = IsLocalRing.closedPoint A)
    (hD : Nonempty (CompleteDevissageAt g F z))
    (hflat : IsFlatOverAt g.toLRSHom.toShHom F z) :
    F.IsFinitePresentation ∧ IsFlatOver g.toLRSHom.toShHom F := by
  obtain ⟨N, ⟨eN⟩⟩ : (tilde.functor R).essImage F := by
    rw [essImage_tilde]
    exact inferInstanceAs F.IsQuasicoherent
  have : (tilde N).IsFiniteType := SheafOfModules.isFiniteType_of_iso eN.symm ‹_›
  let φ : CommRingCat.of A ⟶ R := Spec.preimage g
  have hφmap : Spec.map φ = g := Spec.map_preimage g
  have : LocallyOfFinitePresentation (Spec.map φ) := hφmap ▸ ‹_›
  have hD₁ : Nonempty (CompleteDevissageAt g (tilde N) z) := by
    obtain ⟨D⟩ := hD
    exact ⟨D.ofModuleIso eN⟩
  have hclosed : Spec.map φ z = IsLocalRing.closedPoint A := by rwa [hφmap]
  have hflat₁ : IsFlatOverAt (Spec.map φ).toLRSHom.toShHom (tilde N) z := by
    rw [hφmap]
    exact isFlatOverAt_of_moduleIso g.toLRSHom.toShHom eN.symm z hflat
  obtain ⟨hfpN, hflatN⟩ := isFinitePresentation_isFlatOver_spec_tilde_of_completeDevissageAt
    φ N z hclosed (nonempty_completeDevissageAt_of_eq hφmap.symm (tilde N) z _ _ _ _ hD₁)
    hflat₁
  refine ⟨(SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso eN hfpN, ?_⟩
  refine isFlatOver_of_moduleIso g.toLRSHom.toShHom eN ?_
  rwa [← hφmap]

/-- Let `A` be a local ring, let `X` be an affine scheme locally of finite presentation over
`Spec A` and let `F` be a quasi-coherent `𝒪_X`-module of finite type. If `F` has a complete
dévissage at a point over the closed point and is flat over `Spec A` there, then `F` is of finite
presentation and flat over `Spec A`. -/
@[stacks 05I4 "for schemes"]
theorem isFinitePresentation_isFlatOver_of_completeDevissageAt
    {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}} [IsAffine X]
    (g : X ⟶ Spec (.of A)) [LocallyOfFinitePresentation g]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (z : X)
    (hz : g z = IsLocalRing.closedPoint A)
    (hD : Nonempty (CompleteDevissageAt g F z))
    (hflat : IsFlatOverAt g.toLRSHom.toShHom F z) :
    F.IsFinitePresentation ∧ IsFlatOver g.toLRSHom.toShHom F := by
  let e : (Spec Γ(X, ⊤) : Scheme.{u}) ≅ X := X.isoSpec.symm
  let z₁ : (Spec Γ(X, ⊤) : Scheme.{u}) := e.inv z
  have hez : e.hom z₁ = z := congrArg (fun k : X ⟶ X ↦ k z) e.inv_hom_id
  have : LocallyOfFinitePresentation (e.hom ≫ g) := inferInstance
  have : ((Scheme.Modules.pullback e.hom).obj F).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback e.hom F inferInstance
  have : ((Scheme.Modules.pullback e.hom).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType e.hom.toLRSHom.toShHom F
  have hz₁ : (e.hom ≫ g) z₁ = IsLocalRing.closedPoint A := by
    change g (e.hom z₁) = _
    rw [hez, hz]
  have hD₁ : Nonempty (CompleteDevissageAt (e.hom ≫ g) ((Scheme.Modules.pullback e.hom).obj F)
      z₁) := by
    obtain ⟨D⟩ := hD
    exact ⟨CompleteDevissageAt.ofSourceIso e rfl (Iso.refl _) hez D⟩
  have hflat₁ : IsFlatOverAt (e.hom ≫ g).toLRSHom.toShHom
      ((Scheme.Modules.pullback e.hom).obj F) z₁ := by
    refine (isFlatOverAt_iff_modulePullback_isFlatOverAt e.hom g F z₁ ?_).mp ?_
    · exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
        (Arrow.isoMk (Iso.refl _) (Iso.refl _))).mpr (RingHom.Flat.of_bijective
          (f := (e.hom.stalkMap z₁).hom) (ConcreteCategory.bijective_of_isIso _))
    · rwa [hez]
  obtain ⟨hfp, hflat'⟩ := isFinitePresentation_isFlatOver_spec_of_completeDevissageAt
    (e.hom ≫ g) _ z₁ hz₁ hD₁ hflat₁
  exact isFinitePresentation_isFlatOver_of_surjective_etale_pullback e.hom g F hfp hflat'

end AlgebraicGeometry

end
