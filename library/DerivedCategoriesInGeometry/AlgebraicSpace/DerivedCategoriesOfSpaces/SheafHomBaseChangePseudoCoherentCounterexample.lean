/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SheafHomBaseChangePseudoCoherentCounterexample.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IdentityMorphismProperties
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePseudoCoherentSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeCoefficients
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedSheafHomQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Injective
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor

/-!
# The derived internal Hom into the structure sheaf of an affine scheme

Let `x` be an element of a ring `R` with `x² = 0` whose annihilator is `x R`, as `2` in `ℤ/4`. Then
`R/x` has a periodic free resolution. For a pseudo-coherent complex `F` on an affine scheme, the
cohomology of `RHom(F, 𝒪)` in degree `q` vanishes if and only if every morphism `F ⟶ 𝒪[q]` does.

## Main definitions

* `periodic`, `resolution`: the periodic complex of `x`, and the projective resolution of `R/x`.

## Main results

* `quasiIso_augmentation`: the periodic complex is a resolution of `R/x`.
* `isZero_homology_sheafHom_iff`: the cohomology of `RHom(F, 𝒪)`.

## References

* [Stacks Project, Tag 08JQ](https://stacks.math.columbia.edu/tag/08JQ)
* [Stacks Project, Tag 0DKI](https://stacks.math.columbia.edu/tag/0DKI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### The ring: a periodic free resolution and self-injectivity -/

section Ring

variable {R : Type u} [CommRing R] (x : R)

/-- The complex `⋯ ⟶ R ⟶ R ⟶ R` whose differentials are multiplication by `x`, for `x² = 0`. -/
def periodic (hx : x * x = 0) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun _ => ModuleCat.of R R) (fun _ => x • 𝟙 (ModuleCat.of R R)) (fun _ => by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, hx, zero_smul])

/-- The differentials of `periodic x hx` are multiplication by `x`. -/
theorem periodic_d (hx : x * x = 0) (n : ℕ) :
    (periodic x hx).d (n + 1) n = x • 𝟙 (ModuleCat.of R R) := by
  simp [periodic]

/-- The quotient `R/x` as an `R`-module. -/
abbrev quot : ModuleCat.{u} R := ModuleCat.of R (R ⧸ Ideal.span {x})

/-- The quotient map `R ⟶ R/x`. -/
def reduce : ModuleCat.of R R ⟶ quot x := ModuleCat.ofHom (Submodule.mkQ (Ideal.span {x}))

/-- The first differential of `periodic x hx` followed by the quotient map `R ⟶ R/x` is zero. -/
theorem periodic_d_comp_reduce (hx : x * x = 0) :
    (periodic x hx).d 1 0 ≫ reduce x = 0 := by
  rw [periodic_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  change (Submodule.Quotient.mk (x * (show R from r)) : R ⧸ Ideal.span {x}) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Ideal.mul_mem_right (show R from r) _ (Ideal.mem_span_singleton_self x))

/-- The map from the periodic complex to `R/x` in degree zero. -/
def augmentation (hx : x * x = 0) :
    periodic x hx ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj (quot x) :=
  (ChainComplex.toSingle₀Equiv (periodic x hx) (quot x)).symm
    ⟨reduce x, periodic_d_comp_reduce x hx⟩

/-- The map `augmentation x hx` is the quotient map `R ⟶ R/x` in degree zero. -/
theorem augmentation_f_zero (hx : x * x = 0) : (augmentation x hx).f 0 = reduce x :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

variable {x} in
/-- If the annihilator of `x` is contained in `x R`, then the periodic complex is exact in positive
degrees. -/
theorem periodic_exactAt_succ (hx : x * x = 0)
    (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r) (m : ℕ) :
    (periodic x hx).ExactAt (m + 1) := by
  rw [HomologicalComplex.exactAt_iff' (periodic x hx) (m + 2) (m + 1) m (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro r hr
  change ((periodic x hx).d (m + 1) m).hom r = 0 at hr
  rw [periodic_d] at hr
  change x • r = 0 at hr
  obtain ⟨s, hs⟩ := hker r hr
  refine ⟨s, ?_⟩
  change ((periodic x hx).d (m + 2) (m + 1)).hom s = r
  rw [periodic_d]
  exact hs

variable {x} in
/-- If the annihilator of `x` is contained in `x R`, then the periodic complex is a free resolution
of `R/x`. -/
theorem quasiIso_augmentation (hx : x * x = 0)
    (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r) : QuasiIso (augmentation x hx) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff]
        intro r hr
        change ((augmentation x hx).f 0).hom r = 0 at hr
        rw [augmentation_f_zero] at hr
        change (Submodule.Quotient.mk r : R ⧸ Ideal.span {x}) = 0 at hr
        obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 hr)
        refine ⟨s, ?_⟩
        change ((periodic x hx).d 1 0).hom s = r
        rw [periodic_d]
        change x * s = r
        rw [mul_comm, hs]
      · change Epi ((augmentation x hx).f 0)
        rw [augmentation_f_zero]
        exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
    all_goals rfl
  | succ m =>
    rw [quasiIsoAt_iff_exactAt']
    · exact periodic_exactAt_succ hx hker m
    · exact ChainComplex.exactAt_succ_single_obj _ _

/-- The periodic projective resolution of `R/x`. -/
def resolution (hx : x * x = 0) (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r) :
    ProjectiveResolution (quot x) where
  complex := periodic x hx
  projective := fun _ => ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{u + 1} R)
  π := augmentation x hx
  quasiIso := quasiIso_augmentation hx hker

end Ring

/-! ### Cohomology of `R𝓗om(F, 𝒪)` on an affine representable algebraic space -/

section Affine

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- The algebraic space of the scheme `U`. -/
abbrev space : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩

/-- The structure sheaf in degree zero, as a complex. -/
abbrev structureComplex :
    CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U))) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
    (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U)))

/-- The terms of `structureComplex U` are quasi-coherent. -/
theorem isQuasicoherentOnSite_structureComplex_X (n : ℤ) :
    ((structureComplex U).X n).IsQuasicoherentOnSite := by
  by_cases hn : n = 0
  · subst hn
    exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm ≪≫
        (representedAffineAssociatedObjUnitIso B S hS U).symm).symm
      (isQuasicoherentOnSite_representedAffineAssociated_obj B S hS U _)
  · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n hn)

/-- The structure sheaf in degree zero is in `D^+_QCoh`. -/
theorem derivedCategoryBPlus_structureDerived :
    DerivedCategoryB.derivedCategoryBPlus
      (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U)))
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS (space U).1 (space U).2).O)))
      (structureDerived (space U)) :=
  ⟨⟨0, fun i hi => (DerivedCategory.Q.obj (structureComplex U)).isZero_of_isGE 0 i hi⟩,
    qcohDerived_Q_obj_of_isQuasicoherentOnSite (structureComplex U)
      (isQuasicoherentOnSite_structureComplex_X U)⟩

/-- An `R`-module is zero if and only if every map from `R` to it is zero. -/
theorem isZero_iff_subsingleton_hom_of_self {R : Type u} [CommRing R] (H : ModuleCat.{u} R) :
    IsZero H ↔ Subsingleton (ModuleCat.of R R ⟶ H) := by
  refine ⟨fun h => ⟨fun a b => h.eq_of_tgt a b⟩, fun h => ?_⟩
  have key (a : H) : a = (ModuleCat.ofHom (LinearMap.toSpanSingleton R H a)).hom 1 := by simp
  have : Subsingleton H := ⟨fun a b => by
    rw [key a, key b, Subsingleton.elim (ModuleCat.ofHom (LinearMap.toSpanSingleton R H a))
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R H b))]⟩
  exact ModuleCat.isZero_of_subsingleton H

/-- For `R = Γ(U, 𝒪)`, the maps `R[-q] ⟶ RΓ(U, RHom(F, 𝒪))` are the maps `F ⟶ 𝒪[q]`. -/
private def singleHomSectionsSheafHomEquiv
    (F : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U))))
    (q : ℤ) :
    ((DerivedCategory.singleFunctor _ q).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⟶
      (representedAffineDerivedSections B S hS U).obj
        (((smallEtaleDerivedSheafHom B S hS (space U)).obj (op F)).obj
          (structureDerived (space U)))) ≃
      (F ⟶ (structureDerived (space U))⟦q⟧) :=
  let T := (smallEtaleDerivedTensor B S hS (space U)).flip.obj F
  let : T.CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS (space U)).commShift₂.commShiftFlipObj F
  let O := structureDerived (space U)
  let eO : (DerivedCategory.singleFunctor _ q).obj
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U))) ≅ O⟦-q⟧ :=
    (((DerivedCategory.singleFunctors _).shiftIso (-q) q 0 (by lia)).app _).symm
  let eT : T.obj (O⟦-q⟧) ≅ F⟦-q⟧ :=
    (T.commShiftIso (-q)).app O ≪≫
      (shiftFunctor _ (-q)).mapIso
        ((smallEtaleDerivedTensorProduct B S hS (space U)).leftUnitor.app F)
  ((representedAffineDerivedAdjunction B S hS U).homEquiv _ _).symm.trans <|
    ((representedAffineDerivedAssociatedSingleUnitIso B S hS U q).homCongr (Iso.refl _)).trans <|
    (eO.homCongr (Iso.refl _)).trans <|
    ((smallEtaleDerivedTensorSheafHomAdjunction B S hS (space U) F).homEquiv _ _).symm.trans <|
    (eT.homCongr (Iso.refl O)).trans <|
    (shiftEquiv' _ (-q) q (by lia)).toAdjunction.homEquiv F O

/-- Let `F` be a pseudo-coherent complex on an affine scheme. The cohomology of `RHom(F, 𝒪)` in
degree `q` vanishes if and only if every morphism `F ⟶ 𝒪[q]` is zero. -/
theorem isZero_homology_sheafHom_iff
    (F : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U))))
    (hF : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS (space U).1 (space U).2) F)
    (q : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ q).obj
      (((smallEtaleDerivedSheafHom B S hS (space U)).obj (op F)).obj
        (structureDerived (space U)))) ↔
      Subsingleton (F ⟶ (structureDerived (space U))⟦q⟧) := by
  set K := ((smallEtaleDerivedSheafHom B S hS (space U)).obj (op F)).obj
    (structureDerived (space U))
  have hK : QcohDerived B S hS (space U) K :=
    qcohDerived_smallEtaleDerivedSheafHom_of_isPseudoCoherent (space U) F _ hF
      (derivedCategoryBPlus_structureDerived U)
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U K hK
  let adj := representedAffineDerivedAdjunction B S hS U
  let N := (representedAffineDerivedSections B S hS U).obj K
  let R₀ := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  have : Projective R₀ := ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{u + 1} _)
  let e₁ : (DerivedCategory.homologyFunctor _ q).obj K ≅
      (representedAffineAssociated B S hS U).obj ((DerivedCategory.homologyFunctor _ q).obj N) :=
    (DerivedCategory.homologyFunctor _ q).mapIso (asIso (adj.counit.app K)).symm ≪≫
      ((representedAffineAssociated B S hS U).mapDerivedCategoryHomologyIso q).app N
  have h₁ : IsZero ((DerivedCategory.homologyFunctor _ q).obj K) ↔
      IsZero ((DerivedCategory.homologyFunctor _ q).obj N) := by
    have := (representedAffineAssociatedFullyFaithful B S hS U).faithful
    exact ⟨fun h => isZero_of_faithful (representedAffineAssociated B S hS U) (h.of_iso e₁.symm),
      fun h => ((representedAffineAssociated B S hS U).map_isZero h).of_iso e₁⟩
  rw [h₁, isZero_iff_subsingleton_hom_of_self,
    ← (DerivedCategory.homologyFromSingleAddEquiv R₀ N q).toEquiv.subsingleton_congr]
  exact (singleHomSectionsSheafHomEquiv U F q).subsingleton_congr

end Affine

end AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample

end
