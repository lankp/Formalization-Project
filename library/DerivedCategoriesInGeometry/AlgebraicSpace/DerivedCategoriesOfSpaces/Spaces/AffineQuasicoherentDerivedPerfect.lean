/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineQuasicoherentDerivedPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardOfSupportedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Perfect objects on an affine representable algebraic space

Let `U` be an affine scheme in the big fppf site over `S`, with ring of global functions `R`, let
`Φ : D(R) ⥤ D(𝒪_U)` be the derived associated-module functor on the algebraic space that `U`
represents, and let `RΓ` be its right adjoint.  The functor `Φ` takes perfect objects to perfect
objects, and `RΓ` takes objects represented by strictly perfect complexes to perfect objects.

## Main results

* `AlgebraicGeometry.RingedSite.isPerfect_Q_obj_of_isStrictlyPerfect`
* `AlgebraicGeometry.Space.isPerfect_representedAffineDerivedAssociated_obj`
* `AlgebraicGeometry.Space.isPerfect_representedAffineDerivedSections_obj_of_isStrictlyPerfect`

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 0657](https://stacks.math.columbia.edu/tag/0657)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
variable [HasSheafify X.J AddCommGrpCat.{w}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]

omit [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})] in
/-- A strictly perfect complex is perfect. -/
theorem isPerfectComplex_of_isStrictlyPerfect
    (P : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hP : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf X.O) P) :
    X.IsPerfectComplex P := fun _ ↦ ⟨⊤, by simp, fun V _ _ ↦
  have := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits
    (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O) V
  ⟨X.restrictComplex P V, SheafOfModules.isStrictlyPerfect_map
    (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V)
    (DCAG.SheafOfModules.overFunctorUnitIso _ V).symm hP, 𝟙 _, inferInstance⟩⟩

omit [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})] in
/-- A strictly perfect complex represents a perfect object of the derived category. -/
theorem isPerfect_Q_obj_of_isStrictlyPerfect
    [HasDerivedCategory.{d} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
    (P : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hP : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf X.O) P) :
    X.IsPerfect (DerivedCategory.Q.obj P) :=
  ⟨P, isPerfectComplex_of_isStrictlyPerfect X P hP, ⟨Iso.refl _⟩⟩

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

section Associated

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

/-! ### Perfect objects of `D(R)` go to perfect objects -/

/-- For a perfect object `M` of `D(R)`, the object `Φ(M)` is represented by a strictly perfect
complex. -/
theorem exists_isStrictlyPerfect_iso_representedAffineDerivedAssociated_obj
    (M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))
    (hM : DCAG.Perfect.IsPerfect M) :
    ∃ P : CochainComplex (Modules.{u, u} B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)) ℤ,
      IsStrictlyPerfect.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
          (isAlgebraicSpace_yoneda B S hS U)).O)) P ∧
      Nonempty ((representedAffineDerivedAssociated B S hS U).obj M ≅
        DerivedCategory.Q.obj P) := by
  obtain ⟨P, a, b, hGE, hLE, hfin, hproj, ⟨e⟩⟩ := hM
  exact ⟨_, isStrictlyPerfect_representedAffineAssociated_mapHomologicalComplex B S hS U P a b
    hGE hLE hfin hproj, ⟨(representedAffineDerivedAssociated B S hS U).mapIso e ≪≫
      (representedAffineAssociated B S hS U).mapDerivedCategoryFactors.app P⟩⟩

/-- The functor `Φ` takes perfect objects of `D(R)` to perfect objects of `D(𝒪_U)`. -/
theorem isPerfect_representedAffineDerivedAssociated_obj
    (M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))
    (hM : DCAG.Perfect.IsPerfect M) :
    (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).IsPerfect
      ((representedAffineDerivedAssociated B S hS U).obj M) := by
  obtain ⟨P, hP, ⟨e⟩⟩ :=
    exists_isStrictlyPerfect_iso_representedAffineDerivedAssociated_obj B S hS U M hM
  exact RingedSite.IsPerfect.of_iso _
    (RingedSite.isPerfect_Q_obj_of_isStrictlyPerfect _ P hP) e.symm

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
/-- A strictly perfect complex is bounded. -/
theorem exists_isStrictlyGE_isStrictlyLE_of_isStrictlyPerfect
    (P : CochainComplex (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) ℤ)
    (hP : IsStrictlyPerfect.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O)) P) :
    ∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b := by
  obtain ⟨b, hb⟩ := hP.bounded.bddAbove
  obtain ⟨a, ha⟩ := hP.bounded.bddBelow
  refine ⟨a, b, (CochainComplex.isStrictlyGE_iff P a).2 fun i hi ↦ ?_,
    (CochainComplex.isStrictlyLE_iff P b).2 fun i hi ↦ ?_⟩
  · by_contra h
    exact absurd (ha h) (by lia)
  · by_contra h
    exact absurd (hb h) (by lia)

/-! ### Strictly perfect objects go to perfect objects of `D(R)` -/

section Sections

variable {B S hS U}

/-- The module `𝒪^n` is the associated module of `R^n`. -/
def representedAffineAssociatedSigmaUnitIso (n : ℕ) :
    (representedAffineAssociated B S hS U).obj (∐ (fun _ : ULift.{u} (Fin n) ↦
        ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) ≅
      SheafOfModules.free (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O)) (ULift.{u} (Fin n)) :=
  have : PreservesColimitsOfSize.{u, u} (representedAffineAssociated B S hS U) :=
    (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  haveI : HasFiniteBiproducts (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) := Abelian.hasFiniteBiproducts
  haveI : HasFiniteCoproducts (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) := hasFiniteCoproducts_of_hasFiniteBiproducts _
  haveI : HasColimitsOfShape (Discrete (ULift.{u} (Fin n))) (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) := hasColimitsOfShape_discrete _ _
  PreservesCoproduct.iso (representedAffineAssociated B S hS U) _ ≪≫
    Sigma.mapIso (fun _ ↦ representedAffineAssociatedObjUnitIso B S hS U)

/-- A natural transformation that is an isomorphism at `Y` is one at every retract of `Y`. -/
private theorem isIso_app_of_retract {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (τ : F ⟶ G) {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X) [IsIso (τ.app Y)] :
    IsIso (τ.app X) := by
  refine ⟨G.map i ≫ inv (τ.app Y) ≫ F.map r, ?_, ?_⟩
  · rw [← τ.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, h, F.map_id]
  · rw [Category.assoc, Category.assoc, τ.naturality, IsIso.inv_hom_id_assoc, ← G.map_comp, h,
      G.map_id]

/-- A direct summand `M` of a finite free `𝒪_U`-module is the associated module of `Γ(M)`, which is
a finite projective `R`-module. -/
theorem isIso_counit_app_and_finite_projective_of_isDirectSummandOfFiniteFree
    (M : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hM : IsDirectSummandOfFiniteFree.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O)) M) :
    IsIso ((representedAffineAssociatedAdjunction B S hS U).counit.app M) ∧
      Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        ((representedAffineSections B S hS U).obj M) ∧
      Module.Projective Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        ((representedAffineSections B S hS U).obj M) := by
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free _ _).1 hM
  have hff := representedAffineAssociatedFullyFaithful B S hS U
  have := hff.full
  have := hff.faithful
  let eF := representedAffineAssociatedSigmaUnitIso (B := B) (S := S) (hS := hS) (U := U) n
  have hF : IsIso ((representedAffineAssociatedAdjunction B S hS U).counit.app
      (SheafOfModules.free (ULift.{u} (Fin n)))) :=
    (representedAffineAssociatedAdjunction B S hS U).isIso_counit_app_of_iso eF.symm
  refine ⟨isIso_app_of_retract (representedAffineAssociatedAdjunction B S hS U).counit i r hir, ?_⟩
  -- the sections are a retract of `R^{⊕n}`
  let A := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  let N := ModuleCat.of A (DirectSum (ULift.{u} (Fin n)) fun _ ↦ A)
  let eN :
      (representedAffineSections B S hS U).obj (SheafOfModules.free (ULift.{u} (Fin n))) ≅ N :=
    (representedAffineSections B S hS U).mapIso eF.symm ≪≫
      (asIso ((representedAffineAssociatedAdjunction B S hS U).unit.app _)).symm ≪≫
      ModuleCat.coprodIsoDirectSum _
  let i' := ((representedAffineSections B S hS U).map i ≫ eN.hom).hom
  let r' := (eN.inv ≫ (representedAffineSections B S hS U).map r).hom
  have hir' : r'.comp i' = LinearMap.id := by
    have : ((representedAffineSections B S hS U).map i ≫ eN.hom) ≫
        (eN.inv ≫ (representedAffineSections B S hS U).map r) = 𝟙 _ := by
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, hir,
        CategoryTheory.Functor.map_id]
    exact congrArg ModuleCat.Hom.hom this
  exact ⟨Module.Finite.of_surjective r' fun x ↦ ⟨i' x, LinearMap.congr_fun hir' x⟩,
    Module.Projective.of_split i' r' hir'⟩

/-- An object of `D(𝒪_U)` represented by a strictly perfect complex is `Φ(N)` for a bounded complex
`N` of finite projective `R`-modules. -/
theorem exists_iso_representedAffineDerivedAssociated_of_isStrictlyPerfect
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (P : CochainComplex (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) ℤ)
    (hP : IsStrictlyPerfect.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O)) P)
    (e : E ≅ DerivedCategory.Q.obj P) :
    ∃ (N : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ) (a b : ℤ),
      N.IsStrictlyGE a ∧ N.IsStrictlyLE b ∧
      (∀ j, Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) (N.X j)) ∧
      (∀ j, Module.Projective Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) (N.X j)) ∧
      Nonempty (E ≅
        (representedAffineDerivedAssociated B S hS U).obj (DerivedCategory.Q.obj N)) := by
  let adj₀ := representedAffineAssociatedAdjunction B S hS U
  let Φ₀ := representedAffineAssociated B S hS U
  let Γ₀ := representedAffineSections B S hS U
  have h := fun j ↦ isIso_counit_app_and_finite_projective_of_isDirectSummandOfFiniteFree
    (P.X j) (hP.termDirectSummand j)
  let N := (Γ₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let c : (Φ₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj N ≅ P :=
    HomologicalComplex.Hom.isoOfComponents
      (fun j ↦ @asIso _ _ _ _ (adj₀.counit.app (P.X j)) (h j).1)
      (fun i j _ ↦ (adj₀.counit.naturality (P.d i j)).symm)
  obtain ⟨a, b, hGE, hLE⟩ := exists_isStrictlyGE_isStrictlyLE_of_isStrictlyPerfect B S hS U P hP
  exact ⟨N, a, b, (CochainComplex.isStrictlyGE_iff N a).2 fun j hj ↦
      Γ₀.map_isZero (P.isZero_of_isStrictlyGE a j hj),
    (CochainComplex.isStrictlyLE_iff N b).2 fun j hj ↦
      Γ₀.map_isZero (P.isZero_of_isStrictlyLE b j hj),
    fun j ↦ (h j).2.1, fun j ↦ (h j).2.2,
    ⟨e ≪≫ DerivedCategory.Q.mapIso c.symm ≪≫ (Φ₀.mapDerivedCategoryFactors.app N).symm⟩⟩

/-- If `E` in `D(𝒪_U)` is represented by a strictly perfect complex, then `RΓ(E)` is a perfect
object of `D(R)`. -/
theorem isPerfect_representedAffineDerivedSections_obj_of_isStrictlyPerfect
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (P : CochainComplex (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) ℤ)
    (hP : IsStrictlyPerfect.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O)) P)
    (e : E ≅ DerivedCategory.Q.obj P) :
    DCAG.Perfect.IsPerfect ((representedAffineDerivedSections B S hS U).obj E) := by
  obtain ⟨N, a, b, hGE, hLE, hfin, hproj, ⟨e'⟩⟩ :=
    exists_iso_representedAffineDerivedAssociated_of_isStrictlyPerfect E P hP e
  exact ⟨N, a, b, hGE, hLE, hfin, hproj, ⟨(representedAffineDerivedSections B S hS U).mapIso e' ≪≫
    (asIso ((representedAffineDerivedAdjunction B S hS U).unit.app
      (DerivedCategory.Q.obj N))).symm⟩⟩

end Sections

end Associated

end AlgebraicGeometry.Space
