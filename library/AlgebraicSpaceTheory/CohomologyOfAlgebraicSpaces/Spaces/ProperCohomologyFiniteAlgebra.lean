/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperCohomologyFiniteAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseChangeModuleOfAction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyNaturality
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFiniteAffine
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemEtalePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDirectImageChartEqualizer
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.ModulesOnSites.Sheaf.EndActionLift
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.TopologiesOnSchemes.BaseIdealMultiple

/-!
# Finiteness of cohomology over a finitely generated algebra

Let `X` be proper over an affine scheme with Noetherian ring `A`, `R` a finitely generated
`A`-algebra and `F` a quasi-coherent module on `X` with an action of `R`, of finite type over `𝒪_X`
and `R`. Then `Hⁱ(X, F)` is a finite `R`-module: `F` is the direct image of a coherent module on the
base change of `X` to `Spec R`.

## References

* [Stacks Project, Tag 08AT](https://stacks.math.columbia.edu/tag/08AT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SiteModules
open scoped IsMulCommutative

universe u

private theorem comp_comp_eq_of_comm {C : Type*} [Category C] {P Q R : C} {a : P ⟶ P}
    {b : P ⟶ Q} {c : Q ⟶ Q} {k : Q ⟶ R} {d : R ⟶ R} (h1 : a ≫ b = b ≫ c)
    (h2 : c ≫ k = k ≫ d) : a ≫ b ≫ k = b ≫ k ≫ d := by
  rw [reassoc_of% h1, h2]

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- The `R`-module structure on `G X` for an additive functor `G` to modules and an action of `R` on
`X`. -/
abbrev endActionModule {k : Type*} [Ring k] {R : Type*} [Semiring R] (G : C ⥤ ModuleCat k)
    [G.Additive] {X : C} (ρ : R →+* End X) : Module R (G.obj X) :=
  Module.compHom (G.obj X)
    ((ModuleCat.endRingEquiv (G.obj X)).toRingHom.comp
      ((DCAG.ModuleCatLift.mapEndRingHom G X).comp ρ))

/-- Let `R` act on `X ≅ Y`, and let `N` be a `k'`-module that is isomorphic to `G Y` as an abelian
group, compatibly with the actions of `R`. If `N` is finite over `R`, then so is `G X`. -/
theorem moduleFinite_endActionModule_of_iso {k k' R : Type*} [Ring k] [CommRing k']
    [CommRing R] (G : C ⥤ ModuleCat k) [G.Additive] {X Y : C} (ρ : R →+* End X) (e : X ≅ Y)
    (σ : R → End Y) (he : ∀ r, (ρ r).asHom ≫ e.hom = e.hom ≫ (σ r).asHom)
    (N : ModuleCat k') (κ : R →+* k')
    (τ : R → End N) (hτ : ∀ r y, (τ r).asHom.hom y = κ r • y)
    (D : (forget₂ (ModuleCat k') AddCommGrpCat).obj N ≅
      (forget₂ (ModuleCat k) AddCommGrpCat).obj (G.obj Y))
    (hD : ∀ r, (forget₂ (ModuleCat k') AddCommGrpCat).map (τ r).asHom ≫ D.hom =
      D.hom ≫ (forget₂ (ModuleCat k) AddCommGrpCat).map (G.map (σ r).asHom))
    [Module.Finite R ((ModuleCat.restrictScalars κ).obj N)] :
    letI := G.endActionModule ρ
    Module.Finite R (G.obj X) := by
  let := G.endActionModule ρ
  let I := (forget₂ (ModuleCat k) AddCommGrpCat).mapIso (G.mapIso e) ≪≫ D.symm
  have hI : ∀ r, (forget₂ (ModuleCat k) AddCommGrpCat).map (G.map (ρ r).asHom) ≫ I.hom =
      I.hom ≫ (forget₂ (ModuleCat k') AddCommGrpCat).map (τ r).asHom := by
    intro r
    have h1 := congrArg (fun φ ↦ (forget₂ (ModuleCat k) AddCommGrpCat).map (G.map φ)) (he r)
    simp only [Functor.map_comp] at h1
    have h2 : (forget₂ (ModuleCat k) AddCommGrpCat).map (G.map (σ r).asHom) ≫ D.inv =
        D.inv ≫ (forget₂ (ModuleCat k') AddCommGrpCat).map (τ r).asHom := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (hD r).symm
    simp only [I, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    exact (comp_comp_eq_of_comm h1 h2).trans (Category.assoc _ _ _).symm
  let Ψ : G.obj X ≃ₗ[R] (ModuleCat.restrictScalars κ).obj N :=
    { I.addCommGroupIsoToAddEquiv with
      map_smul' := fun r x ↦ (ConcreteCategory.congr_hom (hI r) x).trans (hτ r _) }
  exact Module.Finite.equiv Ψ.symm

/-- If `G X` is finite over `R'` acting through a surjective homomorphism `e : R' ⟶ R`, then it is
finite over `R`. -/
theorem moduleFinite_endActionModule_of_comp {k R R' : Type*} [Ring k] [CommRing R] [CommRing R']
    (G : C ⥤ ModuleCat k) [G.Additive] {X : C} (ρ : R →+* End X) (e : R' →+* R)
    (he : Function.Surjective e)
    (h : letI := G.endActionModule (ρ.comp e); Module.Finite R' (G.obj X)) :
    letI := G.endActionModule ρ
    Module.Finite R (G.obj X) := by
  let := G.endActionModule (ρ.comp e)
  let := G.endActionModule ρ
  have : RingHomSurjective e := ⟨he⟩
  let l : @LinearMap _ _ _ _ e (G.obj X) (G.obj X) _ _ (G.endActionModule (ρ.comp e))
      (G.endActionModule ρ) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (l.finite_iff_of_bijective Function.bijective_id).1 h

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] hasInjectiveResolutions_modules

/-- The functor `Hⁱ(X, -)` on modules. -/
abbrev spaceCohomology (X : AlgebraicSpaces B S hS) (i : ℕ) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ ModuleCat.{u + 1}
      ↥(GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) :=
  (globalSectionsFunctor.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O))).rightDerived i

/-- The cohomology of modules on `X` is linear over the global functions. -/
instance spaceCohomology_linear (X : AlgebraicSpaces B S hS) (p : ℕ) :
    Functor.Linear ↥(GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))
      (spaceCohomology B S hS X p) := by
  have := enoughInjectives_modules B S hS X.1 X.2
  exact DCAG.DerivedLinear.rightDerived_linear _ p

/-- Multiplication by a global function on a module induces multiplication by it on the cohomology.
-/
theorem spaceCohomology_map_globalSmul (X : AlgebraicSpaces B S hS)
    (σ : GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))
    (M : Modules.{u, u} B S hS X.1 X.2) (i : ℕ) :
    (spaceCohomology B S hS X i).map (globalSmul _ σ M) = σ • 𝟙 _ :=
  (congrArg (spaceCohomology B S hS X i).map (globalSmul_eq_smul_id _ σ M)).trans
    ((Functor.map_smul (spaceCohomology B S hS X i) σ (𝟙 M)).trans
      (congrArg (σ • ·) ((spaceCohomology B S hS X i).map_id M)))

/-- The isomorphism `F ≅ pr_* F'`, for the module `F'` on `W ×_V X` of an action of `Γ(W)` on `F`,
takes the action to multiplication by functions. -/
private theorem exists_iso_modulePushforward_moduleOfAction
    {V W : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] {X X' : AlgebraicSpaces B S hS}
    (p : X ⟶ schemeSpace V) (q : W ⟶ V) (F : Modules.{u, u} B S hS X.1 X.2)
    (ρ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) →+* End F)
    {pr' : X' ⟶ schemeSpace W} {pr : X' ⟶ X} (sq : IsPullback pr' pr (schemeSpaceMap q) p)
    (hrep : yoneda.relativelyRepresentable pr.hom) (hF : F.IsQuasicoherentOnSite)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F) :
    ∃ e : F ≅ (modulePushforward B S hS pr).obj (moduleOfAction B S hS pr' pr F ρ),
      ∀ r, (ρ r).asHom ≫ e.hom = e.hom ≫ (modulePushforward B S hS pr).map
        (globalSmul _ (pullbackFunction B S hS pr' r) (moduleOfAction B S hS pr' pr F ρ)) := by
  have := isIso_toPushforwardModuleOfAction B S hS p q F ρ hrep sq hF hρ
  refine ⟨asIso (toPushforwardModuleOfAction B S hS pr' pr F ρ hrep) ≪≫
    ((modulePushforwardChartIso B S hS pr hrep).app _).symm, fun r ↦ ?_⟩
  change (ρ r).asHom ≫ toPushforwardModuleOfAction B S hS pr' pr F ρ hrep ≫
      (modulePushforwardChartIso B S hS pr hrep).inv.app _ =
    (toPushforwardModuleOfAction B S hS pr' pr F ρ hrep ≫
      (modulePushforwardChartIso B S hS pr hrep).inv.app _) ≫ _
  exact (comp_comp_eq_of_comm
    (toPushforwardModuleOfAction_comp_globalSmul B S hS pr' pr F ρ hrep r).symm
    ((modulePushforwardChartIso B S hS pr hrep).inv.naturality _)).trans
    (Category.assoc _ _ _).symm

/-- An algebraic space that is proper over an affine scheme has a surjective affine étale chart. -/
private theorem exists_isAffine_isSurjective_of_isProper {V : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {X : AlgebraicSpaces B S hS}
    (p : X ⟶ schemeSpace V) (hp : IsProper B S hS p.hom) :
    ∃ U : SmallEtale B S hS X.1,
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U) ∧
        IsSurjective B S hS U.1.hom := by
  obtain ⟨U₀, f₀, het, hsurj⟩ := exists_affine_isSurjective_etaleChart B S hS X.1 X.2
    (isQuasiCompactSpace_source_of_isQuasiCompact B S hS (isAlgebraicSpace_yoneda B S hS V)
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS V inferInstance) hp.2.1.2)
  exact ⟨⟨CostructuredArrow.mk f₀, het⟩, U₀.property, hsurj⟩

/-- Let `W ⟶ V` be a morphism of affine schemes with `W` locally Noetherian, `X` proper over `V` and
`F` a quasi-coherent module on `X` with an action of `Γ(W)` that extends that of `Γ(V)`. If the
sections of `F` over each affine chart are finitely generated over the functions and `Γ(W)`, then
`Hⁱ(X, F)` is a finite `Γ(W)`-module. -/
theorem moduleFinite_cohomology_of_isProper_of_action
    {V W : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj W)]
    (q : W ⟶ V) {X : AlgebraicSpaces B S hS} (p : X ⟶ schemeSpace V)
    (hp : IsProper B S hS p.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (ρ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) →+* End F)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F)
    (hfin : ∀ U : SmallEtale B S hS X.1,
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U) →
      ∃ g : Finset (F.val.obj (op U)), Submodule.span (chartRing B S hS X.1 X.2 U)
        {x | ∃ r, ∃ y ∈ g, x = (ρ r).asHom.val.app (op U) y} = ⊤)
    (i : ℕ) :
    letI := (spaceCohomology B S hS X i).endActionModule ρ
    Module.Finite Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)
      ((spaceCohomology B S hS X i).obj F) := by
  let X' := pullback (schemeSpaceMap q) p
  let pr' : X' ⟶ schemeSpace W := pullback.fst _ _
  let pr : X' ⟶ X := pullback.snd _ _
  have sq : IsPullback pr' pr (schemeSpaceMap q) p := IsPullback.of_hasPullback _ _
  have hpr : IsAffineHom B S hS pr.hom :=
    IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ sq)
      (isAffineHom_yoneda_map B S hS q)
  have hrep := relativelyRepresentable_of_isAffineHom B S hS pr hpr
  have hpr' : IsProper B S hS pr'.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq.flip hp
  have hN := isNoetherian_of_isProper_toAffine B S hS W inferInstance pr' hpr'
  have : Fact (HasEtaleLocalProperty B S hS X'.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  obtain ⟨U, hU, hsurj⟩ := exists_isAffine_isSurjective_of_isProper B S hS p hp
  obtain ⟨g, hg⟩ := hfin U hU
  have hcoh := isCoherent_moduleOfAction B S hS p q F ρ sq hF hρ U hU hsurj g hg
  have hF' := isQuasicoherentOnSite_moduleOfAction B S hS pr' pr F ρ hF
  let F' := moduleOfAction B S hS pr' pr F ρ
  let s : ∀ r, F' ⟶ F' := fun r ↦ globalSmul _ (pullbackFunction B S hS pr' r) F'
  obtain ⟨e, he⟩ := exists_iso_modulePushforward_moduleOfAction B S hS p q F ρ sq hrep hF hρ
  have := moduleFinite_cohomology_of_isProper_of_isAffine B W pr' hpr' F' i
  have := enoughInjectives_modules B S hS X'.1 X'.2
  exact (spaceCohomology B S hS X i).moduleFinite_endActionModule_of_iso ρ e
    (fun r ↦ End.of ((modulePushforward B S hS pr).map (s r)))
    he ((spaceCohomology B S hS X' i).obj F') (pullbackRingHom B W pr')
    (fun r ↦ End.of ((spaceCohomology B S hS X' i).map (s r)))
    (fun r y ↦ congrArg (·.hom y) (spaceCohomology_map_globalSmul B S hS X' _ F' i))
    (cohomologyIsoOfIsAffineHom B S hS pr hpr F' hF' i)
    (fun r ↦ cohomologyIsoOfIsAffineHom_hom_naturality B S hS pr hpr (s r) hF' hF' i)

section AffineAlgebra

variable {V : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
  (A : Type u) [CommRing A] (α : A ≃+* Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))
  (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]

/-- The morphism `Spec R ⟶ V` for an algebra `R` over the ring `A` of the affine scheme `V`. -/
noncomputable def specAlgebraToAffine : Spec (.of R) ⟶ (BigFppfOver.toScheme B S hS).obj V :=
  Spec.map (CommRingCat.ofHom ((algebraMap A R).comp α.symm.toRingHom)) ≫
    ((BigFppfOver.toScheme B S hS).obj V).isoSpec.inv

include hS α in
/-- The scheme `Spec R` belongs to the site if `R` is a finitely generated `A`-algebra. -/
theorem contains_spec_of_isAffine : B.Contains (Spec (.of R)) := by
  have : LocallyOfFiniteType (specAlgebraToAffine B S hS A α R) := by
    have : (CommRingCat.ofHom ((algebraMap A R).comp α.symm.toRingHom)).hom.FiniteType :=
      RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance)
        (RingHom.FiniteType.of_surjective _ α.symm.surjective)
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom ((algebraMap A R).comp
        α.symm.toRingHom))) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 this
    exact inferInstanceAs (LocallyOfFiniteType (_ ≫ _))
  exact (Scheme.size_le_of_locallyOfFiniteType (specAlgebraToAffine B S hS A α R)).trans_lt
    V.left.2

/-- The scheme `Spec R` as an object of the site. -/
noncomputable abbrev specAlgebraObjectOver : BigFppfOver B S hS :=
  Over.mk (ObjectProperty.homMk (specAlgebraToAffine B S hS A α R ≫ B.inclusion.map V.hom) :
    B.obj (contains_spec_of_isAffine B S hS A α R) ⟶ B.obj hS)

/-- The morphism `Spec R ⟶ V` in the site. -/
noncomputable abbrev specAlgebraMapOver : specAlgebraObjectOver B S hS A α R ⟶ V :=
  Over.homMk (ObjectProperty.homMk (specAlgebraToAffine B S hS A α R)) rfl

omit [Algebra.FiniteType A R] in
/-- The pullback of functions along `Spec R ⟶ V` is the homomorphism `A ⟶ R`. -/
theorem specAlgebraToAffine_appTop (x : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    (specAlgebraToAffine B S hS A α R).appTop x =
      (Scheme.ΓSpecIso (.of R)).inv (algebraMap A R (α.symm x)) := by
  rw [specAlgebraToAffine, Scheme.Hom.comp_appTop, DCAG.RelativeSpec.isoSpec_inv_appTop]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ((algebraMap A R).comp
      α.symm.toRingHom))).symm x

/-- Let `X` be proper over an affine scheme with Noetherian ring `A`, `R` a finitely generated
`A`-algebra and `F` a quasi-coherent module on `X` with an action of `R` that extends that of `A`.
If the sections of `F` over each affine chart are finitely generated over the functions and `R`,
then `Hⁱ(X, F)` is a finite `R`-module. -/
@[stacks 08AT "without the grading"]
theorem moduleFinite_cohomology_of_isProper_of_algebra_of_isAffine [IsNoetherianRing A]
    {X : AlgebraicSpaces B S hS} (f : X ⟶ schemeSpace V) (hf : IsProper B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (ρ : R →+* End F)
    (hρ : ∀ a, (ρ (algebraMap A R a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V f (α a)) F)
    (hfin : ∀ U : SmallEtale B S hS X.1,
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U) →
      ∃ g : Finset (F.val.obj (op U)), Submodule.span (chartRing B S hS X.1 X.2 U)
        {x | ∃ r, ∃ y ∈ g, x = (ρ r).asHom.val.app (op U) y} = ⊤)
    (i : ℕ) :
    letI := (spaceCohomology B S hS X i).endActionModule ρ
    Module.Finite R ((spaceCohomology B S hS X i).obj F) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  let e : Γ((BigFppfOver.toScheme B S hS).obj (specAlgebraObjectOver B S hS A α R), ⊤) →+* R :=
    (Scheme.ΓSpecIso (.of R)).hom.hom
  have he : Function.Bijective e :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (specAlgebraObjectOver B S hS A α R)) :=
    inferInstanceAs (IsAffine (Spec (.of R)))
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj
      (specAlgebraObjectOver B S hS A α R)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of R)))
  have hρ' : ∀ x, ((ρ.comp e) (((BigFppfOver.toScheme B S hS).map
      (specAlgebraMapOver B S hS A α R)).appTop x)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V f x) F := by
    intro x
    change (ρ (e ((specAlgebraToAffine B S hS A α R).appTop x))).asHom = _
    rw [specAlgebraToAffine_appTop]
    change (ρ ((Scheme.ΓSpecIso (.of R)).hom.hom ((Scheme.ΓSpecIso (.of R)).inv.hom
      (algebraMap A R (α.symm x))))).asHom = _
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, hρ, α.apply_symm_apply]
  refine (spaceCohomology B S hS X i).moduleFinite_endActionModule_of_comp ρ e he.2 ?_
  exact moduleFinite_cohomology_of_isProper_of_action B S hS
    (specAlgebraMapOver B S hS A α R) f hf F hF (ρ.comp e) hρ' (fun U hU ↦ by
      obtain ⟨g, hg⟩ := hfin U hU
      refine ⟨g, top_unique ?_⟩
      rw [← hg]
      refine Submodule.span_mono ?_
      rintro _ ⟨r, y, hy, rfl⟩
      obtain ⟨r', rfl⟩ := he.2 r
      exact ⟨r', y, hy, rfl⟩) i

end AffineAlgebra

end AlgebraicGeometry.Space
