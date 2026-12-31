/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineQuasicoherentDerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.ModulesOnSites.LocallyBijective
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineReconstruction
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor

/-!
# The derived category of quasi-coherent modules on an affine algebraic space

Let `U` be an affine scheme in the site, `R` its ring of functions, and `h_U` the algebraic space
that it represents. The functor `Φ : D(R) ⥤ D_QCoh(𝒪_{h_U})` that the associated modules induce is
an equivalence of triangulated categories, with quasi-inverse the derived sections `RΓ`.

## Main definitions

* `AlgebraicGeometry.Space.representedAffineAssociated`,
  `AlgebraicGeometry.Space.representedAffineSections`: the associated module of an `R`-module and
  its right adjoint, the sections.
* `AlgebraicGeometry.Space.representedAffineDerivedAssociated`,
  `AlgebraicGeometry.Space.representedAffineDerivedSections`: the functors `Φ` and `RΓ`.
* `AlgebraicGeometry.Space.representedAffineDerivedEquivalence`: the equivalence
  `D(R) ≌ D_QCoh(𝒪_{h_U})`.

## Main results

* `AlgebraicGeometry.Space.isIso_representedAffineDerivedAdjunction_unit`: the unit of `Φ ⊣ RΓ` is
  invertible.
* `AlgebraicGeometry.Space.isIso_representedAffineDerivedAdjunction_counit_app`: the counit
  `Φ(RΓ(E)) ⟶ E` is invertible for `E` in `D_QCoh`.
* `AlgebraicGeometry.Space.isStrictlyPerfect_representedAffineAssociated_mapHomologicalComplex`: a
  bounded complex of finite projective `R`-modules gives a strictly perfect complex.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 09J1](https://stacks.math.columbia.edu/tag/09J1)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

section General

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E']

/-- Let `F ⋙ H ≅ H' ⋙ G`. If `H'` is bijective on the morphisms `X ⟶ Y`, `G` on the morphisms
`H' X ⟶ H' Y`, and `H` is injective on the morphisms `F X ⟶ F Y`, then `F` is bijective on the
morphisms `X ⟶ Y`. -/
theorem bijective_map_of_iso_comp (F : C ⥤ D) (H : D ⥤ E) (H' : C ⥤ E') (G : E' ⥤ E)
    (α : F ⋙ H ≅ H' ⋙ G) (X Y : C)
    (h₁ : Function.Bijective (fun f : X ⟶ Y ↦ H'.map f))
    (h₂ : Function.Bijective (fun f : H'.obj X ⟶ H'.obj Y ↦ G.map f))
    (h₃ : Function.Injective (fun f : F.obj X ⟶ F.obj Y ↦ H.map f)) :
    Function.Bijective (fun f : X ⟶ Y ↦ F.map f) := by
  have hk : (fun f : X ⟶ Y ↦ H.map (F.map f)) =
      (fun g ↦ α.hom.app X ≫ g ≫ α.inv.app Y) ∘ (fun f ↦ G.map f) ∘ (fun f ↦ H'.map f) := by
    funext f
    have := α.hom.naturality f
    simp only [Functor.comp_map] at this
    simp only [Function.comp_apply, ← Category.assoc, ← this]
    simp
  have hc : Function.Bijective (fun g : G.obj (H'.obj X) ⟶ G.obj (H'.obj Y) ↦
      α.hom.app X ≫ g ≫ α.inv.app Y) :=
    (Iso.homCongr (α.app X).symm (α.app Y).symm).bijective
  have hb : Function.Bijective (fun f : X ⟶ Y ↦ H.map (F.map f)) := by
    rw [hk]
    exact hc.comp (h₂.comp h₁)
  refine ⟨fun a b h ↦ hb.1 (by simp only at h ⊢; rw [h]), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hb.2 (H.map y)
  exact ⟨x, h₃ hx⟩

/-- Composition with an isomorphism is bijective. -/
theorem bijective_iso_comp {X Y Z : C} (e : X ≅ Y) :
    Function.Bijective (fun g : Y ⟶ Z ↦ e.hom ≫ g) :=
  e.symm.homFromEquiv.bijective

end General

/-- A map of `R`-modules is an isomorphism if composition with it is bijective on the maps out of
`R`. -/
theorem isIso_of_bijective_comp_moduleCat {R : Type u} [Ring R] {A A' : ModuleCat.{u} R}
    (φ : A ⟶ A') (h : Function.Bijective (fun g : ModuleCat.of R R ⟶ A ↦ g ≫ φ)) : IsIso φ := by
  have hb : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
    · have := h.1 (a₁ := ModuleCat.ofHom (LinearMap.toSpanSingleton R A a))
        (a₂ := ModuleCat.ofHom (LinearMap.toSpanSingleton R A b)) (by
          ext
          simp [hab])
      simpa using congrArg (fun g ↦ g.hom (1 : R)) this
    · obtain ⟨g, hg⟩ := h.2 (ModuleCat.ofHom (LinearMap.toSpanSingleton R A' c))
      refine ⟨g.hom 1, ?_⟩
      simpa using congrArg (fun g ↦ g.hom (1 : R)) hg
  exact (ConcreteCategory.isIso_iff_bijective φ).2 hb

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- The equivalence of `R`-modules with quasi-coherent modules on `h_U`. -/
def representedAffineAssoc :
    ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ≌
      QuasicoherentSheaves.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) :=
  (affineQuasicoherentModulesEquiv _).trans (representedQuasicoherentSheavesEquivalence B S hS U)

/-- The `𝒪`-module on the small étale site of `h_U` associated with an `R`-module. -/
def representedAffineAssociated :
    ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ⥤
      Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) :=
  tilde.functor Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ⋙
    Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).obj U).isoSpec.hom ⋙
    _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    (representedSmallEtaleModuleEquivalence B S hS U).functor

/-- The sections functor from modules on `h_U` to `R`-modules, right adjoint to
`representedAffineAssociated`. -/
abbrev representedAffineSections :
    Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) ⥤
      ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  (representedSmallEtaleModuleEquivalence B S hS U).inverse ⋙
    _root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    Scheme.Modules.pushforward ((BigFppfOver.toScheme B S hS).obj U).isoSpec.hom ⋙
    moduleSpecΓFunctor

/-- The associated module functor is left adjoint to the sections functor. -/
def representedAffineAssociatedAdjunction :
    representedAffineAssociated B S hS U ⊣ representedAffineSections B S hS U :=
  (tilde.adjunction).comp ((Scheme.Modules.pullbackPushforwardAdjunction _).comp
    ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction _ _ _).comp
      (representedSmallEtaleModuleEquivalence B S hS U).toAdjunction))

/-- The associated module functor is the equivalence `representedAffineAssoc` followed by the
inclusion of the quasi-coherent modules. -/
def representedAffineAssociatedIso :
    (representedAffineAssoc B S hS U).functor ⋙
        ObjectProperty.ι (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
            (isAlgebraicSpace_yoneda B S hS U)).O))) ≅
      representedAffineAssociated B S hS U :=
  Functor.isoWhiskerRight (affineQuasicoherentModulesEquivCompι _)
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
        (representedSmallEtaleModuleEquivalence B S hS U).functor) ≪≫
    Functor.associator _ _ _

section Derived

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

/-- The sections functor is additive. -/
instance additive_representedAffineSections :
    (representedAffineSections B S hS U).Additive :=
  have := (representedAffineAssociatedAdjunction B S hS U).rightAdjoint_preservesLimits
  Functor.additive_of_preserves_binary_products _

/-- The associated module functor is additive. -/
instance additive_representedAffineAssociated :
    (representedAffineAssociated B S hS U).Additive :=
  (representedAffineAssociatedAdjunction B S hS U).left_adjoint_additive

/-- The associated module functor is right exact. -/
instance preservesFiniteColimits_representedAffineAssociated :
    PreservesFiniteColimits (representedAffineAssociated B S hS U) :=
  have := (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- The associated module functor is left exact. -/
instance preservesFiniteLimits_representedAffineAssociated :
    PreservesFiniteLimits (representedAffineAssociated B S hS U) :=
  letI := isClosedUnderKernels_quasicoherentSheaves_schemeUniverse B S hS (yoneda.obj U)
    (isAlgebraicSpace_yoneda B S hS U)
  letI := isClosedUnderCokernels_quasicoherentSheaves B S hS (yoneda.obj U)
    (isAlgebraicSpace_yoneda B S hS U)
  preservesFiniteLimits_of_natIso (representedAffineAssociatedIso B S hS U)

/-- The functor `Φ : D(R) ⥤ D(𝒪_{h_U})` induced by the exact associated module functor. -/
abbrev representedAffineDerivedAssociated :
    DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⥤
      DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) :=
  (representedAffineAssociated B S hS U).mapDerivedCategory

/-- The associated module of `R` is the structure sheaf. -/
def representedAffineAssociatedObjUnitIso :
    (representedAffineAssociated B S hS U).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ≅
      structureModule ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :=
  ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    (representedSmallEtaleModuleEquivalence B S hS U).functor).mapIso
      ((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).obj U).isoSpec.hom).mapIso
        tildeSelf ≪≫ Scheme.Modules.pullbackUnitIso _)) ≪≫
    representedAssociatedModuleObjUnitIso B S hS U (isAlgebraicSpace_yoneda B S hS U)

/-- The sections functor has a right derived functor on the unbounded derived category. -/
instance hasRightDerivedFunctor_representedAffineSections :
    ((representedAffineSections B S hS U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso
        (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
        (ComplexShape.up ℤ)) :=
  have := DCAG.DerivedFunctor.hasPointwiseRightDerivedFunctor_of_exists_isKInjective
    ((representedAffineSections B S hS U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (exists_quasiIso_isKInjective_modules B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- The right derived functor `RΓ : D(𝒪_{h_U}) ⥤ D(R)` of the sections functor. -/
abbrev representedAffineDerivedSections :
    DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) ⥤
      DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :=
  ((representedAffineSections B S hS U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso
      (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
      (ComplexShape.up ℤ))

/-- The functor `RΓ` is triangulated. -/
instance isTriangulated_representedAffineDerivedSections :
    (representedAffineDerivedSections B S hS U).IsTriangulated :=
  DCAG.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor
    (exists_quasiIso_isKInjective_modules B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))
    _ (representedAffineDerivedSections B S hS U) (Functor.totalRightDerivedUnit _ _ _)

/-- The adjunction `Φ ⊣ RΓ`. -/
def representedAffineDerivedAdjunction :
    representedAffineDerivedAssociated B S hS U ⊣ representedAffineDerivedSections B S hS U :=
  DCAG.DerivedFunctor.derivedAdjunction (representedAffineAssociatedAdjunction B S hS U)
    (representedAffineDerivedSections B S hS U) (Functor.totalRightDerivedUnit _ _ _)
    (exists_quasiIso_isKInjective_modules B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))

end Derived

section Generator

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable {B S hS} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}

/-- Let `E` be in `D_QCoh(𝒪_X)`, and let the small étale site of `X` have a terminal object that is
affine. Then a morphism `𝒪_X[q] ⟶ E` is determined by the map on `H^q`. -/
theorem homologyFunctor_map_injective_fromUnit (T : SmallEtale B S hS X) (hT : IsTerminal T)
    (hTa : IsAffineChart B S hS X T) (q : ℤ) (E : DerivedCategory (Modules.{u, u} B S hS X hX))
    (hE : QcohDerived B S hS ⟨X, hX⟩ E) :
    Function.Injective (fun x : (DerivedCategory.singleFunctor _ q).obj
        (structureModule ⟨X, hX⟩) ⟶ E ↦
      (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X hX) q).map x) := by
  intro f g hfg
  simp only at hfg
  let c : (DerivedCategory.singleFunctor _ 0).obj (structureModule ⟨X, hX⟩) ≅
      ((DerivedCategory.singleFunctor _ q).obj (structureModule ⟨X, hX⟩))⟦q⟧ :=
    (((DerivedCategory.singleFunctors (Modules.{u, u} B S hS X hX)).shiftIso q 0 q
      (add_zero q)).app (structureModule ⟨X, hX⟩)).symm
  let e := (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X hX) 0).shiftIso q 0 q
    (add_zero q)
  have hsh : ∀ x : (DerivedCategory.singleFunctor _ q).obj (structureModule ⟨X, hX⟩) ⟶ E,
      (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X hX) 0).map (x⟦q⟧') =
        e.hom.app _ ≫
          ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X hX) 0).shift q).map x ≫
            e.inv.app E := fun x ↦ by
    rw [← Category.assoc, ← e.hom.naturality x, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
    rfl
  have h0 : (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X hX) 0).map
        (c.hom ≫ f⟦q⟧') =
      (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X hX) 0).map (c.hom ≫ g⟦q⟧') := by
    rw [Functor.map_comp, Functor.map_comp, hsh, hsh]
    exact congrArg (fun z ↦ (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X hX) 0).map
      c.hom ≫ e.hom.app _ ≫ z ≫ e.inv.app E) hfg
  exact (shiftFunctor _ q).map_injective ((cancel_epi c.hom).mp
    ((bijective_homologyFunctor_map_fromUnit T hT hTa (E⟦q⟧) (qcohDerived_shift E q hE)).1 h0))

end Generator

/-- A finite projective `R`-module is a retract of a finite free module. -/
theorem exists_retract_sigma_of_finite_projective {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (s : M ⟶ ∐ (fun _ : ULift.{u} (Fin n) ↦ ModuleCat.of R R))
      (t : ∐ (fun _ : ULift.{u} (Fin n) ↦ ModuleCat.of R R) ⟶ M), s ≫ t = 𝟙 M := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  let t : ∐ (fun _ : ULift.{u} (Fin n) ↦ ModuleCat.of R R) ⟶ M :=
    Sigma.desc fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R M (g (Pi.single i.down 1)))
  have ht : Epi t := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    obtain ⟨v, rfl⟩ := hg m
    refine ⟨∑ i : Fin n, (Sigma.ι (fun _ : ULift.{u} (Fin n) ↦ ModuleCat.of R R) ⟨i⟩).hom (v i),
      ?_⟩
    rw [map_sum]
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ModuleCat.comp_apply, Sigma.ι_comp_desc, map_smul]
    simp
  have : Projective M := M.projective_of_categoryTheory_projective
  exact ⟨n, Projective.factorThru (𝟙 M) t, t, Projective.factorThru_comp _ _⟩

section StrictlyPerfect

attribute [local instance 5000] SheafOfModules.instAbelian

/-- The associated module of a finite projective `R`-module is a direct summand of a finite free
module. -/
theorem isDirectSummandOfFiniteFree_representedAffineAssociated_obj
    (M : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    [Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) M]
    [Module.Projective Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) M] :
    IsDirectSummandOfFiniteFree.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O))
      ((representedAffineAssociated B S hS U).obj M) := by
  obtain ⟨n, s, t, hst⟩ := exists_retract_sigma_of_finite_projective M
  have : PreservesColimitsOfSize.{u, u} (representedAffineAssociated B S hS U) :=
    (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  have : HasFiniteBiproducts (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) := Abelian.hasFiniteBiproducts
  have : HasFiniteCoproducts (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) := hasFiniteCoproducts_of_hasFiniteBiproducts _
  have : HasColimitsOfShape (Discrete (ULift.{u} (Fin n))) (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) := hasColimitsOfShape_discrete _ _
  let F := representedAffineAssociated B S hS U
  let e : F.obj (∐ (fun _ : ULift.{u} (Fin n) ↦
        ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) ≅
      SheafOfModules.free (ULift.{u} (Fin n)) :=
    PreservesCoproduct.iso F _ ≪≫
      Sigma.mapIso (fun _ ↦ representedAffineAssociatedObjUnitIso B S hS U)
  rw [isDirectSummandOfFiniteFree_iff_free]
  exact ⟨n, F.map s ≫ e.hom, e.inv ≫ F.map t, by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp, hst, F.map_id]⟩

/-- The associated complex of a bounded complex of finite projective `R`-modules is strictly
perfect. -/
theorem isStrictlyPerfect_representedAffineAssociated_mapHomologicalComplex
    (P : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ) (a b : ℤ)
    (hGE : P.IsStrictlyGE a) (hLE : P.IsStrictlyLE b)
    (hfin : ∀ j, Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) (P.X j))
    (hproj : ∀ j, Module.Projective Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) (P.X j)) :
    IsStrictlyPerfect.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O))
      (((representedAffineAssociated B S hS U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) := by
  refine ⟨(Set.finite_Icc a b).subset fun j hj ↦ ?_, fun j ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hj
    simp only [Set.mem_Icc]
    by_contra hne
    apply hj
    refine Functor.map_isZero (representedAffineAssociated B S hS U) ?_
    rcases not_and_or.mp hne with h | h
    · exact P.isZero_of_isStrictlyGE a j (by lia)
    · exact P.isZero_of_isStrictlyLE b j (by lia)
  · exact isDirectSummandOfFiniteFree_representedAffineAssociated_obj B S hS U (P.X j)

end StrictlyPerfect

section Unit

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

/-- The associated module functor is fully faithful. -/
def representedAffineAssociatedFullyFaithful :
    (representedAffineAssociated B S hS U).FullyFaithful :=
  ((representedAffineAssoc B S hS U).fullyFaithfulFunctor.comp
    (ObjectProperty.fullyFaithfulι _)).ofIso (representedAffineAssociatedIso B S hS U)

/-- The associated module of an `R`-module is quasi-coherent. -/
theorem isQuasicoherentOnSite_representedAffineAssociated_obj
    (M : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    ((representedAffineAssociated B S hS U).obj M).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso ((representedAffineAssociatedIso B S hS U).app M)
    ((representedAffineAssoc B S hS U).functor.obj M).property

/-- The functor `Φ` takes values in `D_QCoh`. -/
theorem qcohDerived_representedAffineDerivedAssociated_obj
    (M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) :
    QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
      ((representedAffineDerivedAssociated B S hS U).obj M) := fun n ↦
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((representedAffineAssociated B S hS U).mapDerivedCategoryHomologyIso n).app M).symm
    (isQuasicoherentOnSite_representedAffineAssociated_obj B S hS U _)

/-- The terminal chart of the small étale site of `h_U`. -/
abbrev representedAffineFinalChart : SmallEtale B S hS (yoneda.obj U) :=
  chartOfIso B S hS U (Iso.refl _)

/-- The terminal chart of the small étale site of `h_U` is affine. -/
theorem isAffineChart_representedAffineFinalChart :
    IsAffineChart B S hS (yoneda.obj U) (representedAffineFinalChart B S hS U) :=
  ‹IsAffine ((BigFppfOver.toScheme B S hS).obj U)›

/-- The isomorphism `Φ(R[q]) ≅ 𝒪[q]`. -/
def representedAffineDerivedAssociatedSingleUnitIso (q : ℤ) :
    (representedAffineDerivedAssociated B S hS U).obj
        ((DerivedCategory.singleFunctor _ q).obj
          (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
            Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) ≅
      (DerivedCategory.singleFunctor _ q).obj
        (structureModule ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩) :=
  ((representedAffineAssociated B S hS U).mapDerivedCategorySingleFunctor q).app _ ≪≫
    (DerivedCategory.singleFunctor _ q).mapIso (representedAffineAssociatedObjUnitIso B S hS U)

/-- The functor `Φ` is bijective on morphisms out of `R[q]`. -/
theorem bijective_representedAffineDerivedAssociated_map_single (q : ℤ)
    (M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) :
    Function.Bijective (fun f : (DerivedCategory.singleFunctor _ q).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⟶ M ↦
      (representedAffineDerivedAssociated B S hS U).map f) := by
  set R₀ := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  have : Projective R₀ := ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{1} _)
  refine bijective_map_of_iso_comp (representedAffineDerivedAssociated B S hS U)
    (DerivedCategory.homologyFunctor _ q) (DerivedCategory.homologyFunctor _ q)
    (representedAffineAssociated B S hS U)
    ((representedAffineAssociated B S hS U).mapDerivedCategoryHomologyIso q) _ M ?_
    ((representedAffineAssociatedFullyFaithful B S hS U).map_bijective _ _) ?_
  · have hk : (fun f : (DerivedCategory.singleFunctor _ q).obj R₀ ⟶ M ↦
        (DerivedCategory.homologyFunctor _ q).map f) =
        (fun g ↦ ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ q).app R₀).hom ≫ g) ∘
          DerivedCategory.homologyFromSingle R₀ M q := by
      funext f
      rw [Function.comp_apply, DerivedCategory.homologyFromSingle_apply, ← Category.assoc,
        Iso.app_hom, Iso.hom_inv_id_app, Category.id_comp]
    rw [hk]
    exact (bijective_iso_comp ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ q).app
      R₀)).comp (DerivedCategory.bijective_homologyFromSingle_of_projective R₀ M q)
  · intro a b hab
    have hab' : (DerivedCategory.homologyFunctor _ q).map a =
        (DerivedCategory.homologyFunctor _ q).map b := hab
    set i := representedAffineDerivedAssociatedSingleUnitIso B S hS U q
    have := homologyFunctor_map_injective_fromUnit (representedAffineFinalChart B S hS U)
      (isTerminalChartOfIso U (Iso.refl _)) (isAffineChart_representedAffineFinalChart B S hS U) q
      _ (qcohDerived_representedAffineDerivedAssociated_obj B S hS U M)
      (a₁ := i.inv ≫ a) (a₂ := i.inv ≫ b) (by
        change (DerivedCategory.homologyFunctor _ q).map (i.inv ≫ a) =
          (DerivedCategory.homologyFunctor _ q).map (i.inv ≫ b)
        rw [Functor.map_comp, Functor.map_comp, hab'])
    exact (cancel_epi i.inv).mp this

/-- Composition with the unit `M ⟶ RΓ(Φ(M))` is bijective on morphisms out of `R[q]`. -/
private theorem bijective_comp_representedAffineDerivedAdjunction_unit_app (q : ℤ)
    (M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) :
    Function.Bijective (fun g : (DerivedCategory.singleFunctor _ q).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⟶ M ↦
      g ≫ (representedAffineDerivedAdjunction B S hS U).unit.app M) := by
  set adj := representedAffineDerivedAdjunction B S hS U
  convert (adj.homEquiv _ _).bijective.comp
    (bijective_representedAffineDerivedAssociated_map_single B S hS U q M) using 1
  funext g
  rw [Function.comp_apply, Adjunction.homEquiv_unit]
  exact adj.unit.naturality g

/-- The unit of `Φ ⊣ RΓ` is invertible. -/
instance isIso_representedAffineDerivedAdjunction_unit :
    IsIso (representedAffineDerivedAdjunction B S hS U).unit := by
  suffices ∀ M, IsIso ((representedAffineDerivedAdjunction B S hS U).unit.app M) from
    NatIso.isIso_of_isIso_app _
  intro M
  set adj := representedAffineDerivedAdjunction B S hS U
  set R₀ := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  have : Projective R₀ := ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{1} _)
  rw [DerivedCategory.isIso_iff]
  intro q
  refine isIso_of_bijective_comp_moduleCat _ ?_
  have hu := bijective_comp_representedAffineDerivedAdjunction_unit_app B S hS U q M
  have h₁ := DerivedCategory.bijective_homologyFromSingle_of_projective R₀ M q
  have h₂ := DerivedCategory.bijective_homologyFromSingle_of_projective R₀
    ((representedAffineDerivedAssociated B S hS U ⋙ representedAffineDerivedSections B S hS U).obj
      M) q
  have hk : (DerivedCategory.homologyFromSingle R₀ _ q) ∘
      (fun g : (DerivedCategory.singleFunctor _ q).obj R₀ ⟶ M ↦ g ≫ adj.unit.app M) =
      (fun g ↦ g ≫ (DerivedCategory.homologyFunctor _ q).map (adj.unit.app M)) ∘
        (DerivedCategory.homologyFromSingle R₀ M q) := by
    funext g
    exact DerivedCategory.homologyFromSingle_comp R₀ M q g _
  have := h₂.comp hu
  rw [hk] at this
  exact (Function.Bijective.of_comp_iff _ h₁).mp this

/-- The functor `Φ : D(R) ⥤ D_QCoh(𝒪_{h_U})`. -/
def representedAffineDerivedAssociatedQcoh :
    DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U) :=
  ObjectProperty.lift _ (representedAffineDerivedAssociated B S hS U)
    (qcohDerived_representedAffineDerivedAssociated_obj B S hS U)

/-- The functor `Φ : D(R) ⥤ D_QCoh(𝒪_{h_U})` commutes with shifts. -/
instance commShift_representedAffineDerivedAssociatedQcoh :
    (representedAffineDerivedAssociatedQcoh B S hS U).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

/-- The functor `Φ : D(R) ⥤ D_QCoh(𝒪_{h_U})` is triangulated. -/
instance isTriangulated_representedAffineDerivedAssociatedQcoh :
    (representedAffineDerivedAssociatedQcoh B S hS U).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ _ _).IsTriangulated

/-- The restriction of `RΓ` to `D_QCoh(𝒪_{h_U})`. -/
abbrev representedAffineDerivedSectionsQcoh :
    QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U) ⥤
      DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :=
  ObjectProperty.ι _ ⋙ representedAffineDerivedSections B S hS U

/-- The adjunction `Φ ⊣ RΓ` on `D_QCoh(𝒪_{h_U})`. -/
def representedAffineDerivedQcohAdjunction :
    representedAffineDerivedAssociatedQcoh B S hS U ⊣
      representedAffineDerivedSectionsQcoh B S hS U :=
  Adjunction.restrictFullyFaithful (representedAffineDerivedAdjunction B S hS U)
    (Functor.FullyFaithful.id _) (ObjectProperty.fullyFaithfulι _)
    (Functor.leftUnitor _ ≪≫ (ObjectProperty.liftCompιIso _ _ _).symm)
    (Functor.rightUnitor _).symm

/-- The functor `Φ` is fully faithful. -/
def representedAffineDerivedAssociatedFullyFaithful :
    (representedAffineDerivedAssociated B S hS U).FullyFaithful :=
  Adjunction.fullyFaithfulLOfIsIsoUnit (representedAffineDerivedAdjunction B S hS U)

/-- The functor `Φ : D(R) ⥤ D_QCoh(𝒪_{h_U})` is faithful. -/
instance faithful_representedAffineDerivedAssociatedQcoh :
    (representedAffineDerivedAssociatedQcoh B S hS U).Faithful :=
  have := (representedAffineDerivedAssociatedFullyFaithful B S hS U).faithful
  have : (representedAffineDerivedAssociatedQcoh B S hS U ⋙ ObjectProperty.ι _).Faithful :=
    inferInstanceAs (representedAffineDerivedAssociated B S hS U).Faithful
  Functor.Faithful.of_comp _ (ObjectProperty.ι _)

/-- The functor `Φ : D(R) ⥤ D_QCoh(𝒪_{h_U})` is full. -/
instance full_representedAffineDerivedAssociatedQcoh :
    (representedAffineDerivedAssociatedQcoh B S hS U).Full :=
  have := (representedAffineDerivedAssociatedFullyFaithful B S hS U).full
  have : (representedAffineDerivedAssociatedQcoh B S hS U ⋙ ObjectProperty.ι _).Full :=
    inferInstanceAs (representedAffineDerivedAssociated B S hS U).Full
  Functor.Full.of_comp_faithful _ (ObjectProperty.ι _)

/-- An object `E` of `D_QCoh(𝒪_{h_U})` with `RΓ(E) = 0` is zero. -/
theorem isZero_of_isZero_representedAffineDerivedSectionsQcoh_obj
    (E : QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))
    (hE : IsZero ((representedAffineDerivedSectionsQcoh B S hS U).obj E)) : IsZero E := by
  refine ObjectProperty.isZero_fullSubcategory_of_isZero_obj ?_
  refine isZero_of_forall_homFromUnit_eq_zero (representedAffineFinalChart B S hS U)
    (isTerminalChartOfIso U (Iso.refl _)) (isAffineChart_representedAffineFinalChart B S hS U)
    E.obj E.property fun q g ↦ ?_
  set adj := representedAffineDerivedAdjunction B S hS U
  set i := representedAffineDerivedAssociatedSingleUnitIso B S hS U 0
  have hZ : IsZero ((representedAffineDerivedSections B S hS U).obj (E.obj⟦q⟧)) :=
    IsZero.of_iso ((shiftFunctor _ q).map_isZero hE)
      (((representedAffineDerivedSections B S hS U).commShiftIso q).app E.obj)
  have h0 : adj.homEquiv _ _ (i.hom ≫ g) = 0 := hZ.eq_of_tgt _ _
  have h1 : i.hom ≫ g = 0 := by
    rw [← (adj.homEquiv _ _).symm_apply_apply (i.hom ≫ g), h0, Adjunction.homEquiv_counit,
      Functor.map_zero, Limits.zero_comp]
  simpa using congrArg (i.inv ≫ ·) h1

/-- The functor `Φ : D(R) ⥤ D_QCoh(𝒪_{h_U})` is an equivalence. -/
instance isEquivalence_representedAffineDerivedAssociatedQcoh :
    (representedAffineDerivedAssociatedQcoh B S hS U).IsEquivalence :=
  isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero _ _
    (representedAffineDerivedQcohAdjunction B S hS U)
    (isZero_of_isZero_representedAffineDerivedSectionsQcoh_obj B S hS U)

/-- The equivalence `D(R) ≌ D_QCoh(𝒪_{h_U})` for `U = Spec R`. -/
def representedAffineDerivedEquivalence :
    DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ≌
      QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U) :=
  (representedAffineDerivedAssociatedQcoh B S hS U).asEquivalence

/-- The counit `Φ(RΓ(E)) ⟶ E` is invertible for `E` in `D_QCoh(𝒪_{h_U})`. -/
theorem isIso_representedAffineDerivedAdjunction_counit_app
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E) :
    IsIso ((representedAffineDerivedAdjunction B S hS U).counit.app E) := by
  obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := representedAffineDerivedAssociatedQcoh B S hS U)
    (⟨E, hE⟩ : QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))
  have := (representedAffineDerivedAssociatedFullyFaithful B S hS U).full
  have := (representedAffineDerivedAssociatedFullyFaithful B S hS U).faithful
  exact Adjunction.isIso_counit_app_of_iso _ ((ObjectProperty.ι _).mapIso e.symm)

/-- If the cohomology of `E` vanishes below degree `n`, then so does that of `RΓ(E)`. -/
theorem isGE_representedAffineDerivedSections_obj
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))) (n : ℤ) [E.IsGE n] :
    ((representedAffineDerivedSections B S hS U).obj E).IsGE n :=
  DCAG.DerivedFunctor.isGE_totalRightDerived_obj (representedAffineSections B S hS U) E n

end Unit

end AlgebraicGeometry.Space
