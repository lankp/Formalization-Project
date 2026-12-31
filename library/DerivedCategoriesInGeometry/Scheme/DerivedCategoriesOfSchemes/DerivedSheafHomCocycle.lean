/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.Simplicial.ExtChangeOfUniverse
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSheafHomOverRing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomModels
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomDegree
public import Preliminaries.DerivedCategories.Functors.DerivedUnit
public import Preliminaries.DerivedCategories.Functors.MapDerivedCategoryHomologyCocycle
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnCoarserTopologies
public import SchemeTheory.EtaleCohomology.Descent.Module.AmitsurAcyclic
public import SchemeTheory.EtaleCohomology.EtaleZariskiCohomology
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.LimitsOfSchemes.GenericPoints
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.Schemes.Valuative.Specialization
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleBaseChangeNaturality
public import SchemeTheory.TopologiesOnSchemes.CartesianModulesOnAffineSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import SchemeTheory.TopologiesOnSchemes.StandardCoveringSingletonReduction
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence

/-!
# The cohomology of the derived sheaf hom over a base ring, on cocycles

Let $(\mathcal C, \mathcal O)$ be a ringed site with a terminal object $T$ and let $R\Gamma$ be a
right derived functor, with values in $D(A)$, of the sections over $T$ as $A$-modules.  For
complexes $P$ and $J$ of modules, the isomorphism
$H^n(R\Gamma(R\mathcal{H}om(P, J))) \cong \operatorname{Hom}_{D(\mathcal O)}(P, J[n])$ of
[Stacks, Tag 0B6A] sends the class of a cocycle of sections of $\mathcal{H}om^\bullet(P, J)$ to the
morphism $P \to J[n]$ which it defines.

## Main definitions

* `AlgebraicGeometry.RingedSite.homologySectionsHomComplexIso`: the cohomology of the sections of
  $\mathcal{H}om^\bullet(P, J)$ is that of $\operatorname{Hom}^\bullet(P, J)$.
* `AlgebraicGeometry.RingedSite.homologySectionsToDerivedSheafHom`: the class of a cocycle in
  $H^n(R\Gamma(R\mathcal{H}om(P, J)))$.
* `AlgebraicGeometry.RingedSite.homOfHomologySections`: the morphism $P \to J[n]$ defined by the
  class of a cocycle.
* `AlgebraicGeometry.RingedSite.cocycleOfSection`: the cocycle of $\operatorname{Hom}^\bullet(P,
  J)$ defined by a cocycle of sections, with its components on local sections in
  `AlgebraicGeometry.RingedSite.cocycleOfSection_v_app`.

## Main results

* `AlgebraicGeometry.RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv_class`: the
  isomorphism of [Stacks, Tag 0B6A] on the class of a cocycle.
* `AlgebraicGeometry.RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv_modelIso`: the same
  for arbitrary representatives of two objects, the second one K-injective.
* `AlgebraicGeometry.RingedSite.homOfHomologySections_homologyπ`: the morphism defined by the class
  of a cocycle is the class of a morphism of complexes.

## References

* [Stacks, Tags 0B6A, 0B6E]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.ModuleSections (derivedModuleGlobalSections derivedModuleGlobalSectionsUnit
  moduleGlobalSections)
open DCAG.DerivedCategoryComparisons
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.RingedSite

variable (Y : RingedSite.{u, u, u}) {T : Y.C} (hT : IsTerminal T)
  {A : Type u} [CommRing A] (φ : A →+* (ringSheaf Y.O).obj.obj (op T))
  (RΓ : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)) ⥤
    DerivedCategory (ModuleCat.{u} A))
  (α : (sectionsOverRing Y φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RΓ)
  (hα : RΓ.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ)))
  (M : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)

/-- The pasting of the squares used for the comparison on cohomology. -/
private lemma comp_eq_of_homology_squares {C D : Type*} [Category C] [Category D] (H : D ⥤ C)
    {a b c : C} {q₁ q₂ q₃ q₄ q₅ : D} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ H.obj q₁} {t : q₁ ⟶ q₂}
    {d : b ⟶ H.obj q₃} {u : q₃ ⟶ q₁} {e : a ⟶ H.obj q₄} (f : q₄ ≅ q₃) {s : q₃ ⟶ q₄}
    {g : q₄ ⟶ q₅} {r : q₅ ⟶ q₂} {k : a ⟶ H.obj q₅}
    (h₁ : x₂ ≫ x₃ = d ≫ H.map u) (h₂ : x₁ ≫ d = e ≫ H.map f.hom) (hs : s = f.inv)
    (h₃ : u ≫ t = s ≫ g ≫ r) (h₄ : e ≫ H.map g = k) :
    (x₁ ≫ x₂) ≫ x₃ ≫ H.map t = k ≫ H.map r := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← h₄, ← H.map_comp, h₃, hs]
  simp

/-- The pasting of the squares used for the complex of homomorphisms. -/
private lemma comp_eq_of_homComplex_squares {C D : Type*} [Category C] [Category D] (H : D ⥤ C)
    {a b c d e : C} {q₁ q₂ q₃ q₄ : D} {l : a ⟶ H.obj q₂} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ H.obj q₂} {y : b ⟶ H.obj q₁} {t : q₁ ⟶ q₂} {i : a ⟶ d} {v : d ⟶ H.obj q₃}
    {r : q₃ ⟶ q₁} {k : d ⟶ e} {v' : e ⟶ H.obj q₄} (h₀ : l = x₁ ≫ x₂ ≫ x₃)
    (h₂ : x₂ ≫ x₃ = y ≫ H.map t) (h₁ : x₁ ≫ y = i ≫ v ≫ H.map r)
    {j : q₃ ⟶ q₄} (h₃ : k ≫ v' = v ≫ H.map j) (g : q₃ ≅ q₄) (hj : j = g.hom := by rfl) :
    l = (i ≫ k) ≫ v' ≫ H.map (g.inv ≫ r ≫ t) := by
  rw [h₀, h₂, reassoc_of% h₁, Category.assoc, reassoc_of% h₃, ← H.map_comp, ← H.map_comp, hj]
  simp

/-- The cancellation used for the comparison in the derived category. -/
private lemma comp_eq_of_unit_eq {D : Type*} [Category D] {a b c d e : D} (f : a ≅ b)
    {i : b ⟶ b} {m : a ⟶ c} {t : c ⟶ d} {q : b ⟶ e} {s : e ⟶ d} (hi : i = 𝟙 b)
    (h : (i ≫ f.inv ≫ m) ≫ t = q ≫ s) : m ≫ t = f.hom ≫ q ≫ s := by
  rw [← h, hi]
  simp

/-- On a ringed site with a terminal object $T$, the sections over $T$ as $A$-modules, with the
scalars forgotten, are the compatible families of sections. -/
def sectionsOverRingCompForgetIso :
    sectionsOverRing Y φ ⋙ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ≅ moduleGlobalSections Y :=
  (moduleGlobalSectionsIsoSectionsOverObject Y hT).symm

/-- For a complex $M$, the comparison $\Gamma(T, M) \to R\Gamma(M)$ of $A$-modules, with the scalars
forgotten, is the comparison for the derived global sections with values in abelian groups. -/
theorem map_derivedUnitQ_comp_sectionsOverRingForgetIso :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategory.map
        (derivedUnitQ (sectionsOverRing Y φ) α M) ≫
        (sectionsOverRingForgetIso Y hT φ RΓ α hα).hom.app (DerivedCategory.Q.obj M) =
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategoryFactors.hom.app
          (((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (sectionsOverRingCompForgetIso Y hT φ) (ComplexShape.up ℤ)).hom.app M) ≫
          globalSectionsDerivedUnit Y M := by
  refine map_derivedUnitQ_comp (sectionsOverRing Y φ)
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) (moduleGlobalSections Y)
    (sectionsOverRingCompForgetIso Y hT φ) α (derivedModuleGlobalSectionsUnit Y)
    (sectionsOverRingForgetIso Y hT φ RΓ α hα).hom M ?_
  have := isRightDerivedFunctor_sectionsOverRingForgetUnit Y φ RΓ α hα
  have h := Functor.rightDerivedNatTrans_app (RΓ ⋙
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategory)
    (derivedModuleGlobalSections Y) (sectionsOverRingForgetUnit Y φ RΓ α)
    (derivedModuleGlobalSectionsUnit Y)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight (DCAG.Homology.mapHomotopyCategoryIso
      (moduleGlobalSectionsIsoSectionsOverObject Y hT).symm (ComplexShape.up ℤ))
      DerivedCategory.Qh).hom
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj M)
  exact comp_eq_of_unit_eq ((forget₂ (ModuleCat.{u} A)
      AddCommGrpCat.{u}).mapDerivedCategoryFactorsh.app _)
    (CategoryTheory.Functor.map_id DerivedCategory.Qh _) h

/-- For a complex $M$, the group underlying the $A$-module $H^n(\Gamma(T, M))$ is the cohomology of
the complex of compatible families of sections of $M$. -/
def homologySectionsForgetIso (n : ℤ) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).obj
        ((((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).homology n) ≅
      (globalSectionsComplex Y M).homology n :=
  ((DCAG.Homology.exactHomologyIso
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) n).app _).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso ((NatIso.mapHomologicalComplex
      (sectionsOverRingCompForgetIso Y hT φ) (ComplexShape.up ℤ)).app M)

/-- The comparison $H^n(\Gamma(T, M)) \to H^n(R\Gamma(M))$ of $A$-modules, with the scalars
forgotten, is the comparison for the derived global sections with values in abelian groups. -/
theorem homologySectionsOverRingForgetIso_hom_derivedUnitQ (n : ℤ) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).inv.app
          (((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map
          (derivedUnitQ (sectionsOverRing Y φ) α M)) ≫
        (homologySectionsOverRingForgetIso Y hT φ RΓ α hα n).hom.app (DerivedCategory.Q.obj M) =
      (homologySectionsForgetIso Y hT φ M n).hom ≫
        (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).inv.app
          (globalSectionsComplex Y M) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
          (globalSectionsDerivedUnit Y M) := by
  have h := map_derivedUnitQ_comp_sectionsOverRingForgetIso Y hT φ RΓ α hα M
  have h₂ := DCAG.Homology.map_homologyFunctorFactors_inv_comp_derivedHomologyIso_inv
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) n
    (((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
  have h₁ := (DCAG.Homology.derivedHomologyIso
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) n).inv.naturality
      (derivedUnitQ (sectionsOverRing Y φ) α M)
  have h₄ := (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).inv.naturality
    ((NatIso.mapHomologicalComplex
      (sectionsOverRingCompForgetIso Y hT φ) (ComplexShape.up ℤ)).hom.app M)
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((comp_eq_of_homology_squares
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n)
    ((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategoryFactors.app _).symm h₁
    (h₂.trans (Category.assoc _ _ _).symm) rfl h
    ((Category.assoc _ _ _).trans (whisker_eq _ h₄.symm))).trans ?_)
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm

variable (P J : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)

/-- For complexes $P$ and $J$ of modules, the group underlying the $A$-module
$H^n(\Gamma(T, \mathcal{H}om^\bullet(P, J)))$ is the cohomology of
$\operatorname{Hom}^\bullet(P, J)$. -/
def homologySectionsHomComplexIso (n : ℤ) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).obj
        ((((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (sheafHomComplex Y P J).obj).homology n) ≅ (P.HomComplex J).homology n :=
  homologySectionsForgetIso Y hT φ (sheafHomComplex Y P J).obj n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((sheafHomComplex Y P J).globalSectionsIso ≪≫ uliftComplexSelfIso (P.HomComplex J))

/-- For complexes $P$ and $J$ of modules, the class in $H^n(R\Gamma(R\mathcal{H}om(P, J)))$ of a
cocycle of sections of $\mathcal{H}om^\bullet(P, J)$ over $T$. -/
def homologySectionsToDerivedSheafHom (n : ℤ) :
    (((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (sheafHomComplex Y P J).obj).homology n ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
        (RΓ.obj (((derivedSheafHomBifunctor Y).obj (op (DerivedCategory.Q.obj P))).obj
          (DerivedCategory.Q.obj J))) :=
  ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).inv.app _ ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map
        (derivedUnitQ (sectionsOverRing Y φ) α (sheafHomComplex Y P J).obj)) ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map
      (RΓ.map (sheafHomComplexUnit Y P J))

/-- With the scalars forgotten, `homologySectionsToDerivedSheafHom` is the map which
`AlgebraicGeometry.RingedSite.homComplexToGlobalDerivedHom` induces on cohomology. -/
theorem homologySectionsToDerivedSheafHom_comp_forgetIso (n : ℤ) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
        (homologySectionsToDerivedSheafHom Y φ RΓ α P J n) ≫
        (homologySectionsOverRingForgetIso Y hT φ RΓ α hα n).hom.app _ =
      (homologySectionsHomComplexIso Y hT φ P J n).hom ≫
        (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).inv.app (P.HomComplex J) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
          (homComplexToGlobalDerivedHom Y P J) := by
  have h1 := homologySectionsOverRingForgetIso_hom_derivedUnitQ Y hT φ RΓ α hα
    (sheafHomComplex Y P J).obj n
  have h2 := (homologySectionsOverRingForgetIso Y hT φ RΓ α hα n).hom.naturality
    (sheafHomComplexUnit Y P J)
  have h3 := (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).inv.naturality
    ((sheafHomComplex Y P J).globalSectionsIso ≪≫ uliftComplexSelfIso (P.HomComplex J)).hom
  exact comp_eq_of_homComplex_squares (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n)
    ((congrArg (· ≫ _) ((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map_comp
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).inv.app _ ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map
          (derivedUnitQ (sectionsOverRing Y φ) α (sheafHomComplex Y P J).obj)) _)).trans
      (Category.assoc _ _ _)) h2 h1 h3
    (DerivedCategory.Q.mapIso
      ((sheafHomComplex Y P J).globalSectionsIso ≪≫ uliftComplexSelfIso (P.HomComplex J)))

variable [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **The cohomology of the derived sheaf hom on the class of a cocycle.**  For complexes $P$ and
$J$ of modules, the identification of $H^n(R\Gamma(R\mathcal{H}om(P, J)))$ with
$\operatorname{Hom}_{D(\mathcal O)}(P, J[n])$ ([Stacks, Tag 0B6A]) sends the class of a cocycle of
sections of $\mathcal{H}om^\bullet(P, J)$ over $T$ to the morphism which this cocycle defines:
`AlgebraicGeometry.RingedSite.homComplexToGlobalDerivedHom_homology_degree` ([Stacks, Tag 0B6E]). -/
theorem homologySectionsOverRingDerivedSheafHomAddEquiv_class (n : ℤ)
    (w : (((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (sheafHomComplex Y P J).obj).homology n) :
    homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα (DerivedCategory.Q.obj P)
        (DerivedCategory.Q.obj J) n (homologySectionsToDerivedSheafHom Y φ RΓ α P J n w) ≫
        (DerivedCategory.Q.commShiftIso n).inv.app J =
      localizationHomAddHom Y P (J⟦n⟧)
        (homComplexHomologyAddEquiv P J n
          ((homologySectionsHomComplexIso Y hT φ P J n).hom w)) := by
  have h := ConcreteCategory.congr_hom
    (homologySectionsToDerivedSheafHom_comp_forgetIso Y hT φ RΓ α hα P J n) w
  have h' := homComplexToGlobalDerivedHom_homology_degree Y P J n
    ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).inv.app (P.HomComplex J)
      ((homologySectionsHomComplexIso Y hT φ P J n).hom w))
  refine (congrArg (fun z ↦ globalDerivedHomDegreeEquiv Y _ _ n z ≫ _) h).trans (h'.trans ?_)
  exact congrArg (fun z ↦ localizationHomAddHom Y P (J⟦n⟧)
    (homComplexHomologyAddEquiv P J n z))
    (ConcreteCategory.congr_hom ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u}
      n).inv_hom_id_app (P.HomComplex J)) _)

/-- The morphism $P \to J[n]$ of the derived category defined by the class of a cocycle of sections
of $\mathcal{H}om^\bullet(P, J)$ over the terminal object. -/
def homOfHomologySections (P J : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) (n : ℤ)
    (w : (((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (sheafHomComplex Y P J).obj).homology n) :
    DerivedCategory.Q.obj P ⟶ (DerivedCategory.Q.obj J)⟦n⟧ :=
  localizationHomAddHom Y P (J⟦n⟧) (homComplexHomologyAddEquiv P J n
    ((homologySectionsHomComplexIso Y hT φ P J n).hom w)) ≫
      (DerivedCategory.Q.commShiftIso n).hom.app J

/-- The class zero defines the morphism zero. -/
@[simp]
theorem homOfHomologySections_zero (P J : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (n : ℤ) : homOfHomologySections Y hT φ P J n 0 = 0 := by
  simp [homOfHomologySections]

/-- For a K-injective complex $J$, every morphism $P \to J[n]$ of the derived category is defined
by a unique class of cocycles of sections of $\mathcal{H}om^\bullet(P, J)$ over the terminal object.
-/
theorem homOfHomologySections_bijective
    (P J : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) [J.IsKInjective]
    (n : ℤ) : Function.Bijective (homOfHomologySections Y hT φ P J n) :=
  (((DerivedCategory.Q.commShiftIso n).app J).homToEquiv.bijective.comp
    (homotopyHomDerivedCategoryEquiv P (J⟦n⟧)).bijective).comp
      ((homComplexHomologyAddEquiv P J n).bijective.comp
        ((ConcreteCategory.isIso_iff_bijective
          (homologySectionsHomComplexIso Y hT φ P J n).hom).1 inferInstance))

/-- For representatives $P$ of $K$ and $J$ of $L$, with $J$ K-injective, the identification
$H^n(R\Gamma(R\mathcal{H}om(K, L))) \cong \operatorname{Hom}(K, L[n])$ of [Stacks, Tag 0B6A] sends
the class of a cocycle of sections of $\mathcal{H}om^\bullet(P, J)$ to the morphism which it
defines. -/
theorem homologySectionsOverRingDerivedSheafHomAddEquiv_modelIso
    {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))}
    {P J : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ} [J.IsKInjective]
    (eP : DerivedCategory.Q.obj P ≅ K) (eJ : DerivedCategory.Q.obj J ≅ L) (n : ℤ)
    (w : (((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (sheafHomComplex Y P J).obj).homology n) :
    homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα K L n
        ((((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).inv.app _ ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map
            (derivedUnitQ (sectionsOverRing Y φ) α (sheafHomComplex Y P J).obj)) ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map
            (RΓ.map (derivedSheafHomModelIso Y eP eJ).inv)).hom w) =
      eP.inv ≫ homOfHomologySections Y hT φ P J n w ≫
        (CategoryTheory.shiftFunctor _ n).map eJ.hom := by
  have hinv : (derivedSheafHomModelIso Y eP eJ).inv = sheafHomComplexUnit Y P J ≫
      ((derivedSheafHomBifunctor Y).map eP.inv.op).app (DerivedCategory.Q.obj J) ≫
        ((derivedSheafHomBifunctor Y).obj (op K)).map eJ.hom := by
    rw [sheafHomComplexUnit_eq_derivedSheafHomComparison_inv]
    have := ((derivedSheafHomBifunctor Y).map eP.inv.op).naturality eJ.hom
    simp only [derivedSheafHomModelIso, derivedSheafHomObjectsModelIso, Iso.trans_inv,
      Functor.mapIso_inv, Iso.app_inv, Iso.symm_inv, Iso.op_inv]
    rw [this]
  have hc := homologySectionsOverRingDerivedSheafHomAddEquiv_class Y hT φ RΓ α hα P J n w
  have hn := homologySectionsOverRingDerivedSheafHomAddEquiv_naturality Y hT φ RΓ α hα eP.inv
    eJ.hom n (homologySectionsToDerivedSheafHom Y φ RΓ α P J n w)
  have hc' : homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα
      (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj J) n
        (homologySectionsToDerivedSheafHom Y φ RΓ α P J n w) =
      homOfHomologySections Y hT φ P J n w := by
    rw [homOfHomologySections, ← hc, Category.assoc, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  rw [hc'] at hn
  refine Eq.trans (congrArg (homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα K L n)
    ?_) hn
  rw [hinv, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  exact ConcreteCategory.comp_apply _ _ _

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry.RingedSite

/-! ### The morphism defined by a cocycle, on local sections -/

open CochainComplex.HomComplex

variable (Y : RingedSite.{u, u, u}) {T : Y.C} (hT : IsTerminal T)
  {A : Type u} [CommRing A] (φ : A →+* (ringSheaf Y.O).obj.obj (op T))
  (P J : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)

/-- For complexes $P$ and $J$ of modules, the complex of $A$-modules $\Gamma(T,
\mathcal{H}om^\bullet(P, J))$.  It is an abbreviation so that the lemmas on
`CategoryTheory.Functor.mapHomologicalComplex` apply. -/
abbrev sectionsHomComplex : CochainComplex (ModuleCat.{u} A) ℤ :=
  ((sectionsOverRing Y φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj (sheafHomComplex Y P J).obj

/-- For complexes $P$ and $J$ of modules, the complex of abelian groups underlying $\Gamma(T,
\mathcal{H}om^\bullet(P, J))$ is $\operatorname{Hom}^\bullet(P, J)$. -/
def sectionsHomComplexIso :
    ((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (sectionsHomComplex Y φ P J) ≅ P.HomComplex J :=
  (NatIso.mapHomologicalComplex (sectionsOverRingCompForgetIso Y hT φ) (ComplexShape.up ℤ)).app
    (sheafHomComplex Y P J).obj ≪≫
      (sheafHomComplex Y P J).globalSectionsIso ≪≫ uliftComplexSelfIso (P.HomComplex J)

/-- The cocycle of $\operatorname{Hom}^\bullet(P, J)$ defined by a cocycle of sections of
$\mathcal{H}om^\bullet(P, J)$ over the terminal object $T$. -/
def cocycleOfSection (n : ℤ) (y : (sectionsHomComplex Y φ P J).cycles n) : Cocycle P J n :=
  AddCommGrpCat.Hom.hom (leftHomologyData P J n).cyclesIso.hom
    (HomologicalComplex.cyclesMap (sectionsHomComplexIso Y hT φ P J).hom n
      ((((sectionsHomComplex Y φ P J).sc n).mapCyclesIso
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).inv y))

/-- The cochain underlying `cocycleOfSection` is the image of the section under
`sectionsHomComplexIso`. -/
theorem cocycleOfSection_val (n : ℤ) (y : (sectionsHomComplex Y φ P J).cycles n) :
    (cocycleOfSection Y hT φ P J n y : Cochain P J n) =
      (sectionsHomComplexIso Y hT φ P J).hom.f n ((sectionsHomComplex Y φ P J).iCycles n y) := by
  have h : (((sectionsHomComplex Y φ P J).sc n).mapCyclesIso
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).inv ≫
    HomologicalComplex.cyclesMap (sectionsHomComplexIso Y hT φ P J).hom n ≫
      (leftHomologyData P J n).cyclesIso.hom ≫ (leftHomologyData P J n).i =
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map ((sectionsHomComplex Y φ P J).iCycles n) ≫
      (sectionsHomComplexIso Y hT φ P J).hom.f n := by
    refine (Iso.inv_comp_eq _).2 ?_
    refine (whisker_eq _ (leftHomologyData P J n).cyclesIso_hom_comp_i).trans ?_
    refine (HomologicalComplex.cyclesMap_i _ _).trans ?_
    exact (eq_whisker (((sectionsHomComplex Y φ P J).sc n).mapCyclesIso_hom_iCycles
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).symm _).trans
      (Category.assoc _ _ _)
  exact ConcreteCategory.congr_hom h y

/-- The isomorphism `homologySectionsHomComplexIso` sends the class of a cocycle of sections to the
class of the cocycle which it defines. -/
theorem homologySectionsHomComplexIso_homologyπ (n : ℤ)
    (y : (sectionsHomComplex Y φ P J).cycles n) :
    homologyAddEquiv P J n ((homologySectionsHomComplexIso Y hT φ P J n).hom
      ((sectionsHomComplex Y φ P J).homologyπ n y)) =
      CohomologyClass.mk (cocycleOfSection Y hT φ P J n y) := by
  have h := DCAG.Homology.map_homologyπ_comp_exactHomologyIso_inv
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) (sectionsHomComplexIso Y hT φ P J).hom n
  have h2 : (homologySectionsHomComplexIso Y hT φ P J n).hom =
      (DCAG.Homology.exactHomologyIso _ n).inv.app _ ≫
        HomologicalComplex.homologyMap (sectionsHomComplexIso Y hT φ P J).hom n := by
    exact (Category.assoc _ _ _).trans (whisker_eq _ (HomologicalComplex.homologyMap_comp _ _
      n).symm)
  have h3 := (leftHomologyData P J n).homologyπ_comp_homologyIso_hom
  rw [h2]
  have h4 := congrArg (· ≫ (leftHomologyData P J n).homologyIso.hom) h
  have h5 := (h4.trans (Category.assoc _ _ _)).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ h3)))
  exact ConcreteCategory.congr_hom h5 y

/-- The morphism of the derived category defined by the class of a cocycle of sections of
$\mathcal{H}om^\bullet(P, J)$ is the class of the morphism of complexes $P \to J[n]$ which the
cocycle defines. -/
theorem homOfHomologySections_homologyπ (n : ℤ) (y : (sectionsHomComplex Y φ P J).cycles n) :
    homOfHomologySections Y hT φ P J n ((sectionsHomComplex Y φ P J).homologyπ n y) =
      DerivedCategory.Q.map (Cocycle.equivHomShift.symm (cocycleOfSection Y hT φ P J n y)) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app J := by
  have h := homologySectionsHomComplexIso_homologyπ Y hT φ P J n y
  rw [homOfHomologySections]
  congr 1
  rw [homComplexHomologyAddEquiv, AddEquiv.trans_apply, h, CohomologyClass.homAddEquiv_apply,
    CohomologyClass.toHom_mk, localizationHomAddHom_apply]
  have := (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf Y.O))).hom.naturality
    (Cocycle.equivHomShift.symm (cocycleOfSection Y hT φ P J n y))
  rw [Iso.inv_comp_eq]
  exact this

/-- The components of `cocycleOfSection` on local sections: over an object $V$, the cocycle defined
by a section $y$ over $T$ is the local homomorphism $y$, evaluated at $V \to T$. -/
theorem cocycleOfSection_v_app (n : ℤ) (y : (sectionsHomComplex Y φ P J).cycles n) (p q : ℤ)
    (hpq : p + n = q) (V : Y.C) (x : (P.X p).val.obj (op V)) :
    (((cocycleOfSection Y hT φ P J n y : Cochain P J n).v p q hpq).val.app (op V)) x =
      ((AddCommGrpCat.Hom.hom (((sheafHomComplex Y P J).sectionsIso T).hom.f n)
        (HomologicalComplex.iCycles (sectionsHomComplex Y φ P J) n y)).v p q hpq).val.app
          (op (Over.mk (hT.from V))) x := by
  rw [cocycleOfSection_val]
  refine Eq.trans (sheafHomComplex_globalSectionsIso_v_app Y P J n p q hpq
    ((sectionsOverRingCompForgetIso Y hT φ).hom.app _ ((sectionsHomComplex Y φ P J).iCycles n y))
      V x) ?_
  have h := (sheafHomComplex Y P J).restrict_natural (hT.from V) n p q hpq
    ((sectionsHomComplex Y φ P J).iCycles n y) (𝟙 V) x
  rw [Category.id_comp] at h
  exact h.symm

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry

open DCAG.SheafOfModules (ringedSite)
open TopologicalSpace (Opens)

variable {A : Type u} [CommRing A] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of A))

/-- For a scheme $Z \to \operatorname{Spec}(A)$ and complexes $P$, $J$ of modules on $Z$, the
morphism $P \to J[n]$ of $D(\mathcal{O}_Z)$ defined by the class of a cocycle of global sections of
$\mathcal{H}om^\bullet(P, J)$. -/
def homOfHomologyGlobalSections (P J : CochainComplex Z.Modules ℤ) (n : ℤ)
    (w : (((globalSectionsOver g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (RingedSite.sheafHomComplex (ringedSite Z.sheaf) P J).obj).homology n) :
    DerivedCategory.Q.obj P ⟶ (DerivedCategory.Q.obj J)⟦n⟧ :=
  RingedSite.homOfHomologySections (ringedSite Z.sheaf)
      (T := (⊤ : Opens Z.toTopCat)) isTerminalTop
      ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom P J n w

/-- `AlgebraicGeometry.homOfHomologyGlobalSections` is the morphism of
`AlgebraicGeometry.RingedSite.homOfHomologySections` for the ringed site of $Z$. -/
theorem homOfHomologyGlobalSections_eq (P J : CochainComplex Z.Modules ℤ) (n : ℤ)
    (w : (((globalSectionsOver g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (RingedSite.sheafHomComplex (ringedSite Z.sheaf) P J).obj).homology n) :
    homOfHomologyGlobalSections g P J n w =
      RingedSite.homOfHomologySections (ringedSite Z.sheaf)
        (T := (⊤ : Opens Z.toTopCat)) isTerminalTop
        ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom P J n w := rfl

end AlgebraicGeometry
