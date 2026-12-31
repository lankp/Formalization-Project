/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedStalkCompositionAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionTails
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionComplexLevel

/-!
# The derived stalk of an iterated derived pullback

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes and `x : X`. The derived stalk of
`Lf^* Lg^* K` at `x` is computed in two ways: by the stalk formulas for `g` and `f`, and by the one
for `f ≫ g`. The two isomorphisms are equal.

## Main results

* `AlgebraicGeometry.derivedPullbackStalkCompIso_eq`: the two isomorphisms are equal.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open CochainComplex.DerivedExtensionScalars
open DCAG.DerivedPullback.Composition
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.ModuleSkyscraper
open DCAG.DerivedExtensionScalarsComp

universe u

namespace DCAG.DerivedExtensionScalarsComp

attribute [local instance] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Let `φ = b ∘ a` for ring homomorphisms. The composition isomorphism for extension of scalars of
complexes, transported along `φ = b ∘ a`, is the image of the one of functors on modules. -/
theorem extensionScalarsComplexCompIso_hom_app_comp_eqToHom
    (a : R →+* S) (b : S →+* T) (φ : R →+* T) (h : φ = b.comp a)
    (C : CochainComplex (ModuleCat.{u} R) ℤ) :
    (extensionScalarsComplexCompIso a b).hom.app C ≫
        eqToHom (congrArg (fun ψ ↦ (extensionOfScalarsComplex.{u, u, u} ψ).obj C) h.symm) =
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
        ((ModuleCat.extendScalarsComp a b).symm ≪≫
          eqToIso (congrArg ModuleCat.extendScalars h.symm)) (ComplexShape.up ℤ)).hom.app C) := by
  subst h
  exact Category.comp_id _

end DCAG.DerivedExtensionScalarsComp

namespace DCAG.DerivedStalkCompositionChase

section

variable {C D : Type*} [Category C] [Category D]

/-- A functor preserves composites of three morphisms. -/
private theorem map_comp₃ (F : C ⥤ D) {W X Y Z : C} (α : W ⟶ X) (β : X ⟶ Y) (γ : Y ⟶ Z) :
    F.map (α ≫ β ≫ γ) = F.map α ≫ F.map β ≫ F.map γ := by
  rw [Functor.map_comp, Functor.map_comp]

end

section

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- The localization functor of the derived category preserves composites of three morphisms. -/
private theorem Q_map_comp₃ {K L M N : CochainComplex C ℤ} (α : K ⟶ L) (β : L ⟶ M) (γ : M ⟶ N) :
    DerivedCategory.Q.map α ≫ DerivedCategory.Q.map β ≫ DerivedCategory.Q.map γ =
      DerivedCategory.Q.map (α ≫ β ≫ γ) :=
  (map_comp₃ DerivedCategory.Q α β γ).symm

end

section

variable {C : Type*} [Category C]
variable {O₀ O₁ O₂ O₃ O₄ P₁ P₂ A₁ A₂ A₃ A₄ A₅ A₆ B₁ B₂ B₃ B₄ B₅ B₆ : C}

/-- The diagram chase in `derivedPullbackStalkCompIso_hom_app_comp_comparison`, for morphisms of an
arbitrary category. -/
private theorem stalkCompChase
    {ψ : O₀ ⟶ P₁} {tcm : P₁ ⟶ P₂} {tcc : P₂ ⟶ O₄}
    {φf : O₀ ⟶ A₁} {taφg : A₁ ⟶ A₂} {e : A₂ ⟶ P₁} {tatbm : A₂ ⟶ A₃} {e' : A₃ ⟶ P₂}
    {tatbc : A₃ ⟶ A₄} {tac : A₄ ⟶ A₅} {esc : A₅ ⟶ A₆} {eqh : A₆ ⟶ O₄}
    {tacg : A₁ ⟶ B₂} {slf : O₀ ⟶ B₁} {φf' : B₁ ⟶ B₂} {tam : B₂ ⟶ B₃} {tanu : B₃ ⟶ A₄}
    {tac' : B₃ ⟶ B₄} {qw : B₄ ⟶ A₅} {scf : B₁ ⟶ B₅} {mdf : B₅ ⟶ B₆} {nuf : B₆ ⟶ B₄}
    {sqm : B₅ ⟶ O₂} {qsm : B₆ ⟶ O₃} {mdfg : O₂ ⟶ O₃} {nufg : O₃ ⟶ O₄}
    {sa : O₀ ⟶ O₁} {scfg : O₁ ⟶ O₂}
    (h₁ : ψ = φf ≫ taφg ≫ e)
    (h₂ : e ≫ tcm = tatbm ≫ e')
    (h₃ : e' ≫ tcc = tatbc ≫ tac ≫ esc ≫ eqh)
    (h₄ : taφg ≫ tatbm ≫ tatbc = tacg ≫ tam ≫ tanu)
    (h₅ : φf ≫ tacg = slf ≫ φf')
    (h₆ : tanu ≫ tac = tac' ≫ qw)
    (h₇ : φf' ≫ tam ≫ tac' = scf ≫ mdf ≫ nuf)
    (h₈ : sa ≫ scfg = slf ≫ scf ≫ sqm)
    (h₉ : sqm ≫ mdfg = mdf ≫ qsm)
    (h₁₀ : nuf ≫ qw ≫ esc ≫ eqh = qsm ≫ nufg) :
    ψ ≫ tcm ≫ tcc = sa ≫ scfg ≫ mdfg ≫ nufg := by
  rw [h₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, h₃, reassoc_of% h₄, reassoc_of% h₅, reassoc_of% h₆, reassoc_of% h₇,
    h₁₀, ← reassoc_of% h₉, reassoc_of% h₈]

end

end DCAG.DerivedStalkCompositionChase

namespace AlgebraicGeometry

open DCAG.DerivedStalkCompositionChase

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)

/-- The components of the isomorphism given by the stalk formulas for `f` and `g` and the
composition isomorphism for derived extension of scalars. -/
theorem derivedPullbackStalkCompIso_hom_app (K : DerivedCategory Z.Modules) :
    (derivedPullbackStalkCompIso f g x).hom.app K =
      (derivedPullbackStalkIso f x).hom.app ((derivedPullback g.toLRSHom.toShHom).obj K) ≫
        (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).functor.map
          ((derivedPullbackStalkIso g (f x)).hom.app K) ≫
        (derivedStalkExtensionCompIso f g x).hom.app ((derivedStalkFunctor (g (f x))).obj K) :=
  rfl

/-- For a complex `P` of `𝒪_Z`-modules the inverse stalk formulas for `f` and `g` and the
composition isomorphism for extension of scalars compose to the stalk of `f^* g^* P ≅ (f ≫ g)^* P`
and the inverse stalk formula for `f ≫ g`. -/
theorem derivedStalkTail_comp (P : CochainComplex Z.Modules ℤ) :
    DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (pullbackStalkIso f x).symm
          (ComplexShape.up ℤ)).hom.app
        (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) ≫
      DerivedCategory.Q.map
        (((ModuleCat.extendScalars.{u, u, u} (f.stalkMap x).hom).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          ((NatIso.mapHomologicalComplex (pullbackStalkIso g (f x)).symm
            (ComplexShape.up ℤ)).hom.app P)) ≫
      (extensionScalarsComplexCompIso (g.stalkMap (f x)).hom (f.stalkMap x).hom).hom.app
        (((modulesStalkFunctor Z (g (f x))).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
      eqToHom (congrArg (fun ψ ↦ (extensionOfScalarsComplex.{u, u, u} ψ).obj
        (((modulesStalkFunctor Z (g (f x))).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))
        (DCAG.ModuleSkyscraper.stalkMap_hom_comp f g x).symm) =
    DerivedCategory.Q.map
        (((modulesStalkFunctor X x).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso
            (modulePullbackComp f.toLRSHom.toShHom g.toLRSHom.toShHom)
            (ComplexShape.up ℤ)).hom.app P)) ≫
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (pullbackStalkIso (f ≫ g) x).symm
        (ComplexShape.up ℤ)).hom.app P) := by
  refine (congrArg (fun t ↦ _ ≫ _ ≫ t)
    (extensionScalarsComplexCompIso_hom_app_comp_eqToHom (g.stalkMap (f x)).hom
      (f.stalkMap x).hom ((f ≫ g).stalkMap x).hom (DCAG.ModuleSkyscraper.stalkMap_hom_comp f g x)
      (((modulesStalkFunctor Z (g (f x))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P))).trans ?_
  refine (Q_map_comp₃ _ _ _).trans ?_
  refine (congrArg DerivedCategory.Q.map ?_).trans (DerivedCategory.Q.map_comp _ _)
  refine HomologicalComplex.hom_ext _ _ (fun n ↦ ?_)
  simp only [HomologicalComplex.comp_f, NatIso.mapHomologicalComplex_hom_app_f,
    Functor.mapHomologicalComplex_map_f, Iso.symm_hom]
  have hmod := pullbackStalkIso_comp_inv_app f g x (P.X n)
  rw [extendScalarsStalkComp_eq,
    DCAG.Scheme.Modules.pullbackComp_eq_modulePullbackComp] at hmod
  exact hmod.symm

/-- For a complex `P` of `𝒪_Z`-modules the isomorphism `derivedPullbackStalkCompIso` and the
canonical maps to the underived functors commute with the composition isomorphism for the derived
pullback. -/
theorem derivedPullbackStalkCompIso_hom_app_comp_comparison (P : CochainComplex Z.Modules ℤ) :
    (derivedPullbackStalkCompIso f g x).hom.app (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).functor.map
          ((modulesStalkFunctor Z ((f ≫ g) x)).mapDerivedCategoryFactors.hom.app P) ≫
        (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).comparison.app
          (((modulesStalkFunctor Z ((f ≫ g) x)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) =
      (derivedStalkFunctor x).map ((derivedPullbackCompIsoCanonical f.toLRSHom.toShHom
            g.toLRSHom.toShHom).hom.app (DerivedCategory.Q.obj P)) ≫
        (derivedStalkFunctor x).map (pullbackComparisonOnComplex (f ≫ g) P) ≫
        (modulesStalkFunctor X x).mapDerivedCategoryFactors.hom.app
          (((Scheme.Modules.pullback (f ≫ g)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (pullbackStalkIso (f ≫ g) x).symm (ComplexShape.up ℤ)).hom.app P) := by
  have h₁ := derivedPullbackStalkCompIso_hom_app f g x (DerivedCategory.Q.obj P)
  have h₂ := ((derivedStalkExtensionCompIso f g x).hom.naturality
    ((modulesStalkFunctor Z (g (f x))).mapDerivedCategoryFactors.hom.app P)).symm
  have h₃ := derivedStalkExtensionCompIso_hom_app_comp_comparison f g x
    (((modulesStalkFunctor Z (g (f x))).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
  have hcg := derivedPullbackStalkIso_comp_comparison g (f x) P
  have h₄ := ((map_comp₃ (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).functor
      _ _ _).symm.trans
    (congrArg (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).functor.map hcg)).trans
    (map_comp₃ (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).functor _ _ _)
  have h₅ := ((derivedPullbackStalkIso f x).hom.naturality
    (pullbackComparisonOnComplex g P)).symm
  have h₆ := (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).comparison.naturality
    ((NatIso.mapHomologicalComplex (pullbackStalkIso g (f x)).symm
      (ComplexShape.up ℤ)).hom.app P)
  have h₇ := derivedPullbackStalkIso_comp_comparison f x
    (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
  have hcomp := pullbackComparisonOnComplex_comp f g P
  have h₈ := (((derivedStalkFunctor x).map_comp _ _).symm.trans
    (congrArg (derivedStalkFunctor x).map hcomp)).trans
    (map_comp₃ (derivedStalkFunctor x) _ _ _)
  have h₉ := (modulesStalkFunctor X x).mapDerivedCategoryFactors.hom.naturality
    ((Functor.mapHomologicalComplexCompIso
      (modulePullbackComp f.toLRSHom.toShHom g.toLRSHom.toShHom) (ComplexShape.up ℤ)).hom.app P)
  exact stalkCompChase h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ (derivedStalkTail_comp f g x P)

/-- For a complex `P` of `𝒪_Z`-modules `derivedPullbackStalkCompIso`, composed with the inverse of
the composition isomorphism for the derived pullback, satisfies the equation that characterizes
`derivedPullbackStalkIso` for `f ≫ g`. -/
theorem derivedPullbackStalkCompIso_comp_comparison (P : CochainComplex Z.Modules ℤ) :
    (derivedStalkFunctor x).map ((derivedPullbackCompIsoCanonical f.toLRSHom.toShHom
            g.toLRSHom.toShHom).inv.app (DerivedCategory.Q.obj P)) ≫
        (derivedPullbackStalkCompIso f g x).hom.app (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).functor.map
          ((modulesStalkFunctor Z ((f ≫ g) x)).mapDerivedCategoryFactors.hom.app P) ≫
        (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).comparison.app
          (((modulesStalkFunctor Z ((f ≫ g) x)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) =
      (derivedStalkFunctor x).map (pullbackComparisonOnComplex (f ≫ g) P) ≫
        (modulesStalkFunctor X x).mapDerivedCategoryFactors.hom.app
          (((Scheme.Modules.pullback (f ≫ g)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (pullbackStalkIso (f ≫ g) x).symm (ComplexShape.up ℤ)).hom.app P) :=
  (congrArg (fun t ↦ (derivedStalkFunctor x).map
      ((derivedPullbackCompIsoCanonical f.toLRSHom.toShHom
        g.toLRSHom.toShHom).inv.app (DerivedCategory.Q.obj P)) ≫ t)
    (derivedPullbackStalkCompIso_hom_app_comp_comparison f g x P)).trans
    (Iso.inv_hom_id_assoc ((derivedStalkFunctor x).mapIso
      ((derivedPullbackCompIsoCanonical f.toLRSHom.toShHom g.toLRSHom.toShHom).app
        (DerivedCategory.Q.obj P))) _)

/-- **The coherence, as an equation of morphisms of functors.** The two-step derived stalk
computation is the isomorphism `Lf^*Lg^* ≅ L(f ≫ g)^*` ([Stacks, Tag 0D5S]) followed by the one-step
computation. -/
theorem derivedPullbackStalkCompIso_hom_eq :
    (derivedPullbackStalkCompIso f g x).hom =
      (Functor.isoWhiskerRight
          (derivedPullbackCompIsoCanonical f.toLRSHom.toShHom g.toLRSHom.toShHom)
          (derivedStalkFunctor x)).hom ≫ (derivedPullbackStalkIso (f ≫ g) x).hom :=
  derivedPullbackStalkCompIso_hom_eq_of_kFlat f g x
    (fun P _ => derivedPullbackStalkCompIso_comp_comparison f g x P)

/-- The derived stalk of `Lf^* Lg^* K ≅ L(f ≫ g)^* K` transforms the stalk formula for `f ≫ g` into
the composite of those for `f` and `g`. -/
theorem derivedPullbackStalkCompIso_eq :
    derivedPullbackStalkCompIso f g x =
      Functor.isoWhiskerRight
          (derivedPullbackCompIsoCanonical f.toLRSHom.toShHom g.toLRSHom.toShHom)
          (derivedStalkFunctor x) ≪≫ derivedPullbackStalkIso (f ≫ g) x :=
  Iso.ext ((Iso.inv_comp_eq _).1
    (derivedPullbackStalkIso_hom_eq_of_kFlat_of_iso (f ≫ g) x
      (Functor.isoWhiskerRight
        (derivedPullbackCompIsoCanonical f.toLRSHom.toShHom g.toLRSHom.toShHom)
        (derivedStalkFunctor x)) _
      fun P _ ↦ derivedPullbackStalkCompIso_comp_comparison f g x P))

end AlgebraicGeometry

end
