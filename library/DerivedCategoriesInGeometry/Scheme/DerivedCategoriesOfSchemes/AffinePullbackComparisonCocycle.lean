/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/AffinePullbackComparisonCocycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionOnComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.ColimitHom
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComposition

/-!
# The composition cocycle of the affine comparison square

For a ring map `g : R ⟶ S` let `c_g : L(Spec g)^*M̃ ⟶ (M ⊗ᴸ_R S)~` be the comparison of
[Stacks, Tag 08DW], for `M ∈ D(R)`.  For a second ring map `h : S ⟶ T` the pullback of `c_g` along
`Spec h`, followed by `c_h` and the isomorphism `(M ⊗ᴸ_R S) ⊗ᴸ_S T ≅ M ⊗ᴸ_R T`, is the isomorphism
`L(Spec h)^*L(Spec g)^* ≅ L(Spec (g ≫ h))^*` of [Stacks, Tag 0D5S] followed by `c_{g ≫ h}`.

## Main definitions

* `AlgebraicGeometry.StandardModel.affinePullbackComparisonApp`: the comparison `c_g`.
* `AlgebraicGeometry.StandardModel.specDerivedPullbackCompApp`: the composition isomorphism of
  derived pullback.
* `AlgebraicGeometry.StandardModel.derivedExtendScalarsCompApp`: the composition isomorphism of
  derived extension of scalars.

## Main results

* `AlgebraicGeometry.StandardModel.affinePullbackComparisonApp_cocycle`: the cocycle.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open CochainComplex.DerivedExtensionScalars
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedPullback.Composition

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.StandardModel

section Pullback

variable {X Y Z : RingedSpace.{u, u}}

/-- The component of `DCAG.DerivedPullback.derivedPullbackComplexComparison` at a complex is
`derivedPullbackComparisonOnComplex`. -/
private theorem derivedPullbackComplexComparison_app_eq_onComplex (f : X ⟶ Y)
    (N : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    (DCAG.DerivedPullback.derivedPullbackComplexComparison f).app N =
      derivedPullbackComparisonOnComplex f N := by
  simp [DCAG.DerivedPullback.derivedPullbackComplexComparison, derivedPullbackComparisonOnComplex]

/-- The composition isomorphism of derived pullback along a factorization `k = f ≫ g` is compatible
with the comparisons on complexes. -/
private theorem factorIso_hom_app_comp_complexComparison (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (hk : f ≫ g = k) (N : CochainComplex (SheafOfModules.{u} (structureSheafRing Z)) ℤ) :
    (DCAG.DerivedPullback.factorIso f g k hk).hom.app (DerivedCategory.Q.obj N) ≫
        (DCAG.DerivedPullback.derivedPullbackComplexComparison k).app N =
      (derivedPullback f).map ((DCAG.DerivedPullback.derivedPullbackComplexComparison g).app N) ≫
        (DCAG.DerivedPullback.derivedPullbackComplexComparison f).app
          (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (modulePullbackComp f g)
            (ComplexShape.up ℤ)).hom.app N ≫ eqToHom (by rw [hk])) := by
  subst hk
  simp only [derivedPullbackComplexComparison_app_eq_onComplex, eqToHom_refl, Category.comp_id]
  exact derivedPullbackComparisonOnComplex_comp f g N

end Pullback

variable {R S T : CommRingCat.{u}} (g : R ⟶ S) (h : S ⟶ T)

/-- The composition isomorphism of derived pullback along `Spec T ⟶ Spec S ⟶ Spec R`
([Stacks, Tag 0D5S]). -/
def specDerivedPullbackCompIso :
    specDerivedPullback g ⋙ specDerivedPullback h ≅ specDerivedPullback (g ≫ h) :=
  DCAG.DerivedPullback.schemeFactorIso (Spec.map h) (Spec.map g) (Spec.map (g ≫ h))
    (Spec.map_comp g h).symm

/-- The comparison `(P ⊗ᴸ_R S)~ ⟶ (P ⊗_R S)~` at a complex `P`. -/
private theorem extendScalarsTildeComparison_app (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (extendScalarsTildeComparison R S g).app P =
      (tilde.functor S).mapDerivedCategory.map
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).comparison.app P) ≫
        (tilde.functor S).mapDerivedCategoryFactors.hom.app
          ((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex
            (ComplexShape.up ℤ) |>.obj P) := by
  simp only [extendScalarsTildeComparison, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Category.id_comp]
  exact congrArg _ (Category.id_comp _)

/-- The affine comparison square at a complex: the comparison for `g`, followed by the comparisons
of derived extension of scalars and of derived sheafification with the degreewise functors, is the
pullback of the comparison for sheafification, followed by that for the pullback and by the
isomorphism `g^*P̃ ≅ (P ⊗_R S)~` of [Stacks, Tag 01I9]. -/
private theorem affinePullbackComparison_hom_app_comp (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (affinePullbackComparison R S g).hom.app (DerivedCategory.Q.obj P) ≫
        (tilde.functor S).mapDerivedCategory.map
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).comparison.app P) ≫
        (tilde.functor S).mapDerivedCategoryFactors.hom.app
          ((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex
            (ComplexShape.up ℤ) |>.obj P) =
      (specDerivedPullback g).map ((tilde.functor R).mapDerivedCategoryFactors.hom.app P) ≫
        (DCAG.DerivedPullback.derivedPullbackComplexComparison (Spec.map g).toLRSHom.toShHom).app
          ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) |>.obj P) ≫
        DerivedCategory.Q.map ((tildePullbackComplexIso R S g).hom.app P) := by
  have := AlgebraicGeometry.affinePullbackComparison_fac R S g P
  rw [extendScalarsTildeComparison_app] at this
  simp only [tildeDerivedPullbackComparison, tildeDerivedPullbackFactor,
    tildePullbackComplexCompQIso, NatTrans.comp_app, Iso.trans_hom, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id, Iso.symm_hom] at this
  rw [Category.assoc] at this
  exact this

/-- The composition isomorphism of derived extension of scalars is compatible with the comparisons
on complexes. -/
private theorem derivedExtensionScalarsComp_hom_app_comp_comparison
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (PseudoCoherence.derivedExtensionScalarsComp.{u, u} g.hom h.hom).hom.app
          (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).comparison.app P =
      (totalDerivedExtensionScalars.{u, u, u} h.hom).functor.map
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).comparison.app P) ≫
        (totalDerivedExtensionScalars.{u, u, u} h.hom).comparison.app
          ((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex
            (ComplexShape.up ℤ) |>.obj P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (ModuleCat.extendScalarsComp g.hom h.hom) (ComplexShape.up ℤ)).inv.app P) := by
  rw [PseudoCoherence.derivedExtensionScalarsComp_hom]
  exact PseudoCoherence.derivedExtensionScalarsCompHom_fac.{u, u} g.hom h.hom P

/-- The component of degree `n` of the isomorphism `g^*P̃ ≅ (P ⊗_R S)~` for a complex `P` is the
isomorphism of [Stacks, Tag 01I9] for the module `Pₙ`. -/
theorem tildePullbackComplexIso_hom_app_f (P : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    ((tildePullbackComplexIso R S g).hom.app P).f n = (pullbackTildeIso R S g).hom.app (P.X n) := by
  simp only [tildePullbackComplexIso, HomologicalComplex.comp_f, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, NatIso.mapHomologicalComplex_hom_app_f,
    Functor.mapHomologicalComplexCompIso_hom_app_f,
    Functor.mapHomologicalComplexCompIso_inv_app_f, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

section Generic

variable {𝒜 ℬ 𝒞 𝒟 𝒜' 𝒜'' : Type*} {_ : Category 𝒜} {_ : Category ℬ} {_ : Category 𝒞}
  {_ : Category 𝒟} {_ : Category 𝒜'} {_ : Category 𝒜''} {_ : Preadditive 𝒜} {_ : Preadditive ℬ}
  {_ : Preadditive 𝒞} {_ : Preadditive 𝒟} {_ : Preadditive 𝒜'} {_ : Preadditive 𝒜''}
  (t : 𝒜 ⥤ ℬ) (t' : 𝒜' ⥤ 𝒞) (t'' : 𝒜'' ⥤ 𝒟) (p₁ : ℬ ⥤ 𝒞) (p₂ : 𝒞 ⥤ 𝒟) (p₁₂ p : ℬ ⥤ 𝒟)
  (e₁ : 𝒜 ⥤ 𝒜') (e₂ : 𝒜' ⥤ 𝒜'') (e : 𝒜 ⥤ 𝒜'')
  [t.Additive] [t'.Additive] [t''.Additive] [p₁.Additive] [p₂.Additive] [p₁₂.Additive]
  [p.Additive] [e₁.Additive] [e₂.Additive] [e.Additive]

/-- If a comparison `τ : t ⋙ p ≅ e ⋙ t''` is the composite of `τ₁ : t ⋙ p₁ ≅ e₁ ⋙ t'` and
`τ₂ : t' ⋙ p₂ ≅ e₂ ⋙ t''` through `ν : p ≅ p₁ ⋙ p₂` and `ε : e ≅ e₁ ⋙ e₂`, where `ν` is an equality
of functors followed by the inverse of `μ : p₁ ⋙ p₂ ≅ p₁₂`, then the same holds for the induced
functors on complexes. -/
private theorem mapHomologicalComplex_comparison_cocycle (hp : p = p₁₂) (μ : p₁ ⋙ p₂ ≅ p₁₂)
    (ν : p ≅ p₁ ⋙ p₂) (hν : ν = eqToIso hp ≪≫ μ.symm)
    (τ₁ : t ⋙ p₁ ≅ e₁ ⋙ t') (τ₂ : t' ⋙ p₂ ≅ e₂ ⋙ t'') (τ : t ⋙ p ≅ e ⋙ t'')
    (ε : e ≅ e₁ ⋙ e₂)
    (hτ : τ = Functor.isoWhiskerLeft t ν ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight τ₁ p₂ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft e₁ τ₂ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ε.symm t'')
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex 𝒜 c)
    (E : (p₁₂.mapHomologicalComplex c).obj ((t.mapHomologicalComplex c).obj K) =
      (p.mapHomologicalComplex c).obj ((t.mapHomologicalComplex c).obj K)) :
    (Functor.mapHomologicalComplexCompIso μ c).hom.app ((t.mapHomologicalComplex c).obj K) ≫
        eqToHom E ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (t ⋙ p)) c) ≪≫
          NatIso.mapHomologicalComplex τ c ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (e ⋙ t'')) c).symm).hom.app K =
      (p₂.mapHomologicalComplex c).map
          (((Functor.mapHomologicalComplexCompIso (Iso.refl (t ⋙ p₁)) c) ≪≫
            NatIso.mapHomologicalComplex τ₁ c ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (e₁ ⋙ t')) c).symm).hom.app K) ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (t' ⋙ p₂)) c) ≪≫
            NatIso.mapHomologicalComplex τ₂ c ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (e₂ ⋙ t'')) c).symm).hom.app
          ((e₁.mapHomologicalComplex c).obj K) ≫
        (t''.mapHomologicalComplex c).map
          ((NatIso.mapHomologicalComplex ε c).inv.app K) := by
  subst hp hν hτ
  refine HomologicalComplex.hom_ext _ _ (fun n ↦ ?_)
  simp

end Generic

/-- The isomorphism of [Stacks, Tag 01I9] for complexes is compatible with composition of ring
maps. -/
private theorem tildePullbackComplexIso_comp (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (E : ((Scheme.Modules.pullback (Spec.map h ≫ Spec.map g)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) |>.obj P) =
        ((Scheme.Modules.pullback (Spec.map (g ≫ h))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) |>.obj P)) :
    (Functor.mapHomologicalComplexCompIso
          (Scheme.Modules.pullbackComp (Spec.map h) (Spec.map g)) (ComplexShape.up ℤ)).hom.app
          ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) |>.obj P) ≫
        eqToHom E ≫ (tildePullbackComplexIso R T (g ≫ h)).hom.app P =
      ((Scheme.Modules.pullback (Spec.map h)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map ((tildePullbackComplexIso R S g).hom.app P) ≫
        (tildePullbackComplexIso S T h).hom.app
          ((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex
            (ComplexShape.up ℤ) |>.obj P) ≫
        ((tilde.functor T).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatIso.mapHomologicalComplex
            (ModuleCat.extendScalarsComp g.hom h.hom) (ComplexShape.up ℤ)).inv.app P) := by
  have key := mapHomologicalComplex_comparison_cocycle (tilde.functor R) (tilde.functor S)
      (tilde.functor T)
      (Scheme.Modules.pullback (Spec.map g)) (Scheme.Modules.pullback (Spec.map h))
      (Scheme.Modules.pullback (Spec.map h ≫ Spec.map g))
      (Scheme.Modules.pullback (Spec.map (g ≫ h)))
      (ModuleCat.extendScalars.{u, u, u} g.hom) (ModuleCat.extendScalars.{u, u, u} h.hom)
      (ModuleCat.extendScalars.{u, u, u} (g ≫ h).hom)
      (congrArg Scheme.Modules.pullback (Spec.map_comp g h))
      (Scheme.Modules.pullbackComp (Spec.map h) (Spec.map g)) (pullbackSpecMapCompIso R S T g h)
      rfl (pullbackTildeIso R S g) (pullbackTildeIso S T h) (pullbackTildeIso R T (g ≫ h))
      (ModuleCat.extendScalarsComp g.hom h.hom) (pullbackTildeIso_comp R S T g h) P E
  unfold tildePullbackComplexIso
  exact key

/-! ### The cocycle -/

section Cocycle

/-- Derived pullback along a morphism of schemes, as a functor `D(𝒪_Y) ⥤ D(𝒪_X)`. -/
def schemeDerivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  derivedPullback f.toLRSHom.toShHom

/-- The comparison `Lf^*N ⟶ f^*N` for a complex `N` of `𝒪_Y`-modules. -/
def schemePullbackComparison {X Y : Scheme.{u}} (f : X ⟶ Y) (N : CochainComplex Y.Modules ℤ) :
    (schemeDerivedPullback f).obj (DerivedCategory.Q.obj N) ⟶
      DerivedCategory.Q.obj (((Scheme.Modules.pullback f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj N) :=
  pullbackComparisonOnComplex f N

/-- The comparison `P ⊗ᴸ_R S ⟶ P ⊗_R S` for a complex `P` of `R`-modules. -/
def derivedExtendScalarsComparison {R S : CommRingCat.{u}} (g : R ⟶ S)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj (DerivedCategory.Q.obj P) ⟶
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          P) :=
  (totalDerivedExtensionScalars.{u, u, u} g.hom).comparison.app P

/-- The comparison of derived with degreewise sheafification at a complex of `R`-modules. -/
def derivedTildeComparison (R : CommRingCat.{u}) (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj P) ⟶
      DerivedCategory.Q.obj (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  (tilde.functor R).mapDerivedCategoryFactors.hom.app P

/-- The comparison `L(Spec g)^*M̃ ⟶ (M ⊗ᴸ_R S)~` of [Stacks, Tag 08DW] for `M ∈ D(R)`. -/
def affinePullbackComparisonApp {R S : CommRingCat.{u}} (g : R ⟶ S)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (schemeDerivedPullback (Spec.map g)).obj ((tilde.functor R).mapDerivedCategory.obj M) ⟶
      (tilde.functor S).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj M) :=
  (affinePullbackComparison R S g).hom.app M

/-- The morphism `L(Spec h)^*L(Spec g)^*X ⟶ L(Spec (g ≫ h))^*X` of [Stacks, Tag 0D5S]. -/
def specDerivedPullbackCompApp {R S T : CommRingCat.{u}} (g : R ⟶ S) (h : S ⟶ T)
    (X : DerivedCategory (Spec R).Modules) :
    (schemeDerivedPullback (Spec.map h)).obj ((schemeDerivedPullback (Spec.map g)).obj X) ⟶
      (schemeDerivedPullback (Spec.map (g ≫ h))).obj X :=
  (specDerivedPullbackCompIso g h).hom.app X

/-- The morphism `(M ⊗ᴸ_R S) ⊗ᴸ_S T ⟶ M ⊗ᴸ_R T` for `M ∈ D(R)`. -/
def derivedExtendScalarsCompApp {R S T : CommRingCat.{u}} (g : R ⟶ S) (h : S ⟶ T)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (totalDerivedExtensionScalars.{u, u, u} h.hom).functor.obj
        ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj M) ⟶
      (totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).functor.obj M :=
  (PseudoCoherence.derivedExtensionScalarsComp.{u, u} g.hom h.hom).hom.app M

/-- The morphism `(Spec g)^*P̃ ⟶ (P ⊗_R S)~` of [Stacks, Tag 01I9] for a complex `P`. -/
def tildePullbackComparison {R S : CommRingCat.{u}} (g : R ⟶ S)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((Scheme.Modules.pullback (Spec.map g)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⟶
      ((tilde.functor S).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          P) :=
  (tildePullbackComplexIso R S g).hom.app P

/-- The morphism `(P ⊗_R S) ⊗_S T ⟶ P ⊗_R T` for a complex `P` of `R`-modules. -/
def extendScalarsCompHom {R S T : CommRingCat.{u}} (g : R ⟶ S) (h : S ⟶ T)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((ModuleCat.extendScalars.{u, u, u} h.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          P) ⟶
      ((ModuleCat.extendScalars.{u, u, u} (g ≫ h).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P :=
  (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp g.hom h.hom)
    (ComplexShape.up ℤ)).inv.app P

/-- The morphism `(Spec h)^*(Spec g)^*N ⟶ (Spec (g ≫ h))^*N` for a complex `N`. -/
def specPullbackCompHom {R S T : CommRingCat.{u}} (g : R ⟶ S) (h : S ⟶ T)
    (N : CochainComplex (Spec R).Modules ℤ) :
    ((Scheme.Modules.pullback (Spec.map h)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.pullback (Spec.map g)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ⟶
      ((Scheme.Modules.pullback (Spec.map (g ≫ h))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        N :=
  (Functor.mapHomologicalComplexCompIso
      (Scheme.Modules.pullbackComp (Spec.map h) (Spec.map g)) (ComplexShape.up ℤ)).hom.app N ≫
    eqToHom (by rw [Spec.map_comp])

variable {R S T : CommRingCat.{u}} (g : R ⟶ S) (h : S ⟶ T)

/-- The component of `DCAG.DerivedPullback.derivedPullbackComplexComparison` at a complex is
`schemePullbackComparison`.
-/
private theorem derivedPullbackComplexComparison_app_eq_schemePullbackComparison {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    (N : CochainComplex Y.Modules ℤ) :
    (DCAG.DerivedPullback.derivedPullbackComplexComparison f.toLRSHom.toShHom).app N =
      schemePullbackComparison f N :=
  (derivedPullbackComplexComparison_app_eq_onComplex f.toLRSHom.toShHom N).trans
    (pullbackComparisonOnComplex_eq f N).symm

/-- On a complex `P`, the affine comparison `affinePullbackComparisonApp g` composed with the
comparisons of derived extension of scalars and derived sheafification equals the derived pullback
of `derivedTildeComparison R P` followed by `schemePullbackComparison` and the image of
`tildePullbackComparison g P`. -/
private theorem affinePullbackComparisonApp_comp (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    affinePullbackComparisonApp g (DerivedCategory.Q.obj P) ≫
      (tilde.functor S).mapDerivedCategory.map (derivedExtendScalarsComparison g P) ≫
        derivedTildeComparison S (((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) =
      (schemeDerivedPullback (Spec.map g)).map (derivedTildeComparison R P) ≫
        schemePullbackComparison (Spec.map g) (((tilde.functor R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map (tildePullbackComparison g P) :=
  (affinePullbackComparison_hom_app_comp g P).trans
    (congrArg (fun x ↦ (schemeDerivedPullback (Spec.map g)).map (derivedTildeComparison R P) ≫ x ≫
        DerivedCategory.Q.map (tildePullbackComparison g P))
      (derivedPullbackComplexComparison_app_eq_schemePullbackComparison (Spec.map g)
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)))

/-- On a complex `P`, `derivedExtendScalarsCompApp g h` followed by `derivedExtendScalarsComparison
(g ≫ h) P` equals the composite of the comparisons for `g` and `h` followed by the image of
`extendScalarsCompHom g h P`. -/
private theorem derivedExtendScalarsCompApp_comp (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    derivedExtendScalarsCompApp g h (DerivedCategory.Q.obj P) ≫
      derivedExtendScalarsComparison (g ≫ h) P =
      (totalDerivedExtensionScalars.{u, u, u} h.hom).functor.map
        (derivedExtendScalarsComparison g P) ≫
        derivedExtendScalarsComparison h (((ModuleCat.extendScalars.{u, u, u}
          g.hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map (extendScalarsCompHom g h P) :=
  derivedExtensionScalarsComp_hom_app_comp_comparison g h P

/-- The composition isomorphism of derived pullback along a factorization `k = f ≫ f'` of morphisms
of schemes is compatible with the comparisons on complexes. -/
private theorem schemeFactorIso_hom_app_comp_schemePullbackComparison {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (f' : Y ⟶ Z) (k : X ⟶ Z) (hk : f ≫ f' = k) (N : CochainComplex Z.Modules ℤ) :
    (DCAG.DerivedPullback.schemeFactorIso f f' k hk).hom.app (DerivedCategory.Q.obj N) ≫
        schemePullbackComparison k N =
      (schemeDerivedPullback f).map (schemePullbackComparison f' N) ≫
        schemePullbackComparison f (((Scheme.Modules.pullback f').mapHomologicalComplex
          (ComplexShape.up ℤ)).obj N) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
            (Scheme.Modules.pullbackComp f f') (ComplexShape.up ℤ)).hom.app N ≫
          eqToHom (by rw [hk])) := by
  subst hk
  simp only [← derivedPullbackComplexComparison_app_eq_schemePullbackComparison]
  exact factorIso_hom_app_comp_complexComparison f.toLRSHom.toShHom f'.toLRSHom.toShHom
    (f ≫ f').toLRSHom.toShHom rfl N

/-- The composition isomorphism of derived pullback along `Spec T ⟶ Spec S ⟶ Spec R` is compatible
with the comparisons on complexes. -/
private theorem specDerivedPullbackCompApp_comp (N : CochainComplex (Spec R).Modules ℤ) :
    specDerivedPullbackCompApp g h (DerivedCategory.Q.obj N) ≫
      schemePullbackComparison (Spec.map (g ≫ h)) N =
      (schemeDerivedPullback (Spec.map h)).map (schemePullbackComparison (Spec.map g) N) ≫
        schemePullbackComparison (Spec.map h) (((Scheme.Modules.pullback
          (Spec.map g)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj N) ≫
        DerivedCategory.Q.map (specPullbackCompHom g h N) :=
  schemeFactorIso_hom_app_comp_schemePullbackComparison (Spec.map h) (Spec.map g)
    (Spec.map (g ≫ h)) (Spec.map_comp g h).symm N

/-- The isomorphisms `tildePullbackComparison` are compatible with composition: `specPullbackCompHom
g h` followed by `tildePullbackComparison (g ≫ h)` equals the pullback of `tildePullbackComparison
g` followed by `tildePullbackComparison h` and the sheafification of `extendScalarsCompHom g h`. -/
private theorem tildePullbackComparison_comp (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    specPullbackCompHom g h (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        tildePullbackComparison (g ≫ h) P =
      ((Scheme.Modules.pullback (Spec.map h)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (tildePullbackComparison g P) ≫
        tildePullbackComparison h (((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
        ((tilde.functor T).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendScalarsCompHom g h P) := by
  rw [specPullbackCompHom, Category.assoc]
  exact tildePullbackComplexIso_comp g h P _

/-- Naturality of the affine comparison `affinePullbackComparisonApp h` in the derived-category
object. -/
theorem affinePullbackComparisonApp_naturality {X Y : DerivedCategory (ModuleCat.{u} S)}
    (γ : X ⟶ Y) :
    affinePullbackComparisonApp h X ≫ (tilde.functor T).mapDerivedCategory.map
        ((totalDerivedExtensionScalars.{u, u, u} h.hom).functor.map γ) =
      (schemeDerivedPullback (Spec.map h)).map ((tilde.functor S).mapDerivedCategory.map γ) ≫
        affinePullbackComparisonApp h Y :=
  ((affinePullbackComparison S T h).hom.naturality γ).symm

/-- Naturality of the composition isomorphism `specDerivedPullbackCompApp g h` in the
derived-category object. -/
theorem specDerivedPullbackCompApp_naturality {X Y : DerivedCategory (Spec R).Modules} (φ : X ⟶ Y) :
    specDerivedPullbackCompApp g h X ≫ (schemeDerivedPullback (Spec.map (g ≫ h))).map φ =
      (schemeDerivedPullback (Spec.map h)).map ((schemeDerivedPullback (Spec.map g)).map φ) ≫
        specDerivedPullbackCompApp g h Y :=
  ((specDerivedPullbackCompIso g h).hom.naturality φ).symm

/-- Naturality of `derivedTildeComparison T` in the complex. -/
private theorem derivedTildeComparison_naturality {P P' : CochainComplex (ModuleCat.{u} T) ℤ}
    (ι : P ⟶ P') :
    (tilde.functor T).mapDerivedCategory.map (DerivedCategory.Q.map ι) ≫
      derivedTildeComparison T P' =
      derivedTildeComparison T P ≫
        DerivedCategory.Q.map
          (((tilde.functor T).mapHomologicalComplex (ComplexShape.up ℤ)).map ι) :=
  (tilde.functor T).mapDerivedCategoryFactors.hom.naturality ι

/-- Naturality of the comparison `schemePullbackComparison f` in the complex. -/
private theorem schemePullbackComparison_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {N N' : CochainComplex Y.Modules ℤ} (φ : N ⟶ N') :
    (schemeDerivedPullback f).map (DerivedCategory.Q.map φ) ≫ schemePullbackComparison f N' =
      schemePullbackComparison f N ≫ DerivedCategory.Q.map
        (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  rw [← derivedPullbackComplexComparison_app_eq_schemePullbackComparison,
    ← derivedPullbackComplexComparison_app_eq_schemePullbackComparison]
  exact (DCAG.DerivedPullback.derivedPullbackComplexComparison f.toLRSHom.toShHom).naturality φ

/-- The composition cocycle of the affine comparison square, on a K-flat complex. -/
private theorem affinePullbackComparisonApp_cocycle_of_kFlat
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) :
    (schemeDerivedPullback (Spec.map h)).map
          (affinePullbackComparisonApp g (DerivedCategory.Q.obj P)) ≫
        affinePullbackComparisonApp h
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj (DerivedCategory.Q.obj P)) ≫
        (tilde.functor T).mapDerivedCategory.map
          (derivedExtendScalarsCompApp g h (DerivedCategory.Q.obj P)) =
      specDerivedPullbackCompApp g h
          ((tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≫
        affinePullbackComparisonApp (g ≫ h) (DerivedCategory.Q.obj P) := by
  have hc : IsIso (derivedExtendScalarsComparison (g ≫ h) P) :=
    (totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).comparison_isIso_of_kFlat P hP
  have hf : IsIso (derivedTildeComparison T
      (((ModuleCat.extendScalars.{u, u, u} (g ≫ h).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P)) := by
    rw [derivedTildeComparison]
    infer_instance
  rw [← cancel_mono ((tilde.functor T).mapDerivedCategory.map
    (derivedExtendScalarsComparison (g ≫ h) P) ≫
    derivedTildeComparison T (((ModuleCat.extendScalars.{u, u, u} (g ≫ h).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))]
  simp only [Category.assoc]
  rw [affinePullbackComparisonApp_comp (g ≫ h) P,
    reassoc_of% specDerivedPullbackCompApp_naturality, reassoc_of% specDerivedPullbackCompApp_comp,
    ← Functor.map_comp, tildePullbackComparison_comp, Functor.map_comp, Functor.map_comp,
    ← Functor.map_comp_assoc, derivedExtendScalarsCompApp_comp, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, derivedTildeComparison_naturality,
    reassoc_of% affinePullbackComparisonApp_naturality,
    reassoc_of% affinePullbackComparisonApp_comp h, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  rw [affinePullbackComparisonApp_comp g P, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, reassoc_of% schemePullbackComparison_naturality]

/-- Naturality of the composition isomorphism `derivedExtendScalarsCompApp g h` in the
derived-category object. -/
private theorem derivedExtendScalarsCompApp_naturality {X Y : DerivedCategory (ModuleCat.{u} R)}
    (γ : X ⟶ Y) :
    derivedExtendScalarsCompApp g h X ≫ (totalDerivedExtensionScalars.{u, u, u}
      (g ≫ h).hom).functor.map γ =
      (totalDerivedExtensionScalars.{u, u, u} h.hom).functor.map
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.map γ) ≫
            derivedExtendScalarsCompApp g h Y :=
  ((PseudoCoherence.derivedExtensionScalarsComp.{u, u} g.hom h.hom).hom.naturality γ).symm

/-- The first side of the cocycle is natural in the object of `D(R)`. -/
private theorem affinePullbackComparisonApp_cocycle_left_naturality
    {M N : DerivedCategory (ModuleCat.{u} R)} (γ : M ⟶ N) :
    (schemeDerivedPullback (Spec.map h)).map ((schemeDerivedPullback (Spec.map g)).map
        ((tilde.functor R).mapDerivedCategory.map γ)) ≫
      (schemeDerivedPullback (Spec.map h)).map (affinePullbackComparisonApp g N) ≫
        affinePullbackComparisonApp h
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj N) ≫
        (tilde.functor T).mapDerivedCategory.map (derivedExtendScalarsCompApp g h N) =
      ((schemeDerivedPullback (Spec.map h)).map (affinePullbackComparisonApp g M) ≫
        affinePullbackComparisonApp h
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj M) ≫
        (tilde.functor T).mapDerivedCategory.map (derivedExtendScalarsCompApp g h M)) ≫
        (tilde.functor T).mapDerivedCategory.map
          ((totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).functor.map γ) := by
  simp only [Category.assoc]
  rw [← Functor.map_comp, derivedExtendScalarsCompApp_naturality, Functor.map_comp,
    reassoc_of% affinePullbackComparisonApp_naturality, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, affinePullbackComparisonApp_naturality]

/-- The second side of the cocycle is natural in the object of `D(R)`. -/
private theorem affinePullbackComparisonApp_cocycle_right_naturality
    {M N : DerivedCategory (ModuleCat.{u} R)} (γ : M ⟶ N) :
    (schemeDerivedPullback (Spec.map h)).map ((schemeDerivedPullback (Spec.map g)).map
        ((tilde.functor R).mapDerivedCategory.map γ)) ≫
      specDerivedPullbackCompApp g h ((tilde.functor R).mapDerivedCategory.obj N) ≫
        affinePullbackComparisonApp (g ≫ h) N =
      (specDerivedPullbackCompApp g h ((tilde.functor R).mapDerivedCategory.obj M) ≫
        affinePullbackComparisonApp (g ≫ h) M) ≫
        (tilde.functor T).mapDerivedCategory.map
          ((totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).functor.map γ) := by
  simp only [Category.assoc]
  rw [affinePullbackComparisonApp_naturality,
    ← reassoc_of% specDerivedPullbackCompApp_naturality]

/-- **The composition cocycle of the affine comparison square** of [Stacks, Tag 08DW]. For ring maps
`g : R ⟶ S` and `h : S ⟶ T` and `M ∈ D(R)`, the comparison for `g` pulled back along `Spec h`,
followed by the comparison for `h` and the composition isomorphism of derived extension of
scalars, is the composition isomorphism of [Stacks, Tag 0D5S] followed by the comparison for
`g ≫ h`. -/
theorem affinePullbackComparisonApp_cocycle (M : DerivedCategory (ModuleCat.{u} R)) :
    (schemeDerivedPullback (Spec.map h)).map (affinePullbackComparisonApp g M) ≫
        affinePullbackComparisonApp h
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj M) ≫
        (tilde.functor T).mapDerivedCategory.map (derivedExtendScalarsCompApp g h M) =
      specDerivedPullbackCompApp g h ((tilde.functor R).mapDerivedCategory.obj M) ≫
        affinePullbackComparisonApp (g ≫ h) M := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative M
  rw [← cancel_epi ((schemeDerivedPullback (Spec.map h)).map
      ((schemeDerivedPullback (Spec.map g)).map
        ((tilde.functor R).mapDerivedCategory.map e.hom))),
    affinePullbackComparisonApp_cocycle_left_naturality,
    affinePullbackComparisonApp_cocycle_right_naturality,
    affinePullbackComparisonApp_cocycle_of_kFlat g h P hP]

end Cocycle

end AlgebraicGeometry.StandardModel

end
