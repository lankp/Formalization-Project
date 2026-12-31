/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexQuasiIso
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex into a K-injective complex

Let `L` be a complex of modules on a ringed site `(C, O)` and `I` a K-injective one. The cohomology
of degree `0` of the sections of `SheafHom(L, I)` over an object `U` is
`Hom_{D(O|_U)}(L|_U, I|_U)`, and that of the global sections is `Hom_{D(O)}(L, I)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.homotopyHomDerivedCategoryEquiv`: morphisms to a K-injective
  complex in the homotopy category and in the derived category agree.
* `AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom`: the statement
  over `U`.
* `AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom`: the statement for
  global sections.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom_naturality`: the
  isomorphism over `U` is natural in `L` and `I`.
* `AlgebraicGeometry.RingedSite.sectionsIso_homMap`,
  `AlgebraicGeometry.RingedSite.globalSectionsIso_homMap_v`: the maps `homMap` on sections and on
  global sections.

## References

* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v r w

namespace CochainComplex.HomComplex

/-- The isomorphism `Hⁿ(Hom(K, L)) ≃ CohomologyClass K L n` is natural in `K` and `L`. -/
theorem homologyAddEquiv_homComplexMap {A : Type u} [Category.{v} A] [Abelian A]
    {K K' L L' : CochainComplex A ℤ} (f : K' ⟶ K) (g : L ⟶ L') (n : ℤ)
    (η : (K.HomComplex L).homology n) :
    homologyAddEquiv K' L' n (HomologicalComplex.homologyMap (homComplexMap f g) n η) =
      cohomologyClassPrecomp f L' n
        (cohomologyClassPostcomp K g n (homologyAddEquiv K L n η)) := by
  refine (ConcreteCategory.congr_hom
    (homComplexMapLeftHomologyMapData f g n).homologyMap_comm η).trans ?_
  change cohomologyClassMap f g n (homologyAddEquiv K L n η) = _
  obtain ⟨z, hz⟩ := (homologyAddEquiv K L n η).mk_surjective
  exact hz ▸ rfl

end CochainComplex.HomComplex

namespace AlgebraicGeometry.RingedSite

open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance] HasDerivedCategory.standard

/-- Morphisms from `K` to a K-injective complex `I` in the homotopy category and in the derived
category agree. -/
noncomputable def homotopyHomDerivedCategoryEquiv
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    (K I : CochainComplex C ℤ) [I.IsKInjective] :
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≃+
      (DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj I) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  exact (qhMapAddEquivOfBijective
      (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) I)).trans
    (CategoryTheory.Linear.homCongr ℤ ((DerivedCategory.quotientCompQhIso C).app K)
      ((DerivedCategory.quotientCompQhIso C).app I)).toAddEquiv

/-- For a K-injective complex `I`, the cohomology of degree `0` of the sections of `SheafHom(L, I)`
over `U` is the group of morphisms `L|_U ⟶ I|_U` in `D(O|_U)`. -/
@[stacks 0A94 "sections over an object"]
noncomputable def sheafHomSectionHomologyEquivDerivedCategoryHom
    (X : RingedSite.{u, u, u})
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] (U : X.C) :
    (sectionComplex X (sheafHomComplex X L I).obj U).homology 0 ≃+
      (DerivedCategory.Q.obj (restrictComplex X L U) ⟶
        DerivedCategory.Q.obj (restrictComplex X I U)) :=
  (sheafHomComplexSectionHomologyEquivHomotopyCategory X L I U 0).trans <| by
    let : (restrictComplex X I U).IsKInjective :=
      DCAG.Cohomology.Localization.isKInjective_over X.J
        (ringSheaf X.O) U I
    let q := HomotopyCategory.quotient
      (SheafOfModules ((ringSheaf X.O).over U)) (ComplexShape.up ℤ)
    exact (CategoryTheory.Linear.homCongr ℤ (Iso.refl _)
      (q.mapIso ((shiftFunctorZero _ ℤ).app (restrictComplex X I U)))).toAddEquiv.trans
        (homotopyHomDerivedCategoryEquiv (restrictComplex X L U)
          (restrictComplex X I U))

/-- For a K-injective complex `I`, the cohomology of degree `0` of the global sections of
`SheafHom(L, I)` is the group of morphisms `L ⟶ I` in `D(O)`. -/
@[stacks 0A94 "global sections"]
noncomputable def sheafHomGlobalHomologyEquivDerivedCategoryHom
    (X : RingedSite.{u, v, r})
    [HasSheafify X.J AddCommGrpCat.{max u v w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
    (L I : CochainComplex
      (SheafOfModules.{max u v w} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] :
    (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0 ≃+
      (DerivedCategory.Q.obj L ⟶ DerivedCategory.Q.obj I) :=
  (sheafHomComplexHomologyEquivHomotopyCategory X L I 0).trans <| by
    let q := HomotopyCategory.quotient
      (SheafOfModules.{max u v w} (ringSheaf X.O)) (ComplexShape.up ℤ)
    exact (CategoryTheory.Linear.homCongr ℤ (Iso.refl _)
      (q.mapIso ((shiftFunctorZero _ ℤ).app I))).toAddEquiv.trans
        (homotopyHomDerivedCategoryEquiv L I)

section Naturality

open Opposite CochainComplex.HomComplex

variable (X : RingedSite.{u, u, u})

/-- The morphism of complexes of sections over `U` that a morphism of complexes of `O`-modules
induces. -/
noncomputable abbrev sectionComplexMap (U : X.C)
    {A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (φ : A ⟶ B) :
    sectionComplex X A U ⟶ sectionComplex X B U :=
  ((sheafToPresheaf X.J AddCommGrpCat.{u} ⋙
      (evaluation X.Cᵒᵖ AddCommGrpCat.{u}).obj (op U)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
    (((SheafOfModules.toSheaf (ringSheaf X.O)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ)

/-- On sections over `U` the morphism `homMap k m` is `z ↦ k|_U ≫ z ≫ m|_U`. -/
lemma sectionsIso_homMap (U : X.C)
    {K K' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : K' ⟶ K) (m : M ⟶ M') :
    sectionComplexMap X U (homMap X k m) ≫ ((sheafHomComplex X K' M').sectionsIso U).hom =
      ((sheafHomComplex X K M).sectionsIso U).hom ≫
        homComplexMap (restrictComplexMap X U k) (restrictComplexMap X U m) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Cochain.ext _ _ fun p q hpq ↦ ?_
  exact (sectionsIso_homMap_v X k m U n p q hpq s).trans (cochainMap_v (restrictComplexMap X U k)
    (restrictComplexMap X U m) n p q hpq _).symm

section Localization

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- The isomorphism `homotopyHomDerivedCategoryEquiv` is given by the localization functor. -/
theorem homotopyHomDerivedCategoryEquiv_apply (K I : CochainComplex C ℤ) [I.IsKInjective]
    (θ : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) :
    homotopyHomDerivedCategoryEquiv K I θ =
      (((DerivedCategory.quotientCompQhIso C).app K).inv ≫ DerivedCategory.Qh.map θ) ≫
        ((DerivedCategory.quotientCompQhIso C).app I).hom := rfl

/-- The isomorphism `homotopyHomDerivedCategoryEquiv` is natural in both complexes. -/
theorem homotopyHomDerivedCategoryEquiv_naturality {K K' I I' : CochainComplex C ℤ}
    [I.IsKInjective] [I'.IsKInjective] (f : K' ⟶ K) (g : I ⟶ I')
    (θ : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) :
    homotopyHomDerivedCategoryEquiv K' I'
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f ≫ θ ≫
          (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g) =
      DerivedCategory.Q.map f ≫ homotopyHomDerivedCategoryEquiv K I θ ≫
        DerivedCategory.Q.map g := by
  have hf := (DerivedCategory.quotientCompQhIso C).inv.naturality f
  have hg := (DerivedCategory.quotientCompQhIso C).hom.naturality g
  rw [homotopyHomDerivedCategoryEquiv_apply, homotopyHomDerivedCategoryEquiv_apply]
  simp only [Iso.app_inv, Iso.app_hom, Functor.comp_map, Functor.map_comp,
    Category.assoc] at hf hg ⊢
  rw [hg, ← reassoc_of% hf]

end Localization

/-- The morphism `L|_U ⟶ I|_U` in the homotopy category that a class of degree `0` of the complex of
sections of `SheafHom(L, I)` over `U` gives. -/
noncomputable def sheafHomSectionHomotopyCategoryHom
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C)
    (η : (sectionComplex X (sheafHomComplex X L I).obj U).homology 0) :
    (HomotopyCategory.quotient
        (SheafOfModules.{u} ((ringSheaf X.O).over U))
        (ComplexShape.up ℤ)).obj (restrictComplex X L U) ⟶
      (HomotopyCategory.quotient
        (SheafOfModules.{u} ((ringSheaf X.O).over U))
        (ComplexShape.up ℤ)).obj (restrictComplex X I U) :=
  (𝟙 _ ≫ sheafHomComplexSectionHomologyEquivHomotopyCategory X L I U 0 η) ≫
    (HomotopyCategory.quotient
        (SheafOfModules.{u} ((ringSheaf X.O).over U))
        (ComplexShape.up ℤ)).map
      ((shiftFunctorZero (CochainComplex
          (SheafOfModules.{u} ((ringSheaf X.O).over U)) ℤ) ℤ).app
        (restrictComplex X I U)).hom

/-- `sheafHomSectionHomotopyCategoryHom` in terms of cohomology classes of cochains. -/
theorem sheafHomSectionHomotopyCategoryHom_eq
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C)
    (η : (sectionComplex X (sheafHomComplex X L I).obj U).homology 0) :
    sheafHomSectionHomotopyCategoryHom X L I U η =
      (𝟙 _ ≫ CohomologyClass.homAddEquiv
          (homologyAddEquiv (restrictComplex X L U) (restrictComplex X I U) 0
            (HomologicalComplex.homologyMap ((sheafHomComplex X L I).sectionsIso U).hom 0 η))) ≫
        (HomotopyCategory.quotient
            (SheafOfModules.{u} ((ringSheaf X.O).over U))
            (ComplexShape.up ℤ)).map
          ((shiftFunctorZero (CochainComplex
              (SheafOfModules.{u} ((ringSheaf X.O).over U)) ℤ) ℤ).app
            (restrictComplex X I U)).hom := rfl

/-- The cohomology class of the image under `homMap k m` is the original one composed with `k|_U`
and `m|_U`. -/
private lemma homologyAddEquiv_sectionsIso_homMap
    {L L' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : L' ⟶ L) (m : I ⟶ I') (U : X.C)
    (η : (sectionComplex X (sheafHomComplex X L I).obj U).homology 0) :
    homologyAddEquiv (restrictComplex X L' U) (restrictComplex X I' U) 0
        (HomologicalComplex.homologyMap ((sheafHomComplex X L' I').sectionsIso U).hom 0
          (HomologicalComplex.homologyMap (sectionComplexMap X U (homMap X k m)) 0 η)) =
      cohomologyClassPrecomp (restrictComplexMap X U k) (restrictComplex X I' U) 0
        (cohomologyClassPostcomp (restrictComplex X L U) (restrictComplexMap X U m) 0
          (homologyAddEquiv (restrictComplex X L U) (restrictComplex X I U) 0
            (HomologicalComplex.homologyMap
              ((sheafHomComplex X L I).sectionsIso U).hom 0 η))) := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    sectionsIso_homMap, HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply,
    homologyAddEquiv_homComplexMap]

/-- `sheafHomSectionHomotopyCategoryHom` is natural in both complexes. -/
theorem sheafHomSectionHomotopyCategoryHom_naturality
    {L L' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : L' ⟶ L) (m : I ⟶ I') (U : X.C)
    (η : (sectionComplex X (sheafHomComplex X L I).obj U).homology 0) :
    sheafHomSectionHomotopyCategoryHom X L' I' U
        (HomologicalComplex.homologyMap (sectionComplexMap X U (homMap X k m)) 0 η) =
      (HomotopyCategory.quotient
          (SheafOfModules.{u} ((ringSheaf X.O).over U))
          (ComplexShape.up ℤ)).map (restrictComplexMap X U k) ≫
        sheafHomSectionHomotopyCategoryHom X L I U η ≫
          (HomotopyCategory.quotient
            (SheafOfModules.{u} ((ringSheaf X.O).over U))
            (ComplexShape.up ℤ)).map (restrictComplexMap X U m) := by
  rw [sheafHomSectionHomotopyCategoryHom_eq X L' I' U _,
    sheafHomSectionHomotopyCategoryHom_eq X L I U η, homologyAddEquiv_sectionsIso_homMap]
  simp only [CohomologyClass.homAddEquiv_apply, toHom_cohomologyClassPrecomp,
    toHom_cohomologyClassPostcomp, Category.id_comp, Category.assoc]
  have hz := (shiftFunctorZero
    (CochainComplex (SheafOfModules.{u} ((ringSheaf X.O).over U)) ℤ)
      ℤ).hom.naturality (restrictComplexMap X U m)
  simp only [Iso.app_hom, Functor.id_map] at hz ⊢
  rw [← Functor.map_comp, ← Functor.map_comp, hz]

/-- The isomorphism `sheafHomSectionHomologyEquivDerivedCategoryHom` is
`sheafHomSectionHomotopyCategoryHom` followed by the localization functor. -/
theorem sheafHomSectionHomologyEquivDerivedCategoryHom_apply
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] (U : X.C)
    [(restrictComplex X I U).IsKInjective]
    (η : (sectionComplex X (sheafHomComplex X L I).obj U).homology 0) :
    sheafHomSectionHomologyEquivDerivedCategoryHom X L I U η =
      homotopyHomDerivedCategoryEquiv (restrictComplex X L U) (restrictComplex X I U)
        (sheafHomSectionHomotopyCategoryHom X L I U η) := rfl

/-- The isomorphism of `H⁰` of the sections of `SheafHom(L, I)` over `U` with
`Hom_{D(O|_U)}(L|_U, I|_U)` is natural in `L` and `I`. -/
@[stacks 0A94 "sections over an object, naturality"]
theorem sheafHomSectionHomologyEquivDerivedCategoryHom_naturality
    {L L' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [I'.IsKInjective] (k : L' ⟶ L) (m : I ⟶ I') (U : X.C)
    (η : (sectionComplex X (sheafHomComplex X L I).obj U).homology 0) :
    sheafHomSectionHomologyEquivDerivedCategoryHom X L' I' U
        (HomologicalComplex.homologyMap (sectionComplexMap X U (homMap X k m)) 0 η) =
      DerivedCategory.Q.map (restrictComplexMap X U k) ≫
        sheafHomSectionHomologyEquivDerivedCategoryHom X L I U η ≫
          DerivedCategory.Q.map (restrictComplexMap X U m) := by
  have : (restrictComplex X I U).IsKInjective :=
    DCAG.Cohomology.Localization.isKInjective_over X.J
      (ringSheaf X.O) U I
  have : (restrictComplex X I' U).IsKInjective :=
    DCAG.Cohomology.Localization.isKInjective_over X.J
      (ringSheaf X.O) U I'
  rw [sheafHomSectionHomologyEquivDerivedCategoryHom_apply X L' I' U _,
    sheafHomSectionHomotopyCategoryHom_naturality, homotopyHomDerivedCategoryEquiv_naturality,
    sheafHomSectionHomologyEquivDerivedCategoryHom_apply X L I U η]

end Naturality

section GlobalNaturality

open Opposite CochainComplex.HomComplex

variable (X : RingedSite.{u, v, r})

/-- The morphism of complexes of global sections that a morphism of complexes of `O`-modules
induces. -/
noncomputable abbrev globalSectionsComplexMap
    {A B : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ}
    (φ : A ⟶ B) :
    globalSectionsComplex X A ⟶ globalSectionsComplex X B :=
  ((abelianGlobalSectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (((SheafOfModules.toSheaf (ringSheaf X.O)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ)

/-- The components of `globalSectionsComplexMap` at a global section. -/
lemma globalSectionsComplexMap_val
    {A B : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ}
    (φ : A ⟶ B) (n : ℤ)
    (s : (globalSectionsComplex X A).X n) (U : X.C) :
    (AddCommGrpCat.Hom.hom ((globalSectionsComplexMap X φ).f n) s).val (op U) =
      ((φ.f n).val.app (op U)) (s.val (op U)) := rfl

/-- On global sections the morphism `homMap k m` is `z ↦ k ≫ z ≫ m`. -/
lemma globalSectionsIso_homMap_v
    {K K' M M' : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ}
    (k : K' ⟶ K) (m : M ⟶ M')
    (n p q : ℤ) (hpq : p + n = q)
    (s : (globalSectionsComplex X (sheafHomComplex X K M).obj).X n) :
    (AddCommGrpCat.Hom.hom ((sheafHomComplex X K' M').globalSectionsIso.hom.f n)
        (AddCommGrpCat.Hom.hom ((globalSectionsComplexMap X (homMap X k m)).f n) s)).down.v
          p q hpq =
      k.f p ≫ (AddCommGrpCat.Hom.hom ((sheafHomComplex X K M).globalSectionsIso.hom.f n)
        s).down.v p q hpq ≫ m.f q := by
  ext U x
  obtain ⟨U⟩ := U
  have key := sectionsIso_homMap_v X k m U n p q hpq
    (show ((sheafHomComplex X K M).obj.X n).val.obj (op U) from s.val (op U))
  rw [sheafHomComplex_globalSectionsIso_v_app X K' M' n p q hpq
      (AddCommGrpCat.Hom.hom ((globalSectionsComplexMap X (homMap X k m)).f n) s) U x,
    globalSectionsComplexMap_val, key]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  exact congrArg ((m.f q).val.app (op U))
    (sheafHomComplex_globalSectionsIso_v_app X K M n p q hpq s U _).symm

end GlobalNaturality

end AlgebraicGeometry.RingedSite

end
