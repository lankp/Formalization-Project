/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsNaturality.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomTransport.lean and
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Preliminaries.CohomologyOnSites.DerivedSections.SectionsKInjectiveNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalHomNaturality
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomology of `RSheafHom` in degree `0` is natural

Let `(C, O)` be a ringed site and `L`, `M ∈ D(O)`. The isomorphism
`H⁰(C, RSheafHom(L, M)) ≅ Hom(L, M)` is natural in `L` and `M`, and it can be computed with every
K-flat complex that represents `L` and every K-injective complex that represents `M`.

## Main results

* `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality`: the
  isomorphism is natural.
* `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_apply_of_isKFlat`: the
  isomorphism is computed with K-flat and K-injective complexes.

## References

* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe w v u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### From morphisms of complexes to morphisms of the derived category -/

/-- For `θ : A ⟶ A'` in `D(O)` between complexes there are a K-flat complex `R`, a
quasi-isomorphism `u : R ⟶ A` and a morphism of complexes `v : R ⟶ A'` with `u ≫ θ = v` in
`D(O)`. -/
theorem exists_kFlat_common_refinement
    {A A' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (θ : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj A') :
    ∃ (R : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
      (_ : DCAG.SheafOfModules.IsKFlat X.O R) (u : R ⟶ A) (v : R ⟶ A'),
      IsIso (DerivedCategory.Q.map u) ∧
        DerivedCategory.Q.map u ≫ θ = DerivedCategory.Q.map v := by
  obtain ⟨Y, s, hs, g, hθ⟩ := DerivedCategory.right_fac θ
  obtain ⟨R, r, hR, hr⟩ := DCAG.SheafOfModules.exists_kFlat_quasiIso X Y
  have hr' : IsIso (DerivedCategory.Q.map r) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hr
  refine ⟨R, hR, r ≫ s, r ≫ g, by rw [CategoryTheory.Functor.map_comp]; infer_instance, ?_⟩
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hθ, Category.assoc,
    IsIso.hom_inv_id_assoc]

section Models

variable {E : Type v} [Category.{w} E]
  (H : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤ AddCommGrpCat.{u})
  (T : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤ E)
  (e : ∀ (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
    DCAG.SheafOfModules.IsKFlat X.O A → I.IsKInjective →
      H.obj (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
        (DerivedCategory.Q.obj I)) →
      (T.obj (DerivedCategory.Q.obj A) ⟶ T.obj (DerivedCategory.Q.obj I)))
  (he : ∀ {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hA' : DCAG.SheafOfModules.IsKFlat X.O A')
    (hI : I.IsKInjective) (hI' : I'.IsKInjective) (k : A' ⟶ A) (m : I ⟶ I')
    (x : H.obj (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
      (DerivedCategory.Q.obj I))),
    e A' I' hA' hI' (H.map (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
        (DerivedCategory.Q.obj I) ≫
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A'))).map
        (DerivedCategory.Q.map m)) x) =
      T.map (DerivedCategory.Q.map k) ≫ e A I hA hI x ≫ T.map (DerivedCategory.Q.map m))

include he in
/-- Let `H` and `T` be functors on `D(O)` and let `H(RSheafHom(A, I)) → Hom(T(A), T(I))` be maps for
`A` K-flat and `I` K-injective. If they are natural for morphisms of complexes, then they are
natural for morphisms of `D(O)`. -/
theorem naturality_of_naturality_Q_map
    {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hA' : DCAG.SheafOfModules.IsKFlat X.O A')
    (hI : I.IsKInjective) (hI' : I'.IsKInjective)
    (φ : DerivedCategory.Q.obj A' ⟶ DerivedCategory.Q.obj A)
    (ψ : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj I')
    (x : H.obj (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
      (DerivedCategory.Q.obj I))) :
    e A' I' hA' hI' (H.map (((derivedSheafHomBifunctor X).map φ.op).app (DerivedCategory.Q.obj I) ≫
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A'))).map ψ) x) =
      T.map φ ≫ e A I hA hI x ≫ T.map ψ := by
  obtain ⟨m, rfl⟩ := exists_Q_map_eq_of_isKInjective X ψ
  obtain ⟨R, hR, u, v, hu, huv⟩ := exists_kFlat_common_refinement X φ
  have h₁ := he hA' hR hI' hI' u (𝟙 I') (H.map
    (((derivedSheafHomBifunctor X).map φ.op).app (DerivedCategory.Q.obj I) ≫
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A'))).map
        (DerivedCategory.Q.map m)) x)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, derivedSheafHomBifunctor_map_comp, huv,
    CategoryTheory.Functor.map_id, Category.comp_id, he hA hR hI hI' v m x, ← huv,
    CategoryTheory.Functor.map_id, Category.comp_id, Functor.map_comp, Category.assoc] at h₁
  exact ((cancel_epi (T.map (DerivedCategory.Q.map u))).1 h₁).symm

include he in
/-- Let `H` and `T` be functors on `D(O)` and let `H(RSheafHom(A, I)) → Hom(T(A), T(I))` be maps for
`A` K-flat and `I` K-injective which are natural for morphisms of complexes. The maps
`H(RSheafHom(L, M)) → Hom(T(L), T(M))` which they give for complexes that represent `L` and `M` are
natural in `L` and `M`. -/
theorem naturality_of_representatives
    {L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hA' : DCAG.SheafOfModules.IsKFlat X.O A')
    (hI : I.IsKInjective) (hI' : I'.IsKInjective)
    (eA : DerivedCategory.Q.obj A ≅ L) (eA' : DerivedCategory.Q.obj A' ≅ L')
    (eI : DerivedCategory.Q.obj I ≅ M) (eI' : DerivedCategory.Q.obj I' ≅ M')
    (φ : L' ⟶ L) (ψ : M ⟶ M') (x : H.obj (((derivedSheafHomBifunctor X).obj (op L)).obj M)) :
    T.map eA'.inv ≫ e A' I' hA' hI' (H.map (derivedSheafHomObjectsModelIso X eA' eI').hom
        (H.map (((derivedSheafHomBifunctor X).map φ.op).app M ≫
          ((derivedSheafHomBifunctor X).obj (op L')).map ψ) x)) ≫ T.map eI'.hom =
      T.map φ ≫ (T.map eA.inv ≫ e A I hA hI (H.map (derivedSheafHomObjectsModelIso X eA eI).hom x) ≫
        T.map eI.hom) ≫ T.map ψ := by
  have h := naturality_of_naturality_Q_map X H T e he hA hA' hI hI' (eA'.hom ≫ φ ≫ eA.inv)
    (eI.hom ≫ ψ ≫ eI'.inv) (H.map (derivedSheafHomObjectsModelIso X eA eI).hom x)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, derivedSheafHomObjectsModelIso_hom,
    derivedSheafHomBifunctor_map_comp] at h
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, derivedSheafHomObjectsModelIso_hom,
    derivedSheafHomBifunctor_map_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  rw [h]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_map,
    Category.comp_id, derivedSheafHomObjectsModelIso_hom]

end Models

/-! ### Global sections -/

/-- The isomorphism `H⁰(C, RSheafHom(A, I)) ≅ H⁰(Γ(C, SheafHom(A, I)))` is natural for the morphisms
of complexes `SheafHom(A, I) ⟶ SheafHom(A', I')`. -/
theorem derivedHomGlobalSectionsComparison_naturality_map
    {A I A' I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [I'.IsKInjective]
    [((sheafHomComplex X A I).obj).IsKInjective]
    [((sheafHomComplex X A' I').obj).IsKInjective]
    (φ : (sheafHomComplex X A I).obj ⟶ (sheafHomComplex X A' I').obj)
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj I))) : Type u)) :
    (derivedHomGlobalSectionsComparison X A' I').hom
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections X).map ((derivedSheafHomComparison X A I).hom ≫
            DerivedCategory.Q.map φ ≫ (derivedSheafHomComparison X A' I').inv)) x) =
      HomologicalComplex.homologyMap (globalSectionsComplexMap X φ) 0
        ((derivedHomGlobalSectionsComparison X A I).hom x) := by
  have hg : (derivedModuleGlobalSections X).map (DerivedCategory.Q.map φ) ≫
        (globalSectionsKInjectiveIso X ((sheafHomComplex X A' I').obj)).inv =
      (globalSectionsKInjectiveIso X ((sheafHomComplex X A I).obj)).inv ≫
        DerivedCategory.Q.map (globalSectionsComplexMap X φ) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (globalSectionsKInjectiveIso_naturality X φ).symm
  have hc : (derivedModuleGlobalSections X).map ((derivedSheafHomComparison X A I).hom ≫
          DerivedCategory.Q.map φ ≫ (derivedSheafHomComparison X A' I').inv) ≫
        (derivedModuleGlobalSections X).map (derivedSheafHomComparison X A' I').hom ≫
          (globalSectionsKInjectiveIso X ((sheafHomComplex X A' I').obj)).inv =
      ((derivedModuleGlobalSections X).map (derivedSheafHomComparison X A I).hom ≫
        (globalSectionsKInjectiveIso X ((sheafHomComplex X A I).obj)).inv) ≫
          DerivedCategory.Q.map (globalSectionsComplexMap X φ) := by
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc, hg]
  have hf := (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).hom.naturality
    (globalSectionsComplexMap X φ)
  have h := (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map_commSq ⟨hc⟩).vert_comp
    ⟨hf⟩).w
  exact ConcreteCategory.congr_hom h x

/-- The isomorphism `H⁰(C, RSheafHom(A, I)) ≅ Hom(A, I)`, for `I` and `SheafHom(A, I)` K-injective,
is natural for morphisms of complexes. -/
theorem derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_naturality
    {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [I'.IsKInjective]
    [((sheafHomComplex X A I).obj).IsKInjective]
    [((sheafHomComplex X A' I').obj).IsKInjective] (k : A' ⟶ A) (m : I ⟶ I')
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj I))) : Type u)) :
    derivedSheafHomGlobalSectionsEquivOfKInjectiveHom X A' I'
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections X).map
            (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
                (DerivedCategory.Q.obj I) ≫
              ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A'))).map
                (DerivedCategory.Q.map m))) x) =
      DerivedCategory.Q.map k ≫
        derivedSheafHomGlobalSectionsEquivOfKInjectiveHom X A I x ≫
          DerivedCategory.Q.map m := by
  have h : ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
        (DerivedCategory.Q.obj I) ≫
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A'))).map
        (DerivedCategory.Q.map m) =
      (derivedSheafHomComparison X A I).hom ≫ DerivedCategory.Q.map (homMap X k m) ≫
        (derivedSheafHomComparison X A' I').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc]
    exact derivedSheafHomComparison_naturality X k m
  rw [h, derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_eq_comparison,
    derivedHomGlobalSectionsComparison_naturality_map,
    sheafHomGlobalHomologyEquivDerivedCategoryHom_naturality,
    derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_eq_comparison]

/-- `derivedSheafHomGlobalSectionsEquiv` in terms of the chosen representatives. -/
theorem derivedSheafHomGlobalSectionsEquiv_apply
    (L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv X L M x =
      (kFlatModelIso X L).inv ≫
        derivedSheafHomGlobalSectionsEquivOfKFlat X (kFlatModel X L) (kInjectiveModel X M)
            (isKFlat_kFlatModel X L)
            ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
              ((derivedModuleGlobalSections X).map
                (derivedSheafHomObjectsModelIso X (kFlatModelIso X L)
                  (kInjectiveModelIso X M)).hom) x) ≫
          (kInjectiveModelIso X M).hom :=
  Category.assoc (kFlatModelIso X L).inv _ (kInjectiveModelIso X M).hom

/-- The isomorphisms `H⁰(C, RSheafHom(L, M)) ≅ Hom(L, M)` which are given by K-flat complexes that
represent `L` and K-injective complexes that represent `M` are natural in `L` and `M`. -/
private theorem globalSections_naturality_of_representatives
    {L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hA' : DCAG.SheafOfModules.IsKFlat X.O A')
    [hI : I.IsKInjective] [hI' : I'.IsKInjective]
    (eA : DerivedCategory.Q.obj A ≅ L) (eA' : DerivedCategory.Q.obj A' ≅ L')
    (eI : DerivedCategory.Q.obj I ≅ M) (eI' : DerivedCategory.Q.obj I' ≅ M')
    (φ : L' ⟶ L) (ψ : M ⟶ M')
    (x : (derivedModuleGlobalSections X ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (((derivedSheafHomBifunctor X).obj (op L)).obj M)) :
    eA'.inv ≫ derivedSheafHomGlobalSectionsEquivOfKFlat X A' I' hA'
        ((derivedModuleGlobalSections X ⋙
          DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
            (derivedSheafHomObjectsModelIso X eA' eI').hom
          ((derivedModuleGlobalSections X ⋙
            DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
              (((derivedSheafHomBifunctor X).map φ.op).app M ≫
                ((derivedSheafHomBifunctor X).obj (op L')).map ψ) x)) ≫ eI'.hom =
      φ ≫ (eA.inv ≫ derivedSheafHomGlobalSectionsEquivOfKFlat X A I hA
        ((derivedModuleGlobalSections X ⋙
          DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
            (derivedSheafHomObjectsModelIso X eA eI).hom x) ≫ eI.hom) ≫ ψ :=
  naturality_of_representatives X
    (derivedModuleGlobalSections X ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0) (𝟭 _)
    (fun A I hA hI ↦ derivedSheafHomGlobalSectionsEquivOfKFlat X A I hA)
    (fun {A A' I I'} hA hA' hI hI' k m x ↦ by
      have := isKInjective_sheafHomComplex_of_isKFlat X A I hA
      have := isKInjective_sheafHomComplex_of_isKFlat X A' I' hA'
      exact derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_naturality X k m x)
    hA hA' hI hI' eA eA' eI eI' φ ψ x

/-- The isomorphism `H⁰(C, RSheafHom(L, M)) ≅ Hom(L, M)` is natural in `L` and `M`. -/
@[stacks 08JA "global sections, naturality in both variables"]
theorem derivedSheafHomGlobalSectionsEquiv_naturality
    {L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (φ : L' ⟶ L) (ψ : M ⟶ M')
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv X L' M'
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections X).map
            (((derivedSheafHomBifunctor X).map φ.op).app M ≫
              ((derivedSheafHomBifunctor X).obj (op L')).map ψ)) x) =
      φ ≫ derivedSheafHomGlobalSectionsEquiv X L M x ≫ ψ := by
  rw [derivedSheafHomGlobalSectionsEquiv_apply, derivedSheafHomGlobalSectionsEquiv_apply]
  exact globalSections_naturality_of_representatives X (isKFlat_kFlatModel X L)
    (isKFlat_kFlatModel X L') _ _ _ _ φ ψ x

/-- The isomorphism `H⁰(C, RSheafHom(L, M)) ≅ Hom(L, M)` is natural in `L`. -/
@[stacks 08JA "global sections, naturality in the source"]
theorem derivedSheafHomGlobalSectionsEquiv_naturality_source
    {L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (φ : L' ⟶ L)
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv X L' M
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections X).map
            (((derivedSheafHomBifunctor X).map φ.op).app M)) x) =
      φ ≫ derivedSheafHomGlobalSectionsEquiv X L M x := by
  have h := derivedSheafHomGlobalSectionsEquiv_naturality X φ (𝟙 M) x
  rwa [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at h

/-- The isomorphism `H⁰(C, RSheafHom(L, M)) ≅ Hom(L, M)` is natural in `M`. -/
@[stacks 08JA "global sections, naturality in the target"]
theorem derivedSheafHomGlobalSectionsEquiv_naturality_target
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    {M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (ψ : M ⟶ M')
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv X L M'
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections X).map
            (((derivedSheafHomBifunctor X).obj (op L)).map ψ)) x) =
      derivedSheafHomGlobalSectionsEquiv X L M x ≫ ψ := by
  have h := derivedSheafHomGlobalSectionsEquiv_naturality X (𝟙 L) ψ x
  rwa [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.id_comp] at h

/-- The isomorphism `H⁰(C, RSheafHom(L, M)) ≅ Hom(L, M)` is given by every K-flat complex `A` that
represents `L` and every K-injective complex `I` that represents `M`. -/
theorem derivedSheafHomGlobalSectionsEquiv_apply_of_isKFlat
    {L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ L) (eI : DerivedCategory.Q.obj I ≅ M)
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv X L M x =
      eA.inv ≫
        derivedSheafHomGlobalSectionsEquivOfKFlat X A I hA
            ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
              ((derivedModuleGlobalSections X).map
                (derivedSheafHomObjectsModelIso X eA eI).hom) x) ≫
          eI.hom := by
  have h := globalSections_naturality_of_representatives X hA (isKFlat_kFlatModel X L) eA
    (kFlatModelIso X L) eI (kInjectiveModelIso X M) (𝟙 L) (𝟙 M) x
  have h₁ : ((derivedSheafHomBifunctor X).map (𝟙 L).op).app M ≫
      ((derivedSheafHomBifunctor X).obj (op L)).map (𝟙 M) = 𝟙 _ := by
    simp
  rw [h₁, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, Category.id_comp,
    Category.comp_id] at h
  exact (derivedSheafHomGlobalSectionsEquiv_apply X L M x).trans h

/-- For `A` K-flat and `I` K-injective the isomorphism `H⁰(C, RSheafHom(A, I)) ≅ Hom(A, I)` is the
one constructed from `A` and `I`. -/
theorem derivedSheafHomGlobalSectionsEquiv_eq_ofKFlat
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [I.IsKInjective]
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj I))) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj I) x =
      derivedSheafHomGlobalSectionsEquivOfKFlat X A I hA x := by
  rw [derivedSheafHomGlobalSectionsEquiv_apply_of_isKFlat X hA (Iso.refl _) (Iso.refl _),
    derivedSheafHomObjectsModelIso_refl, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  exact (Category.id_comp _).trans (Category.comp_id _)

end AlgebraicGeometry.RingedSite

end
