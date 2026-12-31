/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomDegreeReading.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomDegreeSource.lean and
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomDegreeTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomCanonicalNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomDegreeNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShiftSquare
public import Preliminaries.MoreOnAlgebra.HomComplex.TargetShift

/-!
# The morphism `Hom(A, B) ⟶ RHom(A, B)` in degree `n`

Let `(C, O)` be a ringed site and let `A` and `B` be complexes of `O`-modules. On `Hⁿ` the morphism
`Hom(A, B) ⟶ RHom(A, B)` is the map from `Hom(A, B[n])` in `K(O)` to `Hom(A, B[n])` in `D(O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.localizationHomAddHom`: the map from `Hom(A, B)` in `K(O)` to
  `Hom(A, B)` in `D(O)`.

## Main results

* `CochainComplex.HomComplex.homComplexHomologyAddEquiv_homComplexMap`: the isomorphism
  `Hⁿ(Hom(K, L)) ≅ Hom(K, L[n])` in the homotopy category is natural.
* `AlgebraicGeometry.RingedSite.homComplexToGlobalDerivedHom_homology_degree`: the statement on
  `Hom(A, B) ⟶ RHom(A, B)`.

## References

* [Stacks Project, Tag 0A5X](https://stacks.math.columbia.edu/tag/0A5X)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace CochainComplex.HomComplex

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The isomorphism `Hⁿ(Hom(K, L)) ≅ Hom(K, L[n])` in the homotopy category is natural in `K` and
`L`. -/
theorem homComplexHomologyAddEquiv_homComplexMap {K K' L L' : CochainComplex C ℤ} (f : K' ⟶ K)
    (g : L ⟶ L') (n : ℤ) (η : (K.HomComplex L).homology n) :
    homComplexHomologyAddEquiv K' L' n
        (HomologicalComplex.homologyMap (homComplexMap f g) n η) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f ≫
        homComplexHomologyAddEquiv K L n η ≫
          (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (g⟦n⟧') := by
  rw [homComplexHomologyAddEquiv, homComplexHomologyAddEquiv, AddEquiv.trans_apply,
    AddEquiv.trans_apply, homologyAddEquiv_homComplexMap f g n η]
  simp only [CohomologyClass.homAddEquiv_apply, toHom_cohomologyClassPrecomp,
    toHom_cohomologyClassPostcomp]

end CochainComplex.HomComplex

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-- The map from `Hom(A, B)` in `K(O)` to `Hom(A, B)` in `D(O)`. -/
def localizationHomAddHom (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj A ⟶
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj B) →+
      (DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj B) :=
  ((Linear.homCongr ℤ
        ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).app A)
        ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).app
          B)).toAddEquiv.toAddMonoidHom).comp
    DerivedCategory.Qh.mapAddHom

/-- The map `localizationHomAddHom` is given by the functor `K(O) ⥤ D(O)`. -/
theorem localizationHomAddHom_apply (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (f : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj A ⟶
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj B) :
    localizationHomAddHom X A B f =
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).app A).inv ≫
        DerivedCategory.Qh.map f ≫
          ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).app B).hom := by
  simp [localizationHomAddHom, Linear.homCongr, Linear.leftComp, Linear.rightComp]

/-- The map from `Hom(A, B)` in `K(O)` to `Hom(A, B)` in `D(O)` is natural for morphisms of
complexes. -/
theorem localizationHomAddHom_naturality
    {A A' B B' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} (u : A' ⟶ A)
    (m : B ⟶ B')
    (f : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj A ⟶
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj B) :
    localizationHomAddHom X A' B'
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map u ≫
          f ≫ (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map m) =
      DerivedCategory.Q.map u ≫ localizationHomAddHom X A B f ≫ DerivedCategory.Q.map m := by
  have hu := (DerivedCategory.quotientCompQhIso
    (SheafOfModules.{u} (ringSheaf X.O))).inv.naturality u
  have hm := (DerivedCategory.quotientCompQhIso
    (SheafOfModules.{u} (ringSheaf X.O))).hom.naturality m
  dsimp only [Functor.comp_map] at hu hm
  rw [localizationHomAddHom_apply, localizationHomAddHom_apply, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc, Iso.app_hom, Iso.app_inv]
  rw [hm, reassoc_of% hu]

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- If `b₁ ≫ b₂ ≫ e.hom = α.hom ≫ p`, then `(α.inv ≫ b₁) ≫ b₂ = p ≫ e.inv`. -/
private lemma inv_comp_eq_comp_inv {C : Type*} [Category C] {W W' Z V V' : C} (α : W ≅ W')
    {p : W' ⟶ Z} {b₁ : W ⟶ V'} {b₂ : V' ⟶ V} (e : V ≅ Z) (h : b₁ ≫ b₂ ≫ e.hom = α.hom ≫ p) :
    (α.inv ≫ b₁) ≫ b₂ = p ≫ e.inv := by
  simp [Iso.eq_comp_inv, h]

/-- For `G` K-injective the morphisms `Hom(F, G)[n] ≅ Hom(F, G[n]) ⟶ RHom(F, G[n])` and
`Hom(F, G)[n] ⟶ RHom(F, G)[n] ≅ RHom(F, G[n])` agree. -/
private theorem homComplexToGlobalDerivedHom_commSq
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [G.IsKInjective] (n : ℤ) :
    CommSq ((DerivedCategory.Q.commShiftIso n).inv.app (F.HomComplex G) ≫
        DerivedCategory.Q.map (homComplexTargetShiftIso F G n).hom)
      ((homComplexToGlobalDerivedHom X F G)⟦n⟧')
      (homComplexToGlobalDerivedHom X F (G⟦n⟧))
      ((((derivedModuleGlobalSections X).commShiftIso n).inv.app
          (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F))).obj
            (DerivedCategory.Q.obj G)) ≫
        (derivedModuleGlobalSections X).map (derivedSheafHomTargetShiftIso X
          (DerivedCategory.Q.obj F) (DerivedCategory.Q.obj G) n).inv) ≫
        (derivedModuleGlobalSections X).map
          (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F))).map
            ((DerivedCategory.Q.commShiftIso n).inv.app G))) := by
  have h : (derivedSheafHomTargetShiftIso X (DerivedCategory.Q.obj F)
          (DerivedCategory.Q.obj G) n).inv ≫
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F))).map
          ((DerivedCategory.Q.commShiftIso n).inv.app G) =
      (derivedSheafHomTargetShiftIsoOfKInjective X F G n).inv := by
    rw [Iso.inv_comp_eq, ← derivedSheafHomTargetShiftIso_eq_ofKInjective X F G n,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, op_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp]
  have h' := (Category.assoc (((derivedModuleGlobalSections X).commShiftIso n).inv.app _) _ _).trans
    (congrArg (((derivedModuleGlobalSections X).commShiftIso n).inv.app _ ≫ ·)
      (((derivedModuleGlobalSections X).map_comp _ _).symm.trans
        (congrArg (derivedModuleGlobalSections X).map h)))
  exact ⟨(inv_comp_eq_comp_inv ((DerivedCategory.Q.commShiftIso n).app (F.HomComplex G))
    ((derivedModuleGlobalSections X).mapIso (derivedSheafHomTargetShiftIsoOfKInjective X F G n) ≪≫
      ((derivedModuleGlobalSections X).commShiftIso n).app _)
    (homComplexToGlobalDerivedHom_shift X F G n)).trans (congrArg (_ ≫ ·) h'.symm)⟩

/-- The statement of `homComplexToGlobalDerivedHom_homology_degree` for `F` K-flat and `G`
K-injective. -/
private theorem homComplexToGlobalDerivedHom_homology_degree_of_isKFlat
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hF : DCAG.SheafOfModules.IsKFlat X.O F) [G.IsKInjective] (n : ℤ)
    (η : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      (DerivedCategory.Q.obj (F.HomComplex G)) : Type u)) :
    globalDerivedHomDegreeEquiv X (DerivedCategory.Q.obj F) (DerivedCategory.Q.obj G) n
          ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
            (homComplexToGlobalDerivedHom X F G) η) ≫
        (DerivedCategory.Q.commShiftIso n).inv.app G =
      localizationHomAddHom X F (G⟦n⟧)
        (homComplexHomologyAddEquiv F G n
          (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).app
            (F.HomComplex G)).hom η)) := by
  have h₁ : CommSq (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).isoShift n).inv.app _)
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        (homComplexToGlobalDerivedHom X F G))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((homComplexToGlobalDerivedHom X F G)⟦n⟧'))
      (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).isoShift n).inv.app _) :=
    ⟨(Functor.isoShift_inv_naturality (F := (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0)) n
      (homComplexToGlobalDerivedHom X F G)).symm⟩
  have h₂ := ConcreteCategory.congr_hom (h₁.horiz_comp ((homComplexToGlobalDerivedHom_commSq X F
    G n).map (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0))).w η
  refine (congrArg (· ≫ (DerivedCategory.Q.commShiftIso n).inv.app G)
    (globalDerivedHomDegreeEquiv_apply X _ _ n _)).trans
      ((derivedSheafHomGlobalSectionsEquiv_naturality_target X (DerivedCategory.Q.obj F)
        ((DerivedCategory.Q.commShiftIso n).inv.app G) _).symm.trans ?_)
  refine (congrArg _ (Eq.trans ?_ h₂.symm)).trans
    ((derivedSheafHomGlobalSectionsEquiv_eq_ofKFlat X F (G⟦n⟧) hF _).trans
      ((homComplexToGlobalDerivedHom_homology_zero_of_isKFlat X F (G⟦n⟧) hF _).trans
        (congrArg (homotopyHomDerivedCategoryEquiv F (G⟦n⟧)) ?_)))
  · exact (ConcreteCategory.congr_hom
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map_comp _ _) _).symm
  · rw [Category.id_comp]
    exact homComplexHomologyAddEquiv_degreeShift_Q F G n η

/-- On `Hⁿ` the morphism `Hom(A, B) ⟶ RHom(A, B)` is the map from `Hom(A, B[n])` in `K(O)` to
`Hom(A, B[n])` in `D(O)`. -/
theorem homComplexToGlobalDerivedHom_homology_degree
    (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (n : ℤ)
    (η : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      (DerivedCategory.Q.obj (A.HomComplex B)) : Type u)) :
    globalDerivedHomDegreeEquiv X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) n
          ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
            (homComplexToGlobalDerivedHom X A B) η) ≫
        (DerivedCategory.Q.commShiftIso n).inv.app B =
      localizationHomAddHom X A (B⟦n⟧)
        (homComplexHomologyAddEquiv A B n
          (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).app
            (A.HomComplex B)).hom η)) := by
  obtain ⟨R, u, hR, hu⟩ := DCAG.SheafOfModules.exists_kFlat_quasiIso X A
  let I := (kInjectiveResolution X).obj B
  let h : B ⟶ I := (kInjectiveAugmentation X).app B
  have : IsIso (DerivedCategory.Q.map u) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hu
  have : IsIso (DerivedCategory.Q.map (h⟦n⟧')) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  have h₁ := ConcreteCategory.congr_hom
    (((⟨homComplexToGlobalDerivedHom_naturality X u h⟩ : CommSq _ _ _ _).map
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n)).w) η
  have h₂ := ConcreteCategory.congr_hom
    ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).hom.naturality
      (homComplexMap u h)) η
  have h₃ := homComplexToGlobalDerivedHom_homology_degree_of_isKFlat X R I hR n
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
      (DerivedCategory.Q.map (homComplexMap u h)) η)
  have h₄ := globalDerivedHomDegreeEquiv_naturality X (DerivedCategory.Q.map u)
    (DerivedCategory.Q.map h) n
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
      (homComplexToGlobalDerivedHom X A B) η)
  have h₅ := homComplexHomologyAddEquiv_homComplexMap u h n
    (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).app
      (A.HomComplex B)).hom η)
  have h₆ := (congrArg (· ≫ (DerivedCategory.Q.commShiftIso n).inv.app I)
    (h₄.symm.trans (congrArg _ h₁.symm))).trans (h₃.trans ((congrArg _
      ((congrArg _ h₂).trans h₅)).trans (localizationHomAddHom_naturality X u (h⟦n⟧') _)))
  rw [Category.assoc, Category.assoc, cancel_epi,
    CategoryTheory.Functor.commShiftIso_inv_naturality DerivedCategory.Q h n, ← Category.assoc,
    cancel_mono] at h₆
  exact h₆

end AlgebraicGeometry.RingedSite

end
