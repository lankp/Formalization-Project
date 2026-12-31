/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedSingleCounitCompatible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedSingleCounit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.ModulesSpellingBridge
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre

/-!
# The counit of derived pullback and direct image for modules

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces, `M` a quasi-coherent `𝒪_X`-module and `a
: G ⟶ f_* M`. This gives a map `Lf^* G ⟶ Lf^* f_* M ≅ Lf^* Rf_* M ⟶ M`. If the adjoint `f^* G ⟶ M`
of `a` is an isomorphism, it is the map `Lf^* G ⟶ f^* G` followed by an isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.SingleCounitCompatible`: this condition.

## Main results

* `DCAG.DerivedSingleCounit.exists_single_counit`,
  `DCAG.DerivedSingleCounit.exists_single_counit_comparison`: the statement for abstract functors.

## References

* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.DerivedSingleCounit

variable {A Bc : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category Bc] [Abelian Bc] [HasDerivedCategory Bc]

/-- In a category let `sa ≫ qi₂ = qi₁ ≫ qa` and `qas = qa ≫ qs`. Then `sa ≫ qi₂ ≫ qs = qi₁ ≫ qas`,
also with an identity `i` in front of the right side. -/
theorem comp_comp_shape {C : Type*} [Category C] {X₁ X₂ Y₁ Y₂ Z : C} (sa : X₁ ⟶ X₂)
    (qi₂ : X₂ ⟶ Y₂) (qs : Y₂ ⟶ Z) (i : X₁ ⟶ X₁) (qi₁ : X₁ ⟶ Y₁) (qa : Y₁ ⟶ Y₂) (qas : Y₁ ⟶ Z)
    (hi : i = 𝟙 _) (h : sa ≫ qi₂ = qi₁ ≫ qa) (hc : qas = qa ≫ qs) :
    sa ≫ qi₂ ≫ qs = i ≫ qi₁ ≫ qas := by
  subst hi hc
  simp [reassoc_of% h]

omit [HasDerivedCategory A] in
/-- The map `a[0]` followed by the inverse of the isomorphism for `w` is the image of a map of
complexes. -/
@[reassoc]
theorem singleFunctor_map_comp_mapSingleQhIso_inv (w : A ⥤ Bc) [w.Additive] {G : Bc} {M : A}
    (a : G ⟶ w.obj M) :
    (DerivedCategory.singleFunctor Bc 0).map a ≫
        (DCAG.DerivedFunctor.mapSingleQhIso w 0).inv.app M =
      (DerivedCategory.singleFunctorIsoCompQ Bc 0).hom.app G ≫
        (DerivedCategory.quotientCompQhIso Bc).inv.app
          ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient Bc (ComplexShape.up ℤ)).map
          ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).map a ≫
            (HomologicalComplex.singleMapHomologicalComplex w (ComplexShape.up ℤ) 0).inv.app
              M)) := by
  rw [mapSingleQhIso_inv_app]
  exact comp_comp_shape _ _ _ _ _ _ _ rfl
    ((DerivedCategory.quotientCompQhIso Bc).inv.naturality
      ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).map a))
    (by rw [Functor.map_comp, Functor.map_comp]; rfl)

/-- Let `L ⊣ R` be an adjunction and `f = qi ≫ θ ≫ uK ≫ R d`. If the counit after `L uK` and the
image of `θ` under `L` factor through `c₁` and `c₂` as stated, then the counit after `L f` is `L qi
≫ c₁ ≫ k ≫ m ≫ vh`. -/
theorem exists_single_counit_shape {C D : Type*} [Category C] [Category D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {X₀ X₁ X₂ : C} {Y₀ Y₁ : D} {Z₁ Z₂ Z₃ Z₄ : D}
    (i : X₀ ⟶ X₀) (qi : X₀ ⟶ X₁) (θ : X₁ ⟶ X₂) (uK : X₂ ⟶ R.obj Y₀) (d : Y₀ ⟶ Y₁)
    (c₂ : L.obj X₂ ⟶ Z₂) (e : Z₂ ⟶ Y₀) (c₁ : L.obj X₁ ⟶ Z₁) (Pθ : Z₁ ⟶ Z₂)
    (k : Z₁ ⟶ Z₃) (m : Z₃ ⟶ Z₄) (vh : Z₄ ⟶ Y₁) (hi : i = 𝟙 _)
    (hLu : L.map uK ≫ adj.counit.app Y₀ = c₂ ≫ e) (hn : L.map θ ≫ c₂ = c₁ ≫ Pθ)
    (hD : Pθ ≫ e ≫ d = k ≫ m ≫ vh) :
    L.map ((i ≫ qi ≫ θ) ≫ uK ≫ R.map d) ≫ adj.counit.app Y₁ =
      L.map i ≫ (L.map qi ≫ c₁ ≫ k ≫ m) ≫ vh := by
  subst hi
  have hc := adj.counit.naturality d
  simp only [Functor.comp_map, Functor.id_map] at hc
  simp only [Functor.map_comp, Category.assoc, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hc, reassoc_of% hLu, reassoc_of% hn, hD]

omit [HasDerivedCategory A] [HasDerivedCategory Bc] in
/-- The counit for complexes after `P(a[0])`, in terms of the isomorphism of the left adjoints. -/
theorem complex_counit_comp (F : A ⥤ Bc) [F.Additive] (P mp : Bc ⥤ A) [P.Additive] [mp.Additive]
    (adjT : P ⊣ F) (adjM : mp ⊣ F) {G : Bc} {M : A} (a : G ⟶ F.obj M) :
    (P.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).map a ≫
          (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M) ≫
      (NatTrans.mapHomologicalComplex adjT.counit (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M) =
    (NatIso.mapHomologicalComplex (adjT.leftAdjointUniq adjM) (ComplexShape.up ℤ)).hom.app
        ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G) ≫
      (HomologicalComplex.singleMapHomologicalComplex mp (ComplexShape.up ℤ) 0).hom.app G ≫
        (HomologicalComplex.single A (ComplexShape.up ℤ) 0).map ((adjM.homEquiv _ _).symm a) := by
  rw [Functor.map_comp, Category.assoc, complex_counit F P mp adjT adjM M]
  have h₁ :=
    (NatIso.mapHomologicalComplex (adjT.leftAdjointUniq adjM) (ComplexShape.up ℤ)).hom.naturality
    ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).map a)
  have h₂ :=
    (HomologicalComplex.singleMapHomologicalComplex mp (ComplexShape.up ℤ) 0).hom.naturality a
  simp only [Functor.comp_map] at h₁ h₂
  rw [reassoc_of% h₁, reassoc_of% h₂, Adjunction.homEquiv_counit, Functor.map_comp]

/-- Let `L ⊣ R` be an adjunction of derived functors of an adjunction `P ⊣ F`, and `mp ⊣ w` an
adjunction with `F = w` and `P ≅ mp`. If the adjoint of `a : G ⟶ w M` is an isomorphism, then
`L(G[0]) ⟶ L((w M)[0]) ⟶ L(R(M[0])) ⟶ M[0]` is the map `L(G[0]) ⟶ (mp G)[0]` followed by an
isomorphism. -/
theorem exists_single_counit (F w : A ⥤ Bc) [F.Additive] [w.Additive] (hF : F = w)
    (P mp : Bc ⥤ A) (hP : P.Additive) (hmp : mp.Additive) (adjT : P ⊣ F) (adjM : mp ⊣ w)
    (L : DerivedCategory Bc ⥤ DerivedCategory A) (R : DerivedCategory A ⥤ DerivedCategory Bc)
    (adjD : L ⊣ R)
    (u : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (cmp : DerivedCategory.Qh ⋙ L ⟶ P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (h0 : ∀ K, L.map (u.app K) ≫ adjD.counit.app (DerivedCategory.Qh.obj K) =
      cmp.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
          ((adjT.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).counit.app K))
    (E : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh =
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (α : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (hα : α = eqToHom E ≫ u)
    {G : Bc} {M : A} (a : G ⟶ w.obj M) (ha : IsIso ((adjM.homEquiv _ _).symm a))
    (i₁ : (DerivedCategory.singleFunctor Bc 0).obj G ⟶ (DerivedCategory.singleFunctor Bc 0).obj G)
    (hi₁ : i₁ = 𝟙 _)
    (i₂ : R.obj ((DerivedCategory.singleFunctor A 0).obj M) ⟶
      R.obj ((DerivedCategory.singleFunctor A 0).obj M)) (hi₂ : i₂ = 𝟙 _) :
    ∃ v : DerivedCategory.Q.obj ((mp.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≅
        (DerivedCategory.singleFunctor A 0).obj M,
      L.map (i₁ ≫ ((DerivedCategory.singleFunctor Bc 0).map a ≫
          ((DCAG.DerivedFunctor.mapSingleQhIso w 0).inv.app M ≫
            α.app ((HomotopyCategory.singleFunctor A 0).obj M) ≫
            R.map ((DerivedCategory.singleFunctorIsoCompQh A 0).inv.app M))) ≫ i₂) ≫
        adjD.counit.app ((DerivedCategory.singleFunctor A 0).obj M) =
      L.map ((DerivedCategory.singleFunctorIsoCompQ Bc 0).hom.app G) ≫
        (L.map ((DerivedCategory.quotientCompQhIso Bc).inv.app
            ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≫
          cmp.app ((HomotopyCategory.quotient Bc (ComplexShape.up ℤ)).obj
            ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≫
          (DerivedCategory.quotientCompQhIso A).hom.app
            ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≫
          DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
            (adjT.leftAdjointUniq (adjM.ofNatIsoRight (eqToIso hF).symm))
              (ComplexShape.up ℤ)).hom.app
              ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G))) ≫ v.hom := by
  subst hF hi₁ hi₂ hα
  have hadj : adjM.ofNatIsoRight (eqToIso rfl).symm = adjM := by
    ext X
    simp [Adjunction.ofNatIsoRight]
  rw [hadj]
  let τ := (adjM.homEquiv _ _).symm a
  refine ⟨DerivedCategory.Q.mapIso
    ((HomologicalComplex.singleMapHomologicalComplex mp (ComplexShape.up ℤ) 0).app G ≪≫
      (HomologicalComplex.single A (ComplexShape.up ℤ) 0).mapIso (asIso τ)), ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [singleFunctor_map_comp_mapSingleQhIso_inv_assoc]
  refine exists_single_counit_shape adjD _ _ _ _ _ _ _ _ _ _ _ _ rfl (h0 _)
    (cmp.naturality _) ?_
  rw [singleFunctorIsoCompQh_inv_app]
  refine (map_comp_map_comp_quotientCompQhIso_hom_app _ _ _ _ _
    (complex_counit_comp F P mp adjT adjM a)).trans ?_
  simp only [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, Iso.app_hom, asIso_hom, τ]

/-- In a category, `x ≫ (p ≫ q ≫ r ≫ s) ≫ t = x ≫ (p ≫ q ≫ r) ≫ st` for `st = s ≫ t`. -/
theorem assoc_shape {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : C} (x : X₀ ⟶ X₁)
    (p : X₁ ⟶ X₂) (q : X₂ ⟶ X₃) (r : X₃ ⟶ X₄) (s : X₄ ⟶ X₅) (t : X₅ ⟶ X₆) (st : X₄ ⟶ X₆)
    (hst : st = s ≫ t) : x ≫ (p ≫ q ≫ r ≫ s) ≫ t = x ≫ (p ≫ q ≫ r) ≫ st := by
  subst hst
  simp only [Category.assoc]

/-- The theorem `exists_single_counit` with the map `L(G[0]) ⟶ (P G)[0]` in place of `L(G[0]) ⟶ (mp
G)[0]`. -/
theorem exists_single_counit_comparison (F w : A ⥤ Bc) [F.Additive] [w.Additive] (hF : F = w)
    (P mp : Bc ⥤ A) (hP : P.Additive) (hmp : mp.Additive) (adjT : P ⊣ F) (adjM : mp ⊣ w)
    (L : DerivedCategory Bc ⥤ DerivedCategory A) (R : DerivedCategory A ⥤ DerivedCategory Bc)
    (adjD : L ⊣ R)
    (u : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (cmp : DerivedCategory.Qh ⋙ L ⟶ P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (h0 : ∀ K, L.map (u.app K) ≫ adjD.counit.app (DerivedCategory.Qh.obj K) =
      cmp.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
          ((adjT.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).counit.app K))
    (E : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh =
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (α : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (hα : α = eqToHom E ≫ u)
    {G : Bc} {M : A} (a : G ⟶ w.obj M) (ha : IsIso ((adjM.homEquiv _ _).symm a))
    (i₁ : (DerivedCategory.singleFunctor Bc 0).obj G ⟶ (DerivedCategory.singleFunctor Bc 0).obj G)
    (hi₁ : i₁ = 𝟙 _)
    (i₂ : R.obj ((DerivedCategory.singleFunctor A 0).obj M) ⟶
      R.obj ((DerivedCategory.singleFunctor A 0).obj M)) (hi₂ : i₂ = 𝟙 _) :
    ∃ v : DerivedCategory.Q.obj ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≅
        (DerivedCategory.singleFunctor A 0).obj M,
      L.map (i₁ ≫ ((DerivedCategory.singleFunctor Bc 0).map a ≫
          ((DCAG.DerivedFunctor.mapSingleQhIso w 0).inv.app M ≫
            α.app ((HomotopyCategory.singleFunctor A 0).obj M) ≫
            R.map ((DerivedCategory.singleFunctorIsoCompQh A 0).inv.app M))) ≫ i₂) ≫
        adjD.counit.app ((DerivedCategory.singleFunctor A 0).obj M) =
      L.map ((DerivedCategory.singleFunctorIsoCompQ Bc 0).hom.app G) ≫
        (L.map ((DerivedCategory.quotientCompQhIso Bc).inv.app
            ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≫
          cmp.app ((HomotopyCategory.quotient Bc (ComplexShape.up ℤ)).obj
            ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≫
          (DerivedCategory.quotientCompQhIso A).hom.app
            ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G))) ≫ v.hom := by
  obtain ⟨v, hv⟩ := exists_single_counit F w hF P mp hP hmp adjT adjM L R adjD u cmp h0 E α hα a
    ha i₁ hi₁ i₂ hi₂
  refine ⟨DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
    (adjT.leftAdjointUniq (adjM.ofNatIsoRight (eqToIso hF).symm)) (ComplexShape.up ℤ)).app
      ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≪≫ v, ?_⟩
  rw [hv]
  exact assoc_shape _ _ _ _ _ _ _ rfl

end DCAG.DerivedSingleCounit

namespace AlgebraicGeometry.Space

attribute [-instance] AlgebraicGeometry.Space.modules_abelian
attribute [local instance] HasDerivedCategory.standard SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The condition on an affine morphism `f : X ⟶ Y`, a quasi-coherent `𝒪_X`-module `M` and a map `a
: G ⟶ f_* M` that the composite `Lf^* G ⟶ Lf^* f_* M ≅ Lf^* Rf_* M ⟶ M` is the map `Lf^* G ⟶ f^* G`
followed by an isomorphism. -/
def SingleCounitCompatible (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    {G : Modules.{u, u} B S hS Y.1 Y.2} (a : G ⟶ (modulePushforward B S hS f).obj M) : Prop :=
  ∃ v : (@DerivedCategory.Q (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) _
      (toposModulesAbelian X) (toposHasDerivedCategory X)).obj
      (((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
          (ComplexShape.up ℤ) 0).obj ((spaceToToposModules Y).obj G))) ≅
      (spaceToToposDerived X).obj ((spaceDerivedSingle B S hS X 0).obj M),
    (smallEtaleDerivedModulePullback B S hS f).map
        ((singleSpaceToToposIso Y).inv.app G ≫
          (spaceToToposDerived Y).map
            ((spaceDerivedSingle B S hS Y 0).map a ≫
              (derivedModulePushforwardSingleIsoOfIsAffineHom B S hS f hf M hM).inv) ≫
          (derivedPushforwardSpaceToToposIso f).hom.app ((spaceDerivedSingle B S hS X 0).obj M)) ≫
      (smallEtaleDerivedModuleAdjunction B S hS f).counit.app
        ((spaceToToposDerived X).obj ((spaceDerivedSingle B S hS X 0).obj M)) =
    (smallEtaleDerivedModulePullback B S hS f).map
        ((DerivedCategory.singleFunctorIsoCompQ
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) 0).hom.app
            ((spaceToToposModules Y).obj G)) ≫
      smallEtaleDerivedPullbackQComparison f
        ((HomologicalComplex.single (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
          (ComplexShape.up ℤ) 0).obj ((spaceToToposModules Y).obj G)) ≫ v.hom
end AlgebraicGeometry.Space
