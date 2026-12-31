/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackTensorComplexComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one statement; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplex
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackCompMonoidal

/-!
# The pull-back of a total tensor complex along a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed topoi. The isomorphism
`(gf)^* Tot(K ⊗ L) ≅ Tot((gf)^*K ⊗ (gf)^*L)` is the composite of those for `g` and `f`, after the
identification `f^* g^* ≅ (gf)^*`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackComplexCompIso`: `f^* g^* K ≅ (gf)^* K`.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackTensorTotalComplexIso_comp`

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.DerivedPullback
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c' c''

attribute [local implicit_reducible] ringSheaf

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}} {Z : RingedTopos.{u, c'', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [Z.J.HasSheafCompose (forget RingCat.{u})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Z.J AddCommGrpCat.{u}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (f : RingedToposHom X Y) (g : RingedToposHom Y Z)

/-- The isomorphism `f^* g^* K ≅ (gf)^* K` for a complex `K` of modules. -/
def pullbackComplexCompIso (K : CochainComplex (SheafOfModules.{u} (ringSheaf Z.O)) ℤ) :
    (pullbackComplex f).obj ((pullbackComplex g).obj K) ≅ (pullbackComplex (g.comp f)).obj K :=
  (NatIso.mapHomologicalComplex (RingedToposHom.pullbackModulesCompIso f g).symm
    (ComplexShape.up ℤ)).app K

omit [HasSheafify Z.J AddCommGrpCat.{u}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The isomorphism `f^* g^* K ≅ (gf)^* K` in degree `n`. -/
lemma pullbackComplexCompIso_hom_f
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf Z.O)) ℤ) (n : ℤ) :
    (pullbackComplexCompIso f g K).hom.f n =
      (RingedToposHom.pullbackModulesCompIso f g).inv.app (K.X n) := rfl

omit [HasSheafify Z.J AddCommGrpCat.{u}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The isomorphism `(gf)^* K ≅ f^* g^* K` in degree `n`. -/
private lemma pullbackComplexCompIso_inv_f
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf Z.O)) ℤ) (n : ℤ) :
    (pullbackComplexCompIso f g K).inv.f n =
      (RingedToposHom.pullbackModulesCompIso f g).hom.app (K.X n) := rfl

/-- A functor carries an equation of composites to one. -/
private lemma map_comp_map_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {P Q Q' R : C} {a : P ⟶ Q} {b : Q ⟶ R} {c : P ⟶ Q'} {d : Q' ⟶ R} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]

/-- Six commuting relations give `ι₁ ≫ T = ι₁ ≫ e ≫ Tg ≫ Tf ≫ M`. -/
private lemma comp_summand {C : Type*} [Category* C] {P₁ P₂ P₃ P₄ Q₀ Q₁ Q₂ Q₃ R₀ R₁ : C}
    {ι₁ : P₁ ⟶ P₂} {T : P₂ ⟶ R₁} {δ : P₁ ⟶ R₀} {ι : R₀ ⟶ R₁} {ε : P₁ ⟶ Q₀} {ι₂ : Q₀ ⟶ P₃}
    {e : P₂ ⟶ P₃} {δg : Q₀ ⟶ Q₁} {ι₃ : Q₁ ⟶ P₄} {Tg : P₃ ⟶ P₄} {δf : Q₁ ⟶ Q₂} {ι₄ : Q₂ ⟶ Q₃}
    {Tf : P₄ ⟶ Q₃} {m : Q₂ ⟶ R₀} {M : Q₃ ⟶ R₁}
    (hT : ι₁ ≫ T = δ ≫ ι) (hδ : δ = ε ≫ δg ≫ δf ≫ m) (he : ι₁ ≫ e = ε ≫ ι₂)
    (hg : ι₂ ≫ Tg = δg ≫ ι₃) (hf : ι₃ ≫ Tf = δf ≫ ι₄) (hM : ι₄ ≫ M = m ≫ ι) :
    ι₁ ≫ T = ι₁ ≫ e ≫ Tg ≫ Tf ≫ M := by
  rw [reassoc_of% he, reassoc_of% hg, reassoc_of% hf, hM, hT, hδ]
  simp only [Category.assoc]

/-- The statement for morphisms `φ`, `ψ`, `χ` with an isomorphism `χ^* ≅ φ^* ψ^*` which is
compatible with the isomorphisms `h^*(A ⊗ B) ≅ h^*A ⊗ h^*B`. -/
private lemma pullbackTensorTotalIso_comp_aux
    (φ : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)
    (ψ : DCAG.Sheaves.RingedToposModules.RingedToposHom Y Z)
    (χ : DCAG.Sheaves.RingedToposModules.RingedToposHom X Z)
    (e : χ.pullbackModules ≅ ψ.pullbackModules ⋙ φ.pullbackModules)
    (he : ∀ A B : SheafOfModules.{u} (ringSheaf Z.O),
      (DCAG.SheafOfModules.pullbackTensorIso χ).hom.app (A, B) =
        e.hom.app ((Functor.uncurry.obj (sheafTensor Z.O)).obj (A, B)) ≫
          φ.pullbackModules.map ((DCAG.SheafOfModules.pullbackTensorIso ψ).hom.app (A, B)) ≫
          (DCAG.SheafOfModules.pullbackTensorIso φ).hom.app
            (ψ.pullbackModules.obj A, ψ.pullbackModules.obj B) ≫
          ((sheafTensor X.O).map (e.inv.app A)).app
              (φ.pullbackModules.obj (ψ.pullbackModules.obj B)) ≫
            ((sheafTensor X.O).obj (χ.pullbackModules.obj A)).map (e.inv.app B))
    (E : ∀ K : CochainComplex (SheafOfModules.{u} (ringSheaf Z.O)) ℤ,
      (pullbackComplexFunctor χ).obj K ≅
        (pullbackComplexFunctor φ).obj ((pullbackComplexFunctor ψ).obj K))
    (hE : ∀ K n, (E K).hom.f n = e.hom.app (K.X n))
    (hE' : ∀ K n, (E K).inv.f n = e.inv.app (K.X n))
    (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Z.O)) ℤ)
    {Tχ : (pullbackComplexFunctor χ).obj (HomologicalComplex.mapBifunctor K L (sheafTensor Z.O)
      (ComplexShape.up ℤ)) ⟶
      HomologicalComplex.mapBifunctor ((pullbackComplexFunctor χ).obj K)
        ((pullbackComplexFunctor χ).obj L) (sheafTensor X.O) (ComplexShape.up ℤ)}
    (hχ : ∀ p q n (hpq : p + q = n), χ.pullbackModules.map
        (HomologicalComplex.ιMapBifunctor K L (sheafTensor Z.O) (ComplexShape.up ℤ)
          p q n hpq) ≫ Tχ.f n =
      (DCAG.SheafOfModules.pullbackTensorIso χ).hom.app (K.X p, L.X q) ≫
        HomologicalComplex.ιMapBifunctor ((pullbackComplexFunctor χ).obj K)
          ((pullbackComplexFunctor χ).obj L) (sheafTensor X.O) (ComplexShape.up ℤ) p q n hpq)
    {Tψ : (pullbackComplexFunctor ψ).obj (HomologicalComplex.mapBifunctor K L (sheafTensor Z.O)
      (ComplexShape.up ℤ)) ⟶
      HomologicalComplex.mapBifunctor ((pullbackComplexFunctor ψ).obj K)
        ((pullbackComplexFunctor ψ).obj L) (sheafTensor Y.O) (ComplexShape.up ℤ)}
    (hψ : ∀ p q n (hpq : p + q = n), ψ.pullbackModules.map
        (HomologicalComplex.ιMapBifunctor K L (sheafTensor Z.O) (ComplexShape.up ℤ)
          p q n hpq) ≫ Tψ.f n =
      (DCAG.SheafOfModules.pullbackTensorIso ψ).hom.app (K.X p, L.X q) ≫
        HomologicalComplex.ιMapBifunctor ((pullbackComplexFunctor ψ).obj K)
          ((pullbackComplexFunctor ψ).obj L) (sheafTensor Y.O) (ComplexShape.up ℤ) p q n hpq)
    {Tφ : (pullbackComplexFunctor φ).obj (HomologicalComplex.mapBifunctor
      ((pullbackComplexFunctor ψ).obj K) ((pullbackComplexFunctor ψ).obj L) (sheafTensor Y.O)
        (ComplexShape.up ℤ)) ⟶
      HomologicalComplex.mapBifunctor ((pullbackComplexFunctor φ).obj
          ((pullbackComplexFunctor ψ).obj K))
        ((pullbackComplexFunctor φ).obj ((pullbackComplexFunctor ψ).obj L)) (sheafTensor X.O)
          (ComplexShape.up ℤ)}
    (hφ : ∀ p q n (hpq : p + q = n), φ.pullbackModules.map
        (HomologicalComplex.ιMapBifunctor ((pullbackComplexFunctor ψ).obj K)
          ((pullbackComplexFunctor ψ).obj L) (sheafTensor Y.O) (ComplexShape.up ℤ)
          p q n hpq) ≫ Tφ.f n =
      (DCAG.SheafOfModules.pullbackTensorIso φ).hom.app (((pullbackComplexFunctor ψ).obj K).X p,
        ((pullbackComplexFunctor ψ).obj L).X q) ≫
        HomologicalComplex.ιMapBifunctor ((pullbackComplexFunctor φ).obj
            ((pullbackComplexFunctor ψ).obj K))
          ((pullbackComplexFunctor φ).obj ((pullbackComplexFunctor ψ).obj L)) (sheafTensor X.O)
            (ComplexShape.up ℤ) p q n hpq) :
    Tχ = (E (HomologicalComplex.mapBifunctor K L (sheafTensor Z.O) (ComplexShape.up ℤ))).hom ≫
        (pullbackComplexFunctor φ).map Tψ ≫ Tφ ≫
        HomologicalComplex.mapBifunctorMap (E K).inv (E L).inv (sheafTensor X.O)
          (ComplexShape.up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext_pullbackTotal χ K L n fun p q hpq ↦ ?_
  simp only [HomologicalComplex.comp_f, hE, Functor.mapHomologicalComplex_map_f]
  have hnat := e.hom.naturality (HomologicalComplex.ιMapBifunctor K L (sheafTensor Z.O)
    (ComplexShape.up ℤ) p q n hpq)
  rw [Functor.comp_map] at hnat
  have hm := HomologicalComplex.ι_mapBifunctorMap (E K).inv (E L).inv (sheafTensor X.O)
    (ComplexShape.up ℤ) p q n hpq
  rw [hE', hE'] at hm
  exact comp_summand (hχ p q n hpq) (he (K.X p) (L.X q)) hnat
    (map_comp_map_eq φ.pullbackModules (hψ p q n hpq)) (hφ p q n hpq)
    (hm.trans (Category.assoc _ _ _).symm)

/-- If `t = e⁻¹ ≫ r`, then `e ≫ t = r`. -/
private lemma hom_comp_of_eq_inv_comp {C : Type*} [Category* C] {P Q R : C} {e : P ≅ Q}
    {t : Q ⟶ R} {r : P ⟶ R} (h : t = e.inv ≫ r) : e.hom ≫ t = r := by
  rw [h, Iso.hom_inv_id_assoc]

/-- The isomorphism `(gf)^* Tot(K ⊗ L) ≅ Tot((gf)^*K ⊗ (gf)^*L)` is the composite of those for `g`
and `f`. -/
lemma pullbackTensorTotalComplexIso_comp
    (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Z.O)) ℤ) :
    (pullbackComplexCompIso f g (HomologicalComplex.mapBifunctor K L (sheafTensor Z.O)
          (ComplexShape.up ℤ))).hom ≫ (pullbackTensorTotalIso (g.comp f).toModulesHom K L).hom =
      (pullbackComplexFunctor f.toModulesHom).map (pullbackTensorTotalIso g.toModulesHom K L).hom ≫
        (pullbackTensorTotalIso f.toModulesHom ((pullbackComplexFunctor g.toModulesHom).obj K)
          ((pullbackComplexFunctor g.toModulesHom).obj L)).hom ≫
        HomologicalComplex.mapBifunctorMap (pullbackComplexCompIso f g K).hom
          (pullbackComplexCompIso f g L).hom (sheafTensor X.O) (ComplexShape.up ℤ) :=
  hom_comp_of_eq_inv_comp (pullbackTensorTotalIso_comp_aux f.toModulesHom g.toModulesHom
    (g.comp f).toModulesHom (RingedToposHom.pullbackModulesCompIso f g)
    (fun A B ↦ RingedToposHom.pullbackTensorIso_hom_app_comp f g A B)
    (fun K ↦ (pullbackComplexCompIso f g K).symm)
    (fun K n ↦ pullbackComplexCompIso_inv_f f g K n)
    (fun K n ↦ pullbackComplexCompIso_hom_f f g K n) K L
    (ι_pullbackTensorTotalIso_hom _ K L) (ι_pullbackTensorTotalIso_hom _ K L)
    (ι_pullbackTensorTotalIso_hom _ _ _))

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
