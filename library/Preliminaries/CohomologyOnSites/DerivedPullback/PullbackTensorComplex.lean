/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackTensorComplex.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorTransport.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackTensorTotalNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; joined; the total complexes by the
general comparison for an additive functor; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackOfToposHom
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorNaturality
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport

/-!
# The pull-back of a total tensor complex

Let `f : (Sh(C), O) ⟶ (Sh(D), O')` be a morphism of ringed topoi and `K`, `L` complexes of
`O'`-modules. The isomorphisms `f^*(K^p ⊗ L^q) ≅ f^*K^p ⊗ f^*L^q` give an isomorphism
`f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)`. It is natural in `K` and `L`, and compatible
with isomorphisms `φ^* ≅ ψ^*`.

## Main definitions

* `DCAG.Sheaves.DerivedPullback.pullbackTensorTotalIso`: `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)`.

## Main results

* `DCAG.Sheaves.DerivedPullback.pullbackTensorTotalIso_hom_naturality`
* `DCAG.Sheaves.DerivedPullback.pullbackTensorTotalIso_transport`

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe w w' v u v' u'

namespace DCAG.Sheaves.DerivedPullback

open DCAG.SheafOfModules

/-- Five commuting squares give `ι ≫ θT ≫ tψ = ι ≫ tφ ≫ m`. -/
private lemma transport_summand {C : Type*} [Category* C] {P₁ P₂ P₃ Q₁ Q₂ R₁ S₁ S₂ : C}
    {ι : P₁ ⟶ P₂} {θT : P₂ ⟶ P₃} {θs : P₁ ⟶ Q₁} {ιψ : Q₁ ⟶ P₃} {tψ : P₃ ⟶ R₁} {δψ : Q₁ ⟶ Q₂}
    {ι' : Q₂ ⟶ R₁} {tφ : P₂ ⟶ S₁} {δφ : P₁ ⟶ S₂} {ι'' : S₂ ⟶ S₁} {m : S₁ ⟶ R₁} {θθ : S₂ ⟶ Q₂}
    (hnat : ι ≫ θT = θs ≫ ιψ) (hψ : ιψ ≫ tψ = δψ ≫ ι') (hφ : ι ≫ tφ = δφ ≫ ι'')
    (hm : ι'' ≫ m = θθ ≫ ι') (hθ : θs ≫ δψ = δφ ≫ θθ) : ι ≫ θT ≫ tψ = ι ≫ tφ ≫ m := by
  rw [reassoc_of% hnat, hψ, reassoc_of% hθ, reassoc_of% hφ, hm]

section Complexes

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X.J AddCommGrpCat.{w}] [HasSheafify Y.J AddCommGrpCat.{w'}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

/-- The functor `f^*` on complexes of modules. -/
abbrev pullbackComplexFunctor :
    CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ ⥤
      CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ :=
  f.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The double complex `f^*(K^p ⊗ L^q)` has a total complex. -/
instance hasTotal_mapBicomplex_pullbackModules
    (K L : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ) :
    (HomologicalComplex₂.mapBicomplex f.pullbackModules
      ((((sheafTensor.{u', v', w', w', w'} Y.O).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L)).HasTotal (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_of_iso (Functor.mapBifunctorBicomplexIso (sheafTensor Y.O)
    (sheafTensor X.O) f.pullbackModules f.pullbackModules f.pullbackModules
    (fun a b ↦ (pullbackTensorIso f).app (a, b)) _ _ (pullbackTensorIso_hom_naturality_fst f)
    (pullbackTensorIso_hom_naturality_snd f) K L).symm _

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)`. -/
def pullbackTensorTotalIso (K L : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ) :
    (pullbackComplexFunctor f).obj (HomologicalComplex.mapBifunctor K L
        (sheafTensor.{u', v', w', w', w'} Y.O) (ComplexShape.up ℤ)) ≅
      HomologicalComplex.mapBifunctor ((pullbackComplexFunctor f).obj K)
        ((pullbackComplexFunctor f).obj L) (sheafTensor.{u, v, w, w, w} X.O)
        (ComplexShape.up ℤ) :=
  Functor.mapBifunctorTotalIso (sheafTensor Y.O) (sheafTensor X.O) f.pullbackModules
    f.pullbackModules f.pullbackModules (fun a b ↦ (pullbackTensorIso f).app (a, b)) _ _ _
    (pullbackTensorIso_hom_naturality_fst f) (pullbackTensorIso_hom_naturality_snd f) K L

variable (K L : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ)

/-- On `f^*(K^p ⊗ L^q)`, the isomorphism of total complexes is that of modules. -/
lemma ι_pullbackTensorTotalIso_hom (p q n : ℤ) (hpq : p + q = n) :
    f.pullbackModules.map (HomologicalComplex.ιMapBifunctor K L
          (sheafTensor.{u', v', w', w', w'} Y.O) (ComplexShape.up ℤ) p q n hpq) ≫
        (pullbackTensorTotalIso f K L).hom.f n =
      (pullbackTensorIso f).hom.app (K.X p, L.X q) ≫
        HomologicalComplex.ιMapBifunctor ((pullbackComplexFunctor f).obj K)
          ((pullbackComplexFunctor f).obj L) (sheafTensor.{u, v, w, w, w} X.O)
          (ComplexShape.up ℤ) p q n hpq :=
  Functor.ι_mapBifunctorTotalIso_hom _ _ _ _ _ _ _ _ _ _ K L p q n hpq

/-- On `f^*K^p ⊗ f^*L^q`, the inverse isomorphism of total complexes is that of modules. -/
lemma ι_pullbackTensorTotalIso_inv (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex.ιMapBifunctor ((pullbackComplexFunctor f).obj K)
          ((pullbackComplexFunctor f).obj L) (sheafTensor.{u, v, w, w, w} X.O)
          (ComplexShape.up ℤ) p q n hpq ≫ (pullbackTensorTotalIso f K L).inv.f n =
      (pullbackTensorIso f).inv.app (K.X p, L.X q) ≫
        f.pullbackModules.map (HomologicalComplex.ιMapBifunctor K L
          (sheafTensor.{u', v', w', w', w'} Y.O) (ComplexShape.up ℤ) p q n hpq) :=
  Functor.ι_mapBifunctorTotalIso_inv _ _ _ _ _ _ _ _ _ _ K L p q n hpq

/-- Two morphisms on `f^* Tot(K ⊗ L)^n` are equal if they are equal on every `f^*(K^p ⊗ L^q)`. -/
lemma hom_ext_pullbackTotal (n : ℤ) {A : SheafOfModules.{w} (ringSheaf X.O)}
    {u v : ((pullbackComplexFunctor f).obj (HomologicalComplex.mapBifunctor K L
      (sheafTensor.{u', v', w', w', w'} Y.O) (ComplexShape.up ℤ))).X n ⟶ A}
    (h : ∀ (p q : ℤ) (hpq : p + q = n),
      f.pullbackModules.map (HomologicalComplex.ιMapBifunctor K L
          (sheafTensor.{u', v', w', w', w'} Y.O) (ComplexShape.up ℤ) p q n hpq) ≫ u =
        f.pullbackModules.map (HomologicalComplex.ιMapBifunctor K L
          (sheafTensor.{u', v', w', w', w'} Y.O) (ComplexShape.up ℤ) p q n hpq) ≫ v) :
    u = v := by
  rw [← cancel_epi (((HomologicalComplex.eval _ _ n).mapIso (pullbackTensorTotalIso f K L)).inv)]
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  have hι := ι_pullbackTensorTotalIso_inv f K L p q n hpq
  rw [← Category.assoc, ← Category.assoc]
  refine (congrArg (· ≫ u) hι).trans (.trans ?_ (congrArg (· ≫ v) hι).symm)
  simpa only [Category.assoc] using congrArg _ (h p q hpq)

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)` is natural in `K` and `L`. -/
lemma pullbackTensorTotalIso_hom_naturality
    {K K' L L' : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ}
    (a : K ⟶ K') (b : L ⟶ L') :
    (pullbackComplexFunctor f).map (HomologicalComplex.mapBifunctorMap a b
          (sheafTensor.{u', v', w', w', w'} Y.O) (ComplexShape.up ℤ)) ≫
        (pullbackTensorTotalIso f K' L').hom =
      (pullbackTensorTotalIso f K L).hom ≫
        HomologicalComplex.mapBifunctorMap ((pullbackComplexFunctor f).map a)
          ((pullbackComplexFunctor f).map b) (sheafTensor.{u, v, w, w, w} X.O)
          (ComplexShape.up ℤ) :=
  Functor.mapBifunctorTotalIso_hom_naturality _ _ _ _ _ _ _ _ _ _ K K' L L' a b

variable (φ ψ : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)
    (θ : φ.pullbackModules ≅ ψ.pullbackModules)

/-- Let `θ : φ^* ≅ ψ^*` be compatible with the isomorphisms `h^*(A ⊗ B) ≅ h^*A ⊗ h^*B`. Then `θ` is
compatible with the isomorphisms `h^* Tot(K ⊗ L) ≅ Tot(h^*K ⊗ h^*L)`. -/
lemma pullbackTensorTotalIso_transport
    (hθ : ∀ A B : SheafOfModules.{w'} (ringSheaf Y.O),
      θ.hom.app ((Functor.uncurry.obj (sheafTensor Y.O)).obj (A, B)) ≫
          (pullbackTensorIso ψ).hom.app (A, B) =
        (pullbackTensorIso φ).hom.app (A, B) ≫
          ((sheafTensor X.O).map (θ.hom.app A)).app (φ.pullbackModules.obj B) ≫
            ((sheafTensor X.O).obj (ψ.pullbackModules.obj A)).map (θ.hom.app B))
    (K L : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ) :
    (NatTrans.mapHomologicalComplex θ.hom (ComplexShape.up ℤ)).app
          (HomologicalComplex.mapBifunctor K L (sheafTensor Y.O) (ComplexShape.up ℤ)) ≫
        (pullbackTensorTotalIso ψ K L).hom =
      (pullbackTensorTotalIso φ K L).hom ≫
        HomologicalComplex.mapBifunctorMap
          ((NatTrans.mapHomologicalComplex θ.hom (ComplexShape.up ℤ)).app K)
          ((NatTrans.mapHomologicalComplex θ.hom (ComplexShape.up ℤ)).app L)
          (sheafTensor X.O) (ComplexShape.up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext_pullbackTotal φ K L n fun p q hpq ↦ ?_
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f]
  have hm := HomologicalComplex.ι_mapBifunctorMap
    ((NatTrans.mapHomologicalComplex θ.hom (ComplexShape.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex θ.hom (ComplexShape.up ℤ)).app L)
    (sheafTensor X.O) (ComplexShape.up ℤ) p q n hpq
  simp only [NatTrans.mapHomologicalComplex_app_f] at hm
  exact transport_summand (θ.hom.naturality _) (ι_pullbackTensorTotalIso_hom ψ K L p q n hpq)
    (ι_pullbackTensorTotalIso_hom φ K L p q n hpq) (hm.trans (Category.assoc _ _ _).symm)
    (hθ (K.X p) (L.X q))

end Complexes

end DCAG.Sheaves.DerivedPullback

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

open DCAG.Sheaves.DerivedPullback
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex)

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : AlgebraicGeometry.RingedToposHom X Y)

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)` for the functor `f^*` on complexes. -/
def pullbackTensorTotalComplexIso
    (K L : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ) :
    (pullbackComplex f).obj
        (HomologicalComplex.mapBifunctor K L (sheafTensor Y.O) (ComplexShape.up ℤ)) ≅
      HomologicalComplex.mapBifunctor ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
        (sheafTensor X.O) (ComplexShape.up ℤ) :=
  pullbackTensorTotalIso f.toModulesHom K L

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)` is natural in `K` and `L`. -/
lemma pullbackTensorTotalComplexIso_hom_naturality
    {K K' L L' : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ}
    (a : K ⟶ K') (b : L ⟶ L') :
    (pullbackComplex f).map
          (HomologicalComplex.mapBifunctorMap a b (sheafTensor Y.O) (ComplexShape.up ℤ)) ≫
        (pullbackTensorTotalComplexIso f K' L').hom =
      (pullbackTensorTotalComplexIso f K L).hom ≫
        HomologicalComplex.mapBifunctorMap ((pullbackComplex f).map a) ((pullbackComplex f).map b)
          (sheafTensor X.O) (ComplexShape.up ℤ) :=
  pullbackTensorTotalIso_hom_naturality f.toModulesHom a b

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
