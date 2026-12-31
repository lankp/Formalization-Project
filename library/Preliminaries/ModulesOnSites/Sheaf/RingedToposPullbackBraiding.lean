/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackBraiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackAssociativity
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Pullback along a morphism of ringed topoi respects the braidings

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CategoryTheory.Sheaf
open scoped TensorProduct
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' v u v' u'

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf
  DCAG.SheafOfModules.Strict.braidedUnderlyingRingSheaf

namespace DCAG.SheafOfModules.RingedToposPullback

section Swap

open DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- A pairing with exchanged factors on sections. -/
private lemma pairingApp_swap {R : Sheaf J RingCat.{w}}
    {P Q M : _root_.SheafOfModules.{w} R}
    (q : Sheaf.moduleSheaf R Q ⨯ Sheaf.moduleSheaf R P ⟶ Sheaf.moduleSheaf R M) (U : Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor J U).obj (Sheaf.moduleSheaf R P))
    (b : (Sheaf.sectionsFunctor J U).obj (Sheaf.moduleSheaf R Q)) :
    pairingApp R (prod.lift prod.snd prod.fst ≫ q) U a b = pairingApp R q U b a := by
  simp only [pairingApp, Functor.map_comp_apply, Functor.map_lift_apply,
    Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk]

omit [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The identity on sections. -/
private lemma idHomValApp {R : Sheaf J RingCat.{w}} (M : _root_.SheafOfModules.{w} R)
    (U : Cᵒᵖ) (x : M.val.obj U) : (𝟙 M : M ⟶ M).val.app U x = x :=
  rfl

end Swap

/-- A functor respects the exchange of the factors of a product. -/
private lemma prodComparison_swap {E : Type*} [Category E] {E' : Type*} [Category E']
    [HasBinaryProducts E] [HasBinaryProducts E'] (Φ : E' ⥤ E) (P Q : E') :
    Φ.map (prod.lift prod.snd prod.fst) ≫ prodComparison Φ Q P =
      prodComparison Φ P Q ≫ prod.lift prod.snd prod.fst := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prodComparison_fst, ← Functor.map_comp, prod.lift_fst,
      Category.assoc, prod.lift_fst, prodComparison_snd]
  · rw [Category.assoc, prodComparison_snd, ← Functor.map_comp, prod.lift_snd,
      Category.assoc, prod.lift_snd, prodComparison_fst]

section Coherence

open DCAG.SheafOfModules DCAG.PresheafOfModules.ChangeOfRings

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

/-- The braiding takes `a ⊗ b` to `b ⊗ a`. -/
theorem canonicalPairing_braiding (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    canonicalPairing (Tensor.ringSheaf Y.O).property F G ≫
        (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map (β_ F G).hom =
      prod.lift prod.snd prod.fst ≫ canonicalPairing (Tensor.ringSheaf Y.O).property G F :=
  pairing_ext (Tensor.ringSheaf Y.O) fun U a b ↦
    (pairingApp_comp (canonicalPairing (Tensor.ringSheaf Y.O).property F G)
          (β_ F G).hom U a b).trans
      ((congrArg (fun z ↦ (β_ F G).hom.val.app U z)
            (pairingApp_canonicalPairing (Tensor.ringSheaf Y.O).property F G U a b)).trans
        ((braiding_tensorSectionsAt Y.O.obj (Tensor.ringSheaf Y.O).property U F G a b).trans
          ((pairingApp_canonicalPairing (Tensor.ringSheaf Y.O).property G F U b a).symm.trans
            (pairingApp_swap (canonicalPairing (Tensor.ringSheaf Y.O).property G F)
              U a b).symm)))

omit [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The inverse image of the braiding takes `a ⊗ b` to `b ⊗ a`. -/
theorem invImageCanonicalPairing_braiding
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    invImageCanonicalPairing f F G ≫
        (Sheaf.moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).map (β_ F G).hom) =
      prod.lift prod.snd prod.fst ≫ invImageCanonicalPairing f G F := by
  have := isIso_prodComparison_inverseImage f.toToposHom
    (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F) (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)
  refine (cancel_epi (prodComparison f.toToposHom.inverseImage
    (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
    (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G))).1 ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker (prodComparison_comp_invImageCanonicalPairing f F G) _) ?_
  refine Eq.trans (whisker_eq _ (moduleSheafFunctor_map_inverseImageModules_map f.toToposHom
    (Tensor.ringSheaf Y.O) (β_ F G).hom)) ?_
  refine Eq.trans (f.toToposHom.inverseImage.map_comp _ _).symm ?_
  refine Eq.trans (congrArg f.toToposHom.inverseImage.map
    (canonicalPairing_braiding (Y := Y) F G)) ?_
  refine Eq.trans (f.toToposHom.inverseImage.map_comp _ _) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (eq_whisker (prodComparison_swap f.toToposHom.inverseImage
    (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F) (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)) _)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact whisker_eq _ (prodComparison_comp_invImageCanonicalPairing f G F).symm

open DCAG.SheafOfModules in
/-- The pairing of the pullback of the braiding followed by `v` is that of `v` with exchanged
factors. -/
theorem toPairing_pullbackMap_braiding_comparison_comp
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (v : f.pullbackModules.obj (G ⊗ F) ⟶ N) :
    (pullbackTensorStep3 f F G N (pullbackTensorStep2 f F G N
        (pullbackTensorStep1 f F G N (f.pullbackModules.map (β_ F G).hom ≫ v)))).1 =
      prod.lift prod.snd prod.fst ≫
        (pullbackTensorStep3 f G F N (pullbackTensorStep2 f G F N
          (pullbackTensorStep1 f G F N v))).1 := by
  have hnat : (structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (F ⊗ G)) ≫
        (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map
          (f.pullbackModules.map (β_ F G).hom) =
      (inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).map (β_ F G).hom ≫
        (structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (G ⊗ F)) :=
    ((structureAdjunction f).unit.naturality
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).map (β_ F G).hom)).symm
  have hbody : (structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (F ⊗ G)) ≫
        (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map
          (f.pullbackModules.map (β_ F G).hom ≫ v) =
      (inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).map (β_ F G).hom ≫
        ((structureAdjunction f).unit.app
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (G ⊗ F)) ≫
          (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map v) :=
    (whisker_eq _ ((_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker hnat _).trans (Category.assoc _ _ _)))
  refine Eq.trans (toPairing_eq f F G N (f.pullbackModules.map (β_ F G).hom ≫ v)) ?_
  refine Eq.trans (whisker_eq _ (congrArg _ hbody)) ?_
  refine Eq.trans (whisker_eq _ (Functor.map_comp _ _ _)) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker (invImageCanonicalPairing_braiding f F G) _) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  exact whisker_eq _ (toPairing_eq f G F N v).symm

open DCAG.SheafOfModules in
/-- The pairing of `pullbackTensorComparison` followed by `k` is `invChainPairing f F G N k`. -/
private lemma toPairing_comparison_comp
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (k : f.pullbackModules.obj F ⊗ f.pullbackModules.obj G ⟶ N) :
    (pullbackTensorStep3 f F G N (pullbackTensorStep2 f F G N
        (pullbackTensorStep1 f F G N (pullbackTensorComparison f F G ≫ k)))).1 =
      (invChainPairing f F G N k).1 :=
  congrArg Subtype.val
    ((congrArg (pullbackTensorStep3 f F G N)
        ((congrArg (pullbackTensorStep2 f F G N)
            (homEquiv_comparison_comp f F G N k)).trans
          ((pullbackTensorStep2 f F G N).apply_symm_apply _))).trans
      ((pullbackTensorStep3 f F G N).apply_symm_apply _))

open DCAG.SheafOfModules in
/-- Two morphisms from `f^*(F ⊗ G)` with the same pairing are equal. -/
private lemma eq_of_toPairing_eq
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    {u u' : f.pullbackModules.obj (F ⊗ G) ⟶ N}
    (h : (pullbackTensorStep3 f F G N (pullbackTensorStep2 f F G N
          (pullbackTensorStep1 f F G N u))).1 =
        (pullbackTensorStep3 f F G N (pullbackTensorStep2 f F G N
          (pullbackTensorStep1 f F G N u'))).1) :
    u = u' :=
  (pullbackTensorStep1 f F G N).injective
    ((pullbackTensorStep2 f F G N).injective
      ((pullbackTensorStep3 f F G N).injective (Subtype.ext h)))

open DCAG.SheafOfModules in
/-- The two sides take `(a, b)` to `(1 ⊗ b) ⊗ (1 ⊗ a)`. -/
theorem residual_braiding (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    prod.lift prod.snd prod.fst ≫
        (invChainPairing f G F
          (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F) (𝟙 _)).1 =
      (invChainPairing f F G (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F)
        (β_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)).hom).1 := by
  refine pairing_ext (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
    fun U a b ↦ ?_
  refine Eq.trans (pairingApp_swap (invChainPairing f G F
    (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F) (𝟙 _)).1 U a b) ?_
  refine Eq.trans (pairingApp_invChainPairing f G F
    (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F) (𝟙 _) U b a) ?_
  refine Eq.trans (idHomValApp
    (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F) U _) ?_
  refine Eq.trans ?_ (pairingApp_invChainPairing f F G
    (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F)
    (β_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)).hom U a b).symm
  exact (braiding_tensorSectionsAt X.O.obj (Tensor.ringSheaf X.O).property U
    (f.pullbackModules.obj F) (f.pullbackModules.obj G) _ _).symm

/-- The isomorphism `f^*(F ⊗ G) ≅ f^* F ⊗ f^* G` respects the braidings. -/
theorem braiding (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    f.pullbackModules.map (β_ F G).hom ≫ pullbackTensorComparison f G F =
      pullbackTensorComparison f F G ≫
        (β_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)).hom := by
  refine eq_of_toPairing_eq f F G
    (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F) ?_
  refine Eq.trans (toPairing_pullbackMap_braiding_comparison_comp f F G
    (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F)
    (pullbackTensorComparison f G F)) ?_
  refine Eq.trans (whisker_eq _
    ((congrArg (fun y ↦ (pullbackTensorStep3 f G F
          (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F)
          (pullbackTensorStep2 f G F (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F)
            (pullbackTensorStep1 f G F
              (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F) y))).1)
        (Category.comp_id (pullbackTensorComparison f G F)).symm).trans
      (toPairing_comparison_comp f G F
        (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F) (𝟙 _)))) ?_
  exact (residual_braiding f F G).trans
    (toPairing_comparison_comp f F G
      (f.pullbackModules.obj G ⊗ f.pullbackModules.obj F)
      (β_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)).hom).symm

end Coherence

end DCAG.SheafOfModules.RingedToposPullback
