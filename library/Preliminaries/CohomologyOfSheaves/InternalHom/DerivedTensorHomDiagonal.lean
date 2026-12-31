/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.TotalComplexNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchange
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The morphism `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)`

Let `K`, `L`, `M` be objects of the derived category of a ringed site. Let `A` be a K-flat complex
that represents `K`, `I` a K-injective complex that represents `L` and `N` a complex that represents
`M`. The morphism of complexes `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` and a K-injective
resolution of `Tot(A ⊗ I)` give the canonical morphism
`K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal`: the canonical morphism.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal_eq`: the canonical morphism in terms of the
  morphism of complexes.
* `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal_natural_hom`: the naturality in `M`.

## References

* [Stacks Project, Tag 0BYS](https://stacks.math.columbia.edu/tag/0BYS)
* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 0BYT](https://stacks.math.columbia.edu/tag/0BYT)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

/-- A square of morphisms conjugated by isomorphisms commutes if the isomorphisms are compatible
with the morphisms and the original square commutes. -/
private lemma conjugated_square {C : Type*} [Category C]
    {Src Src' Tgt Tgt' S S' T T' : C}
    (sIso : Src ≅ S) (sIso' : Src' ≅ S') (tIso : Tgt ≅ T) (tIso' : Tgt' ≅ T')
    {α : Src ⟶ Src'} {β : Tgt ⟶ Tgt'} {σ : S ⟶ S'} {τ : T ⟶ T'} {θ : S ⟶ T} {θ' : S' ⟶ T'}
    (hα : α ≫ sIso'.hom = sIso.hom ≫ σ) (hβ : β ≫ tIso'.hom = tIso.hom ≫ τ)
    (hθ : θ ≫ τ = σ ≫ θ') :
    α ≫ sIso'.hom ≫ θ' ≫ tIso'.inv = (sIso.hom ≫ θ ≫ tIso.inv) ≫ β := by
  have hβ' : tIso.inv ≫ β = τ ≫ tIso'.inv := by
    rw [← Category.comp_id (tIso.inv ≫ β), ← tIso'.hom_inv_id, ← Category.assoc,
      Category.assoc tIso.inv, hβ, ← Category.assoc, tIso.inv_hom_id, Category.id_comp]
  have h1 : α ≫ sIso'.hom ≫ θ' ≫ tIso'.inv = sIso.hom ≫ σ ≫ θ' ≫ tIso'.inv := by
    rw [← Category.assoc, hα, Category.assoc]
  have h2 : σ ≫ θ' ≫ tIso'.inv = θ ≫ τ ≫ tIso'.inv := by
    rw [← Category.assoc, ← hθ, Category.assoc]
  rw [h1, h2, ← hβ']
  simp only [Category.assoc]

/-- A commuting square stays commuting after applying any functor. -/
private lemma map_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {P P' Q Q' : C}
    {f : P ⟶ P'} {g : Q ⟶ Q'} {u : P ⟶ Q} {u' : P' ⟶ Q'} (h : f ≫ u' = u ≫ g) :
    F.map f ≫ F.map u' = F.map u ≫ F.map g := by
  rw [← F.map_comp, ← F.map_comp, h]

variable (X : RingedSite.{u, u, u})

section SourceLift

variable {M M' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
  {h : M' ⟶ M} {t : kInjectiveModel X M' ⟶ kInjectiveModel X M}
  (ht : DerivedCategory.Q.map t =
    (kInjectiveModelIso X M').hom ≫ h ≫ (kInjectiveModelIso X M).inv)

include ht in
/-- Moving a morphism of `D(O)` past the comparisons with the chosen K-injective
representatives of the source of an internal Hom replaces it by the class of its lift. -/
private lemma map_op_kInjectiveModelIso_comp
    (Z : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).map h.op).app Z ≫
        ((derivedSheafHomBifunctor X).map (kInjectiveModelIso X M').hom.op).app Z =
      ((derivedSheafHomBifunctor X).map (kInjectiveModelIso X M).hom.op).app Z ≫
        ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map t).op).app Z := by
  have hcomp : (kInjectiveModelIso X M').hom ≫ h =
      DerivedCategory.Q.map t ≫ (kInjectiveModelIso X M).hom := by
    rw [ht, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, hcomp]

end SourceLift

variable [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

section Construction

variable (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))

/-- The total tensor product of the chosen K-flat representative of `K` and the chosen K-injective
representative of `L`. It is reducible since it only abbreviates a complex. -/
abbrev derivedTensorHomTensorModel :
    CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  tensorTotal X (kFlatModel X K) (kInjectiveModel X L)

/-- The total tensor product of the chosen K-flat representative of `K` and the internal Hom complex
of the chosen representatives of `M` and `L`. It is reducible since it only abbreviates a
complex. -/
abbrev derivedTensorHomSourceModel :
    CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  tensorTotal X (kFlatModel X K)
    (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj

/-- The internal Hom complex of the chosen representative of `M` and the chosen K-injective
resolution of `derivedTensorHomTensorModel`. It is reducible since it only abbreviates a complex. -/
abbrev derivedTensorHomTargetModel :
    CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  (sheafHomComplex X (kInjectiveModel X M)
    ((kInjectiveResolution X).obj (derivedTensorHomTensorModel X K L))).obj

/-- The morphism of complexes from `derivedTensorHomSourceModel` to
`derivedTensorHomTargetModel`. -/
def derivedTensorHomModelMap :
    derivedTensorHomSourceModel X K L M ⟶ derivedTensorHomTargetModel X K L M :=
  tensorHomInterchange X (kFlatModel X K) (kInjectiveModel X L) (kInjectiveModel X M) ≫
    homMap X (𝟙 (kInjectiveModel X M))
      ((kInjectiveAugmentation X).app (derivedTensorHomTensorModel X K L))

/-- `RSheafHom(M, L)` is the class of the internal Hom complex from the chosen representative
of `M` into the chosen K-injective representative of `L`. -/
def derivedSheafHomObjectsKInjectiveModelIso :
    ((derivedSheafHomBifunctor X).obj (op M)).obj L ≅
      DerivedCategory.Q.obj
        (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj :=
  derivedSheafHomObjectsModelIso X (kInjectiveModelIso X M) (kInjectiveModelIso X L) ≪≫
    derivedSheafHomComparison X (kInjectiveModel X M) (kInjectiveModel X L)

/-- `K ⊗^L_O L` is the class of the total tensor product of the chosen K-flat representative
of `K` with the chosen K-injective representative of `L`, by the one-sided K-flat comparison
of Stacks 06YU and the comparison of the two total tensor-product complexes. -/
def derivedTensorObjectsKFlatLeftModelIso :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L ≅
      DerivedCategory.Q.obj (derivedTensorHomTensorModel X K L) :=
  ((DCAG.SheafOfModules.derivedTensorProductFunctor X).mapIso
      (kFlatModelIso X K).symm).app L ≪≫
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj
        (DerivedCategory.Q.obj (kFlatModel X K))).mapIso (kInjectiveModelIso X L).symm ≪≫
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft
          (kFlatModel X K) (kInjectiveModel X L) (isKFlat_kFlatModel X K) ≪≫
        (DerivedCategory.Q.mapIso (tensorTotalIsoTensorComplex X (kFlatModel X K)
          (kInjectiveModel X L))).symm

/-- The source of the diagonal morphism is the class of its chosen complex model. -/
def derivedTensorHomSourceIso :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj
        (((derivedSheafHomBifunctor X).obj (op M)).obj L) ≅
      DerivedCategory.Q.obj (derivedTensorHomSourceModel X K L M) :=
  ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).mapIso
      (derivedSheafHomObjectsKInjectiveModelIso X L M) ≪≫
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).mapIso
        (kFlatModelIso X K).symm).app
      (DerivedCategory.Q.obj
        (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj) ≪≫
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft
          (kFlatModel X K)
          (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj
          (isKFlat_kFlatModel X K) ≪≫
        (DerivedCategory.Q.mapIso (tensorTotalIsoTensorComplex X (kFlatModel X K)
          (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj)).symm

/-- The target of the diagonal morphism is the class of its chosen complex model. -/
def derivedTensorHomTargetIso :
    ((derivedSheafHomBifunctor X).obj (op M)).obj
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) ≅
      DerivedCategory.Q.obj (derivedTensorHomTargetModel X K L M) :=
  ((derivedSheafHomBifunctor X).obj (op M)).mapIso
      (derivedTensorObjectsKFlatLeftModelIso X K L) ≪≫
    ((derivedSheafHomBifunctor X).mapIso (kInjectiveModelIso X M).op).app
        (DerivedCategory.Q.obj (derivedTensorHomTensorModel X K L)) ≪≫
      derivedSheafHomResolutionComparison X (kInjectiveModel X M)
        (derivedTensorHomTensorModel X K L)

/-- The canonical morphism `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)` for objects `K`, `L`, `M`
of `D(O)`. -/
def derivedTensorHomDiagonal :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj
        (((derivedSheafHomBifunctor X).obj (op M)).obj L) ⟶
      ((derivedSheafHomBifunctor X).obj (op M)).obj
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) :=
  (derivedTensorHomSourceIso X K L M).hom ≫
    DerivedCategory.Q.map (derivedTensorHomModelMap X K L M) ≫
      (derivedTensorHomTargetIso X K L M).inv

/-- The canonical morphism `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)` is the morphism of
complexes `derivedTensorHomModelMap` under the isomorphisms of its source and target with the
complexes. -/
theorem derivedTensorHomDiagonal_eq :
    (derivedTensorHomSourceIso X K L M).inv ≫ derivedTensorHomDiagonal X K L M ≫
        (derivedTensorHomTargetIso X K L M).hom =
      DerivedCategory.Q.map (derivedTensorHomModelMap X K L M) := by
  rw [derivedTensorHomDiagonal]
  simp

end Construction

section Naturality

variable (K L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
  {M M' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
  {h : M' ⟶ M} {t : kInjectiveModel X M' ⟶ kInjectiveModel X M}
  (ht : DerivedCategory.Q.map t =
    (kInjectiveModelIso X M').hom ≫ h ≫ (kInjectiveModelIso X M).inv)

omit [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
        (ComplexShape.up ℤ)] in
include ht in
/-- The comparison of `RSheafHom(M, L)` with the internal Hom complex of the chosen
representatives intertwines a morphism of `D(O)` in the source variable with the map of
internal Hom complexes induced by its lift. -/
private lemma derivedSheafHomObjectsKInjectiveModelIso_naturality_hom :
    ((derivedSheafHomBifunctor X).map h.op).app L ≫
        (derivedSheafHomObjectsKInjectiveModelIso X L M').hom =
      (derivedSheafHomObjectsKInjectiveModelIso X L M).hom ≫
        DerivedCategory.Q.map (homMap X t (𝟙 (kInjectiveModel X L))) := by
  have key : ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map t).op).app
          (DerivedCategory.Q.obj (kInjectiveModel X L)) ≫
        (derivedSheafHomComparison X (kInjectiveModel X M') (kInjectiveModel X L)).hom =
      (derivedSheafHomComparison X (kInjectiveModel X M) (kInjectiveModel X L)).hom ≫
        DerivedCategory.Q.map (homMap X t (𝟙 (kInjectiveModel X L))) := by
    simpa using derivedSheafHomComparison_naturality X t (𝟙 (kInjectiveModel X L))
  unfold derivedSheafHomObjectsKInjectiveModelIso derivedSheafHomObjectsModelIso
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  exact square_comp' (map_op_kInjectiveModelIso_comp X ht L)
    (square_comp' (((derivedSheafHomBifunctor X).map
      (DerivedCategory.Q.map t).op).naturality (kInjectiveModelIso X L).inv).symm key)

include ht in
/-- The source comparison intertwines the map induced on `RSheafHom(-, L)` with the map of
total tensor products induced by the lift. -/
private lemma derivedTensorHomSourceIso_naturality_hom :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).map
          (((derivedSheafHomBifunctor X).map h.op).app L) ≫
        (derivedTensorHomSourceIso X K L M').hom =
      (derivedTensorHomSourceIso X K L M).hom ≫
        DerivedCategory.Q.map (tensorTotalMap X (𝟙 (kFlatModel X K))
          (homMap X t (𝟙 (kInjectiveModel X L)))) := by
  have sq1 := map_square ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K)
    (derivedSheafHomObjectsKInjectiveModelIso_naturality_hom X L ht)
  have sq2 := ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map
      (kFlatModelIso X K).inv).naturality
    (DerivedCategory.Q.map (homMap X t (𝟙 (kInjectiveModel X L))))
  have sq34 := comparisonLeft_tensorTotal_naturality_right X (kFlatModel X K)
    (homMap X t (𝟙 (kInjectiveModel X L))) (isKFlat_kFlatModel X K)
  unfold derivedTensorHomSourceIso
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom]
  simpa only [Category.assoc] using square_comp sq1 (square_comp sq2 sq34)

include ht in
/-- The target comparison intertwines the map induced on `RSheafHom(-, K ⊗^L_O L)` with the map
of internal Hom complexes induced by the lift. -/
private lemma derivedTensorHomTargetIso_naturality_hom :
    ((derivedSheafHomBifunctor X).map h.op).app
          (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) ≫
        (derivedTensorHomTargetIso X K L M').hom =
      (derivedTensorHomTargetIso X K L M).hom ≫
        DerivedCategory.Q.map (homMap X t
          (𝟙 ((kInjectiveResolution X).obj (derivedTensorHomTensorModel X K L)))) := by
  have key : ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map t).op).app
          (DerivedCategory.Q.obj (derivedTensorHomTensorModel X K L)) ≫
        (derivedSheafHomResolutionComparison X (kInjectiveModel X M')
          (derivedTensorHomTensorModel X K L)).hom =
      (derivedSheafHomResolutionComparison X (kInjectiveModel X M)
          (derivedTensorHomTensorModel X K L)).hom ≫
        DerivedCategory.Q.map (homMap X t
          (𝟙 ((kInjectiveResolution X).obj (derivedTensorHomTensorModel X K L)))) := by
    simpa using derivedSheafHomResolutionComparison_naturality X t
      (𝟙 (derivedTensorHomTensorModel X K L))
  unfold derivedTensorHomTargetIso
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.op_hom]
  exact square_comp (((derivedSheafHomBifunctor X).map h.op).naturality
      (derivedTensorObjectsKFlatLeftModelIso X K L).hom).symm
    (square_comp (map_op_kInjectiveModelIso_comp X ht
      (DerivedCategory.Q.obj (derivedTensorHomTensorModel X K L))) key)

omit [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)] in
/-- The complex-level morphism is contravariant in the source of the internal Hom: this is the
functoriality of Stacks 0BYR in its third complex, together with the compatibility of the
K-injective resolution with the map induced on internal Hom complexes. -/
private lemma derivedTensorHomModelMap_naturality_hom
    (s : kInjectiveModel X M' ⟶ kInjectiveModel X M) :
    derivedTensorHomModelMap X K L M ≫
        homMap X s (𝟙 ((kInjectiveResolution X).obj (derivedTensorHomTensorModel X K L))) =
      tensorTotalMap X (𝟙 (kFlatModel X K)) (homMap X s (𝟙 (kInjectiveModel X L))) ≫
        derivedTensorHomModelMap X K L M' := by
  have hn := tensorHomInterchange_natural X (𝟙 (kFlatModel X K))
    (𝟙 (kInjectiveModel X L)) s
  rw [tensorTotalMap_id] at hn
  unfold derivedTensorHomModelMap
  rw [Category.assoc, homMap_comp, ← Category.assoc, ← hn, Category.assoc, homMap_comp]
  simp only [Category.comp_id, Category.id_comp]

/-- The canonical morphism `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)` is natural in `M`. -/
@[stacks 0BYS "functoriality in the source of the internal Hom"]
theorem derivedTensorHomDiagonal_natural_hom (g : M' ⟶ M) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).map
          (((derivedSheafHomBifunctor X).map g.op).app L) ≫
        derivedTensorHomDiagonal X K L M' =
      derivedTensorHomDiagonal X K L M ≫
        ((derivedSheafHomBifunctor X).map g.op).app
          (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) := by
  obtain ⟨s, hs⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X M').hom ≫ g ≫ (kInjectiveModelIso X M).inv)
  have hθ := map_square DerivedCategory.Q (derivedTensorHomModelMap_naturality_hom X K L s)
  unfold derivedTensorHomDiagonal
  exact conjugated_square (derivedTensorHomSourceIso X K L M)
    (derivedTensorHomSourceIso X K L M') (derivedTensorHomTargetIso X K L M)
    (derivedTensorHomTargetIso X K L M')
    (derivedTensorHomSourceIso_naturality_hom X K L hs)
    (derivedTensorHomTargetIso_naturality_hom X K L hs) hθ

end Naturality

end AlgebraicGeometry.RingedSite

end
