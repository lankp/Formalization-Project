/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackRightUnitor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the diagrams by one lemma on
abstract categories; docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceUnitNaturality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackRightUnitality
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackSheafTensorUnit

/-!
# The derived pull-back and the unit of the derived tensor product

Let `f : X ⟶ Y` be a morphism of ringed topoi and `E` in `D(O_Y)`. The isomorphisms
`Lf^*(E ⊗^L O_Y) ≅ Lf^*E ⊗^L Lf^*O_Y`, `Lf^*O_Y ≅ O_X` and `Lf^*E ⊗^L O_X ≅ Lf^*E` compose to
`Lf^*` of `E ⊗^L O_Y ≅ E`. For a K-flat complex `K` of flat modules, this is the same statement for
`f^*` and the isomorphism `Tot(K ⊗ O_Y[0]) ≅ K` of complexes. There it holds in each degree, because
`f^*` is monoidal on modules.

## Main results

* `DCAG.SheafOfModules.ι_tensorComplexUnitIsoFreeSections_hom_f`: the isomorphism
  `Tot(K ⊗ O[0]) ≅ K` on a summand.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackComplex_map_tensorComplexUnitIsoFreeSections`:
  the statement for complexes.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_hom_app_unit`: the statement
  for the derived category.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.SheafOfModules

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (S : Sheaf J CommRingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  [(sheafTensor.{_, _, _, w, w} S).Additive] [∀ M, ((sheafTensor.{_, _, _, w, w} S).obj M).Additive]
  [∀ (K L : CochainComplex (_root_.SheafOfModules.{w} (ringSheaf S)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor S) (ComplexShape.up ℤ)]

/-- On the summand `K^n ⊗ O`, the isomorphism `Tot(K ⊗ O[0]) ≅ K` is `K^n ⊗ O ≅ K^n`. -/
lemma ι_tensorComplexUnitIsoFreeSections_hom_f
    (K : CochainComplex (_root_.SheafOfModules.{w} (ringSheaf S)) ℤ) (n : ℤ) (h : n + 0 = n) :
    HomologicalComplex.ιMapBifunctor K ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (_root_.SheafOfModules.unit (ringSheaf S))) (sheafTensor S) (ComplexShape.up ℤ) n 0 n h ≫
        (tensorComplexUnitIsoFreeSections S K).hom.f n =
      ((sheafTensor S).obj (K.X n)).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (_root_.SheafOfModules.unit (ringSheaf S))).hom ≫
        (sheafTensorUnitIsoFreeSections S (K.X n)).hom :=
  (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·)
    (CochainComplex.KFlatBifunctor.ι_totalSingleIso_hom_f (sheafTensor S) K _ n)
    (Category.comp_id _))

end DCAG.SheafOfModules

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

open DCAG.SheafOfModules (tensorComplexUnitIsoFreeSections pullbackTensorIso_hom_naturality_snd
  ι_tensorComplexUnitIsoFreeSections_hom_f kFlat_tensorComplex isKFlat_single_unit)
open DCAG.SheafOfModules.RingedToposPullback (pullbackModules_map_sheafTensorUnitIsoFreeSections)
open DCAG.Sheaves.DerivedPullback (ι_pullbackTensorTotalIso_hom flatKFlatModelsQ
  flatKFlatModelsW flatKFlatModelsQ_isLocalization isFlat_tensorComplex_X)
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex)

universe u c c'

/-- Two commutative squares and a commutative triangle, composed. -/
private lemma comp_of_squares {C : Type*} [Category* C] {A B B' A' E E' M : C} {i : A ⟶ B}
    {t : B ⟶ B'} {p : A ⟶ A'} {j : A' ⟶ B'} {m : B' ⟶ E'} {s : A' ⟶ E} {k : E ⟶ E'} {w : E' ⟶ M}
    {a : E ⟶ M} (h₁ : i ≫ t = p ≫ j) (h₂ : j ≫ m = s ≫ k) (h₃ : k ≫ w = a) :
    p ≫ s ≫ a = i ≫ t ≫ m ≫ w := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

/-- An equation `x = l ≫ (a ≫ d ≫ q⁻¹)⁻¹`, read as `x ≫ a ≫ d = l ≫ q`. -/
private lemma comp_eq_of_eq_trans_symm {C : Type*} [Category* C] {A B E G H : C} {x : A ⟶ B}
    {l : A ≅ E} {a : B ≅ G} {d : G ≅ H} {q : E ≅ H}
    (h : x = (l ≪≫ (a ≪≫ d ≪≫ q.symm).symm).hom) : x ≫ a.hom ≫ d.hom = l.hom ≫ q.hom := by
  simp [h]

/-- Let `L : D ⥤ D'` be a functor, `T'` a tensor product on `D'` with right unit `U'`, and
`μ : L(x ⊗ y) ⟶ Lx ⊗ Ly`. Suppose that `μ` is `m : z' ⟶ v` on models `x'`, `y'` and `z'` of `Lx`,
`Ly` and `L(x ⊗ y)`, and that `s : y' ⟶ U'` and `m` are compatible with the unit laws of the models.
Then `μ` is compatible with the unit laws. -/
private lemma rightUnitor_of_models {D D' : Type*} [Category* D] [Category* D'] {L : D ⥤ D'}
    {T' : D' ⥤ D' ⥤ D'} {U' : D'} {ρ' : T'.flip.obj U' ⟶ 𝟭 D'} {x y t z : D} {x' y' z' v v' : D'}
    {μ : L.obj t ⟶ (T'.obj (L.obj x)).obj (L.obj y)} {φx : L.obj x ≅ x'} {φy : L.obj y ⟶ y'}
    {φz : L.obj z ⟶ z'} {c : t ⟶ z} {c' : (T'.obj x').obj y' ⟶ v} {m : z' ⟶ v}
    {s : y' ⟶ U'} {c'' : (T'.obj x').obj U' ⟶ v'} {l : v ⟶ v'} {r : z ⟶ x} {r' : v' ⟶ x'}
    {ρ : z' ⟶ x'}
    (hμ : μ ≫ ((T'.map φx.hom).app _ ≫ (T'.obj x').map φy) ≫ c' = (L.map c ≫ φz) ≫ m)
    (hs : (T'.obj x').map s ≫ c'' = c' ≫ l) (hρ' : ρ'.app x' = c'' ≫ r')
    (hφ : L.map r ≫ φx.hom = φz ≫ ρ) (hm : ρ = m ≫ l ≫ r') :
    μ ≫ (T'.obj (L.obj x)).map (φy ≫ s) ≫ ρ'.app (L.obj x) = L.map (c ≫ r) := by
  have h : ρ'.app (L.obj x) ≫ φx.hom = (T'.map φx.hom).app U' ≫ ρ'.app x' := (ρ'.naturality _).symm
  simp only [Category.assoc] at hμ
  rw [← cancel_mono φx.hom]
  simp only [Category.assoc, Functor.map_comp]
  rw [h, hφ, hm, ← reassoc_of% hμ, hρ', ← reassoc_of% hs]
  simp only [NatTrans.naturality_assoc]

/-- Compatibility of `μ : L(x ⊗ y) ⟶ Lx ⊗ Ly` with the unit laws at `x` gives it at every object
isomorphic to `x`. -/
private lemma rightUnitor_of_iso {D D' : Type*} [Category* D] [Category* D'] {L : D ⥤ D'}
    {T : D ⥤ D ⥤ D} {T' : D' ⥤ D' ⥤ D'} {U : D} {U' : D'} {ρ : T.flip.obj U ⟶ 𝟭 D}
    {ρ' : T'.flip.obj U' ⟶ 𝟭 D'} {μ : Functor.uncurry.obj T ⋙ L ⟶ L.prod L ⋙ Functor.uncurry.obj T'}
    (ε : L.obj U ⟶ U') {x y : D} (e : x ≅ y)
    (h : μ.app (x, U) ≫ (T'.obj (L.obj x)).map ε ≫ ρ'.app (L.obj x) = L.map (ρ.app x)) :
    μ.app (y, U) ≫ (T'.obj (L.obj y)).map ε ≫ ρ'.app (L.obj y) = L.map (ρ.app y) := by
  have hμ := μ.naturality ((e.hom, 𝟙 U) : (x, U) ⟶ (y, U))
  have hρ := congrArg L.map (ρ.naturality e.hom)
  have hρ' := ρ'.naturality (L.map e.hom)
  simp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map,
    CategoryTheory.Functor.map_id, Category.comp_id, Functor.flip_obj_map, Functor.id_map,
    Functor.map_comp] at hμ hρ hρ'
  rw [← cancel_epi (L.map ((T.map e.hom).app U)), hρ, ← h, reassoc_of% hμ,
    Category.assoc, Category.assoc, ← hρ']
  simp

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphisms `f^* Tot(K ⊗ O_Y[0]) ≅ Tot(f^*K ⊗ f^*(O_Y[0]))`, `f^*(O_Y[0]) ≅ O_X[0]` and
`Tot(f^*K ⊗ O_X[0]) ≅ f^*K` compose to `f^*` of `Tot(K ⊗ O_Y[0]) ≅ K`. -/
theorem pullbackComplex_map_tensorComplexUnitIsoFreeSections (f : RingedToposHom X Y)
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (pullbackComplex f).map (tensorComplexUnitIsoFreeSections Y.O K).hom =
      (pullbackTensorTotalComplexIso f K _).hom ≫
        HomologicalComplex.mapBifunctorMap (𝟙 ((pullbackComplex f).obj K))
          (pullbackSingleUnitIso f 0).hom (sheafTensor X.O) (ComplexShape.up ℤ) ≫
        (tensorComplexUnitIsoFreeSections X.O ((pullbackComplex f).obj K)).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ DCAG.Sheaves.DerivedPullback.hom_ext_pullbackTotal
    f.toModulesHom K _ n fun p q hpq ↦ ?_
  by_cases hq : q = 0
  · subst hq
    obtain rfl : n = p := by lia
    have h₁ := congrArg f.toModulesHom.pullbackModules.map
      (ι_tensorComplexUnitIsoFreeSections_hom_f Y.O K n hpq)
    have h₂ := HomologicalComplex.ι_mapBifunctorMap (𝟙 ((pullbackComplex f).obj K))
      (pullbackSingleUnitIso f 0).hom (sheafTensor X.O) (ComplexShape.up ℤ) n 0 n hpq
    have h₃ := congrArg ((sheafTensor X.O).obj (f.toModulesHom.pullbackModules.obj (K.X n))).map
      (pullbackSingleUnitIso_hom_f_self f 0)
    rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h₂
    rw [Functor.map_comp, Functor.map_comp] at h₃
    refine ((Functor.map_comp _ _ _).symm.trans h₁).trans ?_
    rw [Functor.map_comp, pullbackModules_map_sheafTensorUnitIsoFreeSections,
      reassoc_of% pullbackTensorIso_hom_naturality_snd, ← reassoc_of% h₃]
    exact comp_of_squares (ι_pullbackTensorTotalIso_hom f.toModulesHom K _ n 0 n hpq) h₂
      (ι_tensorComplexUnitIsoFreeSections_hom_f X.O ((pullbackComplex f).obj K) n hpq)
  · exact (Functor.map_isZero _ (Functor.map_isZero _
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hq))).eq_of_src _ _

section Derived

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] (f : RingedToposHom X Y)
  (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)

/-- The case of a K-flat complex of flat modules in `derivedPullbackTensorIso_hom_app_unit`. -/
private lemma derivedPullbackTensorIso_hom_app_unit_model
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (sheafTensor Y.O) K)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i)) :
    (derivedPullbackTensorIso f TX TY).hom.app (DerivedCategory.Q.obj K,
        (DerivedCategory.singleFunctor _ 0).obj (_root_.SheafOfModules.unit (ringSheaf Y.O))) ≫
      (TX.tensor.obj ((derivedPullback f).obj (DerivedCategory.Q.obj K))).map
          (derivedPullbackUnitIsoGeneral f).hom ≫
        TX.unitComplexNatIso.hom.app ((derivedPullback f).obj (DerivedCategory.Q.obj K)) =
      (derivedPullback f).map (TY.unitComplexNatIso.hom.app (DerivedCategory.Q.obj K)) := by
  have hS := isKFlat_single_unit Y.O
  have hS' := isFlat_single_unit_X (Y := Y)
  have hK' := kFlat_pullbackComplex' f K hK hflat
  have hc := TX.comparison_naturality (𝟙 ((pullbackComplex f).obj K))
    (pullbackSingleUnitIso f 0).hom hK' hK' (kFlat_pullbackComplex' f _ hS hS')
    (isKFlat_single_unit X.O)
  rw [DerivedCategory.Q.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at hc
  have hX := TX.unitNatIso_hom_app_Q ((pullbackComplex f).obj K)
  rw [TX.comparisonRight_eq_comparison _ _ hK'] at hX
  rw [TY.unitNatIso_hom_app_Q, TY.comparisonRight_eq_comparison K _ hK hS,
    derivedPullbackUnitIsoGeneral_hom]
  exact rightUnitor_of_models (φx := flatPullbackIso f K hK hflat)
    (m := DerivedCategory.Q.map (pullbackTensorTotalComplexIso f K _).hom)
    (comp_eq_of_eq_trans_symm
      (derivedPullbackTensorIso_hom_app_model f TX TY K _ hK hS hflat hS')) hc hX
    (flatPullbackIso_naturality f (tensorComplexUnitIsoFreeSections Y.O K).hom
      (kFlat_tensorComplex Y.O hK hS) hK (isFlat_tensorComplex_X Y.O K _ hflat hS') hflat)
    ((congrArg DerivedCategory.Q.map
      (pullbackComplex_map_tensorComplexUnitIsoFreeSections f K)).trans
        ((DerivedCategory.Q.map_comp _ _).trans (congrArg _ (DerivedCategory.Q.map_comp _ _))))

/-- **Tag 07A4 and the unit.** For `E` in `D(O_Y)`, the isomorphisms
`Lf^*(E ⊗^L O_Y) ≅ Lf^*E ⊗^L Lf^*O_Y`, `Lf^*O_Y ≅ O_X` and `Lf^*E ⊗^L O_X ≅ Lf^*E` compose to `Lf^*`
of `E ⊗^L O_Y ≅ E`. -/
theorem derivedPullbackTensorIso_hom_app_unit
    (E : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    (derivedPullbackTensorIso f TX TY).hom.app (E, (DerivedCategory.singleFunctor _ 0).obj
        (_root_.SheafOfModules.unit (ringSheaf Y.O))) ≫
      (TX.tensor.obj ((derivedPullback f).obj E)).map (derivedPullbackUnitIsoGeneral f).hom ≫
        TX.unitComplexNatIso.hom.app ((derivedPullback f).obj E) =
      (derivedPullback f).map (TY.unitComplexNatIso.hom.app E) := by
  have := flatKFlatModelsQ_isLocalization Y
  have := Localization.essSurj (flatKFlatModelsQ Y) (flatKFlatModelsW Y)
  let P := (flatKFlatModelsQ Y).objPreimage E
  let e : DerivedCategory.Q.obj P.obj.as ≅ E :=
    (DerivedCategory.quotientCompQhIso _).symm.app P.obj.as ≪≫
      (flatKFlatModelsQ Y).objObjPreimageIso E
  exact rightUnitor_of_iso (μ := (derivedPullbackTensorIso f TX TY).hom)
    (ρ := TY.unitComplexNatIso.hom) (ρ' := TX.unitComplexNatIso.hom)
    (derivedPullbackUnitIsoGeneral f).hom e
    (derivedPullbackTensorIso_hom_app_unit_model f TX TY P.obj.as P.property.1 P.property.2)

end Derived

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
