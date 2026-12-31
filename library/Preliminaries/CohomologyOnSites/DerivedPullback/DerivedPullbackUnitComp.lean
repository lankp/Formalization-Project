/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackUnitComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shorter proof, from the values on
K-flat complexes; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackRightUnitor
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComposition
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The derived pull-back of the structure sheaf along a composite

Let `f : X ⟶ Y`, `g : Y ⟶ Z` and `h : X ⟶ Z` be morphisms of ringed topoi, and let `(gf)^* ≅ h^*` be
an isomorphism compatible with the isomorphisms `φ^*O ≅ O`. Then `Lf^*(Lg^*O_Z) ≅ Lh^*O_Z ≅ O_X` and
`Lf^*(Lg^*O_Z) ≅ Lf^*O_Y ≅ O_X` agree. For `O_Z[0]` is a K-flat complex of flat modules, so both are
given by morphisms of the complexes `f^*g^*(O_Z[0])` and `O_X[0]`, and these agree in degree `0`.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackComplex_map_pullbackSingleUnitIso`: the
  statement for complexes.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackCompIso_hom_app_unit_comp`: the
  statement for the derived category.

## References

* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.SheafOfModules (singleUnitComplex isKFlat_singleUnitComplex)
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex isFlat_pullbackComplex_X)
open DCAG.Sheaves.RingedToposModules (pullbackModulesObjUnitIso)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c' c''

/-- Let `F` be a functor. Suppose that `c`, `d` and `F n` are `k`, `t` and `w` on models, and that
`k ≫ t ≫ q = w ≫ p`. Then `c ≫ d` and `F n` agree on models. -/
private lemma comp_of_models {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {x x' y : C}
    {a b k₁ k₂ k₃ m r : D} {c : F.obj x ⟶ a} {d : a ⟶ b} {φ : b ⟶ k₃} {q : k₃ ⟶ r} {ψ : a ⟶ k₂}
    {n : x ⟶ x'} {χ : F.obj x' ⟶ k₁} {k : k₁ ⟶ k₂} {t : k₂ ⟶ k₃} {s : x' ⟶ y} {χ' : F.obj y ⟶ m}
    {w : k₁ ⟶ m} {p : m ⟶ r} (h₁ : c ≫ ψ = F.map n ≫ χ ≫ k) (h₂ : d ≫ φ = ψ ≫ t)
    (h₃ : F.map s ≫ χ' = χ ≫ w) (h₄ : k ≫ t ≫ q = w ≫ p) :
    c ≫ d ≫ φ ≫ q = F.map (n ≫ s) ≫ χ' ≫ p := by
  rw [reassoc_of% h₂, reassoc_of% h₁, h₄, F.map_comp, Category.assoc, reassoc_of% h₃]

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}} {Z : RingedTopos.{u, c'', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [Z.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Z.J AddCommGrpCat.{u}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify Z.J AddCommGrpCat.{u}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Let `e : (gf)^* ≅ h^*` be compatible with the isomorphisms `φ^*O ≅ O`. Then
`f^*g^*(O_Z[0]) ≅ (gf)^*(O_Z[0]) ≅ h^*(O_Z[0]) ≅ O_X[0]` and
`f^*g^*(O_Z[0]) ≅ f^*(O_Y[0]) ≅ O_X[0]` agree. -/
theorem pullbackComplex_map_pullbackSingleUnitIso (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z) (h : RingedToposHom X Z)
    (e : (g.comp f).toModulesHom.pullbackModules ≅ h.toModulesHom.pullbackModules)
    (he : (pullbackModulesObjUnitIso h.toModulesHom).hom =
      (pullbackModulesObjUnitIso f.toModulesHom).hom ≫
        f.toModulesHom.pullbackModules.map (pullbackModulesObjUnitIso g.toModulesHom).hom ≫
        (RingedToposHom.pullbackModulesCompIso f g).inv.app _ ≫ e.hom.app _) :
    (pullbackComplexCompIso f g (singleUnitComplex Z.O 0)).hom ≫
        (NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app _ ≫
        (pullbackSingleUnitIso h 0).hom =
      (pullbackComplex f).map (pullbackSingleUnitIso g 0).hom ≫
        (pullbackSingleUnitIso f 0).hom := by
  have h₁ : (RingedToposHom.pullbackModulesCompIso f g).inv.app _ ≫ e.hom.app _ ≫
      (pullbackModulesObjUnitIso h.toModulesHom).inv =
      f.toModulesHom.pullbackModules.map (pullbackModulesObjUnitIso g.toModulesHom).inv ≫
        (pullbackModulesObjUnitIso f.toModulesHom).inv := by
    rw [← Category.assoc, Iso.comp_inv_eq, he]
    simp
  have h₂ := ((RingedToposHom.pullbackModulesCompIso f g).inv ≫ e.hom).naturality
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (SheafOfModules.unit (ringSheaf Z.O))).hom
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [← cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom]
  have h₃ := congrArg f.toModulesHom.pullbackModules.map (pullbackSingleUnitIso_hom_f_self g 0)
  simp only [NatTrans.comp_app, Functor.comp_map, Functor.map_comp, Category.assoc] at h₂ h₃
  simp only [HomologicalComplex.comp_f, Category.assoc, pullbackSingleUnitIso_hom_f_self,
    Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f,
    pullbackComplexCompIso_hom_f]
  rw [reassoc_of% h₃, ← h₁, reassoc_of% h₂]

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] [HasSheafify Z.J (Type u)]
  (f : RingedToposHom X Y) (g : RingedToposHom Y Z) (h : RingedToposHom X Z)

/-- Let `e : (gf)^* ≅ h^*` be compatible with the isomorphisms `φ^*O ≅ O`. Then
`Lf^*(Lg^*O_Z) ≅ L(gf)^*O_Z ≅ Lh^*O_Z ≅ O_X` and `Lf^*(Lg^*O_Z) ≅ Lf^*O_Y ≅ O_X` agree. -/
theorem derivedPullbackCompIso_hom_app_unit_comp
    (e : (g.comp f).toModulesHom.pullbackModules ≅ h.toModulesHom.pullbackModules)
    (he : (pullbackModulesObjUnitIso h.toModulesHom).hom =
      (pullbackModulesObjUnitIso f.toModulesHom).hom ≫
        (f.toModulesHom.pullbackModules).map (pullbackModulesObjUnitIso g.toModulesHom).hom ≫
        (RingedToposHom.pullbackModulesCompIso f g).inv.app _ ≫ e.hom.app _) :
    (derivedPullbackCompIso f g).hom.app ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit (ringSheaf Z.O))) ≫
        (derivedPullbackIsoOfPullbackModulesIso e).hom.app _ ≫
        (derivedPullbackUnitIsoGeneral h).hom =
      (derivedPullback f).map (derivedPullbackUnitIsoGeneral g).hom ≫
        (derivedPullbackUnitIsoGeneral f).hom := by
  have hZ := isKFlat_singleUnitComplex Z.O 0
  have hZ' := isFlat_singleUnitComplex_X (Y := Z) 0
  have h₁ := derivedPullbackCompIso_hom_app_flatPullbackIso f g _ hZ hZ'
  have h₂ := derivedPullbackIsoOfPullbackModulesIso_hom_app_flatPullbackIso e _ hZ hZ'
  have h₃ := flatPullbackIso_naturality f (pullbackSingleUnitIso g 0).hom
    (kFlat_pullbackComplex' g _ hZ hZ') (isKFlat_singleUnitComplex Y.O 0)
    (isFlat_pullbackComplex_X g _ hZ') (isFlat_singleUnitComplex_X 0)
  have h₄ := congrArg DerivedCategory.Q.map (pullbackComplex_map_pullbackSingleUnitIso f g h e he)
  simp only [Functor.map_comp] at h₄
  exact comp_of_models h₁ h₂ h₃ h₄

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
