/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisExtRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisExt

/-!
# The maps of the Mayer–Vietoris sequence of homomorphisms

Let `j_{Y!} ⊣ j_Y^*` be exact adjunctions for `Y = U, V, P`, and let
`j_{P!}E|_P ⟶ j_{U!}E|_U ⊕ j_{V!}E|_V ⟶ E ⟶ (j_{P!}E|_P)[1]` be a distinguished triangle.  The
sequence

`⋯ ⟶ Hom(E, F[n]) ⟶ Hom(E|_U, F|_U[n]) ⊕ Hom(E|_V, F|_V[n]) ⟶ Hom(E|_P, F|_P[n]) ⟶ ⋯`

of the restrictions, their difference and the map given by the third morphism is exact.

## Main definitions

* `CategoryTheory.comparisonShiftedHomMap`: the map from morphisms over `U` to morphisms over `P`.
* `CategoryTheory.mayerVietorisShiftedHomBoundary`: the connecting homomorphism.

## Main results

* `CategoryTheory.Adjunction.mapDerivedCategory_counit_eq`: the counit of the derived adjunction is
  the derived counit.
* `CategoryTheory.mayerVietoris_shiftedHom_longExactSequence_restrictions`: the long exact sequence.
* `AlgebraicGeometry.Space.exists_mem_distTriang_edsDerivedShriekMayerVietoris`: the triangle of an
  elementary distinguished square.

## References

* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 08H9](https://stacks.math.columbia.edu/tag/08H9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] HasDerivedCategory.standard

section Comparisons

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The isomorphism between the derived functor of a composite and the composite of the derived
functors, at a complex. -/
theorem Functor.mapDerivedCategoryComp_inv_app_Q (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (K : CochainComplex C₁ ℤ) :
    (Functor.mapDerivedCategoryComp F G).inv.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
            (ComplexShape.up ℤ)).hom.app K) ≫
        (F ⋙ G).mapDerivedCategoryFactors.inv.app K := by
  rw [Functor.mapDerivedCategoryComp, Localization.liftNatIso_inv,
    Localization.liftNatTrans_app]
  simp [Localization.Lifting.iso]

/-- The isomorphism between the derived functor of the identity and the identity, at a complex. -/
theorem Functor.mapDerivedCategoryIdIso_hom_app_Q (K : CochainComplex C₁ ℤ) :
    (𝟭 C₁).mapDerivedCategoryFactors.inv.app K ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexIdIso C₁ (ComplexShape.up ℤ)).hom.app K) := by
  rw [Functor.mapDerivedCategoryIdIso_hom_app, Iso.inv_hom_id_app_assoc]

end Comparisons

section Counit

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [PreservesFiniteLimits R] [PreservesFiniteColimits R] in
/-- The counit of the adjunction on cochain complexes is the counit in each degree. -/
private theorem counit_mapHomologicalComplex_key (adj : L ⊣ R) (K : CochainComplex D ℤ) :
    (Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ L))
          (ComplexShape.up ℤ)).hom.app K ≫
        (NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app K ≫
        (Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℤ)).hom.app K =
      (adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app K := by
  ext i
  simp [Adjunction.mapHomologicalComplex]

/-- The counit of the derived adjunction of exact functors is the derived counit. -/
theorem Adjunction.mapDerivedCategory_counit_eq (adj : L ⊣ R) :
    (Functor.mapDerivedCategoryComp R L).inv ≫
        NatTrans.mapDerivedCategory adj.counit ≫
        (Functor.mapDerivedCategoryIdIso _).hom =
      (Adjunction.mapDerivedCategory adj).counit := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) fun K ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.mapDerivedCategoryComp_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q_obj,
    Adjunction.mapDerivedCategory, Adjunction.localization_counit_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [Functor.mapDerivedCategoryIdIso_hom_app_Q, ← Functor.map_comp, ← Functor.map_comp,
    counit_mapHomologicalComplex_key]
  simp only [Iso.symm_inv]

/-- The equivalence `shiftedHomMapDerivedCategoryEquiv` takes the composite of the counit of the
derived adjunction with `x : E ⟶ F⟦n⟧` to the image of `x` under the right adjoint. -/
theorem Adjunction.shiftedHomMapDerivedCategoryEquiv_counit (adj : L ⊣ R)
    (E F : DerivedCategory D) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    adj.shiftedHomMapDerivedCategoryEquiv (R.mapDerivedCategory.obj E) F n
        ((Adjunction.mapDerivedCategory adj).counit.app E ≫ x) =
      ShiftedHom.map x R.mapDerivedCategory := by
  simp [Adjunction.shiftedHomMapDerivedCategoryEquiv, DCAG.ExtensionByZero.postcompAddEquiv,
    Adjunction.homEquiv_unit, ShiftedHom.map]

/-- The counit of the derived adjunction of exact functors at an object is the derived counit. -/
theorem Adjunction.derivedCounit_app (adj : L ⊣ R) (E : DerivedCategory D) :
    (Functor.mapDerivedCategoryComp R L).inv.app E ≫
        (NatTrans.mapDerivedCategory adj.counit).app E ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app E =
      (Adjunction.mapDerivedCategory adj).counit.app E := by
  simpa only [NatTrans.comp_app] using
    NatTrans.congr_app (Adjunction.mapDerivedCategory_counit_eq adj) E

/-- The equivalence `shiftedHomMapDerivedCategoryEquiv` takes the composite of the derived counit
with `x : E ⟶ F⟦n⟧` to the image of `x` under the right adjoint. -/
theorem Adjunction.shiftedHomMapDerivedCategoryEquiv_derivedCounit (adj : L ⊣ R)
    (E F : DerivedCategory D) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    adj.shiftedHomMapDerivedCategoryEquiv (R.mapDerivedCategory.obj E) F n
        ((Functor.mapDerivedCategoryComp R L).inv.app E ≫
          (NatTrans.mapDerivedCategory adj.counit).app E ≫
          (Functor.mapDerivedCategoryIdIso _).hom.app E ≫ x) =
      ShiftedHom.map x R.mapDerivedCategory := by
  have h := adj.shiftedHomMapDerivedCategoryEquiv_counit E F n x
  rwa [← Adjunction.derivedCounit_app adj E, Category.assoc, Category.assoc] at h

/-- The inverse of `shiftedHomMapDerivedCategoryEquiv` takes the image of `x : E ⟶ F⟦n⟧` under the
right adjoint to the composite of the derived counit with `x`. -/
theorem Adjunction.shiftedHomMapDerivedCategoryEquiv_symm_map (adj : L ⊣ R)
    (E F : DerivedCategory D) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    (adj.shiftedHomMapDerivedCategoryEquiv (R.mapDerivedCategory.obj E) F n).symm
        (ShiftedHom.map x R.mapDerivedCategory) =
      (Functor.mapDerivedCategoryComp R L).inv.app E ≫
        (NatTrans.mapDerivedCategory adj.counit).app E ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app E ≫ x :=
  (AddEquiv.symm_apply_eq _).2
    (adj.shiftedHomMapDerivedCategoryEquiv_derivedCounit E F n x).symm

end Counit

section Sequence

variable {AX : Type*} [Category* AX] [Abelian AX] [HasDerivedCategory AX]
  {AU : Type*} [Category* AU] [Abelian AU] [HasDerivedCategory AU]
  {AV : Type*} [Category* AV] [Abelian AV] [HasDerivedCategory AV]
  {AP : Type*} [Category* AP] [Abelian AP] [HasDerivedCategory AP]
  {rU : AX ⥤ AU} {shriekU : AU ⥤ AX} {rV : AX ⥤ AV} {shriekV : AV ⥤ AX}
  {rP : AX ⥤ AP} {shriekP : AP ⥤ AX}
  [rU.Additive] [PreservesFiniteLimits rU] [PreservesFiniteColimits rU]
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [rV.Additive] [PreservesFiniteLimits rV] [PreservesFiniteColimits rV]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [rP.Additive] [PreservesFiniteLimits rP] [PreservesFiniteColimits rP]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]

/-- Exactness passes along additive equivalences that respect the maps. -/
private theorem exact_of_conj_addEquiv {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*}
    [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
    [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y₃]
    (e₁ : X₁ ≃+ Y₁) (e₂ : X₂ ≃+ Y₂) (e₃ : X₃ ≃+ Y₃)
    {g₁₂ : Y₁ →+ Y₂} {g₂₃ : Y₂ →+ Y₃} (H : Function.Exact g₁₂ g₂₃)
    {f₁₂ : X₁ → X₂} {f₂₃ : X₂ → X₃}
    (h₁₂ : ∀ x, g₁₂ (e₁ x) = e₂ (f₁₂ x)) (h₂₃ : ∀ x, g₂₃ (e₂ x) = e₃ (f₂₃ x)) :
    Function.Exact f₁₂ f₂₃ := by
  have hf₁₂ : f₁₂ = ⇑(e₂.symm.toAddMonoidHom.comp (g₁₂.comp e₁.toAddMonoidHom)) :=
    funext fun x ↦ by simp [h₁₂]
  have hf₂₃ : f₂₃ = ⇑(e₃.symm.toAddMonoidHom.comp (g₂₃.comp e₂.toAddMonoidHom)) :=
    funext fun x ↦ by simp [h₂₃]
  rw [hf₁₂, hf₂₃]
  exact Function.Exact.of_ladder_addEquiv_of_exact' e₁ e₂ e₃
    (AddMonoidHom.ext fun x ↦ by simp) (AddMonoidHom.ext fun x ↦ by simp) H

/-- Under the equivalences `shiftedHomMapDerivedCategoryEquiv`, the first map of the Mayer–Vietoris
sequence is the pair of the restrictions. -/
private theorem shiftedHomRestriction_eq_restrictions (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV)
    (E F : DerivedCategory AX) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    shiftedHomRestriction
        ((Functor.mapDerivedCategoryComp rU shriekU).inv.app E ≫
          (NatTrans.mapDerivedCategory adjU.counit).app E ≫
          (Functor.mapDerivedCategoryIdIso _).hom.app E)
        ((Functor.mapDerivedCategoryComp rV shriekV).inv.app E ≫
          (NatTrans.mapDerivedCategory adjV.counit).app E ≫
          (Functor.mapDerivedCategoryIdIso _).hom.app E) F n x =
      ((adjU.shiftedHomMapDerivedCategoryEquiv (rU.mapDerivedCategory.obj E) F n).symm
          (ShiftedHom.map x rU.mapDerivedCategory),
        (adjV.shiftedHomMapDerivedCategoryEquiv (rV.mapDerivedCategory.obj E) F n).symm
          (ShiftedHom.map x rV.mapDerivedCategory)) := by
  rw [shiftedHomRestriction_apply, adjU.shiftedHomMapDerivedCategoryEquiv_symm_map E F n x,
    adjV.shiftedHomMapDerivedCategoryEquiv_symm_map E F n x]
  simp only [Category.assoc]

/-- Under the equivalences `shiftedHomMapDerivedCategoryEquiv`, the second map of the Mayer–Vietoris
sequence is the difference of the maps of the two comparisons. -/
private theorem shiftedHomDifference_eq_sub (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV)
    (adjP : shriekP ⊣ rP) (cO : rP ⋙ shriekP ⟶ rU ⋙ shriekU)
    (cE : rP ⋙ shriekP ⟶ rV ⋙ shriekV) (E F : DerivedCategory AX) (n : ℤ)
    (w : (rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) ×
      (rV.mapDerivedCategory.obj E ⟶ (rV.mapDerivedCategory.obj F)⟦n⟧)) :
    shiftedHomDifference
        ((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
          (NatTrans.mapDerivedCategory cO).app E ≫
          (Functor.mapDerivedCategoryComp rU shriekU).hom.app E)
        (-((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
          (NatTrans.mapDerivedCategory cE).app E ≫
          (Functor.mapDerivedCategoryComp rV shriekV).hom.app E)) F n
        ((adjU.shiftedHomMapDerivedCategoryEquiv (rU.mapDerivedCategory.obj E) F n).symm w.1,
          (adjV.shiftedHomMapDerivedCategoryEquiv (rV.mapDerivedCategory.obj E) F n).symm w.2) =
      (adjP.shiftedHomMapDerivedCategoryEquiv (rP.mapDerivedCategory.obj E) F n).symm
        ((adjP.shiftedHomMapDerivedCategoryEquiv (rP.mapDerivedCategory.obj E) F n)
            (((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
                (NatTrans.mapDerivedCategory cO).app E ≫
                (Functor.mapDerivedCategoryComp rU shriekU).hom.app E) ≫
              (adjU.shiftedHomMapDerivedCategoryEquiv
                (rU.mapDerivedCategory.obj E) F n).symm w.1) -
          (adjP.shiftedHomMapDerivedCategoryEquiv (rP.mapDerivedCategory.obj E) F n)
            (((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
                (NatTrans.mapDerivedCategory cE).app E ≫
                (Functor.mapDerivedCategoryComp rV shriekV).hom.app E) ≫
              (adjV.shiftedHomMapDerivedCategoryEquiv
                (rV.mapDerivedCategory.obj E) F n).symm w.2)) := by
  rw [map_sub, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, shiftedHomDifference_apply,
    Preadditive.neg_comp, ← sub_eq_add_neg]

/-- The map `Hom(E|_U, F|_U[n]) ⟶ Hom(E|_P, F|_P[n])` that a natural transformation
`c : j_{P!}((-)|_P) ⟶ j_{U!}((-)|_U)` gives by composition. -/
def comparisonShiftedHomMap (adjU : shriekU ⊣ rU) (adjP : shriekP ⊣ rP)
    (c : rP ⋙ shriekP ⟶ rU ⋙ shriekU) (E F : DerivedCategory AX) (n : ℤ) :
    (rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) →+
      (rP.mapDerivedCategory.obj E ⟶ (rP.mapDerivedCategory.obj F)⟦n⟧) :=
  (adjP.shiftedHomMapDerivedCategoryEquiv (rP.mapDerivedCategory.obj E) F n).toAddMonoidHom.comp
    ((shiftedHomPrecomp ((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
        (NatTrans.mapDerivedCategory c).app E ≫
        (Functor.mapDerivedCategoryComp rU shriekU).hom.app E) F n).comp
      (adjU.shiftedHomMapDerivedCategoryEquiv
        (rU.mapDerivedCategory.obj E) F n).symm.toAddMonoidHom)

/-- The connecting homomorphism `Hom(E|_P, F|_P[n]) ⟶ Hom(E, F[n + 1])` of the Mayer–Vietoris
sequence, composition with the third morphism `δ` of the triangle. -/
def mayerVietorisShiftedHomBoundary (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV)
    (adjP : shriekP ⊣ rP) (cO : rP ⋙ shriekP ⟶ rU ⋙ shriekU)
    (cE : rP ⋙ shriekP ⟶ rV ⋙ shriekV) (E F : DerivedCategory AX)
    (δ : E ⟶ (shriekP.mapDerivedCategory.obj (rP.mapDerivedCategory.obj E))⟦(1 : ℤ)⟧) (n : ℤ) :
    (rP.mapDerivedCategory.obj E ⟶ (rP.mapDerivedCategory.obj F)⟦n⟧) →+ (E ⟶ F⟦n + 1⟧) :=
  (biprodTriangleShiftedHomδ
      ((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
        (NatTrans.mapDerivedCategory cO).app E ≫
        (Functor.mapDerivedCategoryComp rU shriekU).hom.app E)
      (-((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
        (NatTrans.mapDerivedCategory cE).app E ≫
        (Functor.mapDerivedCategoryComp rV shriekV).hom.app E))
      ((Functor.mapDerivedCategoryComp rU shriekU).inv.app E ≫
        (NatTrans.mapDerivedCategory adjU.counit).app E ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app E)
      ((Functor.mapDerivedCategoryComp rV shriekV).inv.app E ≫
        (NatTrans.mapDerivedCategory adjV.counit).app E ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app E) δ F n (n + 1) rfl).comp
    (adjP.shiftedHomMapDerivedCategoryEquiv
      (rP.mapDerivedCategory.obj E) F n).symm.toAddMonoidHom

/-- Let `j_{Y!} ⊣ j_Y^*` be exact adjunctions for `Y = U, V, P` with a distinguished triangle
`j_{P!}E|_P ⟶ j_{U!}E|_U ⊕ j_{V!}E|_V ⟶ E ⟶ (j_{P!}E|_P)[1]`.  The restrictions `Hom(E, F[n]) ⟶
Hom(E|_U, F|_U[n]) ⊕ Hom(E|_V, F|_V[n])`, the difference of the maps to `Hom(E|_P, F|_P[n])` and the
connecting homomorphism to `Hom(E, F[n + 1])` form an exact sequence. -/
theorem mayerVietoris_shiftedHom_longExactSequence_restrictions
    (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV) (adjP : shriekP ⊣ rP)
    (cO : rP ⋙ shriekP ⟶ rU ⋙ shriekU) (cE : rP ⋙ shriekP ⟶ rV ⋙ shriekV)
    (_hcO : cO ≫ adjU.counit = adjP.counit) (_hcE : cE ≫ adjV.counit = adjP.counit)
    (E F : DerivedCategory AX)
    (δ : E ⟶ (shriekP.mapDerivedCategory.obj (rP.mapDerivedCategory.obj E))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk
        (biprod.lift
          ((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
            (NatTrans.mapDerivedCategory cO).app E ≫
            (Functor.mapDerivedCategoryComp rU shriekU).hom.app E)
          (-((Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
            (NatTrans.mapDerivedCategory cE).app E ≫
            (Functor.mapDerivedCategoryComp rV shriekV).hom.app E)))
        (biprod.desc
          ((Functor.mapDerivedCategoryComp rU shriekU).inv.app E ≫
            (NatTrans.mapDerivedCategory adjU.counit).app E ≫
            (Functor.mapDerivedCategoryIdIso _).hom.app E)
          ((Functor.mapDerivedCategoryComp rV shriekV).inv.app E ≫
            (NatTrans.mapDerivedCategory adjV.counit).app E ≫
            (Functor.mapDerivedCategoryIdIso _).hom.app E)) δ ∈
      distTriang (DerivedCategory AX)) (n : ℤ) :
    Function.Exact
        (fun x : E ⟶ F⟦n⟧ ↦
          (ShiftedHom.map x rU.mapDerivedCategory, ShiftedHom.map x rV.mapDerivedCategory))
        (fun w ↦ comparisonShiftedHomMap adjU adjP cO E F n w.1 -
          comparisonShiftedHomMap adjV adjP cE E F n w.2) ∧
      Function.Exact
        (fun w : (rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) ×
            (rV.mapDerivedCategory.obj E ⟶ (rV.mapDerivedCategory.obj F)⟦n⟧) ↦
          comparisonShiftedHomMap adjU adjP cO E F n w.1 -
            comparisonShiftedHomMap adjV adjP cE E F n w.2)
        (mayerVietorisShiftedHomBoundary adjU adjV adjP cO cE E F δ n) ∧
      Function.Exact (mayerVietorisShiftedHomBoundary adjU adjV adjP cO cE E F δ n)
        (fun x : E ⟶ F⟦n + 1⟧ ↦
          (ShiftedHom.map x rU.mapDerivedCategory, ShiftedHom.map x rV.mapDerivedCategory)) := by
  let eUV (m : ℤ) := (AddEquiv.prodCongr
    (adjU.shiftedHomMapDerivedCategoryEquiv (rU.mapDerivedCategory.obj E) F m)
    (adjV.shiftedHomMapDerivedCategoryEquiv (rV.mapDerivedCategory.obj E) F m)).symm
  let eP := (adjP.shiftedHomMapDerivedCategoryEquiv (rP.mapDerivedCategory.obj E) F n).symm
  refine ⟨?_, ?_, ?_⟩
  · exact exact_of_conj_addEquiv (AddEquiv.refl (E ⟶ F⟦n⟧)) (eUV n) eP
      (exact_shiftedHomRestriction_shiftedHomDifference _ _ _ _ δ hT F n)
      (shiftedHomRestriction_eq_restrictions adjU adjV E F n)
      (shiftedHomDifference_eq_sub adjU adjV adjP cO cE E F n)
  · exact exact_of_conj_addEquiv (eUV n) eP (AddEquiv.refl (E ⟶ F⟦n + 1⟧))
      (exact_shiftedHomDifference_biprodTriangleShiftedHomδ _ _ _ _ δ hT F n (n + 1) rfl)
      (shiftedHomDifference_eq_sub adjU adjV adjP cO cE E F n) (fun z ↦ rfl)
  · exact exact_of_conj_addEquiv eP (AddEquiv.refl (E ⟶ F⟦n + 1⟧)) (eUV (n + 1))
      (exact_biprodTriangleShiftedHomδ_shiftedHomRestriction _ _ _ _ δ hT F n (n + 1) rfl)
      (fun z ↦ rfl) (shiftedHomRestriction_eq_restrictions adjU adjV E F (n + 1))

end Sequence

end CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

section Data

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq))
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]
include adjU adjV adjP in
/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square and `P = U ×_X V`.  Each object `E`
of `D(𝒪_X)` has a distinguished triangle `j_{P!}E|_P ⟶ j_{U!}E|_U ⊕ j_{V!}E|_V ⟶ E ⟶
(j_{P!}E|_P)[1]` whose first two maps are given by the comparisons of the square and by the counits.
-/
theorem exists_mem_distTriang_edsDerivedShriekMayerVietoris
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ∃ δ : E ⟶ (shriekP.mapDerivedCategory.obj
        ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E))⟦(1 : ℤ)⟧,
      Triangle.mk
          (biprod.lift
            ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
                  (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)) shriekP).inv.app E ≫
              (NatTrans.mapDerivedCategory
                (edsShriekOpenComparison B S hS hsq adjU adjP)).app E ≫
              (Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
                (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)) shriekU).hom.app E)
            (-((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
                  (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)) shriekP).inv.app E ≫
              (NatTrans.mapDerivedCategory
                (edsShriekEtaleComparison B S hS hsq adjV adjP)).app E ≫
              (Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
                (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)) shriekV).hom.app E)))
          (biprod.desc
            ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
                  (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)) shriekU).inv.app E ≫
              (NatTrans.mapDerivedCategory adjU.counit).app E ≫
              (Functor.mapDerivedCategoryIdIso _).hom.app E)
            ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
                  (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)) shriekV).inv.app E ≫
              (NatTrans.mapDerivedCategory adjV.counit).app E ≫
              (Functor.mapDerivedCategoryIdIso _).hom.app E)) δ ∈
        distTriang (DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) := by
  obtain ⟨δ₀, hδ₀⟩ := mem_distTriang_mayerVietoris B S hS hsq adjU adjV
    (edsShriekOpenComparison B S hS hsq adjU adjP)
    (edsShriekEtaleComparison B S hS hsq adjV adjP)
    (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP)
    (shortExact_edsShriekMayerVietoris B S hS hsq adjU adjV adjP) E
  have hT := mem_distTriang_biprod_of_iso
    ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
      (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)) shriekP).app E)
    ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
      (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)) shriekU).app E)
    ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
      (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)) shriekV).app E)
    _ _ _ _ _ δ₀ hδ₀
  simp only [Iso.app_inv, Iso.app_hom, Preadditive.neg_comp, Preadditive.comp_neg] at hT
  exact ⟨_, hT⟩

end Data

end AlgebraicGeometry.Space
