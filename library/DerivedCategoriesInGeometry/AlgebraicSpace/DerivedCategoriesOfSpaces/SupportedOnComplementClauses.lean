/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedOnComplementClauses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ExtensionByZeroConservative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisExtRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.UnitAndCounitIsomorphisms
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsLocalizing
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.Injectives.DerivedCategory.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.TerminalObjectFreeResolution
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Objects supported on the complement of the open subspace of an elementary distinguished square

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of algebraic spaces, and let
`T = |X| \ |U|`.  If `E` in `D(𝒪_X)` is supported on `T`, then `E ⟶ Rj_*(E|_V)` and `j_!(E|_V) ⟶ E`
are isomorphisms.  If `F` in `D(𝒪_V)` is supported on `j^{-1}T`, then `F ⟶ (j_!F)|_V` and
`(Rj_*F)|_V ⟶ F` are isomorphisms.

## Main results

* `AlgebraicGeometry.Space.isIso_unit_derivedRestrict_of_cohomologySupportedOn`
* `AlgebraicGeometry.Space.isIso_counit_derivedRestrict_of_cohomologySupportedOn`
* `AlgebraicGeometry.Space.isIso_unit_mapDerivedCategory_lowerShriek_of_cohomologySupportedOn`
* `AlgebraicGeometry.Space.isIso_counit_derivedPushforward_of_cohomologySupportedOn`

## Implementation notes

The functors `j_!` and `Rj_*` are any left and any right adjoint of the derived restriction.

## References

* [Stacks Project, Tag 08GG](https://stacks.math.columbia.edu/tag/08GG)
* [Stacks Project, Tag 08H9](https://stacks.math.columbia.edu/tag/08H9)
* [Stacks Project, Tag 08HA](https://stacks.math.columbia.edu/tag/08HA)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Let `M ⊣ R`.  If `M` gives a bijection from the morphisms `G ⟶ E` to the morphisms `M G ⟶ M E`
for every `G`, then the unit `E ⟶ R (M E)` is an isomorphism. -/
theorem isIso_unit_app_of_bijective_map {M : C ⥤ D} {R : D ⥤ C} (adj : M ⊣ R) (E : C)
    (h : ∀ G : C, Function.Bijective (fun g : G ⟶ E ↦ M.map g)) :
    IsIso (adj.unit.app E) := by
  refine isIso_of_yoneda_map_bijective _ fun G ↦ ?_
  have heq : (fun x : G ⟶ E ↦ x ≫ adj.unit.app E) =
      (adj.homEquiv G (M.obj E)) ∘ (fun g : G ⟶ E ↦ M.map g) := by
    funext x
    simp only [Function.comp_apply, Adjunction.homEquiv_unit]
    exact (adj.unit_naturality x).symm
  have hb := (adj.homEquiv G (M.obj E)).bijective.comp (h G)
  rw [← heq] at hb
  exact hb

/-- Let `L ⊣ R`.  If the counit at `L X` is an isomorphism, then so is `L` of the unit at `X`. -/
theorem isIso_map_unit_app_of_isIso_counit_app {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) (X : D)
    [IsIso (adj.counit.app (L.obj X))] : IsIso (L.map (adj.unit.app X)) := by
  have : IsIso (L.map (adj.unit.app X) ≫ adj.counit.app (L.obj X)) := by
    rw [adj.left_triangle_components X]
    exact ⟨⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩⟩
  exact IsIso.of_isIso_comp_right _ (adj.counit.app (L.obj X))

end CategoryTheory.Adjunction

namespace CategoryTheory.ShiftedHom

/-- A functor that commutes with shifts is bijective on morphisms `X ⟶ Y` if it is bijective on
shifted morphisms of degree `0`. -/
theorem bijective_map_of_bijective_map_zero {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] {X Y : C}
    (h : Function.Bijective (fun x : ShiftedHom X Y (0 : ℤ) ↦ x.map F)) :
    Function.Bijective (fun g : X ⟶ Y ↦ F.map g) := by
  have key : ∀ g : X ⟶ Y,
      (ShiftedHom.homEquiv (X := F.obj X) (Y := F.obj Y) (0 : ℤ) rfl).symm
        ((ShiftedHom.homEquiv (X := X) (Y := Y) (0 : ℤ) rfl g).map F) = F.map g := by
    intro g
    rw [Equiv.symm_apply_eq, ShiftedHom.homEquiv_apply, ShiftedHom.homEquiv_apply,
      ShiftedHom.map_mk₀]
  have hb := (ShiftedHom.homEquiv (X := F.obj X) (Y := F.obj Y) (0 : ℤ) rfl).symm.bijective.comp
    (h.comp (ShiftedHom.homEquiv (X := X) (Y := Y) (0 : ℤ) rfl).bijective)
  have heq : (fun g : X ⟶ Y ↦ F.map g) =
      (ShiftedHom.homEquiv (X := F.obj X) (Y := F.obj Y) (0 : ℤ) rfl).symm ∘
        (fun x : ShiftedHom X Y (0 : ℤ) ↦ x.map F) ∘
          (ShiftedHom.homEquiv (X := X) (Y := Y) (0 : ℤ) rfl) :=
    funext fun g ↦ (key g).symm
  rw [heq]
  exact hb

end CategoryTheory.ShiftedHom

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- Let `G` and `E` be objects of `D(𝒪_X)` such that all morphisms `G|_U ⟶ E|_U[m]` and
`G|_P ⟶ E|_P[m]` are zero, for `P = U ×_X V`.  Then the restriction
`Hom(G, E[m]) ⟶ Hom(G|_V, E|_V[m])` is bijective. -/
theorem bijective_shiftedHomMap_edsEtale_of_forall_eq_zero
    (G E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hU : ∀ (m : ℤ) (x : (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj G ⟶
        ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E)⟦m⟧), x = 0)
    (hP : ∀ (m : ℤ) (x : (etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj G ⟶
        ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E)⟦m⟧), x = 0)
    (m : ℤ) :
    Function.Bijective (fun x : G ⟶ E⟦m⟧ ↦ ShiftedHom.map x
      (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
  have aU := etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)
  have aV := etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)
  have aP := etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq)
  obtain ⟨δ, hδ⟩ := exists_mem_distTriang_edsDerivedShriekMayerVietoris B S hS hsq aU aV aP G
  have hL := fun k : ℤ ↦ mayerVietoris_shiftedHom_longExactSequence_restrictions aU aV aP
    (edsShriekOpenComparison B S hS hsq _ _) (edsShriekEtaleComparison B S hS hsq _ _)
    (edsShriekOpenComparison_comp_counit B S hS hsq _ _)
    (edsShriekEtaleComparison_comp_counit B S hS hsq _ _) G E δ hδ k
  constructor
  · intro x y hxy
    have hsub : ShiftedHom.map (x - y)
        (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory = 0 := by
      simp only [ShiftedHom.map, Functor.map_sub, Preadditive.sub_comp] at hxy ⊢
      rw [hxy, sub_self]
    obtain ⟨z, hz⟩ := ((hL n).2.2 (x - y)).1 (Prod.ext (hU _ _) hsub)
    rw [hP n z, map_zero] at hz
    exact sub_eq_zero.1 hz.symm
  · intro yV
    obtain ⟨x, hx⟩ := ((hL (n + 1)).1 (0, yV)).1 (hP _ _)
    exact ⟨x, congrArg Prod.snd hx⟩

/-- If `E|_U = 0` and `E|_P = 0`, for `P = U ×_X V`, then the restriction `Hom(G, E) ⟶ Hom(G|_V,
E|_V)` is bijective for every `G`. -/
theorem bijective_map_edsEtale_of_isZero_target
    (G E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hU : IsZero ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E))
    (hP : IsZero ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E)) :
    Function.Bijective (fun g : G ⟶ E ↦
      (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.map g) :=
  ShiftedHom.bijective_map_of_bijective_map_zero _
    (bijective_shiftedHomMap_edsEtale_of_forall_eq_zero B S hS hsq G E
      (fun m _ ↦ ((shiftFunctor _ m).map_isZero hU).eq_of_tgt _ _)
      (fun m _ ↦ ((shiftFunctor _ m).map_isZero hP).eq_of_tgt _ _) 0)

/-- If `E|_U = 0` and `E|_P = 0`, for `P = U ×_X V`, then the restriction `Hom(E, G) ⟶ Hom(E|_V,
G|_V)` is bijective for every `G`. -/
theorem bijective_map_edsEtale_of_isZero_source
    (E G : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hU : IsZero ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E))
    (hP : IsZero ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E)) :
    Function.Bijective (fun g : E ⟶ G ↦
      (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.map g) :=
  ShiftedHom.bijective_map_of_bijective_map_zero _
    (bijective_shiftedHomMap_edsEtale_of_forall_eq_zero B S hS hsq E G
      (fun _ _ ↦ hU.eq_of_src _ _) (fun _ _ ↦ hP.eq_of_src _ _) 0)

/-- An object of `D(𝒪_X)` supported on `T = |X| \ |U|` restricts to zero on `U` and on `U ×_X V`. -/
theorem isZero_edsOpen_and_edsInter_of_cohomologySupportedOn
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hE : CohomologySupportedOn B S hS W.1 W.2 (edsComplementPoints B S hS Uo) E) :
    IsZero ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E) ∧
      IsZero ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E) :=
  ⟨isZero_etaleModulePullback_mapDerivedCategory_of_range_subset B S hS
      (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq) E hE
      (range_pointsMap_edsOpenHom B S hS hsq).subset,
    isZero_etaleModulePullback_mapDerivedCategory_of_range_subset B S hS
      (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq) E hE
      (range_pointsMap_edsInterHom_subset B S hS hsq)⟩

/-- Let `Rj_*` be right adjoint to the restriction `D(𝒪_X) ⥤ D(𝒪_V)`.  If `E` in `D(𝒪_X)` is
supported on `T = |X| \ |U|`, then the unit `E ⟶ Rj_*(E|_V)` is an isomorphism. -/
@[stacks 08GG "(1)(a)"]
theorem isIso_unit_derivedRestrict_of_cohomologySupportedOn
    {RpushD : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
        (edsEtale B S hS hsq).2) ⥤ DerivedCategory (Modules.{u, u} B S hS W.1 W.2)}
    (adjPush : (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory ⊣ RpushD)
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hE : CohomologySupportedOn B S hS W.1 W.2 (edsComplementPoints B S hS Uo) E) :
    IsIso (adjPush.unit.app E) :=
  have h := isZero_edsOpen_and_edsInter_of_cohomologySupportedOn B S hS hsq E hE
  Adjunction.isIso_unit_app_of_bijective_map adjPush E fun G ↦
    bijective_map_edsEtale_of_isZero_target B S hS hsq G E h.1 h.2

/-- Let `j_!` be left adjoint to the restriction `D(𝒪_X) ⥤ D(𝒪_V)`.  If `E` in `D(𝒪_X)` is supported
on `T = |X| \ |U|`, then the counit `j_!(E|_V) ⟶ E` is an isomorphism. -/
@[stacks 08GG "(1)(b)"]
theorem isIso_counit_derivedRestrict_of_cohomologySupportedOn
    {shriekD : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
        (edsEtale B S hS hsq).2) ⥤ DerivedCategory (Modules.{u, u} B S hS W.1 W.2)}
    (adjShriek : shriekD ⊣ (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory)
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hE : CohomologySupportedOn B S hS W.1 W.2 (edsComplementPoints B S hS Uo) E) :
    IsIso (adjShriek.counit.app E) :=
  have h := isZero_edsOpen_and_edsInter_of_cohomologySupportedOn B S hS hsq E hE
  Adjunction.isIso_counit_app_of_bijective_map adjShriek E fun G ↦
    bijective_map_edsEtale_of_isZero_source B S hS hsq E G h.1 h.2

/-- The image of `|U ×_X V|` in `|V|` lies in the preimage of `|U|`. -/
theorem range_pointsMap_edsSnd_subset_preimage :
    Set.range (pointsMap B S hS (edsInter B S hS hsq).1 (edsSnd B S hS hsq).hom) ⊆
      pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹'
        Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) := by
  have hw : (edsInterHom B S hS hsq).hom =
      (edsSnd B S hS hsq).hom ≫ (edsEtaleHom B S hS hsq).hom :=
    congrArg (fun m : edsInter B S hS hsq ⟶ W ↦ m.hom)
      (isPullback_edsInter B S hS hsq).w
  rintro _ ⟨p, rfl⟩
  exact range_pointsMap_edsInterHom_subset B S hS hsq
    ⟨p, by rw [hw, pointsMap_comp, Function.comp_apply]⟩

/-- An object of `D(𝒪_V)` supported on `j^{-1}T` restricts to zero on `U ×_X V`. -/
theorem isZero_edsRestrictSnd_of_cohomologySupportedOn
    (F : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2))
    (hF : CohomologySupportedOn B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2
      (edsEtalePreimageComplementPoints B S hS hsq) F) :
    IsZero ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).mapDerivedCategory.obj F) :=
  isZero_etaleModulePullback_mapDerivedCategory_of_disjoint B S hS
    (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq) _ F hF
    (Set.disjoint_left.mpr fun _ hx hmem ↦
      hmem (range_pointsMap_edsSnd_subset_preimage B S hS hsq hx))

/-- If `F` in `D(𝒪_V)` is supported on `j^{-1}T`, then `j_! F` is supported on `T`. -/
theorem cohomologySupportedOn_lowerShriek_of_cohomologySupportedOn
    (F : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2))
    (hF : CohomologySupportedOn B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2
      (edsEtalePreimageComplementPoints B S hS hsq) F) :
    CohomologySupportedOn B S hS W.1 W.2 (edsComplementPoints B S hS Uo)
      ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj F) := by
  have hbc := isIso_derivedRestrictExtensionByZeroMap B S hS
    (isPullback_edsInter B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq))
  have hvan : IsZero ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj
      ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj F)) :=
    ((etaleModuleLowerShriek B S hS (edsFst B S hS hsq)
        (isEtale_edsFst B S hS hsq)).mapDerivedCategory.map_isZero
          (isZero_edsRestrictSnd_of_cohomologySupportedOn B S hS hsq F hF)).of_iso
      ((@asIso _ _ _ _ _ hbc).app F).symm
  exact cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS
    (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq) _ hvan

/-- If `F` in `D(𝒪_V)` is supported on `j^{-1}T`, then the unit `F ⟶ (j_!F)|_V` is an isomorphism.
-/
theorem isIso_unit_mapDerivedCategory_lowerShriek_of_cohomologySupportedOn
    (F : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2))
    (hF : CohomologySupportedOn B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2
      (edsEtalePreimageComplementPoints B S hS hsq) F) :
    IsIso ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.unit.app F) := by
  have hcounit := isIso_counit_derivedRestrict_of_cohomologySupportedOn B S hS hsq
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory _
    (cohomologySupportedOn_lowerShriek_of_cohomologySupportedOn B S hS hsq F hF)
  have hmap := Adjunction.isIso_map_unit_app_of_isIso_counit_app
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory F
  exact isIso_of_isIso_mapDerivedCategory_map_leftAdjoint_etaleModulePullback B S hS
    (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)) _ hmap

/-- Let `Rj_*` be right adjoint to the restriction `D(𝒪_X) ⥤ D(𝒪_V)`.  If `F` in `D(𝒪_V)` is
supported on `j^{-1}T`, then the counit `(Rj_*F)|_V ⟶ F` is an isomorphism. -/
@[stacks 08GG "(2)(b)"]
theorem isIso_counit_derivedPushforward_of_cohomologySupportedOn
    {RpushD : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
        (edsEtale B S hS hsq).2) ⥤ DerivedCategory (Modules.{u, u} B S hS W.1 W.2)}
    (adjPush : (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory ⊣ RpushD)
    (F : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2))
    (hF : CohomologySupportedOn B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2
      (edsEtalePreimageComplementPoints B S hS hsq) F) :
    IsIso (adjPush.counit.app F) := by
  have hunit : IsIso ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.unit.app F) :=
    isIso_unit_mapDerivedCategory_lowerShriek_of_cohomologySupportedOn B S hS hsq F hF
  have hη := isIso_unit_derivedRestrict_of_cohomologySupportedOn B S hS hsq adjPush _
    (cohomologySupportedOn_lowerShriek_of_cohomologySupportedOn B S hS hsq F hF)
  have hε := Adjunction.isIso_counit_app_obj_of_isIso_unit_app adjPush
    ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj F) hη
  exact (NatTrans.isIso_app_iff_of_iso adjPush.counit
    (asIso ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.unit.app F))).2 hε

end Square

end AlgebraicGeometry.Space
