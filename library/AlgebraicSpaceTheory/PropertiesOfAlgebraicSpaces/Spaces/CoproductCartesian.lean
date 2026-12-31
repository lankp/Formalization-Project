/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension

/-!
# Coproducts of modules on an algebraic space

Let $F$ be an algebraic space. A coproduct of any size of $𝒪_F$-modules that are cartesian on affine
charts is cartesian on affine charts, and so quasi-coherent. The sections of a coproduct over an
affine étale chart are the direct sum of the sections of the summands.

## Main definitions

* `DCAG.Sites.coproductSectionsMap`: the map from the direct sum of the sections of a family of
  sheaves of modules to the sections of its coproduct.

## Main results

* `DCAG.Sites.bijective_coproductSectionsMap`: this map is bijective over a quasi-compact object of
  the site.
* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_coproduct`: a coproduct of modules cartesian on
  affine charts is cartesian on affine charts.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_coproduct_of_isCartesian`: such a coproduct is
  quasi-coherent.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules DirectSum

universe w w' m r v u

namespace DCAG.Sites

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The map from the direct sum of the sections over `X` of a family `G` of sheaves of modules to
the sections over `X` of a coproduct `c` of the family, linear over the sections of the sheaf of
rings. -/
noncomputable def coproductSectionsMap {ι : Type w} [DecidableEq ι]
    {G : ι → SheafOfModules.{m} R} (c : Cofan G) (X : Cᵒᵖ) :
    (⨁ i, ((G i).val.obj X : Type m)) →ₗ[R.obj.obj X] (c.pt.val.obj X : Type m) :=
  DirectSum.toModule (R.obj.obj X) ι _ (fun i ↦ ((c.inj i).val.app X).hom)

/-- On the `i`-th summand, `DCAG.Sites.coproductSectionsMap` is the `i`-th injection of the
coproduct. -/
theorem coproductSectionsMap_lof {ι : Type w} [DecidableEq ι]
    {G : ι → SheafOfModules.{m} R} (c : Cofan G) (X : Cᵒᵖ) (i : ι) (x : (G i).val.obj X) :
    coproductSectionsMap c X (DirectSum.lof (R.obj.obj X) ι _ i x) =
      ((c.inj i).val.app X).hom x :=
  DirectSum.toModule_lof _ _ _

section

variable {ι : Type w} {G : ι → SheafOfModules.{m} R}

/-- The functor of sections over an object of the site, with values in abelian groups. -/
private noncomputable abbrev sectionsFunctorAt (W : C) :
    SheafOfModules.{m} R ⥤ AddCommGrpCat.{m} :=
  SheafOfModules.toSheaf.{m} R ⋙ (sheafSections J AddCommGrpCat.{m}).obj (op W)

/-- The sections over a quasi-compact object of a coproduct of sheaves of modules are the coproduct
of the sections of the summands, as abelian groups (Tag 0935 (2)). -/
private noncomputable def isColimitSectionsCofan (c : Cofan G) (hc : IsColimit c)
    (W : C) (hW : J.IsQuasiCompactObject W) :
    IsColimit (Cofan.mk ((sectionsFunctorAt (J := J) (R := R) W).obj c.pt)
      (fun i ↦ (sectionsFunctorAt (J := J) (R := R) W).map (c.inj i))) :=
  haveI := sheafOfModules_sections_preserves_coproducts J R W hW ι
  Cofan.isColimitMapCoconeEquiv (sectionsFunctorAt (J := J) (R := R) W) G c
    (isColimitOfPreserves (sectionsFunctorAt (J := J) (R := R) W) hc)

/-- For each `j` there is a map from the sections over a quasi-compact object of a coproduct of
sheaves of modules to those of the `j`-th summand whose composite with
`DCAG.Sites.coproductSectionsMap` is the `j`-th component. -/
private theorem exists_comp_coproductSectionsMap_eq_component [DecidableEq ι] (c : Cofan G)
    (hc : IsColimit c) (W : C) (hW : J.IsQuasiCompactObject W) (j : ι) :
    ∃ p : (c.pt.val.obj (op W) : Type m) →+ ((G j).val.obj (op W) : Type m),
      ∀ z, p (coproductSectionsMap c (op W) z) =
        DirectSum.component (R.obj.obj (op W)) ι _ j z := by
  have hcof := isColimitSectionsCofan c hc W hW
  let φ : ∀ i, (sectionsFunctorAt (J := J) (R := R) W).obj (G i) ⟶
      (sectionsFunctorAt (J := J) (R := R) W).obj (G j) := fun i ↦ AddCommGrpCat.ofHom
    ((DirectSum.component (R.obj.obj (op W)) ι (fun i ↦ ((G i).val.obj (op W) : Type m)) j).comp
      (DirectSum.lof (R.obj.obj (op W)) ι _ i)).toAddMonoidHom
  refine ⟨(Cofan.IsColimit.desc hcof φ).hom, fun z ↦ ?_⟩
  induction z using DirectSum.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact map_zero (Cofan.IsColimit.desc hcof φ).hom
  | of i x =>
    rw [← DirectSum.lof_eq_of (R.obj.obj (op W)), coproductSectionsMap_lof]
    exact ConcreteCategory.congr_hom (Cofan.IsColimit.fac hcof φ i) x
  | add z w hz hw =>
    rw [map_add, map_add, ← hz, ← hw]
    exact map_add (Cofan.IsColimit.desc hcof φ).hom _ _

/-- Each section over a quasi-compact object of a coproduct of sheaves of modules comes from the
direct sum of the sections of the summands. -/
private theorem surjective_coproductSectionsMap [DecidableEq ι] (c : Cofan G) (hc : IsColimit c)
    (W : C) (hW : J.IsQuasiCompactObject W) :
    Function.Surjective (coproductSectionsMap c (op W)) := by
  intro y
  let H : AddSubgroup (c.pt.val.obj (op W) : Type m) :=
    (coproductSectionsMap c (op W)).toAddMonoidHom.range
  let π : (sectionsFunctorAt (J := J) (R := R) W).obj c.pt ⟶
      AddCommGrpCat.of ((c.pt.val.obj (op W) : Type m) ⧸ H) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  have hπ : π = 0 := by
    refine Cofan.IsColimit.hom_ext (isColimitSectionsCofan c hc W hW) π 0 fun i ↦ ?_
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact (QuotientAddGroup.eq_zero_iff (((c.inj i).val.app (op W)).hom x)).2
      ⟨DirectSum.lof (R.obj.obj (op W)) ι _ i x, coproductSectionsMap_lof c (op W) i x⟩
  exact (QuotientAddGroup.eq_zero_iff y).1 (ConcreteCategory.congr_hom hπ y)

/-- The sections over a quasi-compact object of a coproduct of sheaves of modules are the direct sum
of the sections of the summands (Tag 0935 (2)). -/
theorem bijective_coproductSectionsMap [DecidableEq ι] (c : Cofan G) (hc : IsColimit c)
    (W : C) (hW : J.IsQuasiCompactObject W) :
    Function.Bijective (coproductSectionsMap c (op W)) := by
  refine ⟨fun x y hxy ↦ DFinsupp.ext fun j ↦ ?_, surjective_coproductSectionsMap c hc W hW⟩
  obtain ⟨p, hp⟩ := exists_comp_coproductSectionsMap_eq_component c hc W hW j
  exact (hp x).symm.trans ((congrArg p hxy).trans (hp y))

end

end DCAG.Sites

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The base change map of the sections of a coproduct of $𝒪_F$-modules, on the `i`-th summand,
is that of the `i`-th module. -/
private theorem sectionsBaseChange_tmul_inj {ι : Type w} {G : ι → Modules.{u, m} B S hS F hF}
    (c : Cofan G) {U V : SmallEtale B S hS F} (f : V ⟶ U) (i : ι)
    (b : chartRing B S hS F hF V) (x : (G i).val.obj (op U)) :
    letI := chartAlgebra (hF := hF) f
    sectionsBaseChange c.pt f (TensorProduct.tmul _ b (((c.inj i).val.app (op U)).hom x)) =
      ((c.inj i).val.app (op V)).hom
        (sectionsBaseChange (G i) f (TensorProduct.tmul _ b x)) := by
  let _ := chartAlgebra (hF := hF) f
  rw [sectionsBaseChange_tmul, sectionsBaseChange_tmul,
    map_smul ((c.inj i).val.app (op V)).hom b (chartRestrictLinear (G i) f x)]
  exact congrArg (fun z ↦ b • z) (PresheafOfModules.naturality_apply (c.inj i).val f.op x).symm

/-- The base change map of the sections of a coproduct of $𝒪_F$-modules is the direct sum of the
base change maps of the summands. -/
private theorem sectionsBaseChange_lTensor_coproductSectionsMap {ι : Type w} [DecidableEq ι]
    {G : ι → Modules.{u, m} B S hS F hF} (c : Cofan G) {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    letI := chartAlgebra (hF := hF) f
    ∀ z, sectionsBaseChange c.pt f (LinearMap.lTensor (chartRing B S hS F hF V)
        (DCAG.Sites.coproductSectionsMap c (op U)) z) =
      DCAG.Sites.coproductSectionsMap c (op V)
        (DirectSum.lmap (R := chartRing B S hS F hF V) (fun i ↦ sectionsBaseChange (G i) f)
          (TensorProduct.directSumRight (chartRing B S hS F hF U) (chartRing B S hS F hF V)
            (chartRing B S hS F hF V) (fun i ↦ ((G i).val.obj (op U) : Type m)) z)) := by
  let _ := chartAlgebra (hF := hF) f
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b y =>
    induction y using DirectSum.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | of i x =>
      rw [← DirectSum.lof_eq_of (chartRing B S hS F hF U), LinearMap.lTensor_tmul,
        DCAG.Sites.coproductSectionsMap_lof, TensorProduct.directSumRight_tmul_lof,
        DirectSum.lmap_lof, DCAG.Sites.coproductSectionsMap_lof]
      exact sectionsBaseChange_tmul_inj B S hS F hF c f i b x
    | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- For a morphism `f` of affine étale charts, the base change map of the sections of a coproduct of
$𝒪_F$-modules is bijective if those of the summands are. -/
theorem bijective_sectionsBaseChange_coproduct {ι : Type w}
    {G : ι → Modules.{u, m} B S hS F hF} (c : Cofan G) (hc : IsColimit c)
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (hG : ∀ i, Function.Bijective (sectionsBaseChange (G i) f)) :
    Function.Bijective (sectionsBaseChange c.pt f) := by
  classical
  let _ := chartAlgebra (hF := hF) f
  have hcU := DCAG.Sites.bijective_coproductSectionsMap c hc U
    (isQuasiCompactObject_of_isAffine B S hS F U hU)
  have hcV := DCAG.Sites.bijective_coproductSectionsMap c hc V
    (isQuasiCompactObject_of_isAffine B S hS F V hV)
  have hlT : Function.Bijective (LinearMap.lTensor (chartRing B S hS F hF V)
      (DCAG.Sites.coproductSectionsMap c (op U))) :=
    (LinearEquiv.lTensor (chartRing B S hS F hF V) (LinearEquiv.ofBijective _ hcU)).bijective
  refine (Function.Bijective.of_comp_iff _ hlT).1 ?_
  rw [show ⇑(sectionsBaseChange c.pt f) ∘ _ = _ from
    funext (sectionsBaseChange_lTensor_coproductSectionsMap B S hS F hF c f)]
  exact hcV.comp (Function.Bijective.comp ⟨(DirectSum.lmap_injective _).2 fun i ↦ (hG i).1,
    (DirectSum.lmap_surjective _).2 fun i ↦ (hG i).2⟩ (LinearEquiv.bijective _))

/-- A coproduct of $𝒪_F$-modules that are cartesian on affine charts is cartesian on affine charts.
-/
theorem isCartesianOnAffineCharts_coproduct {ι : Type w}
    {G : ι → Modules.{u, m} B S hS F hF} (c : Cofan G) (hc : IsColimit c)
    (hG : ∀ i, IsCartesianOnAffineCharts (G i)) :
    IsCartesianOnAffineCharts c.pt := by
  classical
  exact fun U V hU hV f ↦
    bijective_sectionsBaseChange_coproduct B S hS F hF c hc f hU hV fun i ↦ hG i U V hU hV f

/-- A coproduct of $𝒪_F$-modules that are cartesian on affine charts is quasi-coherent. -/
theorem isQuasicoherentOnSite_coproduct_of_isCartesian {ι : Type w}
    {G : ι → Modules.{u, u} B S hS F hF} (c : Cofan G) (hc : IsColimit c)
    (hG : ∀ i, IsCartesianOnAffineCharts (G i)) :
    c.pt.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts c.pt
    (isCartesianOnAffineCharts_coproduct B S hS F hF c hc hG)

/-- The quasi-coherent $𝒪_F$-modules are closed under coproducts (Tag 03M1). -/
theorem isClosedUnderColimitsOfShape_discrete_quasicoherent
    (ι : Type w) [HasColimitsOfShape (Discrete ι) (Modules.{u, u} B S hS F hF)] :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderColimitsOfShape (Discrete ι) := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  rintro _ ⟨D, hD⟩
  have h : (∐ fun i ↦ D.obj ⟨i⟩).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_coproduct_of_isCartesian B S hS F hF _
      (coproductIsCoproduct fun i ↦ D.obj ⟨i⟩) fun i ↦
        isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF _ (hD ⟨i⟩)
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    (HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := D))).symm h

end AlgebraicGeometry.Space

end
