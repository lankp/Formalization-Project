/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricModuleStalkGerm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Field.Shrink
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedChart

/-!
# Germs in the stalk of a module at a geometric point

## Main definitions

* `DCAG.liftedSectionPresheaf`: the presheaf of abelian groups of `F`, in the universe of
  `moduleStalkLarge`.
* `DCAG.moduleStalkLargeFinalIso`: the colimit over a small final family of neighbourhoods is that
  over all neighbourhoods.
* `DCAG.moduleStalkLargeGerm`: the germ `F(U) → F_p` of a neighbourhood of the point `p`.
* `AlgebraicGeometry.Space.geometricModuleStalkAddEquiv`: the stalk `geometricModuleStalk` is
  `moduleStalkLarge` as an abelian group.
* `AlgebraicGeometry.Space.geometricModuleStalkGerm`: the germ at a geometric point of a section
  over an étale neighbourhood.

## Main results

* `DCAG.moduleStalkLargeGerm_w`: the germs are compatible with restriction.
* `DCAG.moduleStalkLargeGerm_jointly_surjective`: every element of the stalk is a germ.
* `DCAG.moduleStalkLargeGerm_smul`: the germ of `r • s` is the germ of `r` times the germ of `s`.
* `DCAG.moduleStalkLargeGerm_eq_iff`: two sections have the same germ if and only if they agree on a
  smaller neighbourhood.
* `AlgebraicGeometry.Space.geometricModuleStalkAddEquiv_smul`: the isomorphism
  `geometricModuleStalkAddEquiv` is semilinear along `pointStalkRingEquiv`.
* `AlgebraicGeometry.Space.geometricModuleStalkGerm_smul`: the germ of `r • s` at a geometric point
  is the germ of `r` times the germ of `s`.
* `AlgebraicGeometry.Space.geometricModuleStalkGerm_map`: the germs at a geometric point are
  compatible with restriction.
* `AlgebraicGeometry.Space.geometricModuleStalkGerm_jointly_surjective`: every element of the stalk
  at a geometric point is a germ.
* `AlgebraicGeometry.Space.geometricModuleStalkGerm_eq_iff`: two sections have the same germ at a
  geometric point if and only if they agree on a smaller étale neighbourhood.
* `AlgebraicGeometry.Space.geometricModuleStalkGerm_eq_zero_iff`: a section has germ zero at a
  geometric point if and only if it is zero on a smaller étale neighbourhood.
* `AlgebraicGeometry.Space.nontrivial_geometricModuleStalk_iff`: the stalk at a geometric point is
  nonzero if and only if a section has a nonzero germ.

## References

* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m v w t

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  (F : SheafOfModules.{m} (commRingSheafToRingSheaf O))

/-! ### Germs in the stalk at a point of a site -/

/-- The colimit over a small final family of neighbourhoods is that over all neighbourhoods. -/
noncomputable abbrev moduleStalkLargeFinalIso :=
  Functor.Final.colimitIso (FinallySmall.fromFilteredFinalModel.{w} p.fiber.Elementsᵒᵖ)
    ((Functor.Elements.π p.fiber).op ⋙ liftedSectionPresheaf.{m} O F)

/-- The germ `F(U) → F_p` of a neighbourhood of the point `p`. -/
noncomputable def moduleStalkLargeGerm (U : C) (x : p.fiber.obj U) :
    F.val.obj (op U) →+ moduleStalkLarge.{m} p O F :=
  (moduleStalkLargeFinalIso.{m} p O F).inv.hom.comp
    ((p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F)).hom.comp
      (AddEquiv.ulift.symm : _ ≃+ ULift.{w} _).toAddMonoidHom)

/-- The germ of a section in terms of the colimit over all neighbourhoods. -/
theorem moduleStalkLargeGerm_apply (U : C) (x : p.fiber.obj U) (s : F.val.obj (op U)) :
    moduleStalkLargeGerm p O F U x s =
      (moduleStalkLargeFinalIso.{m} p O F).inv
        (p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F) (ULift.up s)) :=
  rfl

/-- The germs are compatible with restriction. -/
theorem moduleStalkLargeGerm_w {U V : C} (f : U ⟶ V) (x : p.fiber.obj U)
    (s : F.val.obj (op V)) :
    moduleStalkLargeGerm p O F U x (F.val.map f.op s) =
      moduleStalkLargeGerm p O F V (p.fiber.map f x) s :=
  congrArg (moduleStalkLargeFinalIso.{m} p O F).inv.hom
    (p.toPresheafFiber_w_apply f x (liftedSectionPresheaf.{m} O F) (ULift.up s))

/-- Every element of the stalk is a germ. -/
theorem moduleStalkLargeGerm_jointly_surjective (z : moduleStalkLarge.{m} p O F) :
    ∃ (U : C) (x : p.fiber.obj U) (s : F.val.obj (op U)),
      moduleStalkLargeGerm p O F U x s = z := by
  let : PreservesFilteredColimitsOfSize.{w, w} (forget AddCommGrpCat.{max w m}) :=
    preservesFilteredColimitsOfSize_shrink _
  obtain ⟨U, x, ⟨a⟩, ha⟩ := p.toPresheafFiber_jointly_surjective
    (P := liftedSectionPresheaf.{m} O F) ((moduleStalkLargeFinalIso.{m} p O F).hom z)
  refine ⟨U, x, a, ?_⟩
  change (moduleStalkLargeFinalIso.{m} p O F).inv
    (p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F) (ULift.up a)) = z
  rw [ha]
  exact ConcreteCategory.congr_hom (moduleStalkLargeFinalIso.{m} p O F).hom_inv_id z

/-- `moduleStalkLargeGerm_smul` for the neighbourhoods of the small category that computes the
stalk. -/
private theorem moduleStalkLargeGerm_smul_stalkIndexFunctor
    (j : FinallySmall.FilteredFinalModel.{w} (p.fiber.Elementsᵒᵖ))
    (a : (commRingSheafToRingSheaf O).obj.obj (op ((stalkIndexFunctor p).obj j).unop.1))
    (b : F.val.obj (op ((stalkIndexFunctor p).obj j).unop.1)) :
    moduleStalkLargeGerm p O F ((stalkIndexFunctor p).obj j).unop.1
        ((stalkIndexFunctor p).obj j).unop.2 (a • b) =
      p.toPresheafFiber ((stalkIndexFunctor p).obj j).unop.1
          ((stalkIndexFunctor p).obj j).unop.2 O.obj a •
        moduleStalkLargeGerm p O F ((stalkIndexFunctor p).obj j).unop.1
          ((stalkIndexFunctor p).obj j).unop.2 b := by
  let R := stalkIndexFunctor p ⋙ (Functor.Elements.π p.fiber).op ⋙ (commRingSheafToRingSheaf O).obj
  let M := stalkIndexFunctor p ⋙ (Functor.Elements.π p.fiber).op ⋙ liftedSectionPresheaf.{m} O F
  let (i : _) : Module (R.obj i) (M.obj i) := liftedSectionModule O F _
  let : Module (colimit R : RingCat.{w}) (colimit M : AddCommGrpCat.{max w m}) :=
    IsColimit.module R M (fun _ r x ↦ liftedSectionPresheaf_map_smul O F _ r x)
      (colimit.isColimit R) (colimit.isColimit M)
  have heM (b : F.val.obj (op ((stalkIndexFunctor p).obj j).unop.1)) :
      moduleStalkLargeGerm p O F ((stalkIndexFunctor p).obj j).unop.1
        ((stalkIndexFunctor p).obj j).unop.2 b = colimit.ι M j (ULift.up b) :=
    ConcreteCategory.congr_hom (Functor.Final.ι_colimitIso_inv (stalkIndexFunctor p)
      ((Functor.Elements.π p.fiber).op ⋙ liftedSectionPresheaf.{m} O F) j) (ULift.up b)
  rw [heM, heM]
  change colimit.ι M j (ULift.up (a • b)) = (stalkRingColimitIso p O).inv (p.toPresheafFiber _ _
    O.obj a) • colimit.ι M j (ULift.up b)
  rw [stalkRingColimitIso_inv_toPresheafFiber]
  exact IsColimit.ι_smul R M (fun _ r x ↦ liftedSectionPresheaf_map_smul O F _ r x)
    (colimit.isColimit R) (colimit.isColimit M) j a (ULift.up b)

/-- The germ of `r • s` is the germ of `r` times the germ of `s`. -/
theorem moduleStalkLargeGerm_smul (U : C) (x : p.fiber.obj U)
    (r : (commRingSheafToRingSheaf O).obj.obj (op U)) (s : F.val.obj (op U)) :
    moduleStalkLargeGerm p O F U x (r • s) =
      p.toPresheafFiber U x O.obj r • moduleStalkLargeGerm p O F U x s := by
  obtain ⟨A⟩ := (inferInstance :
    Nonempty (StructuredArrow (op (p.fiber.elementsMk U x)) (stalkIndexFunctor p)))
  let y := ((stalkIndexFunctor p).obj A.right).unop
  let h : y.1 ⟶ U := A.hom.unop.1
  have hy : p.fiber.map h y.2 = x := A.hom.unop.2
  have hw (b : F.val.obj (op U)) :
      moduleStalkLargeGerm p O F y.1 y.2 (F.val.map h.op b) = moduleStalkLargeGerm p O F U x b :=
    (moduleStalkLargeGerm_w p O F h y.2 b).trans
      (congrArg (fun z ↦ moduleStalkLargeGerm p O F U z b) hy)
  have hr : p.toPresheafFiber y.1 y.2 O.obj ((commRingSheafToRingSheaf O).obj.map h.op r) =
      p.toPresheafFiber U x O.obj r :=
    (p.toPresheafFiber_w_apply h y.2 O.obj r).trans
      (congrArg (fun z ↦ p.toPresheafFiber U z O.obj r) hy)
  calc moduleStalkLargeGerm p O F U x (r • s)
      = moduleStalkLargeGerm p O F y.1 y.2 (F.val.map h.op (r • s)) := (hw (r • s)).symm
    _ = moduleStalkLargeGerm p O F y.1 y.2
          ((commRingSheafToRingSheaf O).obj.map h.op r • F.val.map h.op s) :=
        congrArg (moduleStalkLargeGerm p O F y.1 y.2) (F.val.map_smul h.op r s)
    _ = p.toPresheafFiber y.1 y.2 O.obj ((commRingSheafToRingSheaf O).obj.map h.op r) •
          moduleStalkLargeGerm p O F y.1 y.2 (F.val.map h.op s) :=
        moduleStalkLargeGerm_smul_stalkIndexFunctor p O F A.right _ _
    _ = p.toPresheafFiber U x O.obj r • moduleStalkLargeGerm p O F U x s := by rw [hr, hw]

/-- Two sections have the same germ if and only if they agree on a smaller neighbourhood. -/
theorem moduleStalkLargeGerm_eq_iff (U : C) (x : p.fiber.obj U) (s t : F.val.obj (op U)) :
    moduleStalkLargeGerm p O F U x s = moduleStalkLargeGerm p O F U x t ↔
      ∃ (V : C) (f : V ⟶ U) (y : p.fiber.obj V), p.fiber.map f y = x ∧
        F.val.map f.op s = F.val.map f.op t := by
  let : PreservesFilteredColimitsOfSize.{w, w} (forget AddCommGrpCat.{max w m}) :=
    preservesFilteredColimitsOfSize_shrink _
  refine Iff.trans
    (ConcreteCategory.bijective_of_isIso (moduleStalkLargeFinalIso.{m} p O F).inv).1.eq_iff
    ((p.toPresheafFiber_eq_iff' (P := liftedSectionPresheaf.{m} O F) U x
      (ULift.up s) (ULift.up t)).trans ?_)
  exact ⟨fun ⟨V, f, y, hy, heq⟩ ↦ ⟨V, f, y, hy, congrArg ULift.down heq⟩,
    fun ⟨V, f, y, hy, heq⟩ ↦ ⟨V, f, y, hy, congrArg ULift.up heq⟩⟩

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Germs

variable (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
  (F : Modules.{u, m} B S hS X.1 X.2)

/-! ### Germs in the stalk at a geometric point of an algebraic space -/

/-- The stalk `geometricModuleStalk` is `moduleStalkLarge` as an abelian group. -/
noncomputable def geometricModuleStalkAddEquiv :
    DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O F ≃+ geometricModuleStalk B S hS X x F :=
  ModuleCat.extendScalarsRingEquivAddEquiv (pointStalkRingEquiv B S hS X x) _

/-- The isomorphism `geometricModuleStalkAddEquiv` is semilinear along `pointStalkRingEquiv`. -/
theorem geometricModuleStalkAddEquiv_smul
    (r : ((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
      (smallEtaleRingedTopos B S hS X).O.obj)
    (z : DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O F) :
    geometricModuleStalkAddEquiv B S hS X x F (r • z) =
      pointStalkRingEquiv B S hS X x r • geometricModuleStalkAddEquiv B S hS X x F z :=
  ModuleCat.extendScalarsRingEquivAddEquiv_smul _ _ r z

/-- The germ at a geometric point of a section over an étale neighbourhood. -/
noncomputable def geometricModuleStalkGerm (N : SmallEtaleNeighborhood x) :
    F.val.obj (Opposite.op N.chart) →+ geometricModuleStalk B S hS X x F :=
  (geometricModuleStalkAddEquiv B S hS X x F).toAddMonoidHom.comp
    (DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O F N.chart ⟨N.point, N.point_comp⟩)

/-- The germ at a geometric point in terms of `moduleStalkLargeGerm`. -/
theorem geometricModuleStalkGerm_apply (N : SmallEtaleNeighborhood x)
    (s : F.val.obj (Opposite.op N.chart)) :
    geometricModuleStalkGerm B S hS X x F N s =
      geometricModuleStalkAddEquiv B S hS X x F
        (DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X.1 x X.2)
          (smallEtaleRingedTopos B S hS X).O F N.chart ⟨N.point, N.point_comp⟩ s) :=
  rfl

/-- The germ of `r • s` at a geometric point is the germ of `r` times the germ of `s`. -/
theorem geometricModuleStalkGerm_smul (N : SmallEtaleNeighborhood x)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj
      (Opposite.op N.chart))
    (s : F.val.obj (Opposite.op N.chart)) :
    geometricModuleStalkGerm B S hS X x F N (r • s) =
      etaleLocalRingGerm B S hS X.1 x (Opposite.op N) r •
        geometricModuleStalkGerm B S hS X x F N s := by
  refine ((congrArg (geometricModuleStalkAddEquiv B S hS X x F)
      (DCAG.moduleStalkLargeGerm_smul (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O F N.chart ⟨N.point, N.point_comp⟩ r s)).trans
    (geometricModuleStalkAddEquiv_smul B S hS X x F _ _)).trans ?_
  exact congrArg (fun c ↦ c • geometricModuleStalkGerm B S hS X x F N s)
    (pointStalkRingEquiv_germ_neighborhood B S hS X x N r)

/-- The germs at a geometric point are compatible with restriction. -/
theorem geometricModuleStalkGerm_map {N M : SmallEtaleNeighborhood x} (f : M ⟶ N)
    (s : F.val.obj (Opposite.op N.chart)) :
    geometricModuleStalkGerm B S hS X x F M (F.val.map f.hom.op s) =
      geometricModuleStalkGerm B S hS X x F N s :=
  congrArg (geometricModuleStalkAddEquiv B S hS X x F)
    ((DCAG.moduleStalkLargeGerm_w (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O F f.hom ⟨M.point, M.point_comp⟩ s).trans
      (congrArg (fun z ↦ DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O F N.chart z s) (Subtype.ext f.point_comp)))

/-- Every element of the stalk at a geometric point is a germ. -/
theorem geometricModuleStalkGerm_jointly_surjective (z : geometricModuleStalk B S hS X x F) :
    ∃ (N : SmallEtaleNeighborhood x) (s : F.val.obj (Opposite.op N.chart)),
      geometricModuleStalkGerm B S hS X x F N s = z := by
  obtain ⟨V, y, s, hs⟩ := DCAG.moduleStalkLargeGerm_jointly_surjective
    (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O F
    ((geometricModuleStalkAddEquiv B S hS X x F).symm z)
  exact ⟨⟨V, y.1, y.2⟩, s, (congrArg (geometricModuleStalkAddEquiv B S hS X x F) hs).trans
    ((geometricModuleStalkAddEquiv B S hS X x F).apply_symm_apply z)⟩

/-- Two sections have the same germ at a geometric point if and only if they agree on a smaller
étale neighbourhood. -/
theorem geometricModuleStalkGerm_eq_iff (N : SmallEtaleNeighborhood x)
    (s t : F.val.obj (Opposite.op N.chart)) :
    geometricModuleStalkGerm B S hS X x F N s = geometricModuleStalkGerm B S hS X x F N t ↔
      ∃ (M : SmallEtaleNeighborhood x) (f : M ⟶ N),
        F.val.map f.hom.op s = F.val.map f.hom.op t := by
  refine Iff.trans (geometricModuleStalkAddEquiv B S hS X x F).injective.eq_iff
    ((DCAG.moduleStalkLargeGerm_eq_iff (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O F N.chart ⟨N.point, N.point_comp⟩ s t).trans ?_)
  constructor
  · rintro ⟨V, f, y, hy, heq⟩
    exact ⟨⟨V, y.1, y.2⟩, ⟨f, congrArg Subtype.val hy⟩, heq⟩
  · rintro ⟨M, f, heq⟩
    exact ⟨M.chart, f.hom, ⟨M.point, M.point_comp⟩, Subtype.ext f.point_comp, heq⟩

/-- A section has germ zero at a geometric point if and only if it is zero on a smaller étale
neighbourhood. -/
theorem geometricModuleStalkGerm_eq_zero_iff (N : SmallEtaleNeighborhood x)
    (s : F.val.obj (Opposite.op N.chart)) :
    geometricModuleStalkGerm B S hS X x F N s = 0 ↔
      ∃ (M : SmallEtaleNeighborhood x) (f : M ⟶ N), F.val.map f.hom.op s = 0 := by
  have hzero : ∀ (M : SmallEtaleNeighborhood x) (f : M ⟶ N),
      F.val.map f.hom.op (0 : F.val.obj (Opposite.op N.chart)) = 0 :=
    fun M f ↦ map_zero (ConcreteCategory.hom (F.val.map f.hom.op))
  simpa [hzero] using geometricModuleStalkGerm_eq_iff B S hS X x F N s 0

/-- The stalk at a geometric point is nonzero if and only if a section has a nonzero germ. -/
theorem nontrivial_geometricModuleStalk_iff :
    Nontrivial (geometricModuleStalk B S hS X x F) ↔
      ∃ (N : SmallEtaleNeighborhood x) (s : F.val.obj (Opposite.op N.chart)),
        geometricModuleStalkGerm B S hS X x F N s ≠ 0 := by
  refine ⟨fun _ ↦ ?_, fun ⟨N, s, hs⟩ ↦ ⟨_, 0, hs⟩⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : geometricModuleStalk B S hS X x F)
  obtain ⟨N, s, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x F z
  exact ⟨N, s, hz⟩

end Germs

end AlgebraicGeometry.Space

end
