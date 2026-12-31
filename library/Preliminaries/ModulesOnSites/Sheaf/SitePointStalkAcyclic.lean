/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SitePointStalkAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.ModulesOnSites.Sites.Point.ModuleStalkSheafExact

/-!
# Exactness and acyclicity on stalks

## References

* [Stacks Project, Tag 05V3](https://stacks.math.columbia.edu/tag/05V3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  {P : ObjectProperty (GrothendieckTopology.Point.{w} J)} (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The stalk functor preserves finite limits. -/
noncomputable instance preservesFiniteLimits_sheafModuleFiber (Φ : J.Point.{w}) :
    PreservesFiniteLimits (sheafModuleFiber Φ R) :=
  ((exactFunctor_iff _).mp (exactFunctor_sheafModuleFiber Φ R)).1

/-- The stalk functor preserves finite colimits. -/
noncomputable instance preservesFiniteColimits_sheafModuleFiber (Φ : J.Point.{w}) :
    PreservesFiniteColimits (sheafModuleFiber Φ R) :=
  ((exactFunctor_iff _).mp (exactFunctor_sheafModuleFiber Φ R)).2

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A sheaf of modules with zero stalks at a conservative family of points is zero. -/
theorem isZero_of_forall_isZero_sheafModuleFiber (hP : P.IsConservativeFamilyOfPoints)
    {M : SheafOfModules.{w} R}
    (h : ∀ Φ : P.FullSubcategory, IsZero ((sheafModuleFiber Φ.obj R).obj M)) :
    IsZero M := by
  have hiso : IsIso (0 : M ⟶ M) := by
    refine isIso_of_isIso_sheafModuleFiber R hP 0 (fun Φ ↦ ?_)
    rw [(sheafModuleFiber Φ.obj R).map_zero, (h Φ).eq_of_src 0 (𝟙 _)]
    infer_instance
  rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : M ⟶ M), comp_zero]

/-- A complex is exact if and only if it is on stalks at a conservative family of points. -/
theorem exact_iff_forall_exact_map_sheafModuleFiber (hP : P.IsConservativeFamilyOfPoints)
    (S : ShortComplex (SheafOfModules.{w} R)) :
    S.Exact ↔ ∀ Φ : P.FullSubcategory, (S.map (sheafModuleFiber Φ.obj R)).Exact := by
  refine ⟨fun hS _ ↦ hS.map _, fun h ↦ ?_⟩
  rw [S.exact_iff_isZero_homology]
  refine isZero_of_forall_isZero_sheafModuleFiber R hP fun Φ ↦ ?_
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (h Φ)).of_iso
    (S.mapHomologyIso (sheafModuleFiber Φ.obj R)).symm

section CommRing

variable (O : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- Restriction of scalars along the isomorphism of the two stalk rings preserves finite limits. -/
private instance preservesFiniteLimits_restrictScalars_commRingSheafFiberIso (Φ : J.Point.{w}) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{w} (commRingSheafFiberIso Φ O).inv.hom) :=
  preservesFiniteLimits_restrictScalars _

/-- Restriction of scalars along the isomorphism of the two stalk rings preserves finite colimits.
-/
private instance preservesFiniteColimits_restrictScalars_commRingSheafFiberIso
    (Φ : J.Point.{w}) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{w} (commRingSheafFiberIso Φ O).inv.hom) :=
  preservesFiniteColimits_restrictScalars _

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The stalk of an acyclic complex is acyclic. -/
theorem acyclic_map_sheafModuleFiberOfCommRing (Φ : J.Point.{w})
    {K : CochainComplex (SheafOfModules.{w} (commRingSheafToRingSheaf O)) ℤ} (hK : K.Acyclic) :
    (((sheafModuleFiberOfCommRing Φ O).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff]
  have h := (HomologicalComplex.exactAt_iff K i).mp (hK i)
  exact (h.map (sheafModuleFiber Φ (commRingSheafToRingSheaf O))).map
    (ModuleCat.restrictScalars.{w} (commRingSheafFiberIso Φ O).inv.hom)

/-- A complex is exact if and only if it is on stalks at a conservative family of points, for
commutative rings. -/
theorem exact_iff_forall_exact_map_sheafModuleFiberOfCommRing
    (hP : P.IsConservativeFamilyOfPoints)
    (S : ShortComplex (SheafOfModules.{w} (commRingSheafToRingSheaf O))) :
    S.Exact ↔ ∀ Φ : P.FullSubcategory,
      (S.map (sheafModuleFiberOfCommRing Φ.obj O)).Exact := by
  rw [exact_iff_forall_exact_map_sheafModuleFiber (commRingSheafToRingSheaf O) hP S]
  refine forall_congr' fun Φ ↦ ?_
  exact ((S.map (sheafModuleFiber Φ.obj (commRingSheafToRingSheaf O))).exact_map_iff_of_faithful
    (ModuleCat.restrictScalars.{w} (commRingSheafFiberIso Φ.obj O).inv.hom)).symm

/-- A complex is acyclic if and only if it is on stalks at a conservative family of points. -/
theorem acyclic_iff_forall_acyclic_sheafModuleFiberOfCommRing
    (hP : P.IsConservativeFamilyOfPoints)
    (K : CochainComplex (SheafOfModules.{w} (commRingSheafToRingSheaf O)) ℤ) :
    K.Acyclic ↔ ∀ Φ : P.FullSubcategory,
      (((sheafModuleFiberOfCommRing Φ.obj O).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).Acyclic := by
  refine ⟨fun h Φ ↦ acyclic_map_sheafModuleFiberOfCommRing O Φ.obj h, fun h i ↦ ?_⟩
  rw [HomologicalComplex.exactAt_iff]
  exact (exact_iff_forall_exact_map_sheafModuleFiberOfCommRing O hP _).mpr
    fun Φ ↦ (HomologicalComplex.exactAt_iff _ i).mp (h Φ i)

end CommRing

end DCAG
