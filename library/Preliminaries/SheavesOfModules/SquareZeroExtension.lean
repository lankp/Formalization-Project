/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/SquareZeroExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.MoreOnAlgebra.Smooth.SqZeroAlgebra
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The square-zero extension of a sheaf of commutative rings by a sheaf of modules

## Main definitions

* `AlgebraicGeometry.SheafOfModules.sectionRestrict`: restriction of sections of a sheaf of modules,
  as an additive map between the plain section groups.
* `AlgebraicGeometry.SheafOfModules.sqZeroPresheaf`: the presheaf of commutative rings whose
  sections over an open `V` are the trivial square-zero extension of `O(V)` by `N(V)`.

## Main results

* `AlgebraicGeometry.SheafOfModules.moduleSections`: the sections of a sheaf of modules over `O`
  form a module over the commutative ring of sections of `O`.
* `AlgebraicGeometry.SheafOfModules.modulePresheafSections`:
  `AlgebraicGeometry.SheafOfModules.moduleSections` for the sections of the presheaf of a sheaf
  of modules, the one used by its underlying presheaf of abelian groups.
* `AlgebraicGeometry.SheafOfModules.sectionRestrict_smul`: restriction of sections is semilinear
  over the restriction map of `O`.
* `AlgebraicGeometry.SheafOfModules.sqZeroPresheaf_map_fst`: the first component of a restriction in
  the square-zero extension.
* `AlgebraicGeometry.SheafOfModules.sqZeroPresheaf_map_snd_presheaf`: the second component of a
  restriction in the square-zero extension.
* `AlgebraicGeometry.SheafOfModules.sqZeroPresheaf_isSheaf`: the square-zero extension of a sheaf of
  commutative rings by a sheaf of modules is a sheaf.

## References

* [Stacks Project, Tag 08RR](https://stacks.math.columbia.edu/tag/08RR)
-/

@[expose] public section

open CategoryTheory PresheafOfModules TopologicalSpace
attribute [local instance] DCAG.Smooth.isCentralScalarMulOpposite
open CategoryTheory.Functor
open DCAG.Smooth

universe u

namespace AlgebraicGeometry.SheafOfModules

attribute [local instance] DCAG.Smooth.moduleMulOpposite

variable {Z : TopCat.{u}} {O : TopCat.Sheaf CommRingCat.{u} Z}
    {N : _root_.SheafOfModules.{u} (underlyingRingSheaf O)}

/-- The sections of a sheaf of modules over `O` form a module over the commutative ring of
sections of `O`. Mathlib's instance is stated for a presheaf of modules over `R ⋙ forget₂ _ _`,
which `(underlyingRingSheaf O).obj` only matches up to unfolding, so instance search misses
it. -/
scoped instance moduleSections (V : (Opens Z)ᵒᵖ) : Module ↥(O.obj.obj V) ↥(N.val.obj V) :=
  (N.val.obj V).isModule

/-- The module structure on the sections of the underlying presheaf of abelian groups. -/
scoped instance modulePresheafSections (V : (Opens Z)ᵒᵖ) :
    Module ↥(O.obj.obj V) ↥(N.val.presheaf.obj V) :=
  (N.val.obj V).isModule

variable (N) in
/-- Restriction of sections of a sheaf of modules, as an additive map between the plain section
groups. -/
noncomputable def sectionRestrict {V V' : (Opens Z)ᵒᵖ} (h : V ⟶ V') :
    ↥(N.val.obj V) →+ ↥(N.val.obj V') :=
  (N.val.presheaf.map h).hom

/-- Restriction along the identity is the identity. -/
theorem sectionRestrict_id_apply (V : (Opens Z)ᵒᵖ) (m : ↥(N.val.obj V)) :
    sectionRestrict N (𝟙 V) m = m :=
  ConcreteCategory.congr_hom (N.val.presheaf.map_id V) m

/-- Restriction along a composite is the composite of the restrictions. -/
theorem sectionRestrict_comp_apply {V V' V'' : (Opens Z)ᵒᵖ} (h : V ⟶ V') (h' : V' ⟶ V'')
    (m : ↥(N.val.obj V)) :
    sectionRestrict N (h ≫ h') m = sectionRestrict N h' (sectionRestrict N h m) :=
  ConcreteCategory.congr_hom (N.val.presheaf.map_comp h h') m

/-- Restriction of sections is semilinear over the restriction map of `O`. -/
theorem sectionRestrict_smul {V V' : (Opens Z)ᵒᵖ} (h : V ⟶ V')
    (r : ↥(O.obj.obj V)) (m : ↥(N.val.obj V)) :
    sectionRestrict N h (r • m) = (O.obj.map h).hom r • sectionRestrict N h m :=
  N.val.map_smul h r m

variable (O N)

/-- The presheaf of commutative rings whose sections over an open `V` are the trivial square-zero
extension of `O(V)` by `N(V)`. -/
noncomputable def sqZeroPresheaf : (Opens Z)ᵒᵖ ⥤ CommRingCat.{u} where
  obj V := CommRingCat.of (TrivSqZeroExt ↥(O.obj.obj V) ↥(N.val.obj V))
  map h := CommRingCat.ofHom (sqZeroMap (O.obj.map h).hom
    (sectionRestrict N h) (sectionRestrict_smul h))
  map_id V := CommRingCat.hom_ext (RingHom.ext fun x ↦ by
    refine TrivSqZeroExt.ext ?_ ?_
    · refine (sqZeroMap_fst _ _ (sectionRestrict_smul (N := N) (𝟙 V)) x).trans ?_
      simp
    · exact (sqZeroMap_snd _ _ (sectionRestrict_smul (N := N) (𝟙 V)) x).trans
        (sectionRestrict_id_apply V (TrivSqZeroExt.snd x)))
  map_comp h h' := CommRingCat.hom_ext (RingHom.ext fun x ↦ by
    refine TrivSqZeroExt.ext ?_ ?_
    · refine (sqZeroMap_fst _ _ (sectionRestrict_smul (N := N) (h ≫ h')) x).trans ?_
      refine Eq.trans ?_ (sqZeroMap_fst _ _ (sectionRestrict_smul (N := N) h') _).symm
      refine Eq.trans ?_ (congrArg (O.obj.map h').hom
        (sqZeroMap_fst _ _ (sectionRestrict_smul (N := N) h) x).symm)
      simp
    · refine (sqZeroMap_snd _ _ (sectionRestrict_smul (N := N) (h ≫ h')) x).trans ?_
      refine Eq.trans ?_ (sqZeroMap_snd _ _ (sectionRestrict_smul (N := N) h') _).symm
      refine Eq.trans ?_ (congrArg (sectionRestrict N h')
        (sqZeroMap_snd _ _ (sectionRestrict_smul (N := N) h) x).symm)
      exact sectionRestrict_comp_apply h h' (TrivSqZeroExt.snd x))

/-- The first component of a restriction in the square-zero extension. -/
@[simp]
theorem sqZeroPresheaf_map_fst {V V' : (Opens Z)ᵒᵖ} (h : V ⟶ V')
    (x : (sqZeroPresheaf O N).obj V) :
    (((sqZeroPresheaf O N).map h).hom x).fst = (O.obj.map h).hom x.fst :=
  sqZeroMap_fst _ _ (sectionRestrict_smul h) x

/-- The second component of a restriction in the square-zero extension. -/
theorem sqZeroPresheaf_map_snd_presheaf {V V' : (Opens Z)ᵒᵖ} (h : V ⟶ V')
    (x : (sqZeroPresheaf O N).obj V) :
    (((sqZeroPresheaf O N).map h).hom x).snd = (N.val.presheaf.map h).hom x.snd :=
  sqZeroMap_snd _ _ (sectionRestrict_smul h) x

/-- The square-zero extension of a sheaf of commutative rings by a sheaf of modules is a sheaf. -/
theorem sqZeroPresheaf_isSheaf : TopCat.Presheaf.IsSheaf (sqZeroPresheaf O N) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hfst : TopCat.Presheaf.IsCompatible O.obj U (fun i ↦ (sf i).fst) := fun i j ↦ by
    have h := congrArg TrivSqZeroExt.fst (hsf i j)
    rwa [sqZeroPresheaf_map_fst, sqZeroPresheaf_map_fst] at h
  have hsnd : TopCat.Presheaf.IsCompatible N.val.presheaf U (fun i ↦ (sf i).snd) := fun i j ↦ by
    have h := congrArg TrivSqZeroExt.snd (hsf i j)
    rwa [sqZeroPresheaf_map_snd_presheaf, sqZeroPresheaf_map_snd_presheaf] at h
  have hO : TopCat.Presheaf.IsSheaf O.obj := O.property
  have hN : TopCat.Presheaf.IsSheaf N.val.presheaf := N.isSheaf
  obtain ⟨r, hr, hruniq⟩ := hO.isSheafUniqueGluing U _ hfst
  obtain ⟨m, hm, hmuniq⟩ := hN.isSheafUniqueGluing U _ hsnd
  refine ⟨TrivSqZeroExt.inl r + TrivSqZeroExt.inr m, fun i ↦ TrivSqZeroExt.ext ?_ ?_,
    fun s hs ↦ TrivSqZeroExt.ext ?_ ?_⟩
  · rw [sqZeroPresheaf_map_fst]
    exact (congrArg _ (fst_inl_add_inr r m)).trans (hr i)
  · rw [sqZeroPresheaf_map_snd_presheaf]
    exact (congrArg _ (snd_inl_add_inr r m)).trans (hm i)
  · refine (hruniq _ fun i ↦ ?_).trans (fst_inl_add_inr r m).symm
    rw [← sqZeroPresheaf_map_fst]
    exact congrArg TrivSqZeroExt.fst (hs i)
  · refine (hmuniq _ fun i ↦ ?_).trans (snd_inl_add_inr r m).symm
    rw [← sqZeroPresheaf_map_snd_presheaf]
    exact congrArg TrivSqZeroExt.snd (hs i)

end AlgebraicGeometry.SheafOfModules

end
