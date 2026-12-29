/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EmbeddedPoints/SupportStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Support

/-!
# Supports of sheaves of modules, read off their stalks

The support of a sheaf of modules on a scheme is the set of points where the stalk is nontrivial.
This file collects the consequences of that description which are needed to compare the supports
of a sheaf, of a subsheaf of it, and of the corresponding quotient.

The stalk functor is exact on the right — it preserves colimits — so it sends the cokernel of a
morphism to the cokernel of the induced map on stalks. Hence a point outside the support of a
subsheaf is one where the quotient map is an isomorphism on stalks, and a point outside the
support of the ambient sheaf is one where the quotient has vanishing stalk. The support of a
quotient therefore lies inside the support of the sheaf and contains every point of it that is
outside the support of the subsheaf.

## Main results

* `DCAG.AlgebraicGeometry.EmbeddedPoints.supp_eq_setOf_nontrivial_stalk`: the support is the
  set of points with nontrivial stalk.
* `DCAG.AlgebraicGeometry.EmbeddedPoints.supp_cokernel_subset_supp`: the support of a quotient
  lies in the support of the sheaf.
* `DCAG.AlgebraicGeometry.EmbeddedPoints.mem_supp_cokernel_of_mem_supp_of_notMem_supp`: a point
  of the support of the sheaf which is outside the support of the subsheaf lies in the support of
  the quotient.
* `DCAG.AlgebraicGeometry.EmbeddedPoints.isZero_stalkFunctor_obj_sSup`: a supremum of
  subobjects all of whose stalks vanish at a point has vanishing stalk there.

## Implementation notes

Two notions of support coexist: `SheafOfModules.supp`, for a sheaf of modules over a sheaf of
rings on a topological space, and `AlgebraicGeometry.RingedSpace.ModuleSheaf.supp`. They agree,
by `SheafOfModules.supp_eq_moduleSheaf_supp`, and the statements below are phrased with the
latter because that is the spelling in which the support of a module on a scheme appears.

## References

* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
* [Stacks Project, Tag 02OL](https://stacks.math.columbia.edu/tag/02OL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.EmbeddedPoints

variable {X : Scheme.{u}}

/-- The support of a sheaf of modules on a scheme is the set of points at which its stalk is
nontrivial. -/
lemma supp_eq_setOf_nontrivial_stalk (F : X.Modules) :
    (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf X.toRingedSpace).supp =
      {x | Nontrivial (((Scheme.Modules.toPresheaf X).obj F).stalk x)} := by
  let F' : SheafOfModules
      ((sheafCompose (Opens.grothendieckTopology X.toRingedSpace.carrier)
        (forget₂ CommRingCat RingCat)).obj X.toRingedSpace.sheaf) := F
  change (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules F').supp = _
  rw [SheafOfModules.supp_eq_moduleSheaf_supp (F := F')]
  ext x
  exact SheafOfModules.mem_supp_iff_nontrivial_stalk F' x

/-- A module is not nontrivial exactly when it is a zero object. -/
private lemma not_nontrivial_iff_isZero {R : Type u} [Ring R] {A : ModuleCat.{u} R} :
    ¬ Nontrivial A ↔ IsZero A := by
  rw [ModuleCat.isZero_iff_subsingleton, not_nontrivial_iff_subsingleton]

/-- Outside its support, a sheaf of modules has vanishing stalk. -/
lemma isZero_stalkFunctor_obj_of_notMem_supp (M : X.Modules) {x : X}
    (hx : x ∉ (⟨M.val, M.isSheaf⟩ : RingedSpace.ModuleSheaf X.toRingedSpace).supp) :
    IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).obj M) := by
  rw [supp_eq_setOf_nontrivial_stalk] at hx
  exact not_nontrivial_iff_isZero.mp hx

/-- A colimit-preserving additive functor sends the projection to the cokernel of a morphism with
vanishing source to an isomorphism. -/
lemma isIso_map_cokernelπ_of_isZero
    {C : Type (u + 1)} [Category.{u, u + 1} C] [Preadditive C] [HasZeroObject C]
    {D : Type (u + 1)} [Category.{u, u + 1} D] [Preadditive D] [HasZeroObject D]
    (T : C ⥤ D) [T.PreservesZeroMorphisms] [PreservesColimits T]
    {A B : C} (f : A ⟶ B) [HasCokernel f] (hA : IsZero (T.obj A)) :
    IsIso (T.map (cokernel.π f)) := by
  have hf : T.map f = 0 := hA.eq_of_src _ _
  have hπ : IsIso (cokernel.π (T.map f)) := cokernel.π_of_zero hf
  have hc : T.map (cokernel.π f) ≫ (PreservesCokernel.iso T f).hom =
      cokernel.π (T.map f) := PreservesCokernel.π_iso_hom (G := T) (f := f)
  have hcomp : IsIso (T.map (cokernel.π f) ≫ (PreservesCokernel.iso T f).hom) := by
    rw [hc]; exact hπ
  exact IsIso.of_isIso_comp_right _ (PreservesCokernel.iso T f).hom

/-- A colimit-preserving additive functor sends the cokernel of a morphism with vanishing target
to a zero object. -/
lemma isZero_map_cokernel_of_isZero
    {C : Type (u + 1)} [Category.{u, u + 1} C] [Preadditive C]
    {D : Type (u + 1)} [Category.{u, u + 1} D] [Preadditive D]
    (T : C ⥤ D) [T.PreservesZeroMorphisms] [PreservesColimits T]
    {A B : C} (f : A ⟶ B) [HasCokernel f] (hB : IsZero (T.obj B)) :
    IsZero (T.obj (cokernel f)) := by
  have hf : T.map f = 0 := hB.eq_of_tgt _ _
  have hPC : PreservesColimit (parallelPair f 0) T := inferInstance
  have hπ : IsIso (cokernel.π (T.map f)) := cokernel.π_of_zero hf
  have htarget : IsZero (cokernel (T.map f)) :=
    IsZero.of_iso hB (asIso (cokernel.π (T.map f))).symm
  exact IsZero.of_iso htarget (PreservesCokernel.iso T f)

/-- A colimit of modules all of which are zero objects is a zero object. -/
lemma isZero_colimit {R : Type*} [Ring R] {J : Type*} [Category J]
    (D : J ⥤ ModuleCat R) [HasColimit D] (hD : ∀ j, IsZero (D.obj j)) :
    IsZero (colimit D) :=
  (colimit.isColimit D).isZero_pt (D.isZero hD)

/-- If every member of a set of subobjects has vanishing stalk at `x`, so does their
supremum: the supremum is the image of the coproduct of the members, and the stalk functor
preserves both the coproduct and the epimorphism onto the image. -/
lemma isZero_stalkFunctor_obj_sSup (F : X.Modules) (S : Set (Subobject F)) (x : X)
    (hS : ∀ L ∈ S, IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor
      X.ringCatSheaf x).obj (L : X.Modules))) :
    IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).obj
      (Subobject.sSup S : X.Modules)) := by
  classical
  let T := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
  let E := equivShrink (Subobject F) '' S
  let A : E → X.Modules := fun j => (equivShrink (Subobject F)).symm j
  let D : Discrete E ⥤ X.Modules := Discrete.functor A
  have hcol : HasColimit D := inferInstance
  have hTc : PreservesColimits T := inferInstance
  have hDT : PreservesColimit D T := hTc.preservesColimitsOfShape.preservesColimit
  have hD : ∀ j, IsZero ((D ⋙ T).obj j) := by
    intro j
    exact hS _ ((Subobject.symm_apply_mem_iff_mem_image
      (equivShrink (Subobject F)) S j.as).mpr j.as.property)
  have hcop : IsZero (T.obj (@colimit _ _ _ _ D hcol)) :=
    IsZero.of_iso (@isZero_colimit _ _ _ _ (D ⋙ T) inferInstance hD)
      (@preservesColimitIso _ _ _ _ T _ _ D hDT hcol)
  let σ := Subobject.smallCoproductDesc S
  have him : HasImage σ := inferInstance
  let e := @factorThruImage _ _ _ _ σ him
  have hpe : T.PreservesEpimorphisms := preservesEpimorphisms_of_preservesColimitsOfShape _
  have hes : Epi e := by dsimp only [e, σ]; infer_instance
  have hepi : Epi (T.map e) := @Functor.map_epi _ _ _ _ T hpe _ _ e hes
  have hImage : IsZero (T.obj (@image _ _ _ _ σ him)) :=
    ModuleCat.isZero_iff_subsingleton.mpr <| @Function.Surjective.subsingleton _ _ _
      (ModuleCat.isZero_iff_subsingleton.mp hcop) ((ModuleCat.epi_iff_surjective _).mp hepi)
  exact IsZero.of_iso hImage (T.mapIso (Subobject.underlyingIso (@image.ι _ _ _ _ σ him)))

/-- The support of a quotient of a sheaf of modules is contained in the support of the sheaf. -/
lemma supp_cokernel_subset_supp (F : X.Modules) (K : Subobject F) :
    (⟨(cokernel K.arrow).val, (cokernel K.arrow).isSheaf⟩ :
      RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp ⊆
        (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp := by
  rw [supp_eq_setOf_nontrivial_stalk, supp_eq_setOf_nontrivial_stalk]
  intro x hx
  let T := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
  change Nontrivial (T.obj (cokernel K.arrow)) at hx
  by_contra hF
  exact not_nontrivial_iff_isZero.mpr
    (isZero_map_cokernel_of_isZero T K.arrow (not_nontrivial_iff_isZero.mp hF)) hx

/-- A point in the support of a sheaf of modules but outside the support of a subsheaf lies in
the support of the quotient. -/
lemma mem_supp_cokernel_of_mem_supp_of_notMem_supp (F : X.Modules) (K : Subobject F) {x : X}
    (hxF : x ∈ (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf X.toRingedSpace).supp)
    (hxK : x ∉ (⟨(K : X.Modules).val, (K : X.Modules).isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp) :
    x ∈ (⟨(cokernel K.arrow).val, (cokernel K.arrow).isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp := by
  rw [supp_eq_setOf_nontrivial_stalk] at hxF hxK ⊢
  let T := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
  have hFnon : Nontrivial (T.obj F) := hxF
  have hπ := isIso_map_cokernelπ_of_isZero T K.arrow (not_nontrivial_iff_isZero.mp hxK)
  change Nontrivial (T.obj (cokernel K.arrow))
  by_contra hQ
  exact not_nontrivial_iff_isZero.mpr
    ((not_nontrivial_iff_isZero.mp hQ).of_iso (@asIso _ _ _ _ _ hπ)) hFnon

end DCAG.AlgebraicGeometry.EmbeddedPoints

end
