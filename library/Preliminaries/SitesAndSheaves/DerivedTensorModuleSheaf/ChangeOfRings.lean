/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/DerivedTensorModuleSheaf/ChangeOfRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Adjunction

/-!
# Change of rings for sheaves of modules over a ring

Let `(C, J)` be a site and `f : Λ →+* S` a homomorphism of commutative rings. Restriction and
coextension of scalars along `f`, applied to sections, carry sheaves to sheaves. Restriction and
extension of scalars commute with sheafification. If `f` is surjective, then restriction of
scalars is full.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

namespace DCAG.ModuleSheaf

section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {Λ S : Type w} [CommRing Λ] [CommRing S] (f : Λ →+* S)

/-- Restriction of scalars along `f`, applied to sections, carries sheaves to sheaves. -/
instance hasSheafCompose_restrictScalars :
    J.HasSheafCompose (ModuleCat.restrictScalars.{w} f) := by
  have : PreservesLimitsOfSize.{v, max u v} (ModuleCat.restrictScalars.{w} f) :=
    (ModuleCat.extendRestrictScalarsAdj.{w} f).rightAdjoint_preservesLimits
  exact ⟨fun P hP ↦ Presheaf.isSheaf_comp_of_isSheaf J P _ hP⟩

/-- Coextension of scalars along `f`, applied to sections, carries sheaves to sheaves. -/
instance hasSheafCompose_coextendScalars :
    J.HasSheafCompose (ModuleCat.coextendScalars f :
      ModuleCat.{w} Λ ⥤ ModuleCat.{w} S) := by
  have : PreservesLimitsOfSize.{v, max u v} (ModuleCat.coextendScalars f :
      ModuleCat.{w} Λ ⥤ ModuleCat.{w} S) :=
    (ModuleCat.restrictCoextendScalarsAdj.{w} f).rightAdjoint_preservesLimits
  exact ⟨fun P hP ↦ Presheaf.isSheaf_comp_of_isSheaf J P _ hP⟩

/-- Restriction of scalars, applied to sections, commutes with sheafification. -/
instance : J.PreservesSheafification (ModuleCat.restrictScalars.{w} f) :=
  Sheaf.preservesSheafification_of_adjunction J (ModuleCat.restrictCoextendScalarsAdj.{w} f)

/-- Extension of scalars, applied to sections, commutes with sheafification. -/
instance : J.PreservesSheafification (ModuleCat.extendScalars.{w, w, w} f) :=
  Sheaf.preservesSheafification_of_adjunction J (ModuleCat.extendRestrictScalarsAdj.{w} f)

variable {f} in
/-- Restriction of scalars along a surjective ring map is full. -/
theorem _root_.ModuleCat.full_restrictScalars_of_surjective (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars.{w} f).Full where
  map_surjective {M N} g := by
    refine ⟨ModuleCat.ofHom
      { toFun := g.hom
        map_add' := map_add g.hom
        map_smul' := fun s x ↦ ?_ }, rfl⟩
    obtain ⟨r, rfl⟩ := hf s
    exact g.hom.map_smul r x

end

end DCAG.ModuleSheaf
