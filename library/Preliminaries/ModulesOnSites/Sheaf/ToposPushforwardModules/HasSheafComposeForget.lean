/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforwardModules/HasSheafComposeForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# The sheaf of rings of a sheaf of commutative rings

## Main definitions

* `DCAG.SheafOfModules.Tensor.ringSheaf`: the sheaf of rings of a sheaf of commutative rings.

## Main results

* `DCAG.hasSheafCompose_forget₂_commRingCat`: a sheaf of commutative rings on an arbitrary site is a
  sheaf of rings.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe t s u v w

/-- The forgetful functor from commutative rings to rings preserves limits of every size. -/
theorem preservesLimitsOfSize_forget₂_commRingCat_ringCat :
    PreservesLimitsOfSize.{t, s} (forget₂ CommRingCat.{w} RingCat.{w}) :=
  { preservesLimitsOfShape := fun {J} _ ↦
      { preservesLimit := fun {F} ↦
          { preserves := fun {c} hc ↦ by
              have : HasLimit (F ⋙ forget CommRingCat.{w}) :=
                ⟨_, isLimitOfPreserves (forget CommRingCat.{w}) hc⟩
              have : Small.{w} (F ⋙ forget CommRingCat.{w}).sections :=
                (Types.hasLimit_iff_small_sections _).mp inferInstance
              have : Small.{w} ((F ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ⋙
                  forget RingCat.{w}).sections :=
                ‹Small.{w} (F ⋙ forget CommRingCat.{w}).sections›
              have : HasLimit (F ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := inferInstance
              exact (preservesLimit_of_createsLimit_and_hasLimit F
                (forget₂ CommRingCat.{w} RingCat.{w})).preserves hc } } }

end AlgebraicGeometry

namespace DCAG

universe w v u

/-- A sheaf of commutative rings on an arbitrary site is a sheaf of rings. -/
theorem hasSheafCompose_forget₂_commRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) :=
  letI : PreservesLimitsOfSize.{v, max u v} (forget₂ CommRingCat.{w} RingCat.{w}) :=
    AlgebraicGeometry.preservesLimitsOfSize_forget₂_commRingCat_ringCat
  hasSheafCompose_of_preservesLimitsOfSize J

end DCAG

namespace DCAG.SheafOfModules.Tensor

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})

/-- The underlying sheaf of (not necessarily commutative) rings of the ringed site, obtained from
the sheaf of commutative rings `O = R`. -/
def ringSheaf : Sheaf J RingCat.{w} :=
  letI := DCAG.hasSheafCompose_forget₂_commRingCat.{w, v, u} J
  ⟨R.obj ⋙ forget₂ CommRingCat RingCat,
    ((sheafCompose J (forget₂ CommRingCat RingCat)).obj R).property⟩

/-- The commutative structure of a canonical section ring extends its bundled ring structure. -/
instance ringSheafSectionCommRing (siteObject : Cᵒᵖ) :
    CommRing ((ringSheaf R).obj.obj siteObject) :=
  { ((ringSheaf R).obj.obj siteObject).ring with
    mul_comm := (R.obj.obj siteObject).commRing.mul_comm }

universe moduleUniverse

/-- A module over a canonical section ring retains its action over the commutative sections. -/
instance ringSheafSectionModule (siteObject : Cᵒᵖ)
    (sectionModule : ModuleCat.{moduleUniverse} ((ringSheaf R).obj.obj siteObject)) :
    Module (R.obj.obj siteObject) sectionModule :=
  sectionModule.isModule

/-- A module over the commutative sections retains its action over the canonical section ring. -/
instance ringSheafSectionModuleOfCommRing (siteObject : Cᵒᵖ)
    (sectionModule : ModuleCat.{moduleUniverse} (R.obj.obj siteObject)) :
    Module ((ringSheaf R).obj.obj siteObject) sectionModule :=
  sectionModule.isModule

/-- The canonical ring index carries the existing objectwise monoidal structure. -/
noncomputable instance ringSheafPresheafMonoidalCategory :
    MonoidalCategory (PresheafOfModules.{w} (ringSheaf R).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := R.obj)

/-- The canonical presheaf tensor is symmetric because its section rings are commutative. -/
noncomputable instance ringSheafPresheafSymmetricCategory :
    SymmetricCategory (PresheafOfModules.{w} (ringSheaf R).obj) :=
  PresheafOfModulesOfCommRing.symmetricCategory (R := R.obj)

/-- Tensoring a canonical module presheaf on the left preserves colimits. -/
noncomputable instance ringSheafPresheafTensorLeftPreservesColimits
    (modulePresheaf : PresheafOfModules.{w} (ringSheaf R).obj) :
    PreservesColimitsOfSize.{w, w} (MonoidalCategory.tensorLeft modulePresheaf) := by
  let sectionPresheaf : PresheafOfModules.{w} (R.obj ⋙ forget₂ CommRingCat RingCat) :=
    modulePresheaf
  exact (inferInstance : PreservesColimitsOfSize.{w, w}
    (MonoidalCategory.tensorLeft sectionPresheaf))

/-- Tensoring a canonical module presheaf on the right preserves colimits. -/
noncomputable instance ringSheafPresheafTensorRightPreservesColimits
    (modulePresheaf : PresheafOfModules.{w} (ringSheaf R).obj) :
    PreservesColimitsOfSize.{w, w} (MonoidalCategory.tensorRight modulePresheaf) := by
  let sectionPresheaf : PresheafOfModules.{w} (R.obj ⋙ forget₂ CommRingCat RingCat) :=
    modulePresheaf
  exact (inferInstance : PreservesColimitsOfSize.{w, w}
    (MonoidalCategory.tensorRight sectionPresheaf))

end DCAG.SheafOfModules.Tensor

end
