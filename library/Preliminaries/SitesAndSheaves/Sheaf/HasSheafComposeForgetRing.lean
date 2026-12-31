/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Sheaf/HasSheafComposeForgetRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.RingTheory.FreeRing
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# Sheaves of rings and their sheaves of sets

The sets of a sheaf of rings on any site form a sheaf, since the forgetful functor from rings to
sets is corepresentable. The functor from commutative rings to rings also preserves
sheafification.

## Main definitions

* `RingCat.forgetCorepresentableBy`: the free ring on one generator corepresents the forgetful
  functor.

## Main results

* `RingCat.forget_isCorepresentable`: the forgetful functor from rings to sets is corepresentable.
* `DCAG.instPreservesSheafificationForget₂CommRingCatRingCat`: the functor from commutative rings
  to rings preserves sheafification.

## Implementation notes

The search for `J.PreservesSheafification (forget₂ CommRingCat RingCat)` does not end in time when
`Mathlib.CategoryTheory.Sites.Equivalence` is imported; the instance here is found at once.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- The free ring on one generator corepresents the forgetful functor from rings to sets. -/
noncomputable def RingCat.forgetCorepresentableBy :
    (forget RingCat.{w}).CorepresentableBy (RingCat.of (FreeRing PUnit.{w + 1})) where
  homEquiv :=
    { toFun := fun f ↦ f.hom (FreeRing.of PUnit.unit)
      invFun := fun r ↦ RingCat.ofHom (FreeRing.lift fun _ ↦ r)
      left_inv := by
        intro f
        apply RingCat.hom_ext
        apply FreeRing.hom_ext
        intro x
        cases x
        simp
      right_inv := fun r ↦ FreeRing.lift_of _ _ }
  homEquiv_comp := by intros; rfl

/-- The forgetful functor from rings to sets is corepresentable. -/
instance RingCat.forget_isCorepresentable : (forget RingCat.{w}).IsCorepresentable :=
  RingCat.forgetCorepresentableBy.isCorepresentable

namespace DCAG

/-- The rings of a sheaf of commutative rings form a sheaf of rings. -/
instance instHasSheafComposeForget₂CommRingCatRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) :=
  hasSheafCompose_forget₂_commRingCat J

/-- The functor from commutative rings to rings preserves sheafification if the universe of the
rings contains that of the site. -/
instance instPreservesSheafificationForget₂CommRingCatRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [UnivLE.{max u v, w}] :
    J.PreservesSheafification (forget₂ CommRingCat.{w} RingCat.{w}) :=
  let : HasColimitsOfSize.{max u v, max u v} CommRingCat.{w} :=
    hasColimitsOfSizeOfUnivLE.{w, w} _
  let : HasColimitsOfSize.{max u v, max u v} RingCat.{w} :=
    hasColimitsOfSizeOfUnivLE.{w, w} _
  let : PreservesFilteredColimitsOfSize.{max u v, max u v} (forget CommRingCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  let : PreservesFilteredColimitsOfSize.{max u v, max u v} (forget RingCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  let : PreservesFilteredColimitsOfSize.{max u v, max u v}
      (forget₂ CommRingCat.{w} RingCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  let : PreservesLimitsOfSize.{max u v, max u v} (forget CommRingCat.{w}) :=
    preservesLimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  let : PreservesLimitsOfSize.{max u v, max u v} (forget RingCat.{w}) :=
    preservesLimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  GrothendieckTopology.instPreservesSheafification J _

end DCAG
