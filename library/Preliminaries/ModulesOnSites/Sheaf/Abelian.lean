/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Abelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Preliminaries.Tags.StacksAttribute

/-!
# The category of sheaves of modules is abelian

## Main results

* `DCAG.SheafOfModules.instPreservesFiniteColimitsToSheaf`: the forgetful functor to abelian sheaves
  preserves finite colimits. It is therefore exact.

## References

* [Stacks Project, Tag 03DA](https://stacks.math.columbia.edu/tag/03DA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace DCAG.SheafOfModules

add_to_stacks 03DA "abelian category" SheafOfModules.instAbelian
add_to_sga "3 I 3.1.1" "more general" SheafOfModules.instAbelian
add_to_sga "3 I 4.7.1.1" "more general" SheafOfModules.instAbelian
add_to_sga "4 II 6.7" SheafOfModules.instAbelian
add_to_sga "4 IV 11.1.2" "partial" SheafOfModules.instAbelian
add_to_sga "4 Vbis 2.4.0" "The fibers of Mod(E°" SheafOfModules.instAbelian
add_to_sga "4 XVII 2.2.6" "partial" SheafOfModules.instAbelian
add_to_sga "6 I 1.3" "partial" SheafOfModules.instAbelian

add_to_stacks 03DA "exact forgetful functor"
  SheafOfModules.instPreservesFiniteLimitsSheafAddCommGrpCatToSheaf
add_to_sga "4 V 3.5" "left exactness of M ↦ ℳ"
  SheafOfModules.instPreservesFiniteLimitsSheafAddCommGrpCatToSheaf

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u})

/-- The forgetful functor from sheaves of modules to abelian sheaves preserves finite colimits,
including cokernels. -/
@[stacks 03DA "exact forgetful functor"]
public noncomputable instance instPreservesFiniteColimitsToSheaf
    [HasSheafify J AddCommGrpCat.{v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}] :
    PreservesFiniteColimits (_root_.SheafOfModules.toSheaf.{v} R) := by
  let F := PresheafOfModules.sheafification (𝟙 R.obj)
  have hFG : PreservesFiniteColimits (F ⋙ _root_.SheafOfModules.toSheaf.{v} R) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  refine ⟨fun K _ _ => ⟨fun {D} => ?_⟩⟩
  let G := _root_.SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  have e : (D ⋙ G) ⋙ F ≅ D :=
    (Functor.associator D G F) ≪≫
      Functor.isoWhiskerLeft D
        (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit) ≪≫
      D.rightUnitor
  have : PreservesColimit (D ⋙ G) F := inferInstance
  have : PreservesColimit (D ⋙ G) (F ⋙ _root_.SheafOfModules.toSheaf.{v} R) :=
    (hFG.preservesFiniteColimits K).preservesColimit
  have : PreservesColimit ((D ⋙ G) ⋙ F) (_root_.SheafOfModules.toSheaf.{v} R) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves F (colimit.isColimit (D ⋙ G)))
      (isColimitOfPreserves (F ⋙ _root_.SheafOfModules.toSheaf R) (colimit.isColimit (D ⋙ G)))
  exact preservesColimit_of_iso_diagram _ e

end DCAG.SheafOfModules

end
