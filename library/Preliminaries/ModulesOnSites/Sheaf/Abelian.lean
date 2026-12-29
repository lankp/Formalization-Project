/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Abelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
import Preliminaries.Tags.StacksAttribute

/-!
# Sheaves of modules form an abelian category, and forgetting the module structure is exact

Let `R` be a sheaf of rings on a site. The category of sheaves of `R`-modules is abelian, and
the functor to abelian sheaves forgetting the module structure is exact: it preserves kernels
and cokernels, so a short complex of sheaves of modules is exact exactly when its underlying
short complex of abelian sheaves is.

## Main results

* `SheafOfModules.instAbelian` is the abelian structure; it is registered here for Stacks 03DA.
* `DCAG.SheafOfModules.instPreservesFiniteColimitsToSheaf`: the forgetful functor
  `SheafOfModules.toSheaf` preserves finite colimits. Together with Mathlib's finite-limit
  preservation this is exactness of the forgetful functor.

## Implementation notes

Preservation of finite limits by `SheafOfModules.toSheaf` is already available in Mathlib, so
only the colimit half is proved. The proof transports preservation along the sheafification
functor for presheaves of modules: the composite of `PresheafOfModules.sheafification` with
`SheafOfModules.toSheaf` is isomorphic to a composite of two functors that preserve finite
colimits, and every sheaf of modules is, up to isomorphism, the sheafification of its own
underlying presheaf of modules, the isomorphism being the counit of the sheafification
adjunction.

The correspondence of kernels and cokernels is the comparison isomorphism of a functor that
preserves them, and the correspondence of exactness is Mathlib's
`CategoryTheory.ShortComplex.exact_map_iff_of_faithful` applied to `SheafOfModules.toSheaf R`,
which is faithful. The sheafification hypotheses are the standard size conditions for Mathlib's
abelian categories of abelian sheaves. Everything applies to sheaves of modules over an
arbitrary sheaf of rings, hence in particular over the structure sheaf of a ringed topos.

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
including cokernels. Together with its finite-limit preservation this says the functor is
exact. -/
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
