/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Geometry.RingedSpace.SheafedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The left adjoint of the restriction of modules to an open subspace

Let `(X, 𝒪)` be a ringed space and `U` an open subset.

## Main definitions

* `restMod`: the restriction of sheaves of modules to `U`.
* `jShriek`: its left adjoint, Mathlib's pullback along the identity of `𝒪|_U`. It is isomorphic
  to the extension by zero.
* `jShriekAdjunction`: the adjunction.

## References

* [Stacks Project, Tag 00A7](https://stacks.math.columbia.edu/tag/00A7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

variable (X : SheafedSpace RingCat.{u}) (U : Opens X.carrier)

/-- The functor `Opens U ⥤ Opens X` that sends an open subset of `U` to its image in `X`. -/
noncomputable def jFun :
    Opens ((Opens.toTopCat _).obj U) ⥤ Opens X.carrier :=
  U.isOpenEmbedding.functor

/-- The structure sheaf of `X`, as a sheaf of rings. -/
@[ega "0 4.1.1" "partial", sga "4 Vbis 4.2.0" "partial"]
noncomputable def OXSh :
    Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u} := X.sheaf

/-- The functor `Opens U ⥤ Opens X` is continuous. -/
@[sga "4 III 1.9.2", sga "4 III 2.7" "continuity of Φ"]
instance instContinuousJFun : (jFun X U).IsContinuous
    (Opens.grothendieckTopology _) (Opens.grothendieckTopology _) :=
  U.isOpenEmbedding.functor_isContinuous

/-- The structure sheaf `𝒪|_U` of `U`. -/
@[sga "4 IV 14.1" "special case"]
noncomputable def OUSh :
    Sheaf (Opens.grothendieckTopology ((Opens.toTopCat _).obj U)) RingCat.{u} :=
  ((jFun X U).sheafPushforwardContinuous RingCat.{u} _ _).obj (OXSh X)

/-- The identity of `𝒪|_U`, as a morphism to the restriction of `𝒪`. -/
noncomputable def phiSh :
    OUSh X U ⟶ ((jFun X U).sheafPushforwardContinuous _ _ _).obj (OXSh X) :=
  𝟙 _

/-- The restriction of sheaves of `𝒪`-modules to `U`. -/
@[sga "4 IV 11.2.2" "special case"]
noncomputable def restMod :
    SheafOfModules.{u} (OXSh X) ⥤ SheafOfModules.{u} (OUSh X U) :=
  SheafOfModules.pushforward (phiSh X U)

variable (X : SheafedSpace.{u + 1, u, u} RingCat.{u}) (U : Opens X.carrier)

/-- The restriction of sheaves of modules to `U` has a left adjoint. -/
instance isRightAdjoint_pushforward_phiSh :
    (SheafOfModules.pushforward.{u} (phiSh X U)).IsRightAdjoint :=
  haveI : (PresheafOfModules.pushforward.{u} (phiSh X U).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  SheafOfModules.instIsRightAdjointPushforward (phiSh X U)

/-- The left adjoint of the restriction of sheaves of modules to `U`. It is isomorphic to the
extension by zero. -/
@[sga "2 I 1.7" "special case",
  sga "4 IV 11.3.1" "special case",
  sga "4 IV 14.2",
  sga "4 XVII 5.1.1" "partial",
  sga "4½ Arcata 6.1" "partial",
  sga "4½ Etat_0 6.2" "Ringed-space case"]
noncomputable def jShriek :
    SheafOfModules.{u} (OUSh X U) ⥤ SheafOfModules.{u} (OXSh X) :=
  SheafOfModules.pullback (phiSh X U)

/-- The functor `jShriek` is left adjoint to the restriction of sheaves of modules to `U`. -/
@[sga "4 IV 11.3.1" "ringed space, open U",
  sga "4 XVII 5.1.1" "ringed spaces, modules",
  sga "2 I 1.7" "special case",
  sga "4 IV 14.2" "partial"]
noncomputable def jShriekAdjunction : jShriek X U ⊣ restMod X U :=
  SheafOfModules.pullbackPushforwardAdjunction _
