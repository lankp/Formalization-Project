/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/FinitePresentationTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.SliceTransport
public import SchemeTheory.Descent.Modules.FpqcFinitePresentation
public import SchemeTheory.Descent.Parasitic.FinitePushforward
public import SchemeTheory.MoreOnFlatness.Devissage.ElementaryDevissage
public import SchemeTheory.MoreOnMorphisms.FlatLocus
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import Preliminaries.SheavesOnSpaces.StalkFiniteType.FinitePresentation
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit

/-!
# Finite presentation along an elementary dévissage

Let `f : X ⟶ S` be locally of finite presentation and let `D` be an elementary dévissage of a
finite-type quasi-coherent module `F` at a point `x` (Stacks 057S,
`AlgebraicGeometry.ElementaryDevissage`): étale neighbourhoods `U` of `(X, x)` and `V` of
`(S, f x)`, a finitely presented closed immersion `i : Z ⟶ U` carrying a module `G` with
`i_* G ≅ g^* F`, and a factorisation of `Z ⟶ V` as a finite `π : Z ⟶ Y` followed by a smooth
`h : Y ⟶ V`.

This file proves Stacks 057T: the finite morphism `π` is of finite presentation, and the three
modules `F`, `G` and `π_* G` are of finite presentation — near their distinguished points, and
on their stalks at those points — simultaneously.

## Main results

* `AlgebraicGeometry.ElementaryDevissage.finitePresentation_π`: **Stacks 057T**, the finite
  morphism of an elementary dévissage is of finite presentation.

## Implementation notes

The source states (1) ⇔ (2) ⇔ (3) and (a) ⇔ (b) ⇔ (c) as two three-way equivalences. Each is
recorded here as a pair of two-way equivalences through the middle condition, which is where the
proof factors anyway: the step from `F` to `G` is étale descent followed by the closed immersion,
and the step from `G` to `π_* G` is the finite morphism `π` with its singleton fibre.

Both steps over a finite morphism with a singleton fibre go through
`library/SchemeTheory/MoreOnMorphisms/FiniteSingletonFibre.lean` (Stacks
05B8): a prescribed neighbourhood of the source point contains the inverse image of a
neighbourhood of the target point, the stalk map is finite and of finite presentation, and the
stalk of the module is the stalk of its pushforward. Restriction of a direct image to an open of
the target is the direct image of a restriction by
`DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso`.

The stalk conditions are phrased with the ambient module structure of a stalk, the one
`DCAG.StalkFiniteType.finitePresentation_stalk_of_flat` and Stacks 05I7 use, so that the
equivalences compose with those statements without a bridge.

## References

* [Stacks Project, Tag 057T](https://stacks.math.columbia.edu/tag/057T)
* [Stacks Project, Tag 057S](https://stacks.math.columbia.edu/tag/057S)
* [Stacks Project, Tag 05B8](https://stacks.math.columbia.edu/tag/05B8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace ElementaryDevissage

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X}
  {hx : f.asFiber x ∈
    SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)}

/-- **Stacks Project, Tag 057T.** The finite morphism `π` of an elementary dévissage of a
morphism locally of finite presentation is of finite presentation.

The composite `Z ⟶ Y ⟶ V` equals `Z ⟶ U ⟶ X ⟶ S`, which is locally of finite presentation
because the closed immersion `i` is, `U ⟶ X` is étale and `f` is; the structure morphism
`V ⟶ S` is locally of finite type, so Stacks 02FV strips it off twice and leaves `π` locally of
finite presentation. A finite morphism is quasi-compact and quasi-separated, so `π` is of finite
presentation. -/
@[stacks 057T "finite presentation of π"]
theorem finitePresentation_π [LocallyOfFinitePresentation f] (D : ElementaryDevissage f F x hx) :
    FinitePresentation D.π := by
  have : LocallyOfFinitePresentation D.i := D.finitePresentation.locallyOfFinitePresentation
  have : Smooth D.h := D.smooth.smooth
  have : IsFinite D.π := D.finite_π
  have hcomp : (D.π ≫ D.h) ≫ D.V.toBase = (D.i ≫ D.U.toBase) ≫ f := by
    simp only [← D.commutes_closed, Category.assoc, D.commutes_base]
  have : LocallyOfFinitePresentation ((D.π ≫ D.h) ≫ D.V.toBase) := by
    rw [hcomp]
    infer_instance
  have : LocallyOfFinitePresentation (D.π ≫ D.h) :=
    locallyOfFinitePresentation_of_comp (D.π ≫ D.h) D.V.toBase
  have : LocallyOfFinitePresentation D.π := locallyOfFinitePresentation_of_comp D.π D.h
  exact FinitePresentation.mk inferInstance inferInstance inferInstance

end ElementaryDevissage

end AlgebraicGeometry

end
