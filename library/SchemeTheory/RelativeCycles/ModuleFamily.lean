/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/ModuleFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme

/-!
# Modules on the fibres of a morphism

Let `f : X ⟶ S` be a morphism locally of finite type and `F` a quasi-coherent `𝒪_X`-module of finite
type.

## Main results

* `DCAG.Chow.fiberToSpecResidueField_locallyOfFiniteType`: the fibre `X_s` is locally of finite type
  over `κ(s)`.
* `DCAG.Chow.fiberModule_isCoherent`: the pullback of `F` to `X_s` is coherent.

## References

* [Stacks Project, Tag 0H4Q](https://stacks.math.columbia.edu/tag/0H4Q)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

variable {X S : Scheme.{u}}

/-- The fibre of a morphism locally of finite type is locally of finite type over the residue
field. -/
@[ega "I 6.4.11" "partial"]
instance fiberToSpecResidueField_locallyOfFiniteType (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) :
    LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField s)))

/-- The pullback of a quasi-coherent module of finite type to a fibre of a morphism locally of
finite type is coherent. -/
instance fiberModule_isCoherent (f : X ⟶ S) [LocallyOfFiniteType f] (F : X.Modules)
    [F.IsFiniteType] [F.IsQuasicoherent] (s : S) :
    ((Scheme.Modules.pullback (f.fiberι s)).obj F).IsCoherent :=
  have : IsLocallyNoetherian (f.fiber s) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField s)
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

end DCAG.Chow
