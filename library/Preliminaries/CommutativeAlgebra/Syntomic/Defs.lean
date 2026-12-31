/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Syntomic/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Syntomic ring maps

## Main definitions

* `Algebra.Syntomic`: `S` is flat and of finite presentation over `R`, and its fibre rings
  `κ(p) ⊗_R S` are local complete intersections over `κ(p)`.

## References

* [Stacks Project, Tag 00SL](https://stacks.math.columbia.edu/tag/00SL)
-/

@[expose] public section

/-- An `R`-algebra `S` is *syntomic* if it is flat and of finite presentation and all of its fibre
rings `κ(p) ⊗_R S` are local complete intersections over `κ(p)`. -/
@[stacks 00SL,
  ega "IV 19.3.6" "affine case"]
class Algebra.Syntomic (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S] :
    Prop where
  /-- A syntomic algebra is flat. -/
  flat : Module.Flat R S := by infer_instance
  /-- A syntomic algebra is of finite presentation. -/
  finitePresentation : Algebra.FinitePresentation R S := by infer_instance
  /-- Every fibre ring `κ(p) ⊗_R S` of a syntomic algebra is a local complete intersection over
  the residue field `κ(p)`. -/
  isLocalCompleteIntersection_fiber (p : Ideal R) [p.IsPrime] :
    IsLocalCompleteIntersection p.ResidueField (p.Fiber S)

attribute [instance] Algebra.Syntomic.flat Algebra.Syntomic.finitePresentation
