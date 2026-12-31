/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFreeOfRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite locally free morphisms

A morphism of schemes is *finite locally free* if it is affine and the direct image of the structure
sheaf is a finite locally free module. Its *rank* or *degree* is the rank of this module.

## Main definitions

* `DCAG.Morphisms.IsFiniteLocallyFree`: a morphism is finite locally free.
* `DCAG.Morphisms.IsFiniteLocallyFreeOfRank`: a morphism is finite locally free of rank `r`.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Morphisms

/-- **Stacks 02KA.** A morphism of schemes is finite locally free if it is affine and the direct
image of its structure sheaf is a finite locally free module. -/
@[stacks 02KA "finite locally free", sga "1 I 4.10" "more general"]
class IsFiniteLocallyFree {X S : Scheme.{u}} (f : X ⟶ S) : Prop
    extends IsAffineHom f,
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} (pushforwardStructureSheaf.{u} f)

/-- **Stacks 02KA.** A morphism of schemes is finite locally free of rank (or degree) `r` if it is
affine and the direct image of its structure sheaf is finite locally free of rank `r`. -/
@[stacks 02KA "rank or degree"]
class IsFiniteLocallyFreeOfRank {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ) : Prop
    extends IsAffineHom f,
      SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (pushforwardStructureSheaf.{u} f) r

/-- A morphism is finite locally free if and only if it is affine and the direct image of the
structure sheaf is finite locally free. -/
theorem isFiniteLocallyFree_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    IsFiniteLocallyFree f ↔
      IsAffineHom f ∧
        SheafOfModules.IsFiniteLocallyFree.{u, u, u} (pushforwardStructureSheaf.{u} f) :=
  ⟨fun h ↦ ⟨h.toIsAffineHom, h.toIsFiniteLocallyFree⟩, fun ⟨h₁, h₂⟩ ↦
    .mk (toIsAffineHom := h₁) (toIsFiniteLocallyFree := h₂)⟩

/-- A morphism is finite locally free of rank `r` if and only if it is affine and the direct image
of the structure sheaf is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_iff {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ) :
    IsFiniteLocallyFreeOfRank f r ↔
      IsAffineHom f ∧
        SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (pushforwardStructureSheaf.{u} f) r :=
  ⟨fun h ↦ ⟨h.toIsAffineHom, h.toIsFiniteLocallyFreeOfRank⟩, fun ⟨h₁, h₂⟩ ↦
    .mk (toIsAffineHom := h₁) (toIsFiniteLocallyFreeOfRank := h₂)⟩

/-- A finite locally free morphism of rank `r` is finite locally free. This is not an instance,
because `r` cannot be inferred. -/
theorem IsFiniteLocallyFreeOfRank.isFiniteLocallyFree {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ)
    [h : IsFiniteLocallyFreeOfRank f r] : IsFiniteLocallyFree f :=
  .mk (toIsAffineHom := h.toIsAffineHom)
    (toIsFiniteLocallyFree :=
      SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u, u, u} _ r)

end DCAG.Morphisms

end
