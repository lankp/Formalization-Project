/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/SeparatingPointsTangentVectors/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import Preliminaries.Tags.StacksAttribute

/-!
# Sections of a module that vanish along a morphism

## Main definitions

* `AlgebraicGeometry.pullbackSectionTop`: the map `Γ(Y, ℳ) → Γ(X, f^* ℳ)` on global sections.
* `AlgebraicGeometry.VanishesAlong`: a global section of a module on `X` vanishes along a morphism
  `T ⟶ X` if its pullback is zero.

## References

* [Stacks Project, Tag 0E8S](https://stacks.math.columbia.edu/tag/0E8S)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe v u

namespace AlgebraicGeometry

/-! ### Global sections and pullback -/

section Sections

/-- The canonical map `Γ(Y, ℳ) → Γ(X, f^* ℳ)` on global sections attached to a morphism
`f : X ⟶ Y` and a module `ℳ` on `Y`, namely the unit of the pullback-pushforward adjunction
evaluated on the top open. -/
def pullbackSectionTop {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    M.val.obj (op ⊤) → ((Scheme.Modules.pullback f).obj M).val.obj (op ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤)

/-- A section of a module on `X` *vanishes along* a morphism `r : T ⟶ X` if it pulls back to the
zero section of `r^* ℒ`. Vanishing along the residue-field point of `x` is vanishing at `x`, and
vanishing along a dotted tangent arrow is vanishing of the pullback by that tangent vector. -/
def VanishesAlong {X T : Scheme.{u}} (r : T ⟶ X) {L : X.Modules} (s : L.val.obj (op ⊤)) : Prop :=
  pullbackSectionTop r L s = 0

end Sections

end AlgebraicGeometry

end
