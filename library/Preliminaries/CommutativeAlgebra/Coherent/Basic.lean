/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Coherent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Preliminaries.Tags.StacksAttribute

/-!
# Coherent modules and coherent rings

## Main definitions

* `Module.IsCoherent`: finite modules all of whose finitely generated submodules are finitely
  presented.
* `IsCoherentRing`: rings that are coherent as modules over themselves.

## Main results

* `isCoherentRing_of_isNoetherianRing`: a Noetherian ring is coherent.

## References

* [Stacks Project, Tag 05CV](https://stacks.math.columbia.edu/tag/05CV)
* [Stacks Project, Tag 05CY](https://stacks.math.columbia.edu/tag/05CY)
-/

@[expose] public section

/-- An `R`-module `M` is *coherent* if it is finitely generated and every finitely generated
submodule of `M` is finitely presented over `R`. See also [SGA, 6 I 3.1], [SGA, 6 IV 2.1]. -/
@[stacks_fixed 05CV "(1) coherent module: finite, every f.g. submodule finitely presented"]
class Module.IsCoherent (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Prop where
  /-- A coherent module is finitely generated. -/
  finite : Module.Finite R M
  /-- Every finitely generated submodule of a coherent module is finitely presented. -/
  fg_submodule_finitePresentation :
    ∀ (N : Submodule R M), N.FG → Module.FinitePresentation R N

/-- A ring `R` is a *coherent ring* if it is coherent as a module over itself. See also
[EGA, 0 5.3.7]. -/
@[stacks_fixed 05CV "(2) coherent ring: coherent as a module over itself"]
class IsCoherentRing (R : Type*) [Ring R] : Prop where
  /-- A coherent ring is coherent as a module over itself. -/
  isCoherent : Module.IsCoherent R R

variable (R : Type*) [CommRing R]

/-- Every left Noetherian ring is a coherent ring. See also [SGA, 6 I 3.6]. -/
@[stacks 05CY]
theorem isCoherentRing_of_isNoetherianRing (R : Type*) [Ring R] [IsNoetherianRing R] :
    IsCoherentRing R :=
  ⟨⟨inferInstance, fun N hN ↦
    have := Module.Finite.iff_fg.mpr hN
    Module.finitePresentation_of_finite R N⟩⟩
