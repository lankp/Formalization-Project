/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraSheafModuleFunctor/Colimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare

/-!
# Connected colimits of sheaves of algebras

A cocone of sheaves of `𝒪_X`-algebras over a connected diagram is colimiting if and only if the
cocone of the sheaves of rings is.

## Main results

* `DCAG.RelativeSpec.AlgebraSheaf.nonempty_isColimit_iff`: this statement.

## References

* [The Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [The Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v w u

namespace DCAG.RelativeSpec.AlgebraSheaf

variable {X : Scheme.{u}} {K : Type w} [Category.{v} K] [IsConnected K]
  {F : K ⥤ AlgebraSheaf X}

/-- A cocone of sheaves of algebras over a connected diagram is colimiting if the cocone of the
sheaves of rings is. -/
def isColimitOfIsColimitForget (c : Cocone F)
    (hc : IsColimit ((Under.forget X.sheaf).mapCocone c)) : IsColimit c :=
  isColimitOfReflects _ hc

/-- A cocone of sheaves of algebras over a connected diagram is colimiting if and only if the cocone
of the sheaves of rings is. -/
theorem nonempty_isColimit_iff (c : Cocone F) :
    Nonempty (IsColimit c) ↔ Nonempty (IsColimit ((Under.forget X.sheaf).mapCocone c)) :=
  ⟨fun ⟨hc⟩ ↦ ⟨isColimitOfPreserves _ hc⟩, fun ⟨hc⟩ ↦ ⟨isColimitOfIsColimitForget c hc⟩⟩

end DCAG.RelativeSpec.AlgebraSheaf
