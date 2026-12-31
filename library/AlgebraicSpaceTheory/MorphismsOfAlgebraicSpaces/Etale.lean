/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Etale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified

/-!
# Étale morphisms of algebraic spaces are unramified

## Main results

* `AlgebraicGeometry.Space.isUnramified_of_isEtale`: an étale morphism is unramified.

## References

* [Stacks Project, Tag 06CR](https://stacks.math.columbia.edu/tag/06CR)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 06CR.** An étale morphism of algebraic spaces over `S` is unramified. -/
@[stacks 06CR]
theorem isUnramified_of_isEtale {f : X ⟶ Y} (hf : IsEtale B S hS f) :
    IsUnramified B S hS f := by
  intro U V a b h ha hb hcomm
  have : _root_.AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map h) :=
    etale_of_comp_etale_chart B S hS (hf U a ha) hb hcomm
  exact (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
    ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.Space

end
