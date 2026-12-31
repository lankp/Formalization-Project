/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteMorphismSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSeparated

/-!
# Finite and integral morphisms are separated

Integral and finite morphisms of algebraic spaces are separated, and so are étale morphisms from an
affine scheme.

## References

* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03KY](https://stacks.math.columbia.edu/tag/03KY)
* [Stacks Project, Tag 03FZ](https://stacks.math.columbia.edu/tag/03FZ)
* [Stacks Project, Tag 01KN](https://stacks.math.columbia.edu/tag/01KN)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `P` be a property of morphisms of schemes that implies separatedness. A representable
morphism is separated if its base changes along schemes have `P`. -/
private theorem isSeparated_of_presheaf {P : MorphismProperty Scheme.{u}}
    (hP : P ≤ @_root_.AlgebraicGeometry.IsSeparated) (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f)
    (hpres : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsSeparated B S hS f :=
  (isSeparated_iff_presheaf B S hS f hX hY hrep).2
    (MorphismProperty.relative_monotone (F := yoneda)
      (fun _ _ _ hg ↦ hP _ hg) f hpres)

/-- An integral morphism of algebraic spaces is separated. -/
theorem isSeparated_of_isIntegralHom (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsIntegralHom B S hS f) : IsSeparated B S hS f := by
  obtain ⟨hrep, hpres⟩ := (isIntegralHom_iff_representable B S hS f hX hY).1 hf
  exact isSeparated_of_presheaf B S hS (fun _ _ _ (_ : _root_.AlgebraicGeometry.IsIntegralHom _) ↦
    inferInstance) f hX hY hrep hpres

/-- A finite morphism of algebraic spaces is separated. -/
theorem isSeparated_of_isFinite (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsFinite B S hS f) : IsSeparated B S hS f := by
  obtain ⟨hrep, hpres⟩ := (isFinite_iff_representable B S hS f hX hY).1 hf
  exact isSeparated_of_presheaf B S hS (fun _ _ _ (_ : _root_.AlgebraicGeometry.IsFinite _) ↦
    inferInstance) f hX hY hrep hpres

/-- An étale morphism from an affine scheme to an algebraic space is separated. -/
theorem isSeparated_of_isEtale_of_isAffine
    (hX : IsAlgebraicSpace B S hS X) (U : BigFppfOver B S hS)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (f : yoneda.obj U ⟶ X) (hf : IsEtale B S hS f) : IsSeparated B S hS f :=
  isSeparated_of_isEtale_of_scheme_isSeparated B S hS X hX U
    (by let _ := hU; infer_instance) f hf

end AlgebraicGeometry.Space

end
