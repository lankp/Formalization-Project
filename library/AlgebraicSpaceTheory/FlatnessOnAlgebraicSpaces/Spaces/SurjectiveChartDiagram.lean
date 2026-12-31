/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleInDimensionsGE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Surjective étale charts of a morphism

An étale chart of a morphism `f : X ⟶ Y` of algebraic spaces is a commutative square of `f` with a
morphism of schemes `U ⟶ V`, where `U ⟶ X` and `V ⟶ Y` are étale.

## Main results

* `AlgebraicGeometry.Space.exists_surjective_chartDiagram`: a morphism of algebraic spaces has an
  étale chart with surjective `U ⟶ X` and `V ⟶ Y`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02X1
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {Xs Ys : AlgebraicSpaces B S hS}

/-- A morphism `X ⟶ Y` of algebraic spaces has an étale chart `U ⟶ V` for which `U ⟶ X` and `V ⟶ Y`
are surjective. -/
theorem exists_surjective_chartDiagram (f : Xs ⟶ Ys) :
    ∃ d : ChartDiagram B S hS Xs.1 Ys.1 f.hom,
      IsSurjective B S hS d.U.obj.hom ∧ IsSurjective B S hS d.V.obj.hom := by
  obtain ⟨V₀, b, hbSurjective, hbEtale⟩ := Ys.2.exists_atlas
  obtain ⟨U₀, a, g, hcomm, haSurjective, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS Xs.2 Ys.2 f.hom V₀ b hbSurjective hbEtale
  exact ⟨{ U := ⟨CostructuredArrow.mk a, haEtale⟩, V := ⟨CostructuredArrow.mk b, hbEtale⟩
           g := g, comm := hcomm },
    (presheafSurjective_iff_isSurjective_yoneda B S hS Xs.1 Xs.2 U₀ a).mp haSurjective,
    (presheafSurjective_iff_isSurjective_yoneda B S hS Ys.1 Ys.2 V₀ b).mp hbSurjective⟩

end AlgebraicGeometry.Space

end
