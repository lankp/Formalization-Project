/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/MorphismOfFamilies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms of families of schemes

## Main definitions

* `AlgebraicGeometry.MorphismOfSchemeFamilies`: a morphism from a family of schemes over `S'` to one
  over `S`.
* `AlgebraicGeometry.MorphismOfSchemeFamilies.coproductHom`: the morphism between the disjoint
  unions.

## References

* [Stacks Project, Tag 02VS](https://stacks.math.columbia.edu/tag/02VS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A family of schemes over `S'`, a family of schemes over `S`, a morphism `S' ⟶ S`, and a map of
the index sets with compatible morphisms of the members. -/
structure MorphismOfSchemeFamilies where
  /-- The base of the source family. -/
  sourceBase : Scheme.{u}
  /-- The base of the target family. -/
  targetBase : Scheme.{u}
  /-- The family over `sourceBase`. -/
  sourceFamily : PreZeroHypercover.{u} sourceBase
  /-- The family over `targetBase`. -/
  targetFamily : PreZeroHypercover.{u} targetBase
  /-- The morphism of base schemes. -/
  baseHom : sourceBase ⟶ targetBase
  /-- The morphism of families lying over `baseHom`. -/
  familyHom : sourceFamily.HomOver targetFamily baseHom

namespace MorphismOfSchemeFamilies

/-- A morphism of families as a `MorphismOfSchemeFamilies`. -/
abbrev ofHomOver {R T : Scheme.{u}} (𝒳 : PreZeroHypercover.{u} R) (𝒴 : PreZeroHypercover.{u} T)
    (g : R ⟶ T) (φ : 𝒳.HomOver 𝒴 g) : MorphismOfSchemeFamilies.{u} where
  sourceBase := R
  targetBase := T
  sourceFamily := 𝒳
  targetFamily := 𝒴
  baseHom := g
  familyHom := φ

/-- The disjoint union of the source family. -/
noncomputable abbrev sourceCoproduct (F : MorphismOfSchemeFamilies.{u}) : Scheme.{u} :=
  ∐ fun i ↦ F.sourceFamily.X i

/-- The disjoint union of the target family. -/
noncomputable abbrev targetCoproduct (F : MorphismOfSchemeFamilies.{u}) : Scheme.{u} :=
  ∐ fun j ↦ F.targetFamily.X j

/-- The morphism between the disjoint unions given by a morphism of families. -/
@[ega "IV 11.10.3"]
noncomputable def coproductHom (F : MorphismOfSchemeFamilies.{u}) :
    F.sourceCoproduct ⟶ F.targetCoproduct :=
  Sigma.desc fun i ↦ F.familyHom.h₀ i ≫ Sigma.ι _ (F.familyHom.s₀ i)

/-- The morphism `coproductHom` lies over the morphism of the bases. -/
lemma coproductHom_comp (F : MorphismOfSchemeFamilies.{u}) :
    F.coproductHom ≫ Sigma.desc F.targetFamily.f =
      Sigma.desc F.sourceFamily.f ≫ F.baseHom := by
  ext i
  simp [coproductHom, Category.assoc, F.familyHom.w₀]

end MorphismOfSchemeFamilies

end AlgebraicGeometry
