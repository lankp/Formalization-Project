/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/ClosureRelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.FibreDimension
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.FlatFibreSpecialization
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.Geometric.ReducedReduction
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeNeTop
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Preliminaries.CommutativeAlgebra.RelativeDimension.QuasiFiniteAffineSpace
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Bounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The reduced closure of a relative associated point over the reduced closure of its image

Let `f : X ⟶ S` be a morphism of schemes and `y` a point of `X`. The reduced closed subscheme `Y`
supported on the closure of `y` maps to the reduced closed subscheme `T` supported on the closure
of `f y`, and that canonical map `h : Y ⟶ T` is dominant. If moreover `f` is locally of finite
type, `F` is a quasi-coherent `𝒪_X`-module of finite type, `y` lies in `Ass_{X/S}(F)` and `F` is
flat over `S` at every component-generic point of every fibre of `h`, then `h` has constant
relative dimension.

## Implementation notes

Both closures carry their canonical reduced closed-subscheme structures, cut out by their
vanishing ideal sheaves, and the canonical map between them is Mathlib's
`Scheme.IdealSheafData.subschemeMap`; its commutative square over `f` is
`Scheme.IdealSheafData.subschemeMap_subschemeι`. Dominance holds because the generic point of `T`
is the image of the generic point of `Y`. For the relative dimension, `T` being a closed
subscheme of `S` identifies each fibre of `h` with the corresponding fibre of `Y ⟶ S`, so the
fibre dimension equality of Tag 0GSI applies to each component-generic point and shows every
component of every fibre to have the dimension of the fibre of `Y` over `f y`; that common value
is finite because the fibre is of finite type over a residue field.

## References

* [Stacks Project, Tag 0GSJ](https://stacks.math.columbia.edu/tag/0GSJ)
* [Stacks Project, Tag 0GSI](https://stacks.math.columbia.edu/tag/0GSI)
* [Stacks Project, Tag 02NJ](https://stacks.math.columbia.edu/tag/02NJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.RelativeAssassin

/-- On a scheme locally of finite type over a field the local dimension at a point is a natural
number. -/
public theorem exists_nat_eq_topologicalKrullDimAt
    (Z : Scheme.{u}) (k : Type u) [Field k]
    (g : Z ⟶ Spec (.of k)) [LocallyOfFiniteType g] (z : Z) :
    ∃ n : ℕ, topologicalKrullDimAt Z z = (n : WithBot ℕ∞) := by
  obtain ⟨n, hn⟩ := exists_topologicalKrullDimAt_le Z k g z
  have hne := topologicalKrullDimAt_ne_bot z
  generalize hd : topologicalKrullDimAt Z z = d at hne hn
  cases d with
  | bot => exact (hne rfl).elim
  | coe d =>
    have hle : d ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp (by simpa [hd] using hn)
    lift d to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    exact ⟨d, rfl⟩

add_to_stacks 0GSJ "part (1)"
  DCAG.RelativeAssassin.mem_relativeAssassin_of_isGenericPoint_fibre_closure

/-- The fibre of a morphism locally of finite type is locally of finite type over the residue
field. -/
private theorem locallyOfFiniteType_fiberToSpecResidueField {Y S : Scheme.{u}} (g : Y ⟶ S)
    [LocallyOfFiniteType g] (s : S) : LocallyOfFiniteType (g.fiberToSpecResidueField s) :=
  inferInstanceAs <|
    LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd g (S.fromSpecResidueField s))

end DCAG.RelativeAssassin

end
