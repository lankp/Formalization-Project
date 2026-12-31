/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/BoundedBelowSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.DerivedCategories.Duality.CompactGeneration.HomologyDirectSums

/-!
# A bounded below complex over a category with no `Ext²` is the sum of its cohomologies

Let `𝒜` be a Grothendieck abelian category with `Ext²_𝒜(B, A) = 0` for all objects `A`, `B`
(for instance modules over a Dedekind domain, such as `ℤ`). Then every object `M` of `D(𝒜)`
whose cohomology vanishes below `b` is isomorphic to a countable direct sum
`⨁_{n ≥ 0} A_n[-(b + n)]` of objects of `𝒜` placed in single degrees.

This extends the bounded case,
`DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_two_eq_zero`
([Stacks, Tag 0EWX]), to bounded below objects. For each `i ≥ b` the bounded case, applied to the
truncation `τ_{≤ i}M`, produces a morphism `H^i(τ_{≤ i}M)[-i] ⟶ τ_{≤ i}M ⟶ M` which is an
isomorphism on `H^i`; the sum of these morphisms is an isomorphism on every `H^d`, cohomology
commuting with direct sums in `D(𝒜)`, hence an isomorphism.

## References

* [Stacks Project, Tag 0EWX](https://stacks.math.columbia.edu/tag/0EWX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' w'' v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

/-- An object placed in degree `j ≠ i` has no cohomology in degree `i`. -/
private theorem isZero_homologyFunctor_obj_singleFunctor_obj_aux (A : C) {i j : ℤ}
    (hij : j ≠ i) : IsZero ((homologyFunctor C i).obj ((singleFunctor C j).obj A)) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact isZero_of_isLE _ j i hlt
  · exact isZero_of_isGE _ j i hgt

variable [HasExt.{w''} C]

omit [HasExt C] in
/-- In a degree in which an object placed in degree `j ≠ i` has no cohomology. -/
theorem isZero_homologyFunctor_obj_singleFunctor_obj (A : C) {i j : ℤ} (hij : j ≠ i) :
    IsZero ((homologyFunctor C i).obj ((singleFunctor C j).obj A)) :=
  isZero_homologyFunctor_obj_singleFunctor_obj_aux A hij

end DerivedCategory
