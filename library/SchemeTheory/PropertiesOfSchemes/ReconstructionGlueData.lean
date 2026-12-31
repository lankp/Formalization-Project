/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/ReconstructionGlueData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Basic
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Grothendieck
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.LinearAlgebra.Matrix.Dual
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Exactness
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# The descent datum assembled from the local functors of Gabriel–Rosenberg reconstruction

Let `X` and `Y` be quasi-compact and quasi-separated schemes and let
`e : QCoh(𝒪_X) ≌ QCoh(𝒪_Y)` be an equivalence.  Step 6 of [Stacks, Tag 0GPJ] produces, for a
quasi-compact open `U ⊆ X` and an open `V ⊆ Y` whose closed complements are matched by `e`, an
equivalence `QCoh(𝒪_U) ≌ QCoh(𝒪_V)`; combined with restriction to `U` this gives a functor
`QCoh(𝒪_X) ⥤ QCoh(𝒪_V)` for each such pair.  Step 3 then has to glue the functors obtained from
a *family* of such pairs into a single functor out of `QCoh(𝒪_X)` over `Y`.

This file assembles the descent datum that
`DCAG.AlgebraicGeometry.ModuleFunctorDescent.FunctorGlueData` consumes, for a family of pairs
`(U i, V i)`.  The `i`-th local functor is

`M ↦ (e (((U i).ι)_* (M|_{U i})))|_{V i}`,

that is: the explicit bottom functor `AlgebraicGeometry.restrictionSquareFunctor` of step 6
precomposed with restriction to `U i`, read as a sheaf of `𝒪_{V i}`-modules.  The comparison over
an open `W` of `Y` contained in `V i` and in `V j` is

`(η j)|_W ∘ ((η i)|_W)⁻¹`,  where  `η i := e ((quasicoherentRestrictionUnit (U i).ι).app M)`,

both factors being invertible on the sections over `W` by
`AlgebraicGeometry.isIso_app_map_unit_of_le`.  Because every leg is built from the *same* module
`e M` by one of these maps, the cocycle condition telescopes.

## Main results

* `AlgebraicGeometry.ReconstructionGlue.isIso_restrictAdjunctionUnit_app` — the unit of the
  restriction–pushforward adjunction is invertible on the sections over an open contained in the
  image of the open immersion.

## Implementation notes

**Transitions are indexed by opens of the ambient scheme.**  A transition is indexed by an open `W`
of the *ambient* scheme `Y` together with two containments `W ≤ V i` and `W ≤ V j`, never by an
open of `V i ⊓ V j`; both its source and its target are modules over `𝒪_Y(W)`, so no transport
appears.  The cocycle condition is then literally the telescoping of
`chartCompare j ∘ (chartCompare i)⁻¹` with `chartCompare k ∘ (chartCompare j)⁻¹`, which is
`AlgebraicGeometry.ReconstructionGlue.transOf_trans`, one application of
`LinearEquiv.symm_apply_apply`.

**Why the comparison has two factors.**  The sections of `((V i).ι)_* ((chartFunctor i).obj M)`
over `W` are by definition the sections of `e (((U i).ι)_* (M|_{U i}))` over
`(V i).ι ''ᵁ ((V i).ι ⁻¹ᵁ W)`, an open *equal* to `W` but not definitionally so.  The second
factor `AlgebraicGeometry.ReconstructionGlue.chartUnit` is exactly the restriction map between
those two opens: it is the unit of `AlgebraicGeometry.Scheme.Modules.restrictAdjunction` for
`(V i).ι`, whose formula on sections is that restriction map, and it is invertible over
`W ≤ V i` because then the two opens agree.  Putting the identification inside the comparison
rather than beside it is what keeps the datum free of `eqToHom`.

**No `rw` on composites of these types.**  `AlgebraicGeometry.Scheme.Modules.restrictFunctor` is
not reducible, so a composite whose type mentions it is not type-correct at the `implicit`
transparency level and `rw [Category.assoc]` on it fails.  Every reassociation below is
therefore done in term mode, with `CategoryTheory.Category.assoc` and `congrArg`, and every
elementwise step goes through `AlgebraicGeometry.ReconstructionGlue.square_app_apply`.

**One spelling of the module category.**  The category of quasi-coherent modules is a full
subcategory of `SheafOfModules Y.ringCatSheaf`, while the descent machinery is stated for
`AlgebraicGeometry.Scheme.Modules`.  The two are the same category but not reducibly so, and
field notation resolves against the head symbol of a type, so the crossing is confined to
`AlgebraicGeometry.qcohUnderlying` and `AlgebraicGeometry.qcohUnderlyingHom`:
`AlgebraicGeometry.ReconstructionGlue.extendModules` is a hand-built functor whose object and
morphism assignments are those two abbreviations applied to
`AlgebraicGeometry.ReconstructionGlue.extendFunctor`, rather than a composite with
`CategoryTheory.ObjectProperty.ι`.

## References

* [Stacks Project, Proposition 56.6.6 (Tag 0GPJ)](https://stacks.math.columbia.edu/tag/0GPJ)
* [Stacks Project, Lemma 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules
universe u

namespace AlgebraicGeometry.ReconstructionGlue

/-! ### Linear equivalences from invertibility on one open -/

section Sections

variable {S : Scheme.{u}}

/-- **The unit of the restriction–pushforward adjunction is invertible on the sections over an
open contained in the image of the open immersion.**  On sections the unit is the restriction map
from `W` to `j (j⁻¹ W)` (`AlgebraicGeometry.Scheme.Modules.restrictAdjunction_unit_app_app`), and
for `W` inside the image of `j` those two opens are equal, so the map is the image under the
presheaf of an `eqToHom`. -/
theorem isIso_restrictAdjunctionUnit_app {Z : Scheme.{u}} (j : Z ⟶ S) [IsOpenImmersion j]
    (N : S.Modules) (W : S.Opens) (hW : W ≤ j.opensRange) :
    IsIso (((Scheme.Modules.restrictAdjunction j).unit.app N).app W) := by
  have hWeq : j ''ᵁ (j ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  have h2 : homOfLE (j.image_preimage_le W) = eqToHom hWeq := rfl
  rw [h2, eqToHom_op]
  exact CategoryTheory.Functor.map_isIso _ _

end Sections

end AlgebraicGeometry.ReconstructionGlue

end
