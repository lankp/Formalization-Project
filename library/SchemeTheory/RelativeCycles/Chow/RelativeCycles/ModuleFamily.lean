/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/ModuleFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# The family of cycles associated to a module

Let `f : X ⟶ S` be a morphism of schemes locally of finite type, let `r ≥ 0` be an integer, and
let `F` be a quasi-coherent `𝒪_X`-module of finite type. Write `F_s` for the pullback of `F` to
the scheme-theoretic fibre `X_s`, and assume `dim (Supp F_s) ≤ r` for every point `s` of `S`.

The fibre `X_s` is locally of finite type over the residue field `κ(s)`, hence locally
Noetherian, so `F_s` — quasi-coherent and of finite type, both properties being stable under
pullback — is coherent. The dimension assumption says exactly that the support of `F_s` has
delta-dimension at most `r` for the Chow situation on `Spec κ(s)`, so the cycle `[F_s]_r` is
defined on every fibre, and `s ↦ [F_s]_r` is a family of `r`-cycles on the fibres of `X/S`:
the family `[F/X/S]_r`.

## Main results

* `DCAG.Chow.fiberModule_isCoherent` — `F_s` is coherent.

## Implementation notes

The delta-dimension bound is deduced pointwise. By
`DCAG.Chow.schemeDeltaDimension_reducedSupport_le_iff` it suffices to bound the relative
dimension at each point `x` of `Supp F_s`, and that bound is Stacks 02QO applied to the integral
closed subscheme `closure {x}` of the fibre: its dimension is the relative dimension at `x`, and
it is contained in the closed set `Supp F_s`, whose dimension is at most `r` by hypothesis. No
separate argument is needed when the support is empty, where the bound is the empty supremum.

The base of the Chow situation on a residue field is the spectrum of a field, which is a
Jacobson space; the instance is supplied where it is used rather than imported, since the
module that registers it globally also carries the whole projective-line tower.

## References

* [Stacks Project, Tag 0H4Q](https://stacks.math.columbia.edu/tag/0H4Q)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

variable {X S : Scheme.{u}}

/-- The scheme-theoretic fibre of a morphism locally of finite type is locally of finite type
over the residue field of the point it lies over, being the base change of that morphism along
`Spec κ(s) ⟶ S`. -/
@[ega "I 6.4.11" "partial"]
instance fiberToSpecResidueField_locallyOfFiniteType (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) :
    LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField s)))

/-! ### The module on a fibre -/

/-- The pullback of a quasi-coherent module of finite type to a scheme-theoretic fibre of a
morphism locally of finite type is coherent: the fibre is locally of finite type over the
residue field of the point it lies over, hence locally Noetherian, and quasi-coherence
(Stacks 01BG) and finite type (Stacks 01B6) are both stable under pullback. -/
instance fiberModule_isCoherent (f : X ⟶ S) [LocallyOfFiniteType f] (F : X.Modules)
    [F.IsFiniteType] [F.IsQuasicoherent] (s : S) :
    ((Scheme.Modules.pullback (f.fiberι s)).obj F).IsCoherent :=
  have : IsLocallyNoetherian (f.fiber s) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField s)
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

end DCAG.Chow

end
