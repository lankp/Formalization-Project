/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/ProperSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic

/-!
# Proper support of a finite type quasi-coherent module

Let `f : X ⟶ S` be a morphism of schemes which is locally of finite type and let `F` be a
quasi-coherent `O_X`-module of finite type. The support of `F` is a closed subset of `X`, so it
makes sense to ask that it be proper over `S` in the sense of
`AlgebraicGeometry.IsProperOver`. This file shows that this holds exactly when the
scheme-theoretic support of `F` is proper over `S`, and exactly when `F` is the direct image of
a quasi-coherent module of finite type on *some* closed subscheme of `X` proper over `S`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isProperOver_supp_iff_isProper_schemeTheoreticSupport`:
  the support of `F` is proper over `S` if and only if its scheme-theoretic support is.

## Implementation notes

The two results are the two halves of the three-way equivalence of [Stacks, Tag 0CYS]: the
first is conditions (1) and (2), the second is conditions (2) and (3).

Condition (1) speaks about the reduced induced structure on the support, condition (2) about the
scheme-theoretic support. These are two closed subscheme structures on the same closed subset,
by `AlgebraicGeometry.Scheme.Modules.supp_eq_support_schemeTheoreticSupport`, so the comparison
of closed subscheme structures from [Stacks, Tag 0CYL] identifies the two conditions. For
condition (3) the forward implication is the existence of a descent of `F` to its
scheme-theoretic support, and the converse uses minimality of the scheme-theoretic support
together with the fact that a closed subset of a proper closed subset is proper
([Stacks, Tag 0CYN]).

Equality `(Z → X)_* G = F` of the source is expressed as `Nonempty (… ≅ F)`, an isomorphism of
`O_X`-modules without a chosen name, since equality of objects of the category of modules is
not the right notion.

## References

* [Stacks Project, Tag 0CYS](https://stacks.math.columbia.edu/tag/0CYS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
  (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

/-- The support of a quasi-coherent module of finite type is proper over the base if and only if
its scheme-theoretic support is proper over the base. -/
@[stacks 0CYS "conditions (1) and (2)"]
public theorem isProperOver_supp_iff_isProper_schemeTheoreticSupport :
    IsProperOver f ⟨SheafOfModules.supp F, SheafOfModules.isClosed_supp F⟩ ↔
      IsProper ((schemeTheoreticSupport F).subschemeι ≫ f) := by
  have hsupp : (schemeTheoreticSupport F).support =
      (⟨SheafOfModules.supp F, SheafOfModules.isClosed_supp F⟩ : Closeds X) :=
    Closeds.ext (supp_eq_support_schemeTheoreticSupport F).symm
  exact ⟨fun h ↦ (exists_isProper_iff_forall_isProper f _).1
      ((isProperOver_iff_exists_isProper f _).1 h) _ hsupp,
    fun h ↦ (isProperOver_iff_exists_isProper f _).2 ⟨_, hsupp, h⟩⟩

end AlgebraicGeometry.Scheme.Modules

end
