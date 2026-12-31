/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/ClosedSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import SchemeTheory.Schemes.Factorization

/-!
# The closed subspace of an ideal sheaf

Let `j : J ⟶ 𝒪_X` be a monomorphism of sheaves of modules on a locally ringed space `X`.  Its closed
subspace has the support of `𝒪_X / J` as underlying space, and `J` as ideal sheaf.

## Main definitions

* `DCAG.ClosedImmersion.quotientSupport`: the support of `𝒪_X / J`.
* `DCAG.ClosedImmersion.ClosedSubspaceData`: a closed subspace with ideal sheaf `J`.

## Main results

* `DCAG.ClosedImmersion.subsingleton_factorizations_closedSubspace`: a morphism to `X` has at most
  one factorization through the closed subspace.

## References

* [Stacks Project, Tag 01HN](https://stacks.math.columbia.edu/tag/01HN)
* [Stacks Project, Tag 01HP](https://stacks.math.columbia.edu/tag/01HP)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ClosedImmersion

variable (X : LocallyRingedSpace.{u})

/-- The support of `𝒪_X / J`: the points at which no local section of `J` has a unit as germ. -/
def quotientSupport (J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (j : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)) : Set X :=
  {x | ∀ (U : Opens X) (hx : x ∈ U) (s : J.val.obj (op U)),
    ¬ IsUnit (X.presheaf.germ U x hx (j.val.app (op U) s))}

/-- A closed subspace of `X` with ideal sheaf `J`: a closed immersion with image the support of
`𝒪_X / J`, and isomorphisms of its ideal sheaf with `J` and of its structure sheaf with `𝒪_X / J`,
which are compatible with the maps from and to `𝒪_X`. -/
structure ClosedSubspaceData (J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (j : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)) [Mono j] where
  /-- The closed subspace. -/
  space : LocallyRingedSpace.{u}
  /-- Its inclusion into `X`. -/
  inclusion : space ⟶ X
  /-- The inclusion is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion inclusion.toShHom
  /-- Its image is the support of the quotient. -/
  range_eq_support : Set.range inclusion.toHom.base = quotientSupport X J j
  /-- The ideal sheaf of the inclusion is canonically `J`. -/
  idealIso : J ≅ idealSheaf inclusion.toShHom
  /-- The isomorphism is compatible with the inclusions into the structure sheaf. -/
  idealIso_compat : idealIso.hom ≫ kernel.ι _ = j
  /-- The quotient structure sheaf is canonically the cokernel of `j`. -/
  quotientIso : cokernel j ≅
    (SheafOfModules.pushforward (structureSheafHom inclusion.toShHom)).obj
      (SheafOfModules.unit (structureSheafRing space.toRingedSpace))
  /-- The isomorphism is compatible with the quotient maps. -/
  quotientIso_compat : cokernel.π j ≫ quotientIso.hom =
    SheafOfModules.unitToPushforwardObjUnit (structureSheafHom inclusion.toShHom)

/-- The inclusion of the closed subspace is a closed immersion. -/
instance ClosedSubspaceData.instIsClosedImmersion
    {J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)}
    {j : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)} [Mono j]
    (D : ClosedSubspaceData X J j) : IsClosedImmersion D.inclusion.toShHom :=
  D.isClosedImmersion

/-- A morphism to `X` has at most one factorization through the closed subspace of `J`. -/
@[stacks 01HP "uniqueness"]
theorem subsingleton_factorizations_closedSubspace {X' Y : LocallyRingedSpace.{u}}
    (J : SheafOfModules.{u} (structureSheafRing X'.toRingedSpace))
    (j : J ⟶ SheafOfModules.unit (structureSheafRing X'.toRingedSpace)) [Mono j]
    (D : ClosedSubspaceData X' J j) (f : Y ⟶ X') :
    Subsingleton {g : Y ⟶ D.space // g ≫ D.inclusion = f} :=
  subsingleton_factorizations D.inclusion f

end DCAG.ClosedImmersion
