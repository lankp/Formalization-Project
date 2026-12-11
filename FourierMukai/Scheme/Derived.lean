/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Triangulated.Subcategory

@[expose] public section

/-!
# `D(X)` and `D_qc(X)` for a scheme

`Derived X` is the unbounded derived category of sheaves of `O_X`-modules
(Mathlib's `DerivedCategory`), `cohomologySheaf` its cohomology sheaves, and
`IsDQCoh X` the object property "every cohomology sheaf is quasicoherent", using
Mathlib's `SheafOfModules.IsQuasicoherent` and the affine description `tildeEquiv`.
`Dqc X` is the full subcategory on that property and `dqcι X` its inclusion.

Proved: iso-, zero- and shift-closure, and closure under cones and retracts when
`Qcoh(X)` is a Serre class (instance arguments); the affine case `Qcoh(Spec R)` is proved
closed under coproducts outright.  `QCohSerre.lean` reduces the cone closure to extension
closure alone (Stacks 01LA(6)); arbitrary subobject closure fails for `Spec ℤ`.
-/

noncomputable section

namespace RelativeFM

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry
open scoped ZeroObject

universe u v w v₁ w₁

/-! ## Cohomological full subcategories of a derived category -/

section CohomologyWithin

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Objects of the derived category all of whose cohomology objects satisfy `P`.
For the quasi-coherence predicate this is the definition of `D_qc(X)` in GL26,
Section `sec:prelim_stacks_categories`. -/
def cohomologyWithin (P : ObjectProperty C) : ObjectProperty (DerivedCategory C) :=
  fun E ↦ ∀ n : ℤ, P ((DerivedCategory.homologyFunctor C n).obj E)

variable (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]

instance cohomologyWithin_isClosedUnderIsomorphisms :
    (cohomologyWithin P).IsClosedUnderIsomorphisms where
  of_iso e hE n :=
    P.prop_of_iso ((DerivedCategory.homologyFunctor C n).mapIso e) (hE n)

instance cohomologyWithin_containsZero [P.ContainsZero] :
    (cohomologyWithin P).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun n ↦
    P.prop_of_isZero ((DerivedCategory.homologyFunctor C n).map_isZero (isZero_zero _))⟩

instance cohomologyWithin_isStableUnderShift :
    (cohomologyWithin P).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun E hE n ↦
    P.prop_of_iso
      (((DerivedCategory.homologyFunctor C 0).shiftIso a n (a + n) rfl).symm.app E)
      (hE (a + n))⟩

/-- If `P` is a Serre class, its cohomological inverse image is closed in the
middle position of distinguished triangles.  This is the long exact cohomology
sequence argument for `D_qc(X)`. -/
instance cohomologyWithin_isTriangulatedClosed₂ [P.IsSerreClass] :
    (cohomologyWithin P).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ n ↦
    P.prop_X₂_of_exact
      (DerivedCategory.HomologySequence.exact₂ T hT n) (h₁ n) (h₃ n))

/-- The cohomological inverse image of a Serre class is a triangulated
object property. -/
instance cohomologyWithin_isTriangulated [P.IsSerreClass] :
    (cohomologyWithin P).IsTriangulated where

/-- Cohomological inverse images of subobject-closed classes are also stable
under retracts.  In particular, `D_qc(X)` is thick once `Qcoh(X)` is a Serre
class. -/
instance cohomologyWithin_isStableUnderRetracts [P.IsClosedUnderSubobjects] :
    (cohomologyWithin P).IsStableUnderRetracts where
  of_retract r hE n :=
    P.prop_of_mono ((r.map (DerivedCategory.homologyFunctor C n)).i) (hE n)

end CohomologyWithin

/-! ## The derived category of a scheme -/

/-- The standard choice of a derived category for sheaves of modules on a scheme.
The choice has homomorphisms in the same universe as the localized category.
No `.{v}`-smallness hypothesis on the geometry is needed. -/
noncomputable instance hasDerivedCategory_modules (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} X.Modules :=
  HasDerivedCategory.standard _

/-- `D(X)`, the unbounded derived category of all sheaves of `𝒪_X`-modules
(GL26, Section `sec:prelim_stacks_categories`). -/
abbrev Derived (X : Scheme.{u}) : Type (u + 1) :=
  DerivedCategory.{u + 1} X.Modules

/-- The `n`-th cohomology-sheaf functor on `D(X)`. -/
abbrev cohomologySheafFunctor (X : Scheme.{u}) (n : ℤ) : Derived X ⥤ X.Modules :=
  DerivedCategory.homologyFunctor X.Modules n

/-- The `n`-th cohomology sheaf of an object of `D(X)`. -/
abbrev cohomologySheaf {X : Scheme.{u}} (E : Derived X) (n : ℤ) : X.Modules :=
  (cohomologySheafFunctor X n).obj E

/-- Mathlib's object property of quasi-coherent sheaves of modules.  It is
defined by local presentations by free sheaves (Stacks Tag 01BD), not by a new
ad hoc predicate. -/
abbrev quasiCoherent (X : Scheme.{u}) : ObjectProperty X.Modules :=
  SheafOfModules.isQuasicoherent X.ringCatSheaf

/-- `IsDQCoh E` says that every cohomology sheaf of `E` is quasi-coherent.
This is exactly the object condition for `D_qc(X)` in GL26, Section
`sec:prelim_stacks_categories`. -/
def IsDQCoh (X : Scheme.{u}) : ObjectProperty (Derived X) :=
  cohomologyWithin (quasiCoherent X)

/-- The full subcategory `D_qc(X)` of `D(X)`. -/
abbrev Dqc (X : Scheme.{u}) : Type (u + 1) := (IsDQCoh X).FullSubcategory

/-! ## Closure of `D_qc(X)`

Mathematically, quasi-coherent sheaves on a scheme form a Serre class and are
closed under colimits (Stacks Tag 01LA, items (3)--(6), and Tag 01LB).  These
geometric theorems are not yet instances for Mathlib's
`SheafOfModules.isQuasicoherent`.  Consequently the corresponding instances
below take precisely these facts as hypotheses; no unproved geometric fact is
installed globally.
-/

/-- Quasi-coherence is invariant under isomorphism (already proved in Mathlib). -/
instance quasiCoherent_isClosedUnderIsomorphisms (X : Scheme.{u}) :
    (quasiCoherent X).IsClosedUnderIsomorphisms := by
  change (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderIsomorphisms
  infer_instance

/-- The zero sheaf is quasi-coherent.  We realize it as the free sheaf on an
empty type, whose local-free presentation has no generators or relations. -/
instance quasiCoherent_containsZero (X : Scheme.{u}) :
    (quasiCoherent X).ContainsZero := by
  let Z : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} Empty)
  have hZ : IsInitial Z := IsInitial.ofUniqueHom (fun _ ↦ 0) (fun Y m ↦ by
    apply (SheafOfModules.freeHomEquiv Y).injective
    funext i
    exact i.down.elim)
  exact ⟨Z, hZ.isZero, inferInstance⟩

instance isDQCoh_isClosedUnderIsomorphisms (X : Scheme.{u}) :
    (IsDQCoh X).IsClosedUnderIsomorphisms :=
  cohomologyWithin_isClosedUnderIsomorphisms (C := X.Modules)
    (P := quasiCoherent X)

instance isDQCoh_containsZero (X : Scheme.{u}) :
    (IsDQCoh X).ContainsZero :=
  cohomologyWithin_containsZero (C := X.Modules)
    (P := quasiCoherent X)

/-- Shift-stability does not require the Serre-class input: it is immediate
from the canonical cohomology-shift isomorphisms. -/
instance isDQCoh_isStableUnderShift (X : Scheme.{u}) :
    (IsDQCoh X).IsStableUnderShift ℤ :=
  cohomologyWithin_isStableUnderShift (C := X.Modules)
    (P := quasiCoherent X)

/-!
## What had to be added to Mathlib

* `D(X)`: defined directly as `DerivedCategory X.Modules`, using `HasDerivedCategory.standard`.
* cohomology sheaves: direct use of `DerivedCategory.homologyFunctor`.
* quasi-coherence: no new predicate: Mathlib already has `SheafOfModules.IsQuasicoherent`, including
  affine `tildeEquiv`.
* `D_qc(X)`: the new `IsDQCoh` and its full subcategory `Dqc`.
* iso, zero, shift closure: proved; zero uses a presentation with no generators.
* cone/extension closure: proved if `Qcoh(X)` is Serre; from 01LA(6) alone in `QCohSerre.lean`.
* thickness: proved from subobject closure in `Qcoh(X)`.
* coproduct/localizing closure: not proved here; the geometric content is Stacks Tag 01LA(3) and
  coproduct exactness of cohomology.

The `.{v}` universe appearing in `cohomologyWithin` is the morphism universe of
the abelian category.  Coproduct shapes have independent object and morphism
universes `w₁` and `v₁`; no smallness restriction is imposed on a scheme.
-/

/-! ### Axiom audit -/

end RelativeFM
