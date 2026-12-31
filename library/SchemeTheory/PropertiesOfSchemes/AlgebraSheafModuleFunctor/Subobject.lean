/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraSheafModuleFunctor/Subobject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.RingTheory.RingHom.FiniteType
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebra.Basic

/-!
# The subalgebra of a monomorphism

If `B ⟶ A` is a monomorphism of sheaves of algebras and `B` is quasi-coherent and of finite type,
then so is the subobject of `A` that it represents.

## Main definitions

* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.ofMono`: this subobject, as an object of
  `FiniteTypeSubalgebra A`.

## References

* [The Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubalgebras

variable {X : Scheme.{u}} {A B : AlgebraSheaf X}

section Representative

variable (i : B ⟶ A) [Mono i]

/-- The subobject of a monomorphism with quasi-coherent source is quasi-coherent. -/
theorem isQuasicoherent_mk (hB : B.IsQuasicoherent) :
    ((Subobject.mk i : Subobject A) : AlgebraSheaf X).IsQuasicoherent :=
  AlgebraSheaf.isQuasicoherent_of_iso (Subobject.underlyingIso i).symm hB

/-- The subobject of a monomorphism with source of finite type is of finite type. -/
theorem isFiniteType_mk (hB : B.IsFiniteType) :
    ((Subobject.mk i : Subobject A) : AlgebraSheaf X).IsFiniteType :=
  isFiniteType_of_iso (Subobject.underlyingIso i).symm hB

/-- The quasi-coherent subalgebra of finite type of a monomorphism whose source is quasi-coherent
and of finite type. -/
def ofMono (hqc : B.IsQuasicoherent) (hft : B.IsFiniteType) : FiniteTypeSubalgebra A :=
  ⟨Subobject.mk i, isQuasicoherent_mk i hqc, isFiniteType_mk i hft⟩

/-- The subobject of `ofMono i` is that of `i`. -/
@[simp]
theorem ofMono_obj (hqc : B.IsQuasicoherent) (hft : B.IsFiniteType) :
    (ofMono i hqc hft).obj = Subobject.mk i :=
  rfl

end Representative

end DCAG.AlgebraicGeometry.FiniteTypeSubalgebras
