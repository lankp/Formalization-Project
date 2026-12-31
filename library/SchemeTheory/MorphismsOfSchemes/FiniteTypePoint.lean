/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteTypePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms of finite type at a point, and finite type points

A morphism of schemes is of finite type at a point if the ring map induced on suitable affine open
neighbourhoods of the point and of its image is of finite type. A point `s` of a scheme `S` is a
*finite type point* if the morphism `Spec κ(s) ⟶ S` is of finite type. As in Mathlib, a morphism of
finite type is one with the two properties `AlgebraicGeometry.LocallyOfFiniteType` and
`AlgebraicGeometry.QuasiCompact`.

## Main definitions

* `AlgebraicGeometry.finiteTypeAt`: a morphism of schemes is of finite type at a point.
* `AlgebraicGeometry.IsFiniteTypePoint`: a point is a finite type point.

## References

* [Stacks Project, Tag 01T1](https://stacks.math.columbia.edu/tag/01T1)
* [Stacks Project, Tag 02J1](https://stacks.math.columbia.edu/tag/02J1)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes is of finite type at `x` if it induces a finite-type ring map on
some affine open neighbourhood of `x` mapping into an affine open of the target. -/
@[stacks 01T1 "part (1)", ega "IV 1.3.2" "finite type at x"]
def finiteTypeAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1) (hVU : V.1 ≤ f ⁻¹ᵁ U.1),
    (f.appLE U V hVU).hom.FiniteType

/-- A morphism locally of finite type is of finite type at every point. -/
theorem finiteTypeAt_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (x : X) : finiteTypeAt f x := by
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).2
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU, f.finiteType_appLE hU hV hVU⟩

add_to_stacks 01T1 "part (2), and the local finite-type condition in part (3)"
  AlgebraicGeometry.LocallyOfFiniteType
add_to_sga "3 VIB 1.3" AlgebraicGeometry.LocallyOfFiniteType
add_to_sga "4 Vbis 5.2.0" "partial" AlgebraicGeometry.LocallyOfFiniteType
add_to_ega "I 6.3.1" "partial" AlgebraicGeometry.LocallyOfFiniteType
add_to_ega "I 6.6.2" AlgebraicGeometry.LocallyOfFiniteType
add_to_ega "IV 1.3.2" AlgebraicGeometry.LocallyOfFiniteType
add_to_stacks 06LG "locally algebraic k-scheme, and the local half of algebraic k-scheme"
  AlgebraicGeometry.LocallyOfFiniteType

add_to_stacks 01T1 "the quasi-compact condition in part (3)" AlgebraicGeometry.QuasiCompact
add_to_sga "1 XIII 1.5" AlgebraicGeometry.QuasiCompact
add_to_sga "4 Vbis 4.2.0" "partial" AlgebraicGeometry.QuasiCompact
add_to_sga "6 II 3.0" AlgebraicGeometry.QuasiCompact
add_to_sga "7 VII 1.3.8" "partial" AlgebraicGeometry.QuasiCompact
add_to_ega "0 9.1.1" "special case" AlgebraicGeometry.QuasiCompact
add_to_ega "I 6.6.1" AlgebraicGeometry.QuasiCompact
add_to_ega "IV 1.1.1" AlgebraicGeometry.QuasiCompact
add_to_stacks 06LG "the quasi-compact half of algebraic k-scheme" AlgebraicGeometry.QuasiCompact

/-- A point `s` of a scheme `S` is a finite type point if the canonical morphism
`Spec(κ(s)) ⟶ S` is of finite type. -/
@[stacks 02J1 "finite_type_point"]
public abbrev IsFiniteTypePoint {S : AlgebraicGeometry.Scheme.{u}} (s : S) : Prop :=
  AlgebraicGeometry.LocallyOfFiniteType (S.fromSpecResidueField s) ∧
    AlgebraicGeometry.QuasiCompact (S.fromSpecResidueField s)

end AlgebraicGeometry
