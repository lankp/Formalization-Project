/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Preliminaries.SetTheory.Cutoff

/-!
# The spectrum of a finite field extension as an algebraic space

For a finite extension `L/k` of fields with `Spec k` in the site, `Spec L` is again an object of the
site, with its morphism to `Spec k`.  The API is in
`library/AlgebraicSpaceTheory/AlgebraicSpacesOverFields/FieldExtension.lean`.

## Main definitions

* `DCAG.AlgebraicSpace.extensionSpace`, `…extensionHom`: the algebraic space `Spec L` over
  the base and the morphism `Spec L ⟶ Spec k`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Corollary 6.3.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace


variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)
  (L : Type u) [Field L] [Algebra k L] [Module.Finite k L]

/-- The spectrum of a finite extension `L` of `k`, as an object of the site over `S`: it lies in the
site because it is finite over `Spec k`.  An abbreviation, so that it is a `fieldObject`. -/
abbrev extensionObject : BigFppfOver B S hS :=
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  fieldObject hS (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) hk)
    (Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ σ)

/-- The spectrum of a finite extension `L` of `k`, as an algebraic space over the base.  An
abbreviation, so that it is AxiomMath's `yonedaSpace`. -/
abbrev extensionSpace : AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (extensionObject hk σ L)

/-- The morphism `Spec L ⟶ Spec k` of the site, for a finite extension `L` of `k`.  An abbreviation,
so that it is this morphism of schemes. -/
abbrev extensionObjectHom : extensionObject hk σ L ⟶ fieldObject hS hk σ :=
  Over.homMk ⟨Spec.map (CommRingCat.ofHom (algebraMap k L))⟩ rfl

/-- The morphism `Spec L ⟶ Spec k` of algebraic spaces, for a finite extension `L` of `k`.  An
abbreviation, so that lemmas on represented morphisms apply. -/
abbrev extensionHom : extensionSpace (hS := hS) hk σ L ⟶ fieldSpace hS hk σ :=
  representedSpaceMap B S hS (extensionObjectHom hk σ L)

end DCAG.AlgebraicSpace
