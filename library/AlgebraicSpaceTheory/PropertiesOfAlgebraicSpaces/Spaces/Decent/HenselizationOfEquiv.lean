/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/EtaleLocalRingChartHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange

/-!
# Henselizations and isomorphisms

## Main results

* `IsLocalRing.IsHenselization.of_algEquiv`: a henselization with respect to an extension of the
  residue field is one with respect to every isomorphic extension.
* `IsLocalRing.IsHenselization.of_ringEquiv`: a ring isomorphic to a henselization is one.
-/

public section

open IsLocalRing

universe u v w

namespace IsLocalRing.IsHenselization

/-- Let $R$ be a local ring with residue field $k$. A henselization of $R$ with respect to an
extension $L/k$ is one with respect to every extension isomorphic to $L$. -/
theorem of_algEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {L' : Type w} [Field L'] [Algebra (ResidueField R) L']
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R L Rh] (φ : L' ≃ₐ[ResidueField R] L) :
    IsHenselization R L' Rh where
  henselian := IsHenselization.henselian (R := R) (L := L) (Rh := Rh)
  ind_etale := IsHenselization.ind_etale (R := R) (L := L) (Rh := Rh)
  exists_residueFieldEquiv := by
    obtain ⟨e, he⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := L) (Rh := Rh)
    refine ⟨φ.toRingEquiv.trans e, fun y ↦ ?_⟩
    change e (φ (algebraMap (ResidueField R) L' (residue R y))) = _
    rw [φ.commutes]
    exact he y

/-- A ring isomorphic over $R$ to a henselization of $R$ is a henselization of $R$. -/
theorem of_ringEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh] [IsHenselization R L Rh]
    {Rh' : Type*} [CommRing Rh'] [IsLocalRing Rh'] [Algebra R Rh'] (ψ : Rh ≃+* Rh')
    (hψ : ∀ r : R, ψ (algebraMap R Rh r) = algebraMap R Rh' r) :
    IsHenselization R L Rh' := by
  have : HenselianLocalRing Rh := IsHenselization.henselian (R := R) (L := L) (Rh := Rh)
  have hloc : IsLocalHom (ψ : Rh →+* Rh') := IsLocalHom.of_surjective _ ψ.surjective
  refine ⟨HenselianLocalRing.of_ringEquiv ψ,
    DCAG.indEtale_of_equiv (RingEquiv.refl R) ψ hψ
      (IsHenselization.ind_etale (R := R) (L := L) (Rh := Rh)), ?_⟩
  obtain ⟨e, he⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := L) (Rh := Rh)
  refine ⟨e.trans (ResidueField.mapEquiv (ψ : Rh ≃+* Rh')), fun y ↦ ?_⟩
  change ResidueField.mapEquiv (ψ : Rh ≃+* Rh') (e _) = _
  rw [he y]
  change ResidueField.map (ψ : Rh →+* Rh') (residue Rh (algebraMap R Rh y)) = _
  rw [ResidueField.map_residue]
  exact congrArg (residue Rh') (hψ y)

end IsLocalRing.IsHenselization
