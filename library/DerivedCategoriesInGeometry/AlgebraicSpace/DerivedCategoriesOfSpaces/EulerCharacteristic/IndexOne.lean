/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Preliminaries.Tags.Attribute
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldSpaceRingHom
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ClosedImmersionCoherentEquivalence
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceClosedPoint
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceFactorization
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.ClosedPoint
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Isomorphism

/-!
# Spaces of index one over an algebraically closed field

A nonempty proper algebraic space over an algebraically closed field has index `1`.  The residue
fields of the closed points of a Noetherian algebraic space locally of finite type over an
algebraically closed field are algebraically closed.

## Main results

* `DCAG.AlgebraicSpace.hasFibreIndexOne_of_eulerIndex_pullback_snd`: the index of a fibre
  after a change of the base.
* `DCAG.AlgebraicSpace.eulerIndex_eq_one_of_isAlgClosed`: the index of a nonempty proper
  space over an algebraically closed field.
* `DCAG.AlgebraicSpace.isAlgClosed_carrier_of_isClosedPt`: the residue field of a closed point of a
  Noetherian algebraic space locally of finite type over an algebraically closed field is
  algebraically closed, the example in [Lan26m, Proposition A.11 (a)].

## References

* [Lan26m] P. Lank, Lemma 3.8 and Proposition A.11.
* [Stacks] The Stacks Project, Tags 00FV, 0AHB.

## Tags

Euler characteristic, index, algebraically closed field
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {P Q X Y : AlgebraicSpaces B S hS}

/-- The index of a fibre is computed after a change of the base: if a monomorphism `Spec κ ⟶ X`
factors through a morphism `g : X' ⟶ X`, then the fibre of `f : Y ⟶ X` over it is the fibre of
`Y ×_X X' ⟶ X'`. -/
theorem hasFibreIndexOne_of_eulerIndex_pullback_snd {f : Y ⟶ X} (hf : IsProperHom f)
    {X' : AlgebraicSpaces B S hS} (g : X' ⟶ X) (r : Representative X')
    [hm : Mono (r.hom ≫ g).hom]
    (h : eulerIndex (pullback.snd (pullback.snd f g) r.hom) = 1) :
    HasFibreIndexOne f (ptsMap g r.point) := by
  let d : fieldSpace hS r.contained r.toBase ⟶ X' := r.hom
  have hr : (ofHom (d ≫ g)).hom = d ≫ g := hom_ofHom _
  refine ⟨ofHom (d ≫ g), ?_, by rwa [hr], ?_⟩
  · refine (ptsMap_tautological (d ≫ g)).symm.trans ?_
    rw [BaseChange.ptsMap_comp_apply, BaseChange.ptsMap_hom_eq]
  · have key {c : fieldSpace hS r.contained r.toBase ⟶ X} (hc : c = d ≫ g) :
        eulerIndex (pullback.snd f c) = 1 := by
      rw [hc, ← eulerIndex_pullback_snd_pullback_snd hf g d]
      exact h
    exact key hr

/-- A morphism of spectra of fields that induces a bijection of the fields is an isomorphism. -/
private theorem isIso_of_bijective_fieldSpaceRingHom {L : Type u} [Field L]
    {hL : B.Contains (Spec (.of L))} {τ : Spec (.of L) ⟶ S}
    (g : fieldSpace hS hL τ ⟶ fieldSpace hS hk σ)
    (h : Function.Bijective (fieldSpaceRingHom g)) : IsIso g := by
  have h1 : IsIso (CommRingCat.ofHom (fieldSpaceRingHom g)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 h
  have h2 : IsIso ((BigFppfOver.toScheme B S hS).map (Yoneda.fullyFaithful.preimage g.hom)) := by
    rw [← specMap_fieldSpaceRingHom]
    infer_instance
  have h3 : IsIso (Yoneda.fullyFaithful.preimage g.hom) :=
    have h5 : IsIso (B.inclusion.map ((Over.forget _).map
      (Yoneda.fullyFaithful.preimage g.hom))) := h2
    have : IsIso ((Over.forget _).map (Yoneda.fullyFaithful.preimage g.hom)) :=
      isIso_of_fully_faithful B.inclusion _
    isIso_of_reflects_iso _ (Over.forget _)
  have h4 : IsIso ((ObjectProperty.ι _).map g) := by
    change IsIso g.hom
    rw [← Yoneda.fullyFaithful.map_preimage g.hom]
    infer_instance
  exact isIso_of_fully_faithful (ObjectProperty.ι _) g

/-- A nonempty proper algebraic space over an algebraically closed field has index `1`. -/
theorem eulerIndex_eq_one_of_isAlgClosed [IsAlgClosed k] {f : P ⟶ fieldSpace hS hk σ}
    [Nonempty (Pts P)] (hf : IsProperHom f) : eulerIndex f = 1 := by
  obtain ⟨y, hy⟩ := exists_isClosedPt_of_isProperHom hf
  obtain ⟨x, hx, hm, -⟩ := (isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf).1 y
  have : Mono (Representative.hom x).hom := hm
  obtain ⟨-, hfin⟩ := isClosedImmersion_and_finite_of_isClosedPt hf hy (x := x) hx
  let g : fieldSpace hS x.contained x.toBase ⟶ fieldSpace hS hk σ := Representative.hom x ≫ f
  let := (fieldSpaceRingHom g).toAlgebra
  have : Module.Finite k x.carrier := hfin
  have := isIso_of_bijective_fieldSpaceRingHom g
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := x.carrier))
  exact eulerIndex_eq_one_of_section hf (inv g ≫ Representative.hom x)
    ((Category.assoc _ _ _).trans (IsIso.inv_hom_id g))

/-- **Proposition A.11 (a)** (`prop:index-tests-closed`), the example: let `X` be a Noetherian
algebraic space locally of finite type over an algebraically closed field `k`, given by `g : X ⟶
Spec k`, and `x` a closed point of `X`.  Then the residue field of `x` is algebraically closed; it
is isomorphic to `k`.

Source statement: "[...] the residue field $\kappa(x)$ is algebraically closed (e.g. if $X$ is of
finite type over an algebraically closed field and $x$ is a closed point)". -/
@[paper Lan26m "prop:index-tests-closed" "(example)"]
theorem isAlgClosed_carrier_of_isClosedPt [IsAlgClosed k] (hX : IsNoetherianSpace X)
    {g : X ⟶ fieldSpace hS hk σ} (hg : IsLocallyOfFiniteType B S hS g.hom) {x : Pts X}
    (hx : IsClosedPt x) {r : Representative X} (hr : r.Represents x) [hm : Mono r.hom.hom] :
    IsAlgClosed r.carrier := by
  have hres := isResidualSpaceAt_fieldMorphism_of_mono B S hS x r hr hm
  have hp : IsClosedImmersion B S hS r.hom.hom :=
    (hres.isClosed_singleton_iff_isClosedImmersion B S hS X.2 hX.2.2).1 hx
  have hfin := finite_of_isClosedImmersion_fieldSpace (hL := r.contained) (τ := r.toBase) hg hp
  let := (fieldSpaceRingHom (hL := r.contained) (τ := r.toBase) (r.hom ≫ g)).toAlgebra
  have : Module.Finite k r.carrier := hfin
  exact .of_ringEquiv k r.carrier (.ofBijective (algebraMap k r.carrier)
    IsAlgClosed.algebraMap_bijective_of_isIntegral)

end DCAG.AlgebraicSpace
