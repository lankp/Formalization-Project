/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/HenselizationTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import Preliminaries.Tags.StacksAttribute

/-!
# Henselizations and strict henselizations

A local ring `R` has a henselization `Rʰ` and a strict henselization `Rˢʰ`, for a given separable
closure of its residue field, in a tower `R → Rʰ → Rˢʰ`.

## Main definitions

* `IsLocalRing.HenselizationTower`: a tower `R → Rʰ → Rˢʰ` of a henselization and a strict
  henselization, with the identifications of the residue fields.
* `IsLocalRing.henselizationTower`: a chosen tower.

## References

* [Stacks Project, Tag 03QL](https://stacks.math.columbia.edu/tag/03QL)
-/

@[expose] public section

open IsLocalRing

universe u v

namespace IsLocalRing

/-- Chosen representatives of the henselization and strict henselization of a local ring,
together with their canonical flat local maps and compatible residue-field identifications. -/
structure HenselizationTower (R : Type u) [CommRing R] [IsLocalRing R]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep] where
  /-- The chosen henselization. -/
  henselization : Type u
  /-- The ring structure of the henselization. -/
  [henselizationCommRing : CommRing henselization]
  [henselizationIsLocalRing : IsLocalRing henselization]
  /-- The map from `R` to its henselization, as an algebra structure. -/
  [henselizationAlgebra : Algebra R henselization]
  [henselizationIsLocalHom : IsLocalHom (algebraMap R henselization)]
  [henselizationIsFlat : Module.Flat R henselization]
  [henselizationIsHenselization :
    IsLocalRing.IsHenselization R (ResidueField R) henselization]
  /-- The chosen strict henselization. -/
  strictHenselization : Type u
  /-- The ring structure of the strict henselization. -/
  [strictHenselizationCommRing : CommRing strictHenselization]
  [strictHenselizationIsLocalRing : IsLocalRing strictHenselization]
  /-- The map from `R` to its strict henselization, as an algebra structure. -/
  [strictHenselizationAlgebra : Algebra R strictHenselization]
  /-- The map from the henselization to the strict henselization, as an algebra structure. -/
  [henselizationAlgebraStrictHenselization : Algebra henselization strictHenselization]
  [isScalarTower : IsScalarTower R henselization strictHenselization]
  [strictHenselizationIsLocalHom :
    IsLocalHom (algebraMap henselization strictHenselization)]
  [strictHenselizationIsFlat : Module.Flat henselization strictHenselization]
  [strictHenselizationIsHenselization :
    IsLocalRing.IsHenselization R κsep strictHenselization]
  [strictHenselizationIsStrictlyHenselian :
    StrictlyHenselianLocalRing strictHenselization]
  /-- The identification `κ(R) ≃ κ(Rʰ)`. -/
  henselizationResidueEquiv : ResidueField R ≃+* ResidueField henselization
  /-- The residue identification for `Rʰ` is compatible with the structure map from `R`. -/
  henselizationResidueEquiv_residue (x : R) :
    henselizationResidueEquiv (residue R x) =
      residue henselization (algebraMap R henselization x)
  /-- The identification `κsep ≃ κ(Rˢʰ)`. -/
  strictHenselizationResidueEquiv : κsep ≃+* ResidueField strictHenselization
  /-- The residue identification for `Rˢʰ` is compatible with the extension `κ(R) → κsep`. -/
  strictHenselizationResidueEquiv_residue (x : R) :
    strictHenselizationResidueEquiv
        (algebraMap (ResidueField R) κsep (residue R x)) =
      residue strictHenselization (algebraMap R strictHenselization x)
  /-- The local `R`-algebra map from the henselization to the strict henselization is uniquely
  the map induced by the displayed algebra tower. -/
  canonicalMap_unique (f : henselization →ₐ[R] strictHenselization) (hf : IsLocalHom f) :
    f = IsScalarTower.toAlgHom R henselization strictHenselization

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {κsep : Type v} [Field κsep] [Algebra (ResidueField R) κsep]
  [IsSepClosure (ResidueField R) κsep]

/-- The ring structure on the henselization in a chosen tower. -/
instance HenselizationTower.instCommRingHenselization
    (T : HenselizationTower R κsep) : CommRing T.henselization :=
  T.henselizationCommRing

/-- The local-ring structure on the henselization in a chosen tower. -/
instance HenselizationTower.instIsLocalRingHenselization
    (T : HenselizationTower R κsep) : IsLocalRing T.henselization :=
  T.henselizationIsLocalRing

/-- The `R`-algebra structure on the henselization in a chosen tower. -/
instance HenselizationTower.instAlgebraHenselization
    (T : HenselizationTower R κsep) : Algebra R T.henselization :=
  T.henselizationAlgebra

/-- The structure map to the henselization in a chosen tower is local. -/
instance HenselizationTower.instIsLocalHomHenselization
    (T : HenselizationTower R κsep) : IsLocalHom (algebraMap R T.henselization) :=
  T.henselizationIsLocalHom

/-- The henselization in a chosen tower is flat over `R`. -/
instance HenselizationTower.instFlatHenselization
    (T : HenselizationTower R κsep) : Module.Flat R T.henselization :=
  T.henselizationIsFlat

/-- The henselization in a chosen tower has its characterizing henselization structure. -/
instance HenselizationTower.instIsHenselizationHenselization
    (T : HenselizationTower R κsep) :
    IsLocalRing.IsHenselization R (ResidueField R) T.henselization :=
  T.henselizationIsHenselization

/-- The henselization in a chosen tower is henselian. -/
instance HenselizationTower.instHenselianLocalRingHenselization
    (T : HenselizationTower R κsep) : HenselianLocalRing T.henselization :=
  T.henselizationIsHenselization.henselian

/-- The ring structure on the strict henselization in a chosen tower. -/
instance HenselizationTower.instCommRingStrictHenselization
    (T : HenselizationTower R κsep) : CommRing T.strictHenselization :=
  T.strictHenselizationCommRing

/-- The local-ring structure on the strict henselization in a chosen tower. -/
instance HenselizationTower.instIsLocalRingStrictHenselization
    (T : HenselizationTower R κsep) : IsLocalRing T.strictHenselization :=
  T.strictHenselizationIsLocalRing

/-- The `R`-algebra structure on the strict henselization in a chosen tower. -/
instance HenselizationTower.instAlgebraStrictHenselization
    (T : HenselizationTower R κsep) : Algebra R T.strictHenselization :=
  T.strictHenselizationAlgebra

/-- The strict henselization in a chosen tower is an algebra over its henselization. -/
instance HenselizationTower.instAlgebraHenselizationStrictHenselization
    (T : HenselizationTower R κsep) : Algebra T.henselization T.strictHenselization :=
  T.henselizationAlgebraStrictHenselization

/-- The algebra structures in a chosen henselization tower form a scalar tower. -/
instance HenselizationTower.instIsScalarTower
    (T : HenselizationTower R κsep) :
    IsScalarTower R T.henselization T.strictHenselization :=
  T.isScalarTower

/-- The canonical map from the henselization to the strict henselization is local. -/
instance HenselizationTower.instIsLocalHomStrictHenselization
    (T : HenselizationTower R κsep) :
    IsLocalHom (algebraMap T.henselization T.strictHenselization) :=
  T.strictHenselizationIsLocalHom

/-- The strict henselization in a chosen tower is flat over the henselization. -/
instance HenselizationTower.instFlatStrictHenselization
    (T : HenselizationTower R κsep) : Module.Flat T.henselization T.strictHenselization :=
  T.strictHenselizationIsFlat

/-- The strict henselization in a chosen tower has its characterizing henselization structure. -/
instance HenselizationTower.instIsHenselizationStrictHenselization
    (T : HenselizationTower R κsep) :
    IsLocalRing.IsHenselization R κsep T.strictHenselization :=
  T.strictHenselizationIsHenselization

/-- The strict henselization in a chosen tower is strictly henselian. -/
instance HenselizationTower.instStrictlyHenselianLocalRing
    (T : HenselizationTower R κsep) :
    StrictlyHenselianLocalRing T.strictHenselization :=
  T.strictHenselizationIsStrictlyHenselian

/-- A separable closure of the residue field has a copy in the universe of the ring. -/
private theorem exists_isSepClosure_equiv (k : Type u) [Field k] (κsep : Type v) [Field κsep]
    [Algebra k κsep] [IsSepClosure k κsep] :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (_ : IsSepClosure k κ),
      Nonempty (κ ≃ₐ[k] κsep) := by
  have : Small.{u} κsep := by
    have : Algebra.IsAlgebraic k κsep := IsSepClosure.separable.isAlgebraic
    apply small_of_injective (β := k ⊕ ℕ)
      (Classical.choice (Cardinal.lift_mk_le'.mp ?_)).injective
    refine (Algebra.IsAlgebraic.lift_cardinalMk_le_max k κsep).trans ?_
    simp [Cardinal.mk_sum, Cardinal.lift_add]
  let : Algebra k (Shrink.{u} κsep) :=
    ((Shrink.ringEquiv κsep).symm.toRingHom.comp (algebraMap k κsep)).toAlgebra
  let e : Shrink.{u} κsep ≃ₐ[k] κsep :=
    { Shrink.ringEquiv κsep with
      commutes' := fun x ↦ (Shrink.ringEquiv κsep).apply_symm_apply (algebraMap k κsep x) }
  have : IsSepClosed κsep := IsSepClosure.sep_closed k
  have : IsSepClosed (Shrink.{u} κsep) := IsSepClosed.of_ringEquiv e.toRingEquiv
  exact ⟨_, inferInstance, inferInstance, ⟨inferInstance, AlgEquiv.Algebra.isSeparable e.symm⟩, ⟨e⟩⟩

/-- A local map from an ind-étale algebra with surjective map of residue fields to a henselian
algebra is unique. -/
private theorem algHom_eq_toAlgHom_of_isLocalHom {R Rh Rsh : Type u} [CommRing R] [IsLocalRing R]
    [CommRing Rh] [Algebra R Rh] [IsLocalRing Rh] [IsLocalHom (algebraMap R Rh)]
    [CommRing Rsh] [HenselianLocalRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh] [IsLocalHom (algebraMap Rh Rsh)]
    (hInd : (CommAlgCat.etale R).ind.{u} (CommAlgCat.of R Rh))
    (hRes : Function.Surjective (ResidueField.map (algebraMap R Rh)))
    (f : Rh →ₐ[R] Rsh) (hf : IsLocalHom f) : f = IsScalarTower.toAlgHom R Rh Rsh := by
  have : IsLocalHom (algebraMap R Rsh) := by
    rw [IsScalarTower.algebraMap_eq R Rh Rsh]
    exact RingHom.isLocalHom_comp _ _
  have hg := HenselianLocalRing.indEtaleAlgHom_unique (Sh := Rsh)
    ((CommAlgCat.etale R).ind.prop_of_iso
      (CommAlgCat.isoMk (ULift.algEquiv (R := R) (A := Rh)).symm) hInd) hRes
  exact (hg f hf).trans (hg (IsScalarTower.toAlgHom R Rh Rsh)
    ⟨fun x hx ↦ IsLocalHom.map_nonunit (f := algebraMap Rh Rsh) x hx⟩).symm

/-- Every local ring has a tower of a henselization and a strict henselization. -/
theorem nonempty_henselizationTower (R : Type u) [CommRing R] [IsLocalRing R]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep] : Nonempty (HenselizationTower R κsep) := by
  obtain ⟨κ, _, _, _, ⟨e⟩⟩ := exists_isSepClosure_equiv (ResidueField R) κsep
  have : IsSepClosed κ := IsSepClosure.sep_closed (ResidueField R)
  obtain ⟨Rh, _, _, _, _, hRhHens, hRhInd, -, hRhRes⟩ := IsLocalRing.exists_henselization R
  let eRh : ResidueField R ≃+* ResidueField Rh :=
    RingEquiv.ofBijective (ResidueField.map (algebraMap R Rh)) hRhRes
  have heRh (x : R) : eRh (residue R x) = residue Rh (algebraMap R Rh x) :=
    ResidueField.map_residue _ x
  have : IsLocalRing.IsHenselization R (ResidueField R) Rh :=
    IsLocalRing.IsHenselization.of_ind_etale hRhHens hRhInd ⟨eRh, heRh⟩
  obtain ⟨Rsh, _, _, _, _, _, _, hRshHens, _, hRshInd, -, eRshSmall, heRshSmall⟩ :=
    IsLocalRing.exists_strictHenselization R Rh hRhInd hRhRes.2 κ
  let eRsh : κsep ≃+* ResidueField Rsh := e.symm.toRingEquiv.trans eRshSmall
  have heRsh (x : R) :
      eRsh (algebraMap (ResidueField R) κsep (residue R x)) =
        residue Rsh (algebraMap R Rsh x) :=
    (congrArg eRshSmall (e.symm.commutes _)).trans (heRshSmall x)
  have : IsLocalRing.IsHenselization R κsep Rsh :=
    IsLocalRing.IsHenselization.of_ind_etale hRshHens hRshInd ⟨eRsh, heRsh⟩
  have : Module.Flat R Rsh := CommAlgCat.flat_of_ind_etale hRshInd
  exact ⟨{
      henselization := Rh
      henselizationIsFlat := CommAlgCat.flat_of_ind_etale hRhInd
      strictHenselization := Rsh
      strictHenselizationIsFlat := CommAlgCat.flat_of_ind_etale_restrictScalars hRhInd
      strictHenselizationIsStrictlyHenselian := ⟨⟩
      henselizationResidueEquiv := eRh
      henselizationResidueEquiv_residue := heRh
      strictHenselizationResidueEquiv := eRsh
      strictHenselizationResidueEquiv_residue := heRsh
      canonicalMap_unique := algHom_eq_toAlgHom_of_isLocalHom hRhInd hRhRes.2 }⟩

/-- The canonical henselization/strict-henselization tower associated to a local ring and a
chosen separable closure of its residue field. -/
@[stacks 03QL "existence, flat local maps, and parts (1), (2), and (4)"]
noncomputable def henselizationTower (R : Type u) [CommRing R] [IsLocalRing R]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep] : HenselizationTower R κsep :=
  Classical.choice (nonempty_henselizationTower R κsep)

add_to_stacks 03QL "part (3): maximal ideals"
  IsLocalRing.IsHenselization.map_maximalIdeal

end IsLocalRing
