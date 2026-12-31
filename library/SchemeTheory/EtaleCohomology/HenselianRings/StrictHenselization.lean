/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/StrictHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.AugmentedEtale
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import SchemeTheory.EtaleCohomology.HenselianRings.EtaleLocalRing
public import SchemeTheory.EtaleCohomology.HenselianRings.SchemeLocalRings
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The strict henselization of a scheme at a geometric point

## Main definitions

* `AlgebraicGeometry.strictHenselization`: the spectrum of the étale local ring at a geometric
  point.
* `AlgebraicGeometry.strictHenselizationToBase`: the morphism to the scheme.
* `AlgebraicGeometry.geometricPointToStrictHenselization`: the lift of the geometric point.

## Main results

* `AlgebraicGeometry.indEtale_etaleLocalRing`: the étale local ring is a filtered colimit of étale
  algebras over the local ring.
* `AlgebraicGeometry.strictlyHenselianLocalRing_etaleLocalRing`: the étale local ring is strictly
  henselian.

## References

* [Stacks Project, Tag 03PS](https://stacks.math.columbia.edu/tag/03PS)
* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The tower of henselizations of the local ring of `S` at the image of a geometric point `s`, for
the separable closure of the residue field in the field of `s`. -/
abbrev geometricHenselizationTower :
    IsLocalRing.HenselizationTower
      ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      (separableClosure
        (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
        s.residueField) :=
  IsLocalRing.henselizationTower _ _

/-- The étale local ring is the strict henselization of the local ring at the image of the geometric
point. -/
abbrev etaleLocalRingEquivStrictHenselization :
    (geometricHenselizationTower S s).strictHenselization ≃+* ↥(etaleLocalRing B S hS s) :=
  (strictHenselizationEquivEtaleStalk B S hS s
    (geometricHenselizationTower S s)).val

/-- The étale local ring is commutative. -/
instance etaleLocalRingCommRing : CommRing ↥(etaleLocalRing B S hS s) :=
  { (inferInstance : Ring ↥(etaleLocalRing B S hS s)) with
    mul_comm := by
      intro a b
      obtain ⟨a, rfl⟩ :=
        (etaleLocalRingEquivStrictHenselization B S hS s).surjective a
      obtain ⟨b, rfl⟩ :=
        (etaleLocalRingEquivStrictHenselization B S hS s).surjective b
      rw [← map_mul, ← map_mul, mul_comm] }

/-- The étale local ring is a local ring. -/
instance etaleLocalRingIsLocalRing : IsLocalRing ↥(etaleLocalRing B S hS s) :=
  (etaleLocalRingEquivStrictHenselization B S hS s).isLocalRing

/-- The étale local ring at a geometric point is an algebra over the local ring at the image of the
point. -/
instance etaleLocalRingAlgebra :
    Algebra ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      ↥(etaleLocalRing B S hS s) :=
  (structureSheafStalkFromLocalRing B S hS s).toAlgebra

/-- The structure map of the étale local ring is `structureSheafStalkFromLocalRing`. -/
theorem algebraMap_etaleLocalRing :
    algebraMap ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
        ↥(etaleLocalRing B S hS s) = structureSheafStalkFromLocalRing B S hS s :=
  rfl

/-- The étale local ring is the strict henselization, as an algebra over the local ring. -/
abbrev etaleLocalRingAlgEquivStrictHenselization :
    (geometricHenselizationTower S s).strictHenselization ≃ₐ[
        ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))]
      ↥(etaleLocalRing B S hS s) :=
  { etaleLocalRingEquivStrictHenselization B S hS s with
    commutes' := (strictHenselizationEquivEtaleStalk B S hS s
      (geometricHenselizationTower S s)).property.1 }

/-- The map from the local ring to the étale local ring is local. -/
instance isLocalHom_algebraMap_etaleLocalRing :
    IsLocalHom (algebraMap ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      ↥(etaleLocalRing B S hS s)) := by
  set R := ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
  set T := geometricHenselizationTower S s
  have hbase : ((etaleLocalRingAlgEquivStrictHenselization B S hS s :
      T.strictHenselization →+* ↥(etaleLocalRing B S hS s)).comp
        (algebraMap R T.strictHenselization)) =
      algebraMap R ↥(etaleLocalRing B S hS s) :=
    RingHom.ext (strictHenselizationEquivEtaleStalk B S hS s T).property.1
  have : IsLocalHom (algebraMap R T.strictHenselization) := by
    rw [IsScalarTower.algebraMap_eq R T.henselization T.strictHenselization]
    infer_instance
  have : IsLocalHom (etaleLocalRingAlgEquivStrictHenselization B S hS s :
      T.strictHenselization →+* ↥(etaleLocalRing B S hS s)) :=
    IsLocalHom.of_surjective _
      (etaleLocalRingEquivStrictHenselization B S hS s).surjective
  rw [← hbase]
  infer_instance

/-- The étale local ring is a filtered colimit of étale algebras over the local ring. -/
theorem indEtale_etaleLocalRing :
    DCAG.IndEtale ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      ↥(etaleLocalRing B S hS s) := by
  have hT : DCAG.IndEtale
      ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      (geometricHenselizationTower S s).strictHenselization :=
    (IsLocalRing.HenselizationTower.instIsHenselizationStrictHenselization
      (geometricHenselizationTower S s)).ind_etale
  exact DCAG.indEtale_of_equiv (RingEquiv.refl _)
    (etaleLocalRingEquivStrictHenselization B S hS s)
    (strictHenselizationEquivEtaleStalk B S hS s
      (geometricHenselizationTower S s)).property.1 hT

/-- The strict henselization of `S` at a geometric point: the spectrum of the étale local ring. -/
@[stacks 03PS "part (3)",
  sga "4 VIII 4.3",
  sga "2 XIV 1.1",
  sga "4½ Arcata 5.1.1",
  sga "4½ Th_finitude 2.11",
  sga "7 I 0.0.4"]
abbrev strictHenselization : Scheme.{u} :=
  Spec (.of ↥(etaleLocalRing B S hS s))

/-- The morphism `Spec 𝒪_{S, s}^{sh} ⟶ Spec 𝒪_{S, s} ⟶ S`. -/
@[sga "4 VIII 7.1"]
def strictHenselizationToBase : strictHenselization B S hS s ⟶ S :=
  Spec.map (CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s)) ≫
    S.fromSpecStalk (s.hom (closedPoint s.residueField))

/-- The lift of a geometric point of `S` to the strict henselization there. -/
@[stacks 0GJ5 "the special geometric point"]
def geometricPointToStrictHenselization : s.source ⟶ strictHenselization B S hS s :=
  Spec.map (CommRingCat.ofHom (structureSheafStalkToGeometricField B S hS s))

/-- The composition `𝒪_{S, s} ⟶ 𝒪_{S, s}^{sh} ⟶ κ(s)` is the value at `s`. -/
theorem ofHom_toGeometricField_comp_fromLocalRing :
    CommRingCat.ofHom ((structureSheafStalkToGeometricField B S hS s).comp
        (structureSheafStalkFromLocalRing B S hS s)) =
      Scheme.stalkClosedPointTo s.hom := by
  let R := ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
  let κ := ResidueField R
  let κsep := separableClosure κ s.residueField
  let T := geometricHenselizationTower S s
  let c := strictHenselizationEquivEtaleStalk B S hS s T
  let e := c.val
  let η := structureSheafStalkFromLocalRing B S hS s
  let ε := structureSheafStalkToGeometricField B S hS s
  ext r
  calc
    ε (η r) = ε (e (algebraMap R T.strictHenselization r)) := by rw [c.property.1]
    _ = ((T.strictHenselizationResidueEquiv.symm
          (residue T.strictHenselization
            (algebraMap R T.strictHenselization r)) : κsep) : s.residueField) :=
      c.property.2 _
    _ = (algebraMap κ κsep (residue R r) : s.residueField) := by
      congr 1
      exact T.strictHenselizationResidueEquiv.injective
        ((T.strictHenselizationResidueEquiv.apply_symm_apply _).trans
          (T.strictHenselizationResidueEquiv_residue r).symm)
    _ = Scheme.stalkClosedPointTo s.hom r := by
      change (algebraMap κ s.residueField) (residue R r) = _
      exact congrArg (fun φ : S.presheaf.stalk (s.hom (closedPoint s.residueField)) ⟶
          CommRingCat.of s.residueField ↦ φ r)
        (Scheme.residue_descResidueField (f := Scheme.stalkClosedPointTo s.hom))

/-- The lift of a geometric point to the strict henselization lies over the point. -/
@[stacks 0993 "the canonical geometric point",
  stacks 0GJ5 "compatibility of the special geometric point"]
theorem geometricPointToStrictHenselization_comp :
    geometricPointToStrictHenselization B S hS s ≫ strictHenselizationToBase B S hS s =
      s.hom := by
  rw [geometricPointToStrictHenselization, strictHenselizationToBase, ← Spec.map_comp_assoc]
  change Spec.map (CommRingCat.ofHom
      ((structureSheafStalkToGeometricField B S hS s).comp
        (structureSheafStalkFromLocalRing B S hS s))) ≫
      S.fromSpecStalk (s.hom (closedPoint s.residueField)) = s.hom
  rw [ofHom_toGeometricField_comp_fromLocalRing]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk (f := s.hom)

/-- The étale local ring at a geometric point is strictly henselian. -/
@[sga "4 VIII 4.4" "A^hs, special case"]
instance strictlyHenselianLocalRing_etaleLocalRing :
    StrictlyHenselianLocalRing ↥(etaleLocalRing B S hS s) :=
  strictlyHenselianLocalRing_of_ringEquiv (etaleLocalRingEquivStrictHenselization B S hS s)

/-- The value at the geometric point is a local homomorphism from the étale local ring to the field
of the point. -/
instance isLocalHom_structureSheafStalkToGeometricField :
    IsLocalHom (structureSheafStalkToGeometricField B S hS s) := by
  let T := geometricHenselizationTower S s
  let c := strictHenselizationEquivEtaleStalk B S hS s T
  refine ⟨fun a ha ↦ ?_⟩
  have hres : residue T.strictHenselization (c.val.symm a) ≠ 0 := fun hz ↦ ha.ne_zero <| by
    rw [← c.val.apply_symm_apply a, c.property.2, hz, map_zero]
    simp
  simpa only [c.val.apply_symm_apply] using
    ((residue_ne_zero_iff_isUnit _).mp hres).map c.val

end AlgebraicGeometry
