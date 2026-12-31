/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraDictionaryAt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep
public import SchemeTheory.MoreOnFlatness.FiniteOverSmoothFactorization

/-!
# The points of a one-step dévissage in terms of prime ideals

A one-step dévissage at a point has a point `z` of the closed subscheme and a point `y` of the
smooth scheme. The conditions on them are translated into conditions on the corresponding prime
ideals.

## Main definitions

* `AlgebraicGeometry.Scheme.residueFieldIsoOfAffine`: the residue field of a point of an affine
  scheme is that of its prime ideal
* `Ideal.ResidueField.congr`: the residue fields of two equal prime ideals are isomorphic

## Main results

* `AlgebraicGeometry.comap_asIdeal_isoSpec_hom_eq_iff`: a prime ideal contracts to that of `y` if
  and only if its point lies over `y`
* `AlgebraicGeometry.purelyTranscendental_residueField_appTop`: a purely transcendental residue
  extension of points is one of prime ideals
* `AlgebraicGeometry.OneStepDevissageAt.comap_upperPrime_appTop`,
  `AlgebraicGeometry.OneStepDevissageAt.upperPrime_unique`: the prime ideal of `z` is the only one
  over that of `y`
* `AlgebraicGeometry.OneStepDevissageAt.comap_lowerPrime_appTop`,
  `AlgebraicGeometry.OneStepDevissageAt.purelyTranscendental_residueField`: the prime ideal of `y`
  lies over that of the base, with purely transcendental residue extension

## References

* [Stacks Project, Tag 05H5](https://stacks.math.columbia.edu/tag/05H5)
* [Stacks Project, Tag 05HZ](https://stacks.math.columbia.edu/tag/05HZ)
* [Stacks Project, Tag 05I0](https://stacks.math.columbia.edu/tag/05I0)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

/-! ### The residue field of a prime, across an equality of primes -/

/-- The residue fields of two equal prime ideals are isomorphic. -/
def Ideal.ResidueField.congr {R : Type u} [CommRing R] {I J : Ideal R}
    [I.IsPrime] [J.IsPrime] (h : I = J) : I.ResidueField ≃+* J.ResidueField where
  __ := Ideal.ResidueField.map I J (RingHom.id R) (by rwa [Ideal.comap_id])
  invFun := Ideal.ResidueField.map J I (RingHom.id R) (by rwa [Ideal.comap_id, eq_comm])
  left_inv := by
    have hc : (Ideal.ResidueField.map J I (RingHom.id R)
          (by rwa [Ideal.comap_id, eq_comm])).comp
        (Ideal.ResidueField.map I J (RingHom.id R) (by rwa [Ideal.comap_id])) =
        RingHom.id I.ResidueField :=
      Ideal.ResidueField.ringHom_ext_iff.2 (by ext a; simp [Ideal.ResidueField.map_algebraMap])
    exact RingHom.congr_fun hc
  right_inv := by
    have hc : (Ideal.ResidueField.map I J (RingHom.id R) (by rwa [Ideal.comap_id])).comp
        (Ideal.ResidueField.map J I (RingHom.id R)
          (by rwa [Ideal.comap_id, eq_comm])) = RingHom.id J.ResidueField :=
      Ideal.ResidueField.ringHom_ext_iff.2 (by ext a; simp [Ideal.ResidueField.map_algebraMap])
    exact RingHom.congr_fun hc

/-- The isomorphism of the residue fields of two equal prime ideals is compatible with the maps from
the ring. -/
@[simp]
lemma Ideal.ResidueField.congr_algebraMap {R : Type u} [CommRing R] {I J : Ideal R}
    [I.IsPrime] [J.IsPrime] (h : I = J) (a : R) :
    Ideal.ResidueField.congr h (algebraMap R I.ResidueField a) =
      algebraMap R J.ResidueField a :=
  Ideal.ResidueField.map_algebraMap I J (RingHom.id R) _ a

namespace AlgebraicGeometry

/-! ### Primes and points of an affine scheme -/

/-- `p` is the prime ideal of the point `z` if and only if `z` is the point of `p`. -/
private theorem asIdeal_isoSpec_hom_eq_iff_inv {Z : Scheme.{u}} [IsAffine Z] (z : Z)
    (p : Ideal Γ(Z, ⊤)) [hp : p.IsPrime] :
    (Z.isoSpec.hom z).asIdeal = p ↔ Z.isoSpec.inv (⟨p, hp⟩ : Spec Γ(Z, ⊤)) = z := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show (⟨p, hp⟩ : Spec Γ(Z, ⊤)) = Z.isoSpec.hom z from PrimeSpectrum.ext h.symm]
    exact (Scheme.homeoOfIso Z.isoSpec).symm_apply_apply z
  · rw [← h]
    exact congrArg PrimeSpectrum.asIdeal ((Scheme.homeoOfIso Z.isoSpec).apply_symm_apply _)

/-- Let `π` be a morphism of affine schemes. A prime ideal `p` contracts to that of a point `y` of
the target if and only if the point of `p` lies over `y`. -/
theorem comap_asIdeal_isoSpec_hom_eq_iff {Z Y : Scheme.{u}} [IsAffine Z] [IsAffine Y]
    (π : Z ⟶ Y) (y : Y) (qY : Ideal Γ(Y, ⊤)) [qY.IsPrime]
    (hqY : (Y.isoSpec.hom y).asIdeal = qY) (p : Ideal Γ(Z, ⊤)) [hp : p.IsPrime] :
    p.comap π.appTop.hom = qY ↔ π (Z.isoSpec.inv ⟨p, hp⟩) = y := by
  have key : Spec.map π.appTop (⟨p, hp⟩ : Spec Γ(Z, ⊤)) =
      Y.isoSpec.hom (π (Z.isoSpec.inv ⟨p, hp⟩)) := by
    have h := congrArg (fun k : Z ⟶ Spec Γ(Y, ⊤) ↦ k (Z.isoSpec.inv ⟨p, hp⟩))
      (Scheme.isoSpec_hom_naturality π)
    simp only [Scheme.Hom.comp_apply] at h
    rwa [show Z.isoSpec.hom (Z.isoSpec.inv ⟨p, hp⟩) = ⟨p, hp⟩ from
      (Scheme.homeoOfIso Z.isoSpec).apply_symm_apply _] at h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hpt : Spec.map π.appTop (⟨p, hp⟩ : Spec Γ(Z, ⊤)) = Y.isoSpec.hom y :=
      PrimeSpectrum.ext (h.trans hqY.symm)
    rw [key] at hpt
    exact (Scheme.homeoOfIso Y.isoSpec).injective hpt
  · rw [h] at key
    exact (congrArg PrimeSpectrum.asIdeal key).trans hqY

/-- The prime ideal of a point contracts to that of its image. -/
theorem comap_asIdeal_isoSpec_hom {Z Y : Scheme.{u}} [IsAffine Z] [IsAffine Y]
    (π : Z ⟶ Y) (z : Z) (y : Y) (hzy : π z = y)
    (qZ : Ideal Γ(Z, ⊤)) [hqZp : qZ.IsPrime] (hqZ : (Z.isoSpec.hom z).asIdeal = qZ)
    (qY : Ideal Γ(Y, ⊤)) [qY.IsPrime] (hqY : (Y.isoSpec.hom y).asIdeal = qY) :
    qZ.comap π.appTop.hom = qY := by
  refine (comap_asIdeal_isoSpec_hom_eq_iff π y qY hqY qZ).2 ?_
  rw [(asIdeal_isoSpec_hom_eq_iff_inv z qZ).1 hqZ]
  exact hzy

/-- If `z` is the only point over `y`, then the prime ideal of `z` is the only one that contracts to
that of `y`. -/
theorem eq_of_comap_asIdeal_isoSpec_hom_eq {Z Y : Scheme.{u}} [IsAffine Z] [IsAffine Y]
    (π : Z ⟶ Y) (z : Z) (y : Y) (hfib : π ⁻¹' {y} = {z})
    (qZ : Ideal Γ(Z, ⊤)) [qZ.IsPrime] (hqZ : (Z.isoSpec.hom z).asIdeal = qZ)
    (qY : Ideal Γ(Y, ⊤)) [qY.IsPrime] (hqY : (Y.isoSpec.hom y).asIdeal = qY)
    (p : Ideal Γ(Z, ⊤)) [hp : p.IsPrime] (h : p.comap π.appTop.hom = qY) : p = qZ := by
  have hmem : Z.isoSpec.inv (⟨p, hp⟩ : Spec Γ(Z, ⊤)) ∈ π ⁻¹' {y} :=
    (comap_asIdeal_isoSpec_hom_eq_iff π y qY hqY p).1 h
  rw [hfib] at hmem
  exact ((asIdeal_isoSpec_hom_eq_iff_inv z p).2 hmem).symm.trans hqZ

/-! ### Residue fields of points of an affine scheme -/

/-- Evaluation at a point is compatible with the isomorphism of the residue fields of two equal
points. -/
lemma Scheme.Γevaluation_residueFieldCongr {X : Scheme.{u}} {a b : X} (h : a = b) :
    X.Γevaluation a ≫ (X.residueFieldCongr h).hom = X.Γevaluation b := by
  subst h
  simp

/-- The residue field of a point of an affine scheme is the residue field of its prime ideal. -/
def Scheme.residueFieldIsoOfAffine (X : Scheme.{u}) [IsAffine X] (x : X) :
    letI := (X.isoSpec.hom x).isPrime
    CommRingCat.of (X.isoSpec.hom x).asIdeal.ResidueField ≅ X.residueField x :=
  letI := (X.isoSpec.hom x).isPrime
  (Scheme.Spec.residueFieldIso Γ(X, ⊤) (X.isoSpec.hom x)).symm ≪≫
    asIso (X.isoSpec.hom.residueFieldMap x)

/-- `residueFieldIsoOfAffine` carries the map to the residue field of the prime ideal to evaluation
at the point. -/
lemma Scheme.algebraMap_residueFieldIsoOfAffine (X : Scheme.{u}) [IsAffine X] (x : X) :
    letI := (X.isoSpec.hom x).isPrime
    CommRingCat.ofHom (algebraMap Γ(X, ⊤) (X.isoSpec.hom x).asIdeal.ResidueField) ≫
        (X.residueFieldIsoOfAffine x).hom = X.Γevaluation x := by
  let _ := (X.isoSpec.hom x).isPrime
  change CommRingCat.ofHom (algebraMap Γ(X, ⊤) (X.isoSpec.hom x).asIdeal.ResidueField) ≫
      ((Scheme.Spec.residueFieldIso Γ(X, ⊤) (X.isoSpec.hom x)).symm ≪≫
        asIso (X.isoSpec.hom.residueFieldMap x)).hom = _
  rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, ← Category.assoc,
    Scheme.Spec.algebraMap_residueFieldIso_inv]
  have h : (Spec Γ(X, ⊤)).presheaf.germ ⊤ (X.isoSpec.hom x) trivial ≫
      (Spec Γ(X, ⊤)).residue (X.isoSpec.hom x) =
      (Spec Γ(X, ⊤)).Γevaluation (X.isoSpec.hom x) := rfl
  rw [Category.assoc (Scheme.ΓSpecIso Γ(X, ⊤)).inv, h, Scheme.Γevaluation_naturality]
  change (Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ Scheme.Hom.appTop X.toSpecΓ ≫ X.Γevaluation x = _
  rw [← Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.id_comp]

/-- The same for a prime ideal equal to that of the point. -/
lemma Scheme.algebraMap_congr_residueFieldIsoOfAffine (X : Scheme.{u}) [IsAffine X]
    (x : X) (p : Ideal Γ(X, ⊤)) [p.IsPrime] (hp : (X.isoSpec.hom x).asIdeal = p) :
    letI := (X.isoSpec.hom x).isPrime
    CommRingCat.ofHom (algebraMap Γ(X, ⊤) p.ResidueField) ≫
      CommRingCat.ofHom (Ideal.ResidueField.congr hp.symm).toRingHom ≫
        (X.residueFieldIsoOfAffine x).hom = X.Γevaluation x := by
  let _ := (X.isoSpec.hom x).isPrime
  rw [← Category.assoc, show CommRingCat.ofHom (algebraMap Γ(X, ⊤) p.ResidueField) ≫
      CommRingCat.ofHom (Ideal.ResidueField.congr hp.symm).toRingHom =
      CommRingCat.ofHom (algebraMap Γ(X, ⊤) (X.isoSpec.hom x).asIdeal.ResidueField) by
    ext a; exact Ideal.ResidueField.congr_algebraMap hp.symm a]
  exact X.algebraMap_residueFieldIsoOfAffine x

/-! ### Pure transcendence of a residue extension, read on rings -/

/-- For `g y = s`, evaluation at `s` followed by the residue field map of `g` is `g` on global
sections followed by evaluation at `y`. -/
private theorem Γevaluation_comp_residueFieldCongr_inv {Y S : Scheme.{u}} (g : Y ⟶ S) {y : Y}
    {s : S}
    (hgy : g y = s) : S.Γevaluation s ≫ (S.residueFieldCongr hgy).inv ≫ g.residueFieldMap y =
      g.appTop ≫ Y.Γevaluation y := by
  rw [← Scheme.Γevaluation_residueFieldCongr hgy]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact Scheme.Γevaluation_naturality g y

/-- Evaluation at `y` followed by the inverse of the isomorphism of residue fields is the map to the
residue field of the prime ideal of `y`. -/
private theorem Γevaluation_comp_residueFieldIsoOfAffine_inv {Y : Scheme.{u}} [IsAffine Y] (y : Y)
    (p : Ideal Γ(Y, ⊤)) [p.IsPrime] (hp : (Y.isoSpec.hom y).asIdeal = p) :
    letI := (Y.isoSpec.hom y).isPrime
    Y.Γevaluation y ≫ (Y.residueFieldIsoOfAffine y).inv ≫
        CommRingCat.ofHom (Ideal.ResidueField.congr hp).toRingHom =
      CommRingCat.ofHom (algebraMap Γ(Y, ⊤) p.ResidueField) := by
  let _ := (Y.isoSpec.hom y).isPrime
  have hinv : Y.Γevaluation y ≫ (Y.residueFieldIsoOfAffine y).inv =
      CommRingCat.ofHom (algebraMap Γ(Y, ⊤) (Y.isoSpec.hom y).asIdeal.ResidueField) :=
    (Iso.comp_inv_eq _).2 (Y.algebraMap_residueFieldIsoOfAffine y).symm
  rw [← Category.assoc, hinv]
  ext a
  exact Ideal.ResidueField.congr_algebraMap hp a

/-- A homomorphism of the residue fields of prime ideals `r` and `p` that is compatible with
`φ : A ⟶ B` is the one that `φ` induces. -/
private theorem residueFieldMap_eq_of_algebraMap_comp {A B : CommRingCat.{u}} {φ : A ⟶ B}
    {r : Ideal A} [r.IsPrime] {p : Ideal B} [p.IsPrime] (hr : r = p.comap φ.hom)
    {ψ : CommRingCat.of r.ResidueField ⟶ CommRingCat.of p.ResidueField}
    (h : CommRingCat.ofHom (algebraMap A r.ResidueField) ≫ ψ =
      φ ≫ CommRingCat.ofHom (algebraMap B p.ResidueField)) :
    Ideal.ResidueField.map r p φ.hom hr = ψ.hom := by
  refine Ideal.ResidueField.ringHom_ext_iff.2 (RingHom.ext fun a ↦ ?_)
  rw [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]
  exact congr($h.symm a)

/-- Let `g : Y ⟶ S` be a morphism of affine schemes with `g y = s`. If the residue field of `y` is
purely transcendental over that of `s`, then so are the residue fields of their prime ideals. -/
theorem purelyTranscendental_residueField_appTop {Y S : Scheme.{u}} [IsAffine Y]
    [IsAffine S] (g : Y ⟶ S) (y : Y) (s : S) (hgy : g y = s)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r)
    (p : Ideal Γ(Y, ⊤)) [p.IsPrime] (hp : (Y.isoSpec.hom y).asIdeal = p)
    (hcomap : r = p.comap g.appTop.hom)
    (hPT : letI := ((S.residueFieldCongr hgy).inv ≫ g.residueFieldMap y).hom.toAlgebra
      PurelyTranscendental (S.residueField s) (Y.residueField y)) :
    letI := (Ideal.ResidueField.map r p g.appTop.hom hcomap).toAlgebra
    PurelyTranscendental r.ResidueField p.ResidueField := by
  let _ := (S.isoSpec.hom s).isPrime
  let _ := (Y.isoSpec.hom y).isPrime
  let _ := ((S.residueFieldCongr hgy).inv ≫ g.residueFieldMap y).hom.toAlgebra
  let _ := (Ideal.ResidueField.map r p g.appTop.hom hcomap).toAlgebra
  let b : CommRingCat.of r.ResidueField ⟶ S.residueField s :=
    CommRingCat.ofHom (Ideal.ResidueField.congr hr.symm).toRingHom ≫
      (S.residueFieldIsoOfAffine s).hom
  let m : S.residueField s ⟶ Y.residueField y :=
    (S.residueFieldCongr hgy).inv ≫ g.residueFieldMap y
  let c : Y.residueField y ⟶ CommRingCat.of p.ResidueField :=
    (Y.residueFieldIsoOfAffine y).inv ≫
      CommRingCat.ofHom (Ideal.ResidueField.congr hp).toRingHom
  have hb : Function.Bijective b.hom :=
    (ConcreteCategory.bijective_of_isIso (S.residueFieldIsoOfAffine s).hom).comp
      (Ideal.ResidueField.congr hr.symm).bijective
  have hc : Function.Bijective c.hom :=
    (Ideal.ResidueField.congr hp).bijective.comp
      (ConcreteCategory.bijective_of_isIso (Y.residueFieldIsoOfAffine y).inv)
  have hsquare : CommRingCat.ofHom (algebraMap Γ(S, ⊤) r.ResidueField) ≫ b ≫ m ≫ c =
      g.appTop ≫ CommRingCat.ofHom (algebraMap Γ(Y, ⊤) p.ResidueField) := by
    rw [← Category.assoc, S.algebraMap_congr_residueFieldIsoOfAffine s r hr, ← Category.assoc,
      Γevaluation_comp_residueFieldCongr_inv g hgy, Category.assoc,
      Γevaluation_comp_residueFieldIsoOfAffine_inv y p hp]
  refine DCAG.Flatness.purelyTranscendental_of_factorisation b hb m c hc
    (RingEquiv.refl (S.residueField s)) (RingEquiv.refl (Y.residueField y))
    (fun _ => rfl) (fun a => ?_) hPT
  exact RingHom.congr_fun (residueFieldMap_eq_of_algebraMap_comp hcomap hsquare) a

/-! ### The pointed data of a one-step dévissage, read on rings -/

namespace OneStepDevissageAt

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]

/-- The prime ideal of `z` contracts to that of `y`. -/
theorem comap_upperPrime_appTop (D : OneStepDevissageAt f F x)
    (qZ : Ideal Γ(D.toOneStepDevissage.Z, ⊤)) [qZ.IsPrime]
    (qY : Ideal Γ(D.toOneStepDevissage.Y, ⊤)) [qY.IsPrime]
    (hqZ : letI := D.toOneStepDevissage.affine_Z
      (D.toOneStepDevissage.Z.isoSpec.hom D.z).asIdeal = qZ)
    (hqY : letI := D.toOneStepDevissage.affine_Y
      (D.toOneStepDevissage.Y.isoSpec.hom D.y).asIdeal = qY) :
    qZ.comap D.toOneStepDevissage.π.appTop.hom = qY :=
  let := D.toOneStepDevissage.affine_Y
  let := D.toOneStepDevissage.affine_Z
  comap_asIdeal_isoSpec_hom D.toOneStepDevissage.π D.z D.y D.π_z qZ hqZ qY hqY

/-- The prime ideal of `z` is the only one that contracts to that of `y` ([Stacks, Tag 05HZ], (2)).
-/
theorem upperPrime_unique (D : OneStepDevissageAt f F x)
    (qZ : Ideal Γ(D.toOneStepDevissage.Z, ⊤)) [qZ.IsPrime]
    (qY : Ideal Γ(D.toOneStepDevissage.Y, ⊤)) [qY.IsPrime]
    (hqZ : letI := D.toOneStepDevissage.affine_Z
      (D.toOneStepDevissage.Z.isoSpec.hom D.z).asIdeal = qZ)
    (hqY : letI := D.toOneStepDevissage.affine_Y
      (D.toOneStepDevissage.Y.isoSpec.hom D.y).asIdeal = qY)
    (p : Ideal Γ(D.toOneStepDevissage.Z, ⊤)) (hp : p.IsPrime)
    (h : p.comap D.toOneStepDevissage.π.appTop.hom = qY) : p = qZ :=
  let := D.toOneStepDevissage.affine_Y
  let := D.toOneStepDevissage.affine_Z
  let := hp
  eq_of_comap_asIdeal_isoSpec_hom_eq D.toOneStepDevissage.π D.z D.y D.fiber_eq_singleton
    qZ hqZ qY hqY p h

/-- The prime ideal of `y` contracts to that of `f x`. -/
theorem comap_lowerPrime_appTop (D : OneStepDevissageAt f F x)
    (qY : Ideal Γ(D.toOneStepDevissage.Y, ⊤)) [qY.IsPrime]
    (hqY : letI := D.toOneStepDevissage.affine_Y
      (D.toOneStepDevissage.Y.isoSpec.hom D.y).asIdeal = qY)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.toOneStepDevissage.affine_S
      (S.isoSpec.hom (f x)).asIdeal = r) :
    qY.comap D.toOneStepDevissage.g.appTop.hom = r :=
  let := D.toOneStepDevissage.affine_Y
  let := D.toOneStepDevissage.affine_S
  comap_asIdeal_isoSpec_hom D.toOneStepDevissage.g D.y (f x) D.g_y qY hqY r hr

/-- The residue field of the prime ideal of `y` is purely transcendental over that of `f x`
([Stacks, Tag 05HZ], (1)). -/
theorem purelyTranscendental_residueField (D : OneStepDevissageAt f F x)
    (qY : Ideal Γ(D.toOneStepDevissage.Y, ⊤)) [qY.IsPrime]
    (hqY : letI := D.toOneStepDevissage.affine_Y
      (D.toOneStepDevissage.Y.isoSpec.hom D.y).asIdeal = qY)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.toOneStepDevissage.affine_S
      (S.isoSpec.hom (f x)).asIdeal = r)
    (hcomap : r = qY.comap D.toOneStepDevissage.g.appTop.hom) :
    letI := (Ideal.ResidueField.map r qY
      D.toOneStepDevissage.g.appTop.hom hcomap).toAlgebra
    PurelyTranscendental r.ResidueField qY.ResidueField :=
  let := D.toOneStepDevissage.affine_Y
  let := D.toOneStepDevissage.affine_S
  purelyTranscendental_residueField_appTop D.toOneStepDevissage.g D.y (f x) D.g_y r hr
    qY hqY hcomap D.residueField_purelyTranscendental

end OneStepDevissageAt

end AlgebraicGeometry

end
