/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorIndependenceSchemeComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartLocalRingSquare
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Decent.HenselizationOfEquiv
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdentityNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceEtaleLocal
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteBaseChange
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.StrictTensorProduct
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Tor independence of schemes and of the algebraic spaces they represent

Schemes that are Tor independent over a base scheme represent Tor independent algebraic spaces.  So
two algebraic spaces `X` and `Y` over `B` are Tor independent if there is an étale surjective
diagram of schemes `U ⟶ W ⟵ V` over `X ⟶ B ⟵ Y` with `U` and `V` Tor independent over `W`.

## Main results

* `RingTheory.TorIndependence.torIndependent_of_flat_lifts`
* `IsLocalRing.IsHenselization.flat_tensorProduct_lift`
* `AlgebraicGeometry.Space.isHenselization_etaleLocalRing_chart`: the étale local ring is a strict
  henselization of the local ring of a chart
* `AlgebraicGeometry.Space.torIndependent_yoneda_of_torIndependent_scheme`
* `AlgebraicGeometry.Space.torIndependent_of_torIndependent_scheme_diagram`

## References

* [Stacks Project, Tag 08IQ](https://stacks.math.columbia.edu/tag/08IQ)
* [Stacks Project, Tag 08IA](https://stacks.math.columbia.edu/tag/08IA)
* [Stacks Project, Tag 08HV](https://stacks.math.columbia.edu/tag/08HV)
* [Stacks Project, Tag 08HW](https://stacks.math.columbia.edu/tag/08HW)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 0FXF](https://stacks.math.columbia.edu/tag/0FXF)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u v

open scoped TensorProduct

namespace RingTheory.TorIndependence

/-- Let `R → R'` be flat, let `A` and `B` be `R`-algebras, and let `A'` and `B'` be `R'`-algebras
with maps `A → A'` and `B → B'` over `R` such that `A ⊗_R R' → A'` and `B ⊗_R R' → B'` are flat.  If
`A` and `B` are Tor independent over `R`, then `A'` and `B'` are over `R'`. -/
theorem torIndependent_of_flat_lifts
    {R A B : Type u} {R' A' B' : Type (u + 1)}
    [CommRing R] [CommRing A] [CommRing B] [CommRing R'] [CommRing A'] [CommRing B']
    [Algebra R A] [Algebra R B] [Algebra R R'] [Algebra R A'] [Algebra R B']
    [Algebra R' A'] [Algebra R' B'] [IsScalarTower R R' A'] [IsScalarTower R R' B']
    (fA : A →ₐ[R] A') (fB : B →ₐ[R] B')
    (hR' : RingHom.Flat (algebraMap R R'))
    (hA : RingHom.Flat (Algebra.TensorProduct.lift fA
      (IsScalarTower.toAlgHom R R' A') fun _ _ ↦ Commute.all _ _).toRingHom)
    (hB : RingHom.Flat (Algebra.TensorProduct.lift fB
      (IsScalarTower.toAlgHom R R' B') fun _ _ ↦ Commute.all _ _).toRingHom)
    (h : TorIndependent R A B) :
    TorIndependent R' A' B' := by
  let : Algebra R' (A ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
  let : Algebra R' (B ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
  have h1 : TorIndependent R' (A ⊗[R] R') (B ⊗[R] R') :=
    torIndependent_tensorProduct_of_flat R R' A B h hR'
  let gA : (A ⊗[R] R') →ₐ[R'] A' :=
    { (Algebra.TensorProduct.lift fA (IsScalarTower.toAlgHom R R' A')
        fun _ _ ↦ Commute.all _ _) with
      commutes' := fun r ↦ by
        change Algebra.TensorProduct.lift _ _ _ (1 ⊗ₜ[R] r) = _
        rw [Algebra.TensorProduct.lift_tmul]
        simp }
  let gB : (B ⊗[R] R') →ₐ[R'] B' :=
    { (Algebra.TensorProduct.lift fB (IsScalarTower.toAlgHom R R' B')
        fun _ _ ↦ Commute.all _ _) with
      commutes' := fun r ↦ by
        change Algebra.TensorProduct.lift _ _ _ (1 ⊗ₜ[R] r) = _
        rw [Algebra.TensorProduct.lift_tmul]
        simp }
  rw [torIndependent_iff_subsingleton_tor] at h1 ⊢
  intro i hi
  let : Subsingleton (TorChangeOfRings.torObj R' i (A ⊗[R] R') (B ⊗[R] R')) := h1 i hi
  let e := TorChangeOfRings.extensionMap R' R' (A ⊗[R] R') (B ⊗[R] R') A' B' i gA gB
  have he : IsIso e := TorChangeOfRings.isIso_extensionMap_of_flat_algebra
    R' (A ⊗[R] R') (B ⊗[R] R') A' B' gA gB hA hB i
  have hz := (asIso e).isZero_iff.mp ((ModuleCat.extendScalars _).map_isZero
    (ModuleCat.isZero_iff_subsingleton.mpr inferInstance))
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz
  exact hs

end RingTheory.TorIndependence

namespace IsLocalRing.IsHenselization

/-- The maps `S ⊗_R T → C` and `T ⊗_R S → C` that `g : S → C` and `f : T → C` induce agree up to the
exchange of the factors. -/
private theorem lift_eq_lift_comp_comm {R S T C : Type*} [CommRing R] [CommRing S] [CommRing T]
    [CommRing C] [Algebra R S] [Algebra R T] [Algebra R C] (g : S →ₐ[R] C) (f : T →ₐ[R] C) :
    (Algebra.TensorProduct.lift g f fun _ _ ↦ Commute.all _ _).toRingHom =
      (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).toRingHom.comp
        (Algebra.TensorProduct.comm R S T).toAlgHom.toRingHom := by
  refine RingHom.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a r =>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.lift_tmul]
    exact Commute.all _ _
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- A local homomorphism `T → C` over `R` and the map of residue fields are compatible with the maps
from `R`. -/
private theorem residueFieldMap_comp_residue_comp_algebraMap {R T C : Type*} [CommRing R]
    [CommRing T] [CommRing C] [IsLocalRing T] [IsLocalRing C] [Algebra R T] [Algebra R C]
    [Algebra T C] [IsScalarTower R T C] [IsLocalHom (algebraMap T C)] :
    (ResidueField.map (algebraMap T C)).comp ((residue T).comp (algebraMap R T)) =
      (residue C).comp (algebraMap R C) := by
  rw [IsScalarTower.algebraMap_eq R T C, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  exact congrArg (RingHom.comp · (algebraMap R T))
    (RingHom.ext fun x ↦ ResidueField.map_residue (algebraMap T C) x)

/-- Let `R → S` be a ring map and `q` a prime of `S` over the prime `p` of `R`.  Let `Rsh` and `Ssh`
be strict henselizations of `R_p` and `S_q` in a commutative square.  Then `S ⊗_R Rsh → Ssh` is
flat. -/
theorem flat_tensorProduct_lift_atPrime
    {R S : Type u} {Rp Sq : Type u} {Rsh Ssh : Type v} {LR LS : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    [CommRing Rp] [IsLocalRing Rp] [Algebra R Rp] [IsLocalization.AtPrime Rp p]
    [CommRing Sq] [IsLocalRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q]
    [Algebra R Sq] [Algebra Rp Sq] [IsScalarTower R S Sq] [IsScalarTower R Rp Sq]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh] [Algebra Rp Rsh] [IsScalarTower R Rp Rsh]
    [CommRing Ssh] [IsLocalRing Ssh] [Algebra R Ssh] [Algebra S Ssh] [Algebra Rp Ssh]
    [Algebra Sq Ssh] [IsScalarTower R S Ssh] [IsScalarTower S Sq Ssh] [IsScalarTower R Rp Ssh]
    [IsScalarTower Rp Sq Ssh]
    [Algebra Rsh Ssh] [IsScalarTower R Rsh Ssh] [IsLocalHom (algebraMap Rsh Ssh)]
    [Field LR] [Algebra (ResidueField Rp) LR] [IsSepClosure (ResidueField Rp) LR]
    [IsHenselization Rp LR Rsh]
    [Field LS] [Algebra (ResidueField Sq) LS] [IsSepClosure (ResidueField Sq) LS]
    [IsHenselization Sq LS Ssh] :
    RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R S Ssh)
      (IsScalarTower.toAlgHom R Rsh Ssh) fun _ _ ↦ Commute.all _ _).toRingHom := by
  obtain ⟨algR, hhR, hsepR, -⟩ :=
    exists_residueFieldAlgebra (R := Rp) (L := LR) (Rh := Rsh)
  obtain ⟨algS, hhS, hsepS, -⟩ :=
    exists_residueFieldAlgebra (R := Sq) (L := LS) (Rh := Ssh)
  have := hsepR inferInstance
  have := hsepS inferInstance
  set phi : ResidueField Rsh →+* ResidueField Ssh :=
    ResidueField.map (algebraMap Rsh Ssh)
  have hphires : (residue Ssh).comp (algebraMap Rsh Ssh) = phi.comp (residue Rsh) :=
    RingHom.ext fun x ↦ (ResidueField.map_residue (algebraMap Rsh Ssh) x).symm
  obtain ⟨f, hfloc, hfres, huniq, Q, hQ, -, -, -, alg, hlocHom, algRes, -, hhens, -, hcomp⟩ :=
    DCAG.strictHenselization_tensorProduct_at_induced_prime
      (R := R) (Rp := Rp) (Rsh := Rsh) (S := S) (Sq := Sq) (Ssh := Ssh) p q phi
      residueFieldMap_comp_residue_comp_algebraMap
  have hf : IsScalarTower.toAlgHom R Rsh Ssh = f :=
    huniq _ ⟨fun a ha ↦ IsLocalHom.map_nonunit (f := algebraMap Rsh Ssh) a ha⟩ hphires.symm
  have hflatQ : RingHom.Flat (algebraMap (Localization.AtPrime Q) Ssh) := by
    have : Module.Flat (Localization.AtPrime Q) Ssh :=
      IsHenselization.flat (R := Localization.AtPrime Q) (L := ResidueField Ssh) (Rh := Ssh)
    exact RingHom.flat_algebraMap_iff.mpr this
  have hflatLoc : RingHom.Flat (algebraMap (Rsh ⊗[R] S) (Localization.AtPrime Q)) :=
    RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (Localization.AtPrime Q) Q.primeCompl)
  rw [lift_eq_lift_comp_comm, hf, ← hcomp]
  exact (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R S Rsh).bijective).comp
    (hflatLoc.comp hflatQ)

/-- Let `R → A` be a local homomorphism of local rings, and let `R'` and `A'` be strict
henselizations of `R` and `A` in a commutative square.  Then `A ⊗_R R' → A'` is flat. -/
theorem flat_tensorProduct_lift
    {R A : Type u} {R' A' : Type v} {LR LA : Type*}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [IsLocalRing R] [IsLocalRing A] [IsLocalRing R'] [IsLocalRing A']
    [Algebra R A] [IsLocalHom (algebraMap R A)]
    [Algebra R R'] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    [Algebra R' A'] [IsScalarTower R R' A'] [IsLocalHom (algebraMap R' A')]
    [Field LR] [Algebra (ResidueField R) LR] [IsSepClosure (ResidueField R) LR]
    [IsHenselization R LR R']
    [Field LA] [Algebra (ResidueField A) LA] [IsSepClosure (ResidueField A) LA]
    [IsHenselization A LA A'] :
    RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R A A')
      (IsScalarTower.toAlgHom R R' A') fun _ _ ↦ Commute.all _ _).toRingHom := by
  let : IsLocalization.AtPrime R (maximalIdeal R) :=
    IsLocalRing.isLocalization_atPrime_maximalIdeal R
  let : IsLocalization.AtPrime A (maximalIdeal A) :=
    IsLocalRing.isLocalization_atPrime_maximalIdeal A
  let : (maximalIdeal A).LiesOver (maximalIdeal R) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap R A)).symm⟩
  exact flat_tensorProduct_lift_atPrime (R := R) (S := A) (Rp := R) (Sq := A)
    (Rsh := R') (Ssh := A') (LR := LR) (LS := LA) (maximalIdeal R) (maximalIdeal A)

end IsLocalRing.IsHenselization

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The étale local ring of an algebraic space at a geometric point is a strict henselization of the
local ring of a chart at the image of the point. -/
theorem isHenselization_etaleLocalRing_chart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x) :
    letI : IsLocalRing ↥(etaleLocalRing B S hS X x) := isLocalRing_etaleLocalRing B S hS X hX x
    letI : Algebra ↥(chartLocalRing B S hS X V) ↥(etaleLocalRing B S hS X x) :=
      (chartLocalRingToEtaleLocalRing B S hS X hX V).toAlgebra
    IsHenselization ↥(chartLocalRing B S hS X V)
      (separableClosure (ResidueField ↥(chartLocalRing B S hS X V))
        (chartGeometricPoint V).residueField) ↥(etaleLocalRing B S hS X x) := by
  let : IsLocalRing ↥(etaleLocalRing B S hS X x) := isLocalRing_etaleLocalRing B S hS X hX x
  let : Algebra ↥(chartLocalRing B S hS X V) ↥(etaleLocalRing B S hS X x) :=
    (chartLocalRingToEtaleLocalRing B S hS X hX V).toAlgebra
  exact IsHenselization.of_ringEquiv (chartStrictHenselizationEquiv B S hS X hX V) fun _ ↦ rfl

/-- Let `fA : R → A` and `fB : R → B` be local homomorphisms of local rings, let `R'`, `A'` and `B'`
be strict henselizations of `R`, `A` and `B`, and let `gA : R' → A'` and `gB : R' → B'` be local
homomorphisms that extend `fA` and `fB`.  If `A` and `B` are Tor independent over `R`, then `A'` and
`B'` are over `R'`. -/
private theorem torIndependent_of_isHenselization {R A C : Type u} {R' A' C' : Type (u + 1)}
    {LR LA LC : Type*} [CommRing R] [CommRing A] [CommRing C] [CommRing R'] [CommRing A']
    [CommRing C'] [IsLocalRing R] [IsLocalRing A] [IsLocalRing C] [IsLocalRing R'] [IsLocalRing A']
    [IsLocalRing C'] [Field LR] [Algebra (ResidueField R) LR] [IsSepClosure (ResidueField R) LR]
    [Field LA] [Algebra (ResidueField A) LA] [IsSepClosure (ResidueField A) LA]
    [Field LC] [Algebra (ResidueField C) LC] [IsSepClosure (ResidueField C) LC]
    (fA : R →+* A) (fC : R →+* C) (sR : R →+* R') (sA : A →+* A') (sC : C →+* C') (gA : R' →+* A')
    (gC : R' →+* C') (hfA : IsLocalHom fA) (hfC : IsLocalHom fC) (hgA : IsLocalHom gA)
    (hgC : IsLocalHom gC) (hA : gA.comp sR = sA.comp fA) (hC : gC.comp sR = sC.comp fC)
    (hR' : letI := sR.toAlgebra; IsHenselization R LR R')
    (hA' : letI := sA.toAlgebra; IsHenselization A LA A')
    (hC' : letI := sC.toAlgebra; IsHenselization C LC C')
    (h : letI := fA.toAlgebra; letI := fC.toAlgebra
      RingTheory.TorIndependence.TorIndependent R A C) :
    letI := gA.toAlgebra; letI := gC.toAlgebra
    RingTheory.TorIndependence.TorIndependent R' A' C' := by
  let := fA.toAlgebra
  let := fC.toAlgebra
  let := sR.toAlgebra
  let := sA.toAlgebra
  let := sC.toAlgebra
  let := gA.toAlgebra
  let := gC.toAlgebra
  let : Algebra R A' := (sA.comp fA).toAlgebra
  let : Algebra R C' := (sC.comp fC).toAlgebra
  have : IsScalarTower R A A' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R C C' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' A' := .of_algebraMap_eq' hA.symm
  have : IsScalarTower R R' C' := .of_algebraMap_eq' hC.symm
  have : IsLocalHom (algebraMap R A) := hfA
  have : IsLocalHom (algebraMap R C) := hfC
  have : IsLocalHom (algebraMap R' A') := hgA
  have : IsLocalHom (algebraMap R' C') := hgC
  exact RingTheory.TorIndependence.torIndependent_of_flat_lifts (IsScalarTower.toAlgHom R A A')
    (IsScalarTower.toAlgHom R C C')
    (RingHom.flat_algebraMap_iff.mpr (IsHenselization.flat (R := R) (L := LR) (Rh := R')))
    (IsHenselization.flat_tensorProduct_lift (LR := LR) (LA := LA))
    (IsHenselization.flat_tensorProduct_lift (LR := LR) (LA := LC)) h

/-- The map from the local ring of a scheme to the étale local ring of the algebraic space it
represents is compatible with equalities of geometric points. -/
theorem chartLocalRingToEtaleLocalRing_yonedaIdentityNeighborhood_congr (U₀ : BigFppfOver B S hS)
    {z₁ z₂ : GeometricPoint B S hS (yoneda.obj U₀)} (hz : z₁ = z₂)
    (h₁ : chartLocalRing B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ z₁) =
      chartLocalRing B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ z₂))
    (h₂ : etaleLocalRing B S hS (yoneda.obj U₀) z₁ = etaleLocalRing B S hS (yoneda.obj U₀) z₂) :
    (eqToHom h₂).hom.comp (chartLocalRingToEtaleLocalRing B S hS (yoneda.obj U₀)
        (isAlgebraicSpace_yoneda B S hS U₀) (yonedaIdentityNeighborhood U₀ z₁)) =
      (chartLocalRingToEtaleLocalRing B S hS (yoneda.obj U₀)
        (isAlgebraicSpace_yoneda B S hS U₀) (yonedaIdentityNeighborhood U₀ z₂)).comp
        (eqToHom h₁).hom := by
  cases hz
  simp

/-- For a morphism `U ⟶ W` of schemes in the big fppf site and a geometric point of `U`, the maps
from the local rings to the étale local rings of the algebraic spaces that `U` and `W` represent
commute with the maps that `U ⟶ W` induces. -/
theorem etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing_yoneda
    {U₀ W₀ : BigFppfOver B S hS} (gU : U₀ ⟶ W₀)
    (ubar : GeometricPoint B S hS (yoneda.obj U₀)) :
    (chartLocalRingToEtaleLocalRing B S hS (yoneda.obj U₀) (isAlgebraicSpace_yoneda B S hS U₀)
          (yonedaIdentityNeighborhood U₀ ubar)).comp
        (((BigFppfOver.toScheme B S hS).map gU).stalkMap
          (chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ ubar))).hom =
      (etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS U₀) (yoneda.map gU) ubar).comp
        (chartLocalRingToEtaleLocalRing B S hS (yoneda.obj W₀)
          (isAlgebraicSpace_yoneda B S hS W₀)
          (yonedaIdentityNeighborhood W₀ (geometricPointMap (yoneda.map gU) ubar))) :=
  etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing B S hS
    (Xs := ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩)
    (Ys := ⟨yoneda.obj W₀, isAlgebraicSpace_yoneda B S hS W₀⟩)
    (ObjectProperty.homMk (yoneda.map gU)) ubar (yonedaIdentityNeighborhood U₀ ubar)
    (yonedaIdentityNeighborhood W₀ (geometricPointMap (yoneda.map gU) ubar)).chart gU (by simp)

/-- A local homomorphism preceded by the transport along an equality of rings is local. -/
private theorem isLocalHom_eqToHom_comp {R₁ R₂ C : CommRingCat.{v}} (hR : R₁ = R₂)
    [IsLocalRing R₂] (ψ : R₂ ⟶ C) (hψ : IsLocalHom ψ.hom) :
    IsLocalHom ((eqToHom hR ≫ ψ).hom) := by
  cases hR
  simpa using hψ

/-- For a morphism `g : V ⟶ W` of schemes in the big fppf site, a geometric point of `V` and a
geometric point `z` of `W` equal to its image, the maps from the local rings to the étale local
rings commute with the maps that `g` induces and the transports along the equality. -/
private theorem eqToHom_comp_etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing
    {V₀ W₀ : BigFppfOver B S hS} (g : V₀ ⟶ W₀) (vbar : GeometricPoint B S hS (yoneda.obj V₀))
    {z : GeometricPoint B S hS (yoneda.obj W₀)} (hz : z = geometricPointMap (yoneda.map g) vbar)
    (h₁ : chartLocalRing B S hS (yoneda.obj W₀) (yonedaIdentityNeighborhood W₀ z) =
      chartLocalRing B S hS (yoneda.obj W₀)
        (yonedaIdentityNeighborhood W₀ (geometricPointMap (yoneda.map g) vbar)))
    (h₂ : etaleLocalRing B S hS (yoneda.obj W₀) z =
      etaleLocalRing B S hS (yoneda.obj W₀) (geometricPointMap (yoneda.map g) vbar)) :
    (eqToHom h₂ ≫ CommRingCat.ofHom (etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS V₀)
        (yoneda.map g) vbar)).hom.comp
        (chartLocalRingToEtaleLocalRing B S hS (yoneda.obj W₀) (isAlgebraicSpace_yoneda B S hS W₀)
          (yonedaIdentityNeighborhood W₀ z)) =
      (chartLocalRingToEtaleLocalRing B S hS (yoneda.obj V₀) (isAlgebraicSpace_yoneda B S hS V₀)
        (yonedaIdentityNeighborhood V₀ vbar)).comp
        (eqToHom h₁ ≫ ((BigFppfOver.toScheme B S hS).map g).stalkMap
          (chartPoint B S hS (yoneda.obj V₀) (yonedaIdentityNeighborhood V₀ vbar))).hom := by
  subst hz
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
  exact (etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing_yoneda B S hS g vbar).symm.trans
    (congrArg (fun φ ↦ RingHom.comp _ (CommRingCat.Hom.hom φ)) (Category.id_comp _).symm)

/-- The local rings of Tor independent schemes `X` and `Y` over `S` at points over the same point of
`S` are Tor independent. -/
private theorem torIndependent_stalk {S X Y : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (h : AlgebraicGeometry.TorIndependent f g) (x : X) (y : Y) (hxy : f.base x = g.base y) :
    letI := (f.stalkMap x).hom.toAlgebra
    letI := (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hxy) ≫ g.stalkMap y).hom.toAlgebra
    RingTheory.TorIndependence.TorIndependent (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x)
      (Y.presheaf.stalk y) :=
  letI := (f.stalkMap x).hom.toAlgebra
  letI := (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hxy) ≫ g.stalkMap y).hom.toAlgebra
  (RingTheory.TorIndependence.torIndependent_iff_isZero_tor _ _ _).mpr (h x y hxy)

/-- Let `U ⟶ W ⟵ V` be morphisms in the big fppf site over `S`.  Two geometric points of `U` and `V`
over the same geometric point of `W` have images in `U` and `V` over the same point of `W`. -/
private theorem map_chartPoint_eq_map_chartPoint {U₀ V₀ W₀ : BigFppfOver B S hS} (gU : U₀ ⟶ W₀)
    (gV : V₀ ⟶ W₀) {ubar : GeometricPoint B S hS (yoneda.obj U₀)}
    {vbar : GeometricPoint B S hS (yoneda.obj V₀)}
    (hpt : geometricPointMap (yoneda.map gU) ubar = geometricPointMap (yoneda.map gV) vbar) :
    ((BigFppfOver.toScheme B S hS).map gU).base
        (chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ ubar)) =
      ((BigFppfOver.toScheme B S hS).map gV).base
        (chartPoint B S hS (yoneda.obj V₀) (yonedaIdentityNeighborhood V₀ vbar)) :=
  have h₀ : chartPoint B S hS (yoneda.obj W₀)
        (yonedaIdentityNeighborhood W₀ (geometricPointMap (yoneda.map gU) ubar)) =
      chartPoint B S hS (yoneda.obj W₀)
        (yonedaIdentityNeighborhood W₀ (geometricPointMap (yoneda.map gV) vbar)) :=
    congrArg (fun z : GeometricPoint B S hS (yoneda.obj W₀) ↦
      (show ↥((BigFppfOver.toScheme B S hS).obj W₀) from
        chartPoint B S hS (yoneda.obj W₀) (yonedaIdentityNeighborhood W₀ z))) hpt
  h₀

/-- Let `U ⟶ W ⟵ V` be morphisms of schemes in the big fppf site over `S`.  If `U` and `V` are Tor
independent over `W`, then so are the algebraic spaces they represent. -/
theorem torIndependent_yoneda_of_torIndependent_scheme
    {U₀ V₀ W₀ : BigFppfOver B S hS} (gU : U₀ ⟶ W₀) (gV : V₀ ⟶ W₀)
    (h : AlgebraicGeometry.TorIndependent ((BigFppfOver.toScheme B S hS).map gU)
      ((BigFppfOver.toScheme B S hS).map gV)) :
    TorIndependent (isAlgebraicSpace_yoneda B S hS U₀) (isAlgebraicSpace_yoneda B S hS V₀)
      (isAlgebraicSpace_yoneda B S hS W₀) (yoneda.map gU) (yoneda.map gV) := by
  intro ubar vbar hpt
  refine ⟨_, _, etaleLocalRingMap_isEtaleLocalRingMap (isAlgebraicSpace_yoneda B S hS U₀) _ ubar,
    etaleLocalRingMap_isEtaleLocalRingMap (isAlgebraicSpace_yoneda B S hS V₀) _ vbar, ?_⟩
  have (T : BigFppfOver B S hS) (z : GeometricPoint B S hS (yoneda.obj T)) :=
    isLocalRing_etaleLocalRing B S hS _ (isAlgebraicSpace_yoneda B S hS T) z
  let N {T : BigFppfOver B S hS} (z : GeometricPoint B S hS (yoneda.obj T)) :=
    yonedaIdentityNeighborhood T z
  let s {T : BigFppfOver B S hS} (z : GeometricPoint B S hS (yoneda.obj T)) :=
    chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T) (N z)
  let O {T : BigFppfOver B S hS} (z : GeometricPoint B S hS (yoneda.obj T)) :=
    chartLocalRing B S hS (yoneda.obj T) (N z)
  have h₁ : O (geometricPointMap (yoneda.map gU) ubar) =
    O (geometricPointMap (yoneda.map gV) vbar) := congrArg (fun z ↦ O z) hpt
  exact torIndependent_of_isHenselization
    (R := O (geometricPointMap (yoneda.map gU) ubar)) (A := O ubar) (C := O vbar)
    (((BigFppfOver.toScheme B S hS).map gU).stalkMap
      (chartPoint B S hS (yoneda.obj U₀) (N ubar))).hom
    (eqToHom h₁ ≫ ((BigFppfOver.toScheme B S hS).map gV).stalkMap
      (chartPoint B S hS (yoneda.obj V₀) (N vbar))).hom (s (geometricPointMap (yoneda.map gU) ubar))
    (s ubar) (s vbar) _ _ (((BigFppfOver.toScheme B S hS).map gU).prop _)
    (isLocalHom_eqToHom_comp h₁ _ (((BigFppfOver.toScheme B S hS).map gV).prop _))
    (isLocalHom_etaleLocalRingMap B S hS _ (isAlgebraicSpace_yoneda B S hS W₀) (yoneda.map gU) ubar)
    (isLocalHom_eqToHom_comp _ _ (isLocalHom_etaleLocalRingMap B S hS
      (isAlgebraicSpace_yoneda B S hS V₀) (isAlgebraicSpace_yoneda B S hS W₀) (yoneda.map gV) vbar))
    (etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing_yoneda B S hS gU ubar).symm
    (eqToHom_comp_etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing B S hS gV vbar hpt h₁ _)
    (isHenselization_etaleLocalRing_chart B S hS _ _)
    (isHenselization_etaleLocalRing_chart B S hS _ _)
    (isHenselization_etaleLocalRing_chart B S hS _ _)
    (torIndependent_stalk h _ _ (map_chartPoint_eq_map_chartPoint B S hS gU gV hpt))

/-! ### An étale surjective diagram of schemes -/

/-- Let `X` and `Y` be algebraic spaces over an algebraic space `B`, and let
```
U ⟶ W ⟵ V
↓    ↓    ↓
X ⟶ B ⟵ Y
```
be a commutative diagram with `U`, `V` and `W` schemes and étale vertical arrows such that `W ⟶ B`
is surjective and `U ⟶ X ×_B W` and `V ⟶ Y ×_B W` are étale and surjective.  If the schemes `U` and
`V` are Tor independent over `W`, then `X` and `Y` are Tor independent over `B`. -/
@[stacks 08IQ "(4) => (1)"]
theorem torIndependent_of_torIndependent_scheme_diagram
    {Bs X Y PX PY : AlgebraicSpaces B S hS} (fX : X ⟶ Bs) (gY : Y ⟶ Bs)
    {U₀ V₀ W₀ : BigFppfOver B S hS}
    (c : yoneda.obj W₀ ⟶ Bs.1) (a : yoneda.obj U₀ ⟶ X.1) (uw : U₀ ⟶ W₀)
    (b : yoneda.obj V₀ ⟶ Y.1) (vw : V₀ ⟶ W₀)
    (pX : PX ⟶ X) (pW : PX.1 ⟶ yoneda.obj W₀) (qY : PY ⟶ Y) (qW : PY.1 ⟶ yoneda.obj W₀)
    (u' : yoneda.obj U₀ ⟶ PX.1) (v' : yoneda.obj V₀ ⟶ PY.1)
    (sqX : IsPullback pX.hom pW fX.hom c) (sqY : IsPullback qY.hom qW gY.hom c)
    (hu'X : u' ≫ pX.hom = a) (hu'W : u' ≫ pW = yoneda.map uw)
    (hv'Y : v' ≫ qY.hom = b) (hv'W : v' ≫ qW = yoneda.map vw)
    (hcEtale : IsEtale B S hS c) (hcSurj : IsSurjective B S hS c)
    (haEtale : IsEtale B S hS a) (hbEtale : IsEtale B S hS b)
    (huEtale : IsEtale B S hS u') (huSurj : IsSurjective B S hS u')
    (hvEtale : IsEtale B S hS v') (hvSurj : IsSurjective B S hS v')
    (h : AlgebraicGeometry.TorIndependent ((BigFppfOver.toScheme B S hS).map uw)
      ((BigFppfOver.toScheme B S hS).map vw)) :
    TorIndependent X.2 Y.2 Bs.2 fX.hom gY.hom :=
  torIndependent_of_isEtale_surjective_diagram B S hS
    (U := ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩)
    (V := ⟨yoneda.obj V₀, isAlgebraicSpace_yoneda B S hS V₀⟩)
    (W := ⟨yoneda.obj W₀, isAlgebraicSpace_yoneda B S hS W₀⟩) fX gY
    (ObjectProperty.homMk c) (ObjectProperty.homMk a) (ObjectProperty.homMk (yoneda.map uw))
    (ObjectProperty.homMk b) (ObjectProperty.homMk (yoneda.map vw)) pX
    (ObjectProperty.homMk pW) qY (ObjectProperty.homMk qW) (ObjectProperty.homMk u')
    (ObjectProperty.homMk v') sqX sqY (by apply ObjectProperty.hom_ext; exact hu'X)
    (by apply ObjectProperty.hom_ext; exact hu'W) (by apply ObjectProperty.hom_ext; exact hv'Y)
    (by apply ObjectProperty.hom_ext; exact hv'W)
    hcEtale hcSurj haEtale hbEtale huEtale huSurj hvEtale hvSurj
    (torIndependent_yoneda_of_torIndependent_scheme B S hS uw vw h)

end AlgebraicGeometry.Space
