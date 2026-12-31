/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/Independence.lean
StacksFrontier/Homology/Tor/IndependenceUniverseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.RingTheory.Flat.Equalizer
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.MoreOnAlgebra.RightKanExtension
public import Preliminaries.MoreOnAlgebra.Tor.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.UniverseChange
public import Preliminaries.Tags.StacksAttribute

/-!
# Tor independence

Two algebras `A` and `B` over a commutative ring `R` are Tor independent if `Torᵢ(A, B) = 0` over
`R` for all `i > 0`.

## Main definitions

* `RingTheory.TorIndependence.TorIndependent`: two algebras are Tor independent.
* `RingTheory.TorIndependence.derivedBaseChangeComparison`: for a commutative square of rings, the
  comparison `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'`.

## Main results

* `RingTheory.TorIndependence.torIndependent_iff_isZero_tor`: for rings in one universe, the Tor
  modules are the usual ones.
* `RingTheory.TorIndependence.torIndependent_congr_universe`: Tor independence is invariant under
  isomorphisms of the rings.
* `RingTheory.TorIndependence.isIso_torExtensionMap_of_flat`: Tor commutes with flat changes of the
  rings.
* `RingTheory.TorIndependence.torIndependent_tensorProduct_of_flat`: Tor independence is preserved
  by flat base change.
* `RingTheory.TorIndependence.torIndependent_localizations_tfae`: Tor independence is local.

## Implementation notes

The definition lifts the three rings to one universe, since Mathlib's tensor product of modules
needs the ring and the modules in the same universe.

The composite of the derived functor of extension of scalars along `A → A'` with restriction along
`R' → A'` is again a left derived functor. This is shown with the left derivability structure of the
cellular complexes of projective modules, in the namespace `Resolutions`.

## References

* [Stacks Project, Tag 0660](https://stacks.math.columbia.edu/tag/0660)
* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 08HW](https://stacks.math.columbia.edu/tag/08HW)
* [Stacks Project, Tag 0FXF](https://stacks.math.columbia.edu/tag/0FXF)
* [Stacks Project, Tag 08HX](https://stacks.math.columbia.edu/tag/08HX)
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped TensorProduct

namespace RingTheory.TorIndependence

section

open CategoryTheory Limits

universe uR uA uB

/-- Two `R`-algebras `A` and `B` are Tor independent over `R` if `Torᵢ(A, B) = 0` for all `i > 0`.
-/
@[stacks 0660, sga "6 III 1.5" "affine case"]
def TorIndependent (R : Type uR) (A : Type uA) (B : Type uB)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] : Prop :=
  letI : Algebra (ULift.{max uR uA uB} R)
      (ULift.{max uR uA uB} A) :=
    ULift.algebra' R (ULift.{max uR uA uB} A)
  letI : Algebra (ULift.{max uR uA uB} R)
      (ULift.{max uR uA uB} B) :=
    ULift.algebra' R (ULift.{max uR uA uB} B)
  ∀ p : ℕ, 0 < p →
    IsZero (((Tor (ModuleCat.{max uR uA uB}
      (ULift.{max uR uA uB} R)) p).obj
      (ModuleCat.of (ULift.{max uR uA uB} R)
        (ULift.{max uR uA uB} A))).obj
          (ModuleCat.of (ULift.{max uR uA uB} R)
            (ULift.{max uR uA uB} B)))

universe u u'

/-- `Tor` vanishes after restricting scalars along a ring isomorphism if and only if it vanishes
before. -/
theorem isZero_tor_restrict_iff {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (M N : ModuleCat.{u} S) (i : ℕ) :
    IsZero (((Tor (ModuleCat R) i).obj
      ((ModuleCat.restrictScalars e.toRingHom).obj M)).obj
        ((ModuleCat.restrictScalars e.toRingHom).obj N)) ↔
    IsZero (((Tor (ModuleCat S) i).obj M).obj N) :=
  isZero_tor_iff_of_ringEquiv.{u, u} e (.refl M) (fun _ _ ↦ rfl) (.refl N) (fun _ _ ↦ rfl) i

/-- For rings in one universe, Tor independence is the vanishing of `Torᵢ(A, B)` for all `i > 0`. -/
theorem torIndependent_iff_isZero_tor (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    TorIndependent R A B ↔
      ∀ i : ℕ, 0 < i →
        IsZero (((Tor (ModuleCat R) i).obj (ModuleCat.of R A)).obj (ModuleCat.of R B)) := by
  let : Algebra (ULift.{u} R) (ULift.{u} A) := ULift.algebra' R (ULift.{u} A)
  let : Algebra (ULift.{u} R) (ULift.{u} B) := ULift.algebra' R (ULift.{u} B)
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦
    isZero_tor_iff_of_ringEquiv.{u, u} ULift.ringEquiv (M := ModuleCat.of R A)
      (N := ModuleCat.of R B) (P := ModuleCat.of (ULift R) (ULift A))
      (Q := ModuleCat.of (ULift R) (ULift B)) AddEquiv.ulift (fun _ _ ↦ rfl) AddEquiv.ulift
      (fun _ _ ↦ rfl) i

/-- For rings in one universe, `A` and `B` are Tor independent if and only if the modules `Torᵢ(A,
B)` are zero for all `i > 0`. -/
theorem torIndependent_iff_subsingleton_tor (R A B : Type u)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    TorIndependent R A B ↔ ∀ i : ℕ, 0 < i →
      Subsingleton (((Tor (ModuleCat R) i).obj (ModuleCat.of R A)).obj
        (ModuleCat.of R B)) := by
  simp only [torIndependent_iff_isZero_tor, ModuleCat.isZero_iff_subsingleton]

/-- Let `eR : R ≃+* R'` be an isomorphism of rings, and let `A ≃+* A'` and `B ≃+* B'` be compatible
isomorphisms of algebras over them, where the second rings may lie in a larger universe.  Then `A'`
and `B'` are Tor independent over `R'` if and only if `A` and `B` are over `R`. -/
theorem torIndependent_congr_universe {R A B : Type u} {R' A' B' : Type (max u u')}
    [CommRing R] [CommRing A] [CommRing B] [CommRing R'] [CommRing A'] [CommRing B']
    [Algebra R A] [Algebra R B] [Algebra R' A'] [Algebra R' B']
    (eR : R ≃+* R') (eA : A ≃+* A') (eB : B ≃+* B')
    (hA : ∀ r, eA (algebraMap R A r) = algebraMap R' A' (eR r))
    (hB : ∀ r, eB (algebraMap R B r) = algebraMap R' B' (eR r)) :
    TorIndependent R' A' B' ↔ TorIndependent R A B := by
  rw [torIndependent_iff_isZero_tor, torIndependent_iff_isZero_tor]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦
    isZero_tor_iff_of_ringEquiv.{u, u'} eR.symm eA.symm.toAddEquiv (fun r a ↦ ?_)
      eB.symm.toAddEquiv (fun r b ↦ ?_) i
  · exact eA.injective (by simp [Algebra.smul_def, hA])
  · exact eB.injective (by simp [Algebra.smul_def, hB])

end

section

open CategoryTheory

open scoped TensorProduct

universe u

/-- Flatness of the map out of a tensor product is symmetric in the two factors. -/
theorem _root_.RingHom.Flat.tensorProduct_lift_swap {R S A C : Type*} [CommRing R]
    [CommRing S] [CommRing A] [CommRing C] [Algebra R S] [Algebra R A] [Algebra R C]
    (f : A →ₐ[R] C) (g : S →ₐ[R] C)
    (h : RingHom.Flat (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)).toRingHom) :
    RingHom.Flat (Algebra.TensorProduct.lift g f (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  have he : Algebra.TensorProduct.lift g f (fun _ _ ↦ Commute.all _ _) =
      (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)).comp
        (Algebra.TensorProduct.comm R S A).toAlgHom :=
    Algebra.TensorProduct.ext' fun s a ↦ by simp [mul_comm]
  rw [he]
  exact (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R S A).bijective).comp h

universe uR uS uA uB uC uD
attribute [local instance] ULift.algebra'

private theorem isIso_torExtensionMap_of_flat_aux {R : Type uR} {R' : Type uS} {A : Type uA}
    {B : Type uB} {A' : Type uC} {B' : Type uD} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra R R'] [Algebra R A] [Algebra R B] [Algebra R A']
    [Algebra R B'] [Algebra R' A'] [Algebra R' B'] [IsScalarTower R R' A'] [IsScalarTower R R' B']
    {fA : A →ₐ[R] A'} {fB : B →ₐ[R] B'}
    (hB' : (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R R' B') fB fun (x : R') (x_1 : B) ↦
      Commute.all ((IsScalarTower.toAlgHom R R' B') x) (fB x_1)).Flat) {i : ℕ} :
    let RU := ULift.{max uR uS uA uB uC uD} R
    let SU := ULift.{max uR uS uA uB uC uD} R'
    let CU := ULift.{max uR uS uA uB uC uD} A'
    RingHom.Flat (algebraMap RU SU) →
    ((Algebra.TensorProduct.lift
      (AlgHom.ulift.{max (max (max (max (max uA uB) uC) uD) uR) uS,
      max (max (max (max (max uA uB) uC) uD) uR) uS,
      max (max (max (max (max uA uB) uC) uD) uR) uS, uR, uA, uC}
      fA)
      (IsScalarTower.toAlgHom RU SU CU)
      fun (x : ULift.{max (max (max (max (max uA uB) uC) uD) uR) uS, uA} A) (x_1 : SU) ↦
      Commute.all
      ((AlgHom.ulift.{max (max (max (max (max uA uB) uC) uD) uR) uS,
      max (max (max (max (max uA uB) uC) uD) uR) uS,
      max (max (max (max (max uA uB) uC) uD) uR) uS, uR, uA, uC}
      fA)
      x)
      ((IsScalarTower.toAlgHom RU SU CU) x_1)).Flat) →
    IsIso
      (TorChangeOfRings.extensionMap (ULift.{max uR uS uA uB uC uD, uR} R)
        (ULift.{max uR uS uA uB uC uD, uS} R') (ULift.{max uR uS uA uB uC uD, uA} A)
        (ULift.{max uR uS uA uB uC uD, uB} B) (ULift.{max uR uS uA uB uC uD, uC} A')
        (ULift.{max uR uS uA uB uC uD, uD} B') i
        (AlgHom.ulift.{max (max (max (max (max uA uB) uC) uD) uR) uS,
            max (max (max (max (max uA uB) uC) uD) uR) uS,
            max (max (max (max (max uA uB) uC) uD) uR) uS, uR, uA, uC}
          fA)
        (AlgHom.ulift.{max (max (max (max (max uA uB) uC) uD) uR) uS,
            max (max (max (max (max uA uB) uC) uD) uR) uS,
            max (max (max (max (max uA uB) uC) uD) uR) uS, uR, uB, uD}
          fB)) := by
  intro RU SU CU hR hA
  let AU := ULift.{max uR uS uA uB uC uD} A
  let BU := ULift.{max uR uS uA uB uC uD} B
  let DU := ULift.{max uR uS uA uB uC uD} B'
  let eB : ULift.{max uR uS uA uB uC uD} (R' ⊗[R] B) ≃ₐ[R] SU ⊗[RU] BU :=
    Algebra.TensorProduct.uliftEquiv R R R' B
  have hB : RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom RU SU DU) (fB.ulift : BU →ₐ[RU] DU)
      (fun _ _ ↦ Commute.all _ _)).toRingHom := by
    have he : (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom RU SU DU)
        (fB.ulift : BU →ₐ[RU] DU) (fun _ _ ↦ Commute.all _ _)).toRingHom =
        (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R R' B') fB
          (fun _ _ ↦ Commute.all _ _)).toRingHom.ulift.comp eB.symm.toRingHom := by
      ext r <;> rfl
    rw [he]
    exact (RingHom.Flat.of_bijective eB.symm.bijective).comp
      (RingHom.Flat.ulift_iff.mpr hB')
  exact TorChangeOfRings.isIso_extensionMap_of_flat RU SU AU BU CU DU fA.ulift fB.ulift hR hA hB i

/-- If `R'` is flat over `R`, `A'` over `A ⊗[R] R'` and `B'` over `R' ⊗[R] B`, then the map from the
base change of `Torᵢ(A, B)` over `R` to `Torᵢ(A', B')` over `R'` is an isomorphism. The rings are
lifted to one universe. -/
@[stacks 08HW]
theorem isIso_torExtensionMap_of_flat
    (R : Type uR) (R' : Type uS) (A : Type uA) (B : Type uB)
    (A' : Type uC) (B' : Type uD)
    [CommRing R] [CommRing R'] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra R R'] [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']
    [Algebra R' A'] [Algebra R' B'] [IsScalarTower R R' A'] [IsScalarTower R R' B']
    (fA : A →ₐ[R] A') (fB : B →ₐ[R] B')
    (hR' : RingHom.Flat (algebraMap R R'))
    (hA' : RingHom.Flat (Algebra.TensorProduct.lift fA
      (IsScalarTower.toAlgHom R R' A') (fun _ _ ↦ Commute.all _ _)).toRingHom)
    (hB' : RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom R R' B') fB (fun _ _ ↦ Commute.all _ _)).toRingHom)
    (i : ℕ) :
    IsIso (TorChangeOfRings.extensionMap
      (ULift.{max uR uS uA uB uC uD} R) (ULift.{max uR uS uA uB uC uD} R')
      (ULift.{max uR uS uA uB uC uD} A) (ULift.{max uR uS uA uB uC uD} B)
      (ULift.{max uR uS uA uB uC uD} A') (ULift.{max uR uS uA uB uC uD} B')
      i fA.ulift fB.ulift) := by
  let RU := ULift.{max uR uS uA uB uC uD} R
  let SU := ULift.{max uR uS uA uB uC uD} R'
  let AU := ULift.{max uR uS uA uB uC uD} A
  let BU := ULift.{max uR uS uA uB uC uD} B
  let CU := ULift.{max uR uS uA uB uC uD} A'
  let DU := ULift.{max uR uS uA uB uC uD} B'
  have hR : RingHom.Flat (algebraMap RU SU) := RingHom.Flat.ulift_iff.mpr hR'
  let eA : ULift.{max uR uS uA uB uC uD} (A ⊗[R] R') ≃ₐ[R] AU ⊗[RU] SU :=
    Algebra.TensorProduct.uliftEquiv R R A R'
  let eB : ULift.{max uR uS uA uB uC uD} (R' ⊗[R] B) ≃ₐ[R] SU ⊗[RU] BU :=
    Algebra.TensorProduct.uliftEquiv R R R' B
  have hA : RingHom.Flat (Algebra.TensorProduct.lift (fA.ulift : AU →ₐ[RU] CU)
      (IsScalarTower.toAlgHom RU SU CU) (fun _ _ ↦ Commute.all _ _)).toRingHom := by
    have he : (Algebra.TensorProduct.lift (fA.ulift : AU →ₐ[RU] CU)
        (IsScalarTower.toAlgHom RU SU CU) (fun _ _ ↦ Commute.all _ _)).toRingHom =
        (Algebra.TensorProduct.lift fA (IsScalarTower.toAlgHom R R' A')
          (fun _ _ ↦ Commute.all _ _)).toRingHom.ulift.comp eA.symm.toRingHom := by
      ext a <;> rfl
    rw [he]
    exact (RingHom.Flat.of_bijective eA.symm.bijective).comp
      (RingHom.Flat.ulift_iff.mpr hA')
  exact isIso_torExtensionMap_of_flat_aux hB' hR hA

end

section

open CategoryTheory Limits
open MonoidalCategory
open scoped TensorProduct
open scoped MonoidalCategory

universe uR uS uA uB

attribute [local instance] ULift.algebra'

/-- The lift of `includeLeft` and the structure map into `X ⊗[R] R'` is the identity, hence
flat. -/
private theorem flat_lift_includeLeft (R R' X : Type*) [CommRing R] [CommRing R'] [CommRing X]
    [Algebra R R'] [Algebra R X] :
    letI : Algebra R' (X ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
    RingHom.Flat (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : X →ₐ[R] X ⊗[R] R')
      (IsScalarTower.toAlgHom R R' (X ⊗[R] R')) (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  let : Algebra R' (X ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
  have he : Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : X →ₐ[R] X ⊗[R] R')
      (IsScalarTower.toAlgHom R R' (X ⊗[R] R')) (fun _ _ ↦ Commute.all _ _) =
      AlgHom.id R (X ⊗[R] R') := by
    refine Algebra.TensorProduct.ext' fun a r ↦ ?_
    rw [Algebra.TensorProduct.lift_tmul]
    change (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] r) = a ⊗ₜ[R] r
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [he]
  exact RingHom.Flat.id _

/-- Tor independence is preserved by flat base change. -/
@[stacks 0FXF]
theorem torIndependent_tensorProduct_of_flat
    (R : Type uR) (R' : Type uS) (A : Type uA) (B : Type uB)
    [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra R R']
    (h : TorIndependent R A B)
    (hR' : RingHom.Flat (algebraMap R R')) :
    let _ : Algebra R' (A ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra R' (B ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
    TorIndependent R' (A ⊗[R] R') (B ⊗[R] R') := by
  let : Algebra R' (A ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
  let : Algebra R' (B ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
  change TorIndependent R' (A ⊗[R] R') (B ⊗[R] R')
  let fA : A →ₐ[R] A ⊗[R] R' := Algebra.TensorProduct.includeLeft
  let fB : B →ₐ[R] B ⊗[R] R' := Algebra.TensorProduct.includeLeft
  have hA := flat_lift_includeLeft R R' A
  have hB := RingHom.Flat.tensorProduct_lift_swap fB _ (flat_lift_includeLeft R R' B)
  unfold TorIndependent at h ⊢
  intro i hi
  let e := TorChangeOfRings.extensionMap (ULift.{max uR uS uA uB} R) (ULift.{max uR uS uA uB} R')
    (ULift.{max uR uS uA uB} A) (ULift.{max uR uS uA uB} B)
    (ULift.{max uR uS uA uB} (A ⊗[R] R')) (ULift.{max uR uS uA uB} (B ⊗[R] R'))
    i fA.ulift fB.ulift
  have he : IsIso e := isIso_torExtensionMap_of_flat
    R R' A B (A ⊗[R] R') (B ⊗[R] R') fA fB hR' hA hB i
  have hR : IsZero (ModuleCat.of (ULift.{max uR uS uA uB} R)
      (TorChangeOfRings.torObj (ULift.{max uR uS uA uB} R) i
        (ULift.{max uR uS uA uB} A) (ULift.{max uR uS uA uB} B))) :=
    (isZero_tor_iff_of_ringEquiv.{max uR uA uB, uS}
      (ULift.ringEquiv.trans ULift.ringEquiv.symm) (AddEquiv.ulift.trans AddEquiv.ulift.symm)
      (fun _ _ ↦ rfl) (AddEquiv.ulift.trans AddEquiv.ulift.symm) (fun _ _ ↦ rfl) i).2 (h i hi)
  have hbig := (asIso e).isZero_iff.mp ((ModuleCat.extendScalars _).map_isZero (by
    rw [ModuleCat.isZero_iff_subsingleton] at hR ⊢; assumption))
  have hR'' : IsZero (((Tor (ModuleCat (ULift.{max uR uS uA uB} R')) i).obj
      (ModuleCat.of _ (ULift.{max uR uS uA uB} (A ⊗[R] R')))).obj
        (ModuleCat.of _ (ULift.{max uR uS uA uB} (B ⊗[R] R')))) := by
    rw [ModuleCat.isZero_iff_subsingleton] at hbig ⊢; assumption
  exact (isZero_tor_iff_of_ringEquiv.{max uS uA uB, uR}
    (ULift.ringEquiv.trans ULift.ringEquiv.symm) (AddEquiv.ulift.trans AddEquiv.ulift.symm)
    (fun _ _ ↦ rfl) (AddEquiv.ulift.trans AddEquiv.ulift.symm) (fun _ _ ↦ rfl) i).1 hR''

end

section

open CategoryTheory Limits

open scoped TensorProduct

universe u

private theorem flat_tensorProduct_lift_of_isLocalization
    {R S A C : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing C]
    [Algebra R S] [Algebra R A] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
    (U : Submonoid R) [IsLocalization U S] (f : A →ₐ[R] C)
    (hf : RingHom.Flat f.toRingHom) :
    RingHom.Flat (Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom R S C)
      (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  let g := Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom R S C)
    (fun _ _ ↦ Commute.all _ _)
  let : Algebra A C := f.toRingHom.toAlgebra
  let : Algebra (A ⊗[R] S) C := g.toRingHom.toAlgebra
  let : IsScalarTower A (A ⊗[R] S) C := .of_algebraMap_eq fun a ↦ by
    simp [g, RingHom.algebraMap_toAlgebra]
  exact (Module.flat_iff_of_isLocalization (A ⊗[R] S)
    (Algebra.algebraMapSubmonoid A U) C).mpr hf

private theorem flat_tensorProduct_lift_of_isLocalization_right
    {R S B C : Type*} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R B] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
    (U : Submonoid R) [IsLocalization U S] (f : B →ₐ[R] C)
    (hf : RingHom.Flat f.toRingHom) :
    RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R S C) f
      (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  exact RingHom.Flat.tensorProduct_lift_swap f _ (flat_tensorProduct_lift_of_isLocalization U f hf)

/-- For primes `p` of `A` and `q` of `B` over the prime `r` of `R`, the map from the base change of
`Torᵢ(A, B)` over `R` to `Torᵢ(A_p, B_q)` over `R_r` is an isomorphism. -/
theorem isIso_torExtensionMap_atPrime
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]
    (r : PrimeSpectrum R) (p : PrimeSpectrum A) (q : PrimeSpectrum B)
    [p.asIdeal.LiesOver r.asIdeal] [q.asIdeal.LiesOver r.asIdeal]
    [Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal)]
    [Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal)]
    [IsScalarTower R (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal)]
    [IsScalarTower R (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal)] (i : ℕ) :
    IsIso (TorChangeOfRings.extensionMap R (Localization.AtPrime r.asIdeal) A B
      (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) i
      (IsScalarTower.toAlgHom R A _) (IsScalarTower.toAlgHom R B _)) := by
  apply TorChangeOfRings.isIso_extensionMap_of_flat
  · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ r.asIdeal.primeCompl)
  · exact flat_tensorProduct_lift_of_isLocalization r.asIdeal.primeCompl _
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ p.asIdeal.primeCompl))
  · exact flat_tensorProduct_lift_of_isLocalization_right r.asIdeal.primeCompl _
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ q.asIdeal.primeCompl))

/-- If `S ⊗ M = 0` and there is a homomorphism of `R`-algebras `S → S'`, then `S' ⊗ M = 0`. -/
theorem _root_.TensorProduct.subsingleton_of_algHom {R S S' M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing S'] [Algebra R S'] [AddCommGroup M] [Module R M] (f : S →ₐ[R] S')
    [Subsingleton (S ⊗[R] M)] : Subsingleton (S' ⊗[R] M) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R S S' := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S S' M).symm.injective.subsingleton

section LocalizationAtPrime

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (r : PrimeSpectrum R) (p : PrimeSpectrum A) (q : PrimeSpectrum B)
  [p.asIdeal.LiesOver r.asIdeal] [q.asIdeal.LiesOver r.asIdeal]

/-- If `A` and `B` are Tor independent over `R`, then `A_p` and `B_q` are Tor independent over `R_r`
for primes `p` and `q` over `r`. -/
private theorem TorIndependent.localization_atPrime (h : TorIndependent R A B) :
    letI : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
    letI : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
    TorIndependent (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal) := by
  let : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
  let : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
  change TorIndependent _ _ _
  rw [torIndependent_iff_subsingleton_tor] at h ⊢
  intro i hi
  let : Subsingleton (TorChangeOfRings.torObj R i A B) := h i hi
  let e := TorChangeOfRings.extensionMap R (Localization.AtPrime r.asIdeal) A B
    (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) i
    (IsScalarTower.toAlgHom R A _) (IsScalarTower.toAlgHom R B _)
  have : IsIso e := isIso_torExtensionMap_atPrime R A B r p q i
  have hz := (asIso e).isZero_iff.mp ((ModuleCat.extendScalars _).map_isZero
    (ModuleCat.isZero_iff_subsingleton.mpr inferInstance))
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz
  exact hs

/-- If `A_p` and `B_q` are Tor independent over `R_r` for primes `p` and `q` over `r`, then the base
change of `Torᵢ(A, B)` to `A_p ⊗ B_q` over `R_r` is zero for `i > 0`. -/
private theorem subsingleton_tensorProduct_tor_of_localization_atPrime (i : ℕ) (hi : 0 < i) :
    letI : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
    letI : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
    letI : Algebra (A ⊗[R] B) (Localization.AtPrime p.asIdeal ⊗[Localization.AtPrime r.asIdeal]
        Localization.AtPrime q.asIdeal) :=
      (TorChangeOfRings.tensorProductMap R (Localization.AtPrime r.asIdeal) A B
        (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)
        (IsScalarTower.toAlgHom R A _) (IsScalarTower.toAlgHom R B _)).toAlgebra
    letI := TorChangeOfRings.moduleStructure R A B i
    TorIndependent (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime q.asIdeal) →
      Subsingleton ((Localization.AtPrime p.asIdeal ⊗[Localization.AtPrime r.asIdeal]
        Localization.AtPrime q.asIdeal) ⊗[A ⊗[R] B] TorChangeOfRings.torObj R i A B) := by
  let : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
  let : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
  intro h
  have hlocal := (torIndependent_iff_subsingleton_tor _ _ _).mp h i hi
  let e := TorChangeOfRings.extensionMap R (Localization.AtPrime r.asIdeal) A B
    (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) i
    (IsScalarTower.toAlgHom R A _) (IsScalarTower.toAlgHom R B _)
  have : IsIso e := isIso_torExtensionMap_atPrime R A B r p q i
  exact ((ModuleCat.mono_iff_injective e).mp inferInstance).subsingleton

/-- For a prime `s` of `A ⊗_R B` over `p` and `q`, there is a homomorphism of `A ⊗_R B`-algebras
from `A_p ⊗ B_q` over `R_r` to `(A ⊗_R B)_s`. -/
private theorem nonempty_algHom_localization_atPrime (s : PrimeSpectrum (A ⊗[R] B))
    (hp : p.asIdeal = s.asIdeal.comap (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B))
    (hq : q.asIdeal = s.asIdeal.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)) :
    letI : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
    letI : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
    letI : Algebra (A ⊗[R] B) (Localization.AtPrime p.asIdeal ⊗[Localization.AtPrime r.asIdeal]
        Localization.AtPrime q.asIdeal) :=
      (TorChangeOfRings.tensorProductMap R (Localization.AtPrime r.asIdeal) A B
        (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)
        (IsScalarTower.toAlgHom R A _) (IsScalarTower.toAlgHom R B _)).toAlgebra
    Nonempty ((Localization.AtPrime p.asIdeal ⊗[Localization.AtPrime r.asIdeal]
      Localization.AtPrime q.asIdeal) →ₐ[A ⊗[R] B] Localization.AtPrime s.asIdeal) := by
  let : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
  let : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
  let fA := IsScalarTower.toAlgHom R A (Localization.AtPrime p.asIdeal)
  let fB := IsScalarTower.toAlgHom R B (Localization.AtPrime q.asIdeal)
  let f := TorChangeOfRings.tensorProductMap R (Localization.AtPrime r.asIdeal) A B
    (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) fA fB
  let := f.toAlgebra
  let gA := Localization.localAlgHom p.asIdeal s.asIdeal
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) hp
  let gB := Localization.localAlgHom q.asIdeal s.asIdeal
    (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) hq
  let g := (Algebra.TensorProduct.lift gA gB (fun _ _ ↦ Commute.all _ _)).toRingHom.comp
    (IsLocalization.algebraTensorEquiv r.asIdeal.primeCompl
      (Localization.AtPrime r.asIdeal)
      (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)).toRingHom
  have hg : g.comp f = algebraMap (A ⊗[R] B) (Localization.AtPrime s.asIdeal) := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hf : f (a ⊗ₜ[R] b) = fA a ⊗ₜ[Localization.AtPrime r.asIdeal] fB b := by
        simp [f, TorChangeOfRings.tensorProductMap, Algebra.TensorProduct.tmul_mul_tmul]
      rw [RingHom.comp_apply, hf]
      change gA (fA a) * gB (fB b) = _
      simp [gA, gB, fA, fB, Localization.localAlgHom, Localization.localRingHom_to_map,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp_all only [map_add]
  exact ⟨{ __ := g, commutes' := fun x ↦ congrArg (fun k : _ →+* _ ↦ k x) hg }⟩

end LocalizationAtPrime

/-- If `A_p` and `B_q` are Tor independent over `R_r` for all primes `p` and `q` over `r`, then the
localization of `Torᵢ(A, B)` at every prime of `A ⊗_R B` is zero for `i > 0`. -/
private theorem subsingleton_localizedModule_tor {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (s : PrimeSpectrum (A ⊗[R] B))
    (h : ∀ (r : PrimeSpectrum R) (p : PrimeSpectrum A) (q : PrimeSpectrum B)
      (hp : r.asIdeal = p.asIdeal.comap (algebraMap R A))
      (hq : r.asIdeal = q.asIdeal.comap (algebraMap R B)),
      letI : p.asIdeal.LiesOver r.asIdeal := ⟨hp⟩
      letI : q.asIdeal.LiesOver r.asIdeal := ⟨hq⟩
      letI : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal) :=
        Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
      letI : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal) :=
        Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
      TorIndependent (Localization.AtPrime r.asIdeal)
        (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal))
    (i : ℕ) (hi : 0 < i) :
    letI := TorChangeOfRings.moduleStructure R A B i
    Subsingleton (LocalizedModule s.asIdeal.primeCompl (TorChangeOfRings.torObj R i A B)) := by
  let r := PrimeSpectrum.comap (algebraMap R (A ⊗[R] B)) s
  let p := PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom s
  let q := PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom s
  have hp : r.asIdeal = p.asIdeal.comap (algebraMap R A) := by
    change s.asIdeal.comap _ = (s.asIdeal.comap _).comap _
    rw [Ideal.comap_comap]
    congr 1
  have hq : r.asIdeal = q.asIdeal.comap (algebraMap R B) := by
    change s.asIdeal.comap _ = (s.asIdeal.comap _).comap _
    rw [Ideal.comap_comap]
    congr 1
    ext b
    exact (Algebra.TensorProduct.includeRight.commutes b).symm
  let : p.asIdeal.LiesOver r.asIdeal := ⟨hp⟩
  let : q.asIdeal.LiesOver r.asIdeal := ⟨hq⟩
  let : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
  let : Algebra (Localization.AtPrime r.asIdeal) (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
  let : Algebra (A ⊗[R] B) (Localization.AtPrime p.asIdeal ⊗[Localization.AtPrime r.asIdeal]
      Localization.AtPrime q.asIdeal) :=
    (TorChangeOfRings.tensorProductMap R (Localization.AtPrime r.asIdeal) A B
      (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)
      (IsScalarTower.toAlgHom R A _) (IsScalarTower.toAlgHom R B _)).toAlgebra
  let := TorChangeOfRings.moduleStructure R A B i
  have := subsingleton_tensorProduct_tor_of_localization_atPrime r p q i hi (h r p q hp hq)
  obtain ⟨g⟩ := nonempty_algHom_localization_atPrime r p q s rfl rfl
  have := TensorProduct.subsingleton_of_algHom (M := TorChangeOfRings.torObj R i A B) g
  exact (LocalizedModule.equivTensorProduct s.asIdeal.primeCompl _).injective.subsingleton

/-- For `R`-algebras `A` and `B` the following are equivalent:

1. `A` and `B` are Tor independent over `R`;
2. `A_p` and `B_q` are Tor independent over `R_r` for all primes `p` and `q` over `r`;
3. for every `i > 0` the localization of `Torᵢ(A, B)` at every prime of `A ⊗[R] B` is zero. -/
@[stacks 08HX]
theorem torIndependent_localizations_tfae
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    List.TFAE [
      TorIndependent R A B,
      (∀ (r : PrimeSpectrum R) (p : PrimeSpectrum A) (q : PrimeSpectrum B)
        (hp : r.asIdeal = p.asIdeal.comap (algebraMap R A))
        (hq : r.asIdeal = q.asIdeal.comap (algebraMap R B)),
        letI : p.asIdeal.LiesOver r.asIdeal := ⟨hp⟩
        letI : q.asIdeal.LiesOver r.asIdeal := ⟨hq⟩
        letI : Algebra (Localization.AtPrime r.asIdeal)
            (Localization.AtPrime p.asIdeal) :=
          Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
        letI : Algebra (Localization.AtPrime r.asIdeal)
            (Localization.AtPrime q.asIdeal) :=
          Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
        TorIndependent (Localization.AtPrime r.asIdeal)
          (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)),
      (∀ (i : ℕ), 0 < i → ∀ s : PrimeSpectrum (A ⊗[R] B),
        letI := TorChangeOfRings.moduleStructure R A B i
        Subsingleton
          (LocalizedModule s.asIdeal.primeCompl (TorChangeOfRings.torObj R i A B)))] := by
  tfae_have 1 → 2 := fun h r p q hp hq ↦
    haveI : p.asIdeal.LiesOver r.asIdeal := ⟨hp⟩
    haveI : q.asIdeal.LiesOver r.asIdeal := ⟨hq⟩
    h.localization_atPrime r p q
  tfae_have 2 → 3 := fun h i hi s ↦
    subsingleton_localizedModule_tor s (fun r p q hp hq ↦ h r p q hp hq) i hi
  tfae_have 3 → 1 := by
    intro h
    rw [torIndependent_iff_subsingleton_tor]
    intro i hi
    let := TorChangeOfRings.moduleStructure R A B i
    exact Module.subsingleton_of_localization_maximal
      (fun P _ ↦ LocalizedModule P.primeCompl (TorChangeOfRings.torObj R i A B))
      (fun P _ ↦ LocalizedModule.mkLinearMap P.primeCompl _)
      (fun P _ ↦ h i hi ⟨P, inferInstance⟩)
  tfae_finish

end


end RingTheory.TorIndependence
