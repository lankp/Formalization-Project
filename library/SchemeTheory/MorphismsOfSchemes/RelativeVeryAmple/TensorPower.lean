/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeVeryAmple/TensorPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.Topology.Separation.IsolatedPoint
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tensor powers of invertible modules and ampleness

Ampleness of an invertible module depends only on its isomorphism class, and an invertible module
with an ample positive tensor power is ample, absolutely and relative to a morphism.

## Main definitions

* `DCAG.RelativeVeryAmple.tensorModules`, `DCAG.RelativeVeryAmple.tensorModulesMapIso`: the tensor
  product of modules on a scheme and its functoriality for isomorphisms.
* `DCAG.RelativeVeryAmple.pullbackTensorModulesIso`: `f^* (A ⊗ B) ≅ f^* A ⊗ f^* B`.
* `DCAG.RelativeVeryAmple.tensorPowModuleCongr`: tensor powers with equal exponents.
* `DCAG.RelativeVeryAmple.tensorPowModuleIsoOfIso`: isomorphic invertible modules have isomorphic
  tensor powers.
* `DCAG.RelativeVeryAmple.tensorPowModulePowIso`: `(L ^⊗ d) ^⊗ n ≅ L ^⊗ (d * n)`.
* `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso`: `f^* (L ^⊗ n) ≅ (f^* L) ^⊗ n`.

## Main results

* `DCAG.RelativeVeryAmple.isAmple_congr`: ampleness is invariant under isomorphism.
* `DCAG.RelativeVeryAmple.isAmple_of_isAmple_tensorPowModule`,
  `DCAG.RelativeVeryAmple.isRelativelyAmple_of_isRelativelyAmple_tensorPowModule`: ampleness from a
  tensor power.

## References

* [Stacks Project, Tag 01PT](https://stacks.math.columbia.edu/tag/01PT)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe u

namespace DCAG.RelativeVeryAmple

/-! ### The tensor product of `𝒪_X`-modules, with no monoidal instance -/

/-- The tensor product of two modules on a scheme. It is an abbreviation, so that it unifies with
the tensor product of modules on ringed spaces. -/
abbrev tensorModules (X : Scheme.{u}) (A B : X.Modules) : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).obj (A)).obj (B))

/-- The isomorphism of tensor products given by isomorphisms of the factors. -/
def tensorModulesMapIso (X : Scheme.{u}) {A A' B B' : X.Modules} (e : A ≅ A') (g : B ≅ B') :
    tensorModules X A B ≅ tensorModules X A' B' :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
        (X.presheaf) (forget₂ CommRingCat RingCat)
        ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).mapIso e).app B ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
        (X.presheaf) (forget₂ CommRingCat RingCat)
        ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).obj A').mapIso g

/-- **Stacks 01CD, for schemes.** Pullback of modules commutes with tensor products. -/
def pullbackTensorModulesIso {X S : Scheme.{u}} (f : X ⟶ S) (A B : S.Modules) :
    (modulePullback f.toLRSHom.toShHom).obj (tensorModules S A B) ≅
      tensorModules X ((modulePullback f.toLRSHom.toShHom).obj A)
        ((modulePullback f.toLRSHom.toShHom).obj B) :=
  (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).app (A, B)

/-! ### Reindexing, and the degrees the ampleness predicate can see -/

/-- Tensor powers of an invertible module with equal exponents are isomorphic. -/
def tensorPowModuleCongr (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L] {n m : ℤ}
    (h : n = m) : tensorPowModule X L n ≅ tensorPowModule X L m :=
  eqToIso (by rw [h])

/-- If `pow n ≅ pow' (m n)` for all `n`, where `m` sends positive integers to positive integers,
then ampleness for `pow` implies ampleness for `pow'`. -/
private theorem isAmpleForPowers_of_iso_comp {X : Scheme.{u}} {pow pow' : ℤ → X.Modules}
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ n → 1 ≤ m n) (e : ∀ n : ℕ, pow (n : ℤ) ≅ pow' (m n : ℤ)) :
    IsAmpleForPowers X pow → IsAmpleForPowers X pow' := by
  rintro ⟨hc, h⟩
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨n, hn, s, U, hU, hxU, hUaff⟩ := h x
  exact ⟨m n, hm n hn, (e n).hom.app ⊤ s, U, hU.trans (nonvanishingLocus_congr (e n) s).symm,
    hxU, hUaff⟩

/-- Families of modules that are isomorphic in every nonnegative degree are ample at the same time.
-/
theorem isAmpleForPowers_congr_nat {X : Scheme.{u}} {pow pow' : ℤ → X.Modules}
    (e : ∀ n : ℕ, pow (n : ℤ) ≅ pow' (n : ℤ)) :
    IsAmpleForPowers X pow ↔ IsAmpleForPowers X pow' :=
  ⟨isAmpleForPowers_of_iso_comp id (fun _ => id) e,
    isAmpleForPowers_of_iso_comp id (fun _ => id) fun n => (e n).symm⟩

/-! ### The three isomorphisms of tensor powers -/

/-- Isomorphic invertible modules have isomorphic tensor powers in every nonnegative degree. -/
def tensorPowModuleIsoOfIso (X : Scheme.{u}) (N N' : X.Modules) [IsInvertibleModule X N]
    [IsInvertibleModule X N'] (e : N ≅ N') :
    (n : ℕ) → tensorPowModule X N (n : ℤ) ≅ tensorPowModule X N' (n : ℤ)
  | 0 => tensorPowModuleZeroIso X N ≪≫ (tensorPowModuleZeroIso X N').symm
  | (n + 1) =>
      tensorPowModuleCongr X N (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring) ≪≫
        (tensorPowModuleAddIso X N (n : ℤ) 1).symm ≪≫
        tensorModulesMapIso X (tensorPowModuleIsoOfIso X N N' e n)
          (tensorPowModuleOneIso X N ≪≫ e ≪≫ (tensorPowModuleOneIso X N').symm) ≪≫
        tensorPowModuleAddIso X N' (n : ℤ) 1 ≪≫
        tensorPowModuleCongr X N' (show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring)

/-- The isomorphism `(L ^⊗ d) ^⊗ n ≅ L ^⊗ (d * n)` for an integer `d` and a natural number `n`. -/
def tensorPowModulePowIso (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L] (d : ℤ) :
    (n : ℕ) →
      tensorPowModule X (tensorPowModule X L d) (n : ℤ) ≅ tensorPowModule X L (d * (n : ℤ))
  | 0 =>
      tensorPowModuleZeroIso X (tensorPowModule X L d) ≪≫
        (tensorPowModuleZeroIso X L).symm ≪≫
        tensorPowModuleCongr X L (show (0 : ℤ) = d * ((0 : ℕ) : ℤ) by push_cast; ring)
  | (n + 1) =>
      tensorPowModuleCongr X (tensorPowModule X L d)
          (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring) ≪≫
        (tensorPowModuleAddIso X (tensorPowModule X L d) (n : ℤ) 1).symm ≪≫
        tensorModulesMapIso X (tensorPowModulePowIso X L d n)
          (tensorPowModuleOneIso X (tensorPowModule X L d)) ≪≫
        tensorPowModuleAddIso X L (d * (n : ℤ)) d ≪≫
        tensorPowModuleCongr X L
          (show d * (n : ℤ) + d = d * ((n + 1 : ℕ) : ℤ) by push_cast; ring)

/-- Pullback of modules commutes with the tensor powers of an invertible module in every nonnegative
degree. -/
def pullbackTensorPowModuleIso {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [IsInvertibleModule S M] :
    (n : ℕ) →
      (modulePullback f.toLRSHom.toShHom).obj (tensorPowModule S M (n : ℤ)) ≅
        tensorPowModule X ((modulePullback f.toLRSHom.toShHom).obj M) (n : ℤ)
  | 0 =>
      (modulePullback f.toLRSHom.toShHom).mapIso (tensorPowModuleZeroIso S M) ≪≫
        DCAG.RelativeAmple.pullbackUnitModuleIso f ≪≫
        (tensorPowModuleZeroIso X ((modulePullback f.toLRSHom.toShHom).obj M)).symm
  | (n + 1) =>
      (modulePullback f.toLRSHom.toShHom).mapIso
          (tensorPowModuleCongr S M (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring) ≪≫
            (tensorPowModuleAddIso S M (n : ℤ) 1).symm) ≪≫
        pullbackTensorModulesIso f (tensorPowModule S M (n : ℤ)) (tensorPowModule S M 1) ≪≫
        tensorModulesMapIso X (pullbackTensorPowModuleIso f M n)
          ((modulePullback f.toLRSHom.toShHom).mapIso (tensorPowModuleOneIso S M) ≪≫
            (tensorPowModuleOneIso X ((modulePullback f.toLRSHom.toShHom).obj M)).symm) ≪≫
        tensorPowModuleAddIso X ((modulePullback f.toLRSHom.toShHom).obj M) (n : ℤ) 1 ≪≫
        tensorPowModuleCongr X ((modulePullback f.toLRSHom.toShHom).obj M)
          (show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring)

/-! ### The two constructions of the tensor powers agree -/

/-- An invertible module on a scheme is invertible for the tensor product,
`DCAG.SheafOfModules.IsInvertible` ([Stacks, Tag 01CS]). -/
theorem stacksIsInvertible (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L :=
  ‹_›

/-- The tensor product with an invertible module is an equivalence of categories. -/
theorem isEquivalence_tensorRightFunctor_of_isInvertibleModule (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).flip.obj
        (L))).IsEquivalence := by
  let _ := stacksIsInvertible X L
  exact DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L

/-! ### Ampleness is an invariant of the isomorphism class -/

/-- Isomorphic invertible modules are ample at the same time. -/
theorem isAmple_congr {X : Scheme.{u}} (N N' : X.Modules) [hN : IsInvertibleModule X N]
    [hN' : IsInvertibleModule X N'] (e : N ≅ N') : IsAmple X N ↔ IsAmple X N' :=
  isAmpleForPowers_congr_nat (tensorPowModuleIsoOfIso X N N' e)

/-! ### Ampleness of a module with an ample power -/

/-- An invertible module with an ample positive tensor power is ample (one implication of Stacks
01PT). -/
theorem isAmple_of_isAmple_tensorPowModule {X : Scheme.{u}} (L : X.Modules)
    [IsInvertibleModule X L] (d : ℕ) (hd : 1 ≤ d)
    (h : IsAmple X (tensorPowModule X L (d : ℤ))) : IsAmple X L := by
  refine isAmpleForPowers_of_iso_comp (fun n => d * n)
    (fun n hn => Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by lia) (by lia)))
    (fun n => tensorPowModulePowIso X L (d : ℤ) n ≪≫
      tensorPowModuleCongr X L (show (d : ℤ) * (n : ℤ) = ((d * n : ℕ) : ℤ) by push_cast; ring))
    h

/-- An invertible module with a positive tensor power ample relative to `f` is ample relative to
`f`. -/
@[ega "II 4.6.9" "Clause (i)"]
theorem isRelativelyAmple_of_isRelativelyAmple_tensorPowModule {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] (d : ℕ) (hd : 1 ≤ d)
    (h : DCAG.RelativeAmple.IsRelativelyAmple f (tensorPowModule X L (d : ℤ))) :
    DCAG.RelativeAmple.IsRelativelyAmple f L := by
  refine ⟨h.1, fun V hV => isAmple_of_isAmple_tensorPowModule _ d hd ?_⟩
  exact (isAmple_congr _ _ (hN' := isInvertibleModule_tensorPowModule _ _ (d : ℤ))
    (pullbackTensorPowModuleIso (f ⁻¹ᵁ V).ι L d)).mp (h.2 V hV)

end DCAG.RelativeVeryAmple

end
