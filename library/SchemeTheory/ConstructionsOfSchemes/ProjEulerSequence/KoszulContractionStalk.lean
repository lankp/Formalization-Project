/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/WedgeFiltrationArrow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.ProjEulerSequence.ExteriorPowerMono
public import Preliminaries.SheavesOfModules.ProjEulerSequence.KoszulContraction
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.StalkSplitting
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The Koszul contraction on stalks

Let `M` be a sheaf of modules on a ringed space and `φ : M ⟶ 𝒪` a morphism. The contraction with `φ`
is a morphism `⋀^{m+1} M ⟶ ⋀^m M`. On the stalk at `x` it is the contraction of the exterior powers
of `Mₓ` with the functional given by `φ`, for the isomorphism `(⋀^m M)ₓ ≅ ⋀^m Mₓ`.

## Main results

* `exteriorPower.map_comp_contraction`: the contraction of exterior powers of modules is natural.
* `SheafOfModules.exteriorPowerStalkEquiv_stalkMapL_exteriorContraction`: the contraction with `φ`
  on stalks.
* `DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv_germ`: the isomorphism of the stalk
  of the unit sheaf of modules with the local ring sends germs to germs.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TopologicalSpace Opposite
open AlgebraicGeometry

universe u

/-! ### Contraction and functoriality of exterior powers of modules -/

namespace exteriorPower

section Naturality

variable {S : Type u} [CommRing S] {M N : Type u} [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N]

/-- For a linear map `g : M ⟶ N` and a functional `ξ` on `N`, the contraction with `ξ ∘ g` followed
by `⋀^m g` is `⋀^{m+1} g` followed by the contraction with `ξ`. -/
theorem map_comp_contraction (ξ : N →ₗ[S] S) (g : M →ₗ[S] N) (m : ℕ) :
    map m g ∘ₗ contraction (ξ ∘ₗ g) m = contraction ξ m ∘ₗ map (m + 1) g := by
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  have h (i : Fin (m + 1)) : g ∘ i.removeNth v = i.removeNth (g ∘ v) := rfl
  simp only [LinearMap.compAlternatingMap_apply, map_apply_ιMulti,
    contraction_ιMulti, map_sum, map_zsmul, LinearMap.map_smul_of_tower, LinearMap.comp_apply,
    h, Function.comp_apply]

end Naturality

end exteriorPower

/-! ### The stalk of the Koszul contraction on exterior powers of a sheaf of modules -/

namespace SheafOfModules

section ContractionStalk

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {M : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (A : GradedAlgebra.{u, u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp))
  (gen : M ⟶ A.piece 1) (hA : GradedAlgebra.IsExteriorAlgebra A gen)

/-- The isomorphism `(⋀^m M)ₓ ≅ ⋀^m Mₓ` sends the germ of `s₁ ∧ ⋯ ∧ sₘ` to the wedge product of the
germs. -/
theorem exteriorPowerStalkEquiv_germ_extPowCmp_ιMulti (m : ℕ) (x : ↥X) (U : Opens ↥X)
    (hx : x ∈ U) (s : Fin m → M.val.obj (op U)) :
    exteriorPowerStalkEquiv A gen hA m x
        (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx
          ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
              gen hA.1 m).app (op U)
            (exteriorPower.ιMulti
              ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m s))) =
      exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) m
        fun i ↦ TopCat.Presheaf.germ M.val.presheaf U x hx (s i) := by
  refine Eq.trans (congrArg (fun z ↦ exteriorPowerStalkEquiv A gen hA m x
      (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx z))
    (DCAG.GradedAlgebra.extCmpSections_ιMulti A.toPresheafGradedAlgebra gen.val
      (fun Y y ↦ hA.1 Y y) m (op U) s)) ?_
  exact exteriorPowerStalkEquiv_germ_homogeneousProd A gen hA m x U hx s

variable (φ : M ⟶ SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp))

/-- The isomorphism `(⋀^m M)ₓ ≅ ⋀^m Mₓ` sends the germ of a linear combination to the linear
combination of the images of the germs. -/
theorem germ_smul_sum_extPowCmp (m : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (a : Fin (m + 1) → ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)))
    (w : Fin (m + 1) → (PresheafOfModules.extPow m M.val).obj (op U)) :
    exteriorPowerStalkEquiv A gen hA m x
        (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx
          ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
              gen hA.1 m).app (op U) (∑ k, a k • w k))) =
      ∑ k, TopCat.Presheaf.germ Osharp.obj U x hx (a k) •
        exteriorPowerStalkEquiv A gen hA m x
          (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx
            ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
                gen hA.1 m).app (op U) (w k))) := by
  change exteriorPowerStalkEquiv A gen hA m x
    (PresheafOfModules.germₛₗ (A.piece (m : ℤ)).val x U hx _) = _
  simp only [map_sum, map_smul, map_smulₛₗ, PresheafOfModules.germₛₗ_apply]

/-- The germ of `(-1)ᵏ φ(t)` is `(-1)ᵏ ψ(tₓ)`, for the functional `ψ` on the stalk given by `φ`. -/
theorem germ_sign_mul_unitDualApp (x : ↥X) (U : Opens ↥X) (hx : x ∈ U) (k : ℕ)
    (ψ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk Osharp.obj x))
    (hψ : ∀ (V : Opens ↥X) (hv : x ∈ V) (t : M.val.obj (op V)),
      ψ (TopCat.Presheaf.germ M.val.presheaf V x hv t) =
        TopCat.Presheaf.germ Osharp.obj V x hv (unitDualApp φ (op V) t))
    (t : M.val.obj (op U)) :
    TopCat.Presheaf.germ Osharp.obj U x hx
        ((-1 : (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) ^ k *
          unitDualApp φ (op U) t) =
      (-1 : ↑(TopCat.Presheaf.stalk Osharp.obj x)) ^ k *
        ψ (TopCat.Presheaf.germ M.val.presheaf U x hx t) := by
  simp only [map_mul, map_pow, map_neg, map_one, hψ U hx t]

/-- On the germ of a wedge product of sections, the contraction with `φ` on the stalk is the
contraction with `ψ` of the wedge product of the germs. -/
theorem exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_germ_ιMulti (m : ℕ) (x : ↥X)
    (ψ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk Osharp.obj x))
    (hψ : ∀ (V : Opens ↥X) (hv : x ∈ V) (t : M.val.obj (op V)),
      ψ (TopCat.Presheaf.germ M.val.presheaf V x hv t) =
        TopCat.Presheaf.germ Osharp.obj V x hv (unitDualApp φ (op V) t))
    (U : Opens ↥X) (hx : x ∈ U) (s : Fin (m + 1) → M.val.obj (op U)) :
    exteriorPowerStalkEquiv A gen hA m x
        (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val
          (TopCat.Presheaf.germ (A.piece ((m + 1 : ℕ) : ℤ)).val.presheaf U x hx
            ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
                gen hA.1 (m + 1)).app (op U)
              (exteriorPower.ιMulti
                ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) (m + 1) s)))) =
      exteriorPower.contraction ψ m
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) (m + 1)
          fun i ↦ TopCat.Presheaf.germ M.val.presheaf U x hx (s i)) := by
  refine Eq.trans (congrArg (exteriorPowerStalkEquiv A gen hA m x)
    (PresheafOfModules.stalkMapL_germ x (exteriorContraction M A gen hA φ m).val U hx _)) ?_
  refine Eq.trans (congrArg (fun z ↦ exteriorPowerStalkEquiv A gen hA m x
      (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx z))
    (extPowCmp_app_exteriorContraction_ιMulti M A gen hA φ m (op U) s)) ?_
  refine Eq.trans (germ_smul_sum_extPowCmp A gen hA m x U hx
    (fun k ↦ (-1 : (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) ^ (k : ℕ) *
      unitDualApp φ (op U) (s k))
    (fun k ↦ exteriorPower.ιMulti
      ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m
      fun j ↦ s (k.succAbove j))) ?_
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· • ·)
    (germ_sign_mul_unitDualApp φ x U hx (k : ℕ) ψ hψ (s k))
    (exteriorPowerStalkEquiv_germ_extPowCmp_ιMulti A gen hA m x U hx fun j ↦ s (k.succAbove j))) ?_
  exact Eq.trans
    (DCAG.RegularSequence.koszulD_ιMulti ψ m
      (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U x hx (s i))).symm
    (DFunLike.congr_fun (exteriorPower.contraction_eq_koszulD ψ m) _).symm

/-- The contraction with `φ` on the stalk is the contraction with `ψ`, on the image of an element of
`⋀^{m+1} Mₓ`. -/
theorem exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_symm (m : ℕ) (x : ↥X)
    (ψ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk Osharp.obj x))
    (hψ : ∀ (V : Opens ↥X) (hv : x ∈ V) (t : M.val.obj (op V)),
      ψ (TopCat.Presheaf.germ M.val.presheaf V x hv t) =
        TopCat.Presheaf.germ Osharp.obj V x hv (unitDualApp φ (op V) t))
    (w : ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^(m + 1)
      ↑(TopCat.Presheaf.stalk M.val.presheaf x)) :
    exteriorPowerStalkEquiv A gen hA m x
        (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val
          ((exteriorPowerStalkEquiv A gen hA (m + 1) x).symm w)) =
      exteriorPower.contraction ψ m w := by
  have hgen : ∀ v : Fin (m + 1) → ↑(TopCat.Presheaf.stalk M.val.presheaf x),
      exteriorPowerStalkEquiv A gen hA m x
          (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val
            ((exteriorPowerStalkEquiv A gen hA (m + 1) x).symm
              (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) (m + 1) v))) =
        exteriorPower.contraction ψ m
          (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) (m + 1) v) := by
    intro v
    refine (exists_germ_eq_family M x (m + 1) v).elim fun U h1 ↦ h1.elim fun hx h2 ↦
      h2.elim fun s hs ↦ ?_
    have hv : v = fun i ↦ TopCat.Presheaf.germ M.val.presheaf U x hx (s i) :=
      funext fun i ↦ (hs i).symm
    subst hv
    refine Eq.trans (congrArg (fun y ↦ exteriorPowerStalkEquiv A gen hA m x
      (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val y))
      ((LinearEquiv.symm_apply_eq _).2
        (exteriorPowerStalkEquiv_germ_extPowCmp_ιMulti A gen hA (m + 1) x U hx s).symm)) ?_
    exact exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_germ_ιMulti A gen hA φ m x ψ hψ
      U hx s
  have hL : (exteriorPowerStalkEquiv A gen hA m x).toLinearMap ∘ₗ
        (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val ∘ₗ
          (exteriorPowerStalkEquiv A gen hA (m + 1) x).symm.toLinearMap) =
      exteriorPower.contraction ψ m :=
    LinearMap.ext_on_range (exteriorPower.ιMulti_span _ (m + 1) _) hgen
  exact DFunLike.congr_fun hL w

/-- Let `ψ` be the functional on `Mₓ` given by a morphism `φ : M ⟶ 𝒪`. The stalk at `x` of the
contraction with `φ` is the contraction with `ψ`, for the isomorphism `(⋀^m M)ₓ ≅ ⋀^m Mₓ`. -/
theorem exteriorPowerStalkEquiv_stalkMapL_exteriorContraction (m : ℕ) (x : ↥X)
    (ψ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk Osharp.obj x))
    (hψ : ∀ (V : Opens ↥X) (hv : x ∈ V) (t : M.val.obj (op V)),
      ψ (TopCat.Presheaf.germ M.val.presheaf V x hv t) =
        TopCat.Presheaf.germ Osharp.obj V x hv (unitDualApp φ (op V) t))
    (t : ↑(TopCat.Presheaf.stalk (A.piece ((m + 1 : ℕ) : ℤ)).val.presheaf x)) :
    exteriorPowerStalkEquiv A gen hA m x
        (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val t) =
      exteriorPower.contraction ψ m (exteriorPowerStalkEquiv A gen hA (m + 1) x t) := by
  simpa only [LinearEquiv.symm_apply_apply] using
    exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_symm A gen hA φ m x ψ hψ
      (exteriorPowerStalkEquiv A gen hA (m + 1) x t)

end ContractionStalk

end SheafOfModules

namespace DCAG.AlgebraicGeometry.ProjEulerSequence

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

/-! ### The stalk of the unit sheaf of modules -/

section UnitGerm

variable {X : TopCat.{u}} (Oc : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}) (x : ↥X)

/-- The isomorphism of the stalk of the unit sheaf of modules with the stalk of the structure sheaf
sends the germ of a section to its germ. -/
theorem unitStalkCommEquiv_germ (U : Opens ↥X) (hx : x ∈ U)
    (r : (SheafOfModules.unit (ringSheafOfComm Oc)).val.obj (op U)) :
    unitStalkCommEquiv Oc x
        (TopCat.Presheaf.germ (SheafOfModules.unit (ringSheafOfComm Oc)).val.presheaf U x hx r) =
      TopCat.Presheaf.germ Oc.obj U x hx r :=
  Eq.trans (congrArg (SemilinearStalk.commStalkRingEquiv Oc.obj x)
      (LocallyFreeRank.unitStalkLEquiv_germ
        (Oc.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x U hx r))
    (SemilinearStalk.commStalkRingEquiv_germ Oc.obj x U hx r)

end UnitGerm

end DCAG.AlgebraicGeometry.ProjEulerSequence

end
