/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleProjectiveImmersion/Basic.lean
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
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic

/-!
# Immersions into projective space over a base

## Main definitions

* `DCAG.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf`: the module `𝒪(1)` on `ℙⁿ_S`.
* `DCAG.AmpleProjectiveImmersion.liftOver`: the morphism `X ⟶ ℙⁿ_S` with components `X ⟶ S` and `X ⟶
  ℙⁿ_ℤ`.
* `DCAG.AmpleProjectiveImmersion.tensorPowerModule`: the tensor powers of an invertible module.
* `DCAG.AmpleProjectiveImmersion.HasImmersionTwistOver`: a module is the pullback of `𝒪(1)` under an
  immersion into a projective space over `S`.
* `DCAG.AmpleProjectiveImmersion.EventualImmersionTwist`: this holds for all large members of a
  family of modules.

## Main results

* `DCAG.AmpleProjectiveImmersion.hasImmersionTwist_iff`: `HasImmersionTwistOver` in terms of
  morphisms to `ℙⁿ_ℤ`.
* `DCAG.AmpleProjectiveImmersion.liftOverTwistIso`: the pullback of `𝒪(1)` under `liftOver f g` is
  its pullback under `g`.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AmpleProjectiveImmersion

/-! ### The hyperplane sheaf -/

/-- The module `𝒪(1)` on `ℙⁿ_ℤ`. -/
abbrev twistingSheafAtUniverse (n : ℕ) : (projectiveSpaceAtUniverse.{u} n).Modules := by
  letI : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  exact ProjectiveSpectrum.Proj.twistingSheaf
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) 1

/-- The module `𝒪(1)` on `ℙⁿ_S`, the pullback of that on `ℙⁿ_ℤ`. -/
abbrev projectiveSpaceTwistingSheaf (n : ℕ) (S : Scheme.{u}) :
    (projectiveSpaceOver n S).Modules :=
  (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse n S)).obj
    (twistingSheafAtUniverse n)

/-! ### Immersions into a fibre product -/

/-- A morphism to a fibre product is an immersion if one of its components is. -/
theorem isImmersion_lift {X Y Z T : Scheme.{u}} {a : Y ⟶ T} {b : Z ⟶ T} (p : X ⟶ Y) (q : X ⟶ Z)
    (h : p ≫ a = q ≫ b) [IsImmersion p] : IsImmersion (pullback.lift p q h) := by
  have : IsImmersion (pullback.lift p q h ≫ pullback.fst a b) := by rwa [pullback.lift_fst]
  exact IsImmersion.of_comp (pullback.lift p q h) (pullback.fst a b)

/-! ### Morphisms to projective space over a base -/

section Lift

variable {X S : Scheme.{u}} (f : X ⟶ S) {n : ℕ} (g : X ⟶ projectiveSpaceAtUniverse.{u} n)

/-- The morphism `X ⟶ ℙⁿ_S` with components `f : X ⟶ S` and `g : X ⟶ ℙⁿ_ℤ`. -/
def liftOver : X ⟶ projectiveSpaceOver n S :=
  pullback.lift f g (terminal.hom_ext _ _)

/-- The composition of `liftOver f g` with the structure morphism of `ℙⁿ_S` is `f`. -/
@[simp] theorem liftOver_fst :
    liftOver f g ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f :=
  pullback.lift_fst _ _ _

/-- The composition of `liftOver f g` with the projection to `ℙⁿ_ℤ` is `g`. -/
@[simp] theorem liftOver_snd :
    liftOver f g ≫ projectiveSpaceOver.toIntegralAtUniverse n S = g :=
  pullback.lift_snd _ _ _

/-- A morphism `X ⟶ ℙⁿ_S` over `S` is `liftOver` of its components. -/
theorem liftOver_eq (i : X ⟶ projectiveSpaceOver n S)
    (h : i ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f) :
    liftOver f (i ≫ projectiveSpaceOver.toIntegralAtUniverse n S) = i :=
  pullback.hom_ext (by rw [liftOver_fst, h]) (by rw [liftOver_snd])

/-- The pullback of `𝒪(1)` under `liftOver f g` is isomorphic to its pullback under `g`. -/
def liftOverTwistIso :
    (Scheme.Modules.pullback (liftOver f g)).obj (projectiveSpaceTwistingSheaf n S) ≅
      (Scheme.Modules.pullback g).obj (twistingSheafAtUniverse n) :=
  (Scheme.Modules.pullbackComp (liftOver f g)
      (projectiveSpaceOver.toIntegralAtUniverse n S)).app (twistingSheafAtUniverse n) ≪≫
    (Scheme.Modules.pullbackCongr (liftOver_snd f g)).app (twistingSheafAtUniverse n)

end Lift

/-! ### Tensor powers -/

/-- The `d`-th tensor power of an invertible module on a scheme, for `d ∈ ℤ`. -/
abbrev tensorPowerModule (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (d : ℤ) : X.Modules := by
  have hL : DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L :=
    inferInstance
  letI := DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L
  exact DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L d

/-! ### Modules that define immersions -/

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)

/-- There is a morphism `g : X ⟶ ℙⁿ_ℤ` such that `liftOver f g` is an immersion under which `M` is
the pullback of `𝒪(1)`. -/
def HasImmersionTwist : Prop :=
  ∃ (n : ℕ) (g : X ⟶ projectiveSpaceAtUniverse.{u} n), IsImmersion (liftOver f g) ∧
    Nonempty (M ≅
      (Scheme.Modules.pullback (liftOver f g)).obj (projectiveSpaceTwistingSheaf n S))

/-- There is an immersion `X ⟶ ℙⁿ_S` over `S` under which `M` is the pullback of `𝒪(1)`. -/
def HasImmersionTwistOver : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpaceOver n S), IsImmersion i ∧
    i ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f ∧
    Nonempty (M ≅ (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n S))

/-- The two forms of the condition that `M` is the pullback of `𝒪(1)` under an immersion into a
projective space over `S` are equivalent. -/
theorem hasImmersionTwist_iff : HasImmersionTwist f M ↔ HasImmersionTwistOver f M := by
  constructor
  · rintro ⟨n, g, hi, e⟩
    exact ⟨n, liftOver f g, hi, liftOver_fst f g, e⟩
  · rintro ⟨n, i, hi, hf, e⟩
    rw [← liftOver_eq f i hf] at hi e
    exact ⟨n, _, hi, e⟩

/-! ### Families of modules -/

/-- All members of large degree of a family of modules are pullbacks of `𝒪(1)` under immersions into
projective spaces over `S`. -/
def EventualImmersionTwist (pow : ℤ → X.Modules) : Prop :=
  ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → HasImmersionTwist f (pow (d : ℤ))

/-- A family with `EventualImmersionTwist` has a degree `d₀ ≥ 1` such that each member of degree `d
≥ d₀` is the pullback of `𝒪(1)` under an immersion into a projective space over `S`. -/
theorem exists_immersion_of_eventualImmersionTwist {pow : ℤ → X.Modules}
    (h : EventualImmersionTwist f pow) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (n : ℕ) (i : X ⟶ projectiveSpaceOver n S),
        IsImmersion i ∧
        i ≫ pullback.fst (terminal.from S)
          (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f ∧
        Nonempty (pow (d : ℤ) ≅
          (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n S)) := by
  obtain ⟨d₀, hd₀, hd⟩ := h
  exact ⟨d₀, hd₀, fun d hdd => (hasImmersionTwist_iff f _).mp (hd d hdd)⟩

end DCAG.AmpleProjectiveImmersion

end
