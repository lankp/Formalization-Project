/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionIdealSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.DerivedCategories.ShortComplex.ShortExactTransport
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.Divisors.PullbackUnit
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist

/-!
# The ideal sequence of a regular section

Let `s` be a regular section of an invertible module `L` on a scheme `X`, with zero scheme `i : Z(s)
⟶ X`, and `M` an inverse of `L`. The sequence `0 ⟶ M ⟶ 𝒪_X ⟶ i_* 𝒪_{Z(s)} ⟶ 0` is exact, where the
first morphism is the multiplication by `s`.

## Main results

* `AlgebraicGeometry.unitToPushforwardObjUnit_eq_unit_comp_pullback`
* `AlgebraicGeometry.shortExact_zeroScheme_ideal_of_tensorIsoUnit`

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal

namespace AlgebraicGeometry

/-- Let `i : Z ⟶ X` be a morphism of schemes and `θ : A ≅ 𝒪_X`. The composite of `θ` with `𝒪_X ⟶ i_*
𝒪_Z` is the composite of the unit `A ⟶ i_* i^* A` with the morphism given by `θ`. -/
theorem unitToPushforwardObjUnit_eq_unit_comp_pullback {X Z : Scheme.{u}} (i : Z ⟶ X)
    (A : X.Modules) (θ : A ≅ SheafOfModules.unit X.ringCatSheaf) :
    θ.hom ≫ SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom =
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫
        (Scheme.Modules.pushforward i).map
          ((Scheme.Modules.pullback i).map θ.hom ≫ DCAG.Divisors.unitComparison i) :=
  have hn : θ.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit X.ringCatSheaf) =
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫
        (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map θ.hom) :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.naturality θ.hom
  have hadj : (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pushforward i).map (DCAG.Divisors.unitComparison i) =
      SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      i.toRingCatSheafHom
  ((congrArg (fun k ↦ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫ k)
      (Functor.map_comp (Scheme.Modules.pushforward i) ((Scheme.Modules.pullback i).map θ.hom)
        (DCAG.Divisors.unitComparison i))).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ (Scheme.Modules.pushforward i).map
            (DCAG.Divisors.unitComparison i)) hn.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (fun k ↦ θ.hom ≫ k) hadj))))).symm

variable (X : Scheme.{u}) (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- Let `s` be a regular section of an invertible module `L`, with zero scheme `i : Z(s) ⟶ X`, and
let `θ : M ⊗ L ≅ 𝒪_X`. The sequence `0 ⟶ M ⟶ 𝒪_X ⟶ i_* 𝒪_{Z(s)} ⟶ 0` is exact, where the first
morphism is the multiplication by `s`. -/
theorem shortExact_zeroScheme_ideal_of_tensorIsoUnit (s : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (θ : M ⊗ L ≅ SheafOfModules.unit X.ringCatSheaf) :
    let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
    let u : M ⟶ SheafOfModules.unit X.ringCatSheaf :=
      ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≫ θ.hom
    let q : SheafOfModules.unit X.ringCatSheaf ⟶
        (Scheme.Modules.pushforward i).obj
          (SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf) :=
      SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
    ∃ h : u ≫ q = 0, (ShortComplex.mk u q h).ShortExact := by
  obtain ⟨h0, hse⟩ := shortExact_zeroScheme_twist_of_isRegularSection X L s hs M
  exact DCAG.ShortComplex.shortExact_transport₂₃ hse θ
    ((Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).mapIso
      ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).mapIso θ ≪≫
        asIso (DCAG.Divisors.unitComparison
          (zeroScheme X L (s.eval (op ⊤))).subschemeι)))
    (unitToPushforwardObjUnit_eq_unit_comp_pullback
      (zeroScheme X L (s.eval (op ⊤))).subschemeι (M ⊗ L) θ)

end AlgebraicGeometry

end
