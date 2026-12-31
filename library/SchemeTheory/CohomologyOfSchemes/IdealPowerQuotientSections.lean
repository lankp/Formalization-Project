/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/IdealPowerQuotientSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.SectionsComplete
public import SchemeTheory.AlgebraicAndFormalGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme
public import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# Functions modulo a power of a sheaf of ideals

Let `𝓘` be a quasi-coherent sheaf of ideals on a scheme `Z`.  The module `𝒪_Z / 𝓘ⁿ 𝒪_Z` is the
direct image of the structure sheaf of the closed subscheme of `𝓘ⁿ`, compatibly with the maps for
`n ≤ m`.  If `Z` is a scheme over `Spec A` and `𝓘 = I 𝒪_Z`, then this subscheme is
`Z ×_{Spec A} Spec (A / Iⁿ)`.

## Main definitions

* `pushforwardUnitComparison`: the homomorphism `w_* 𝒪_W ⟶ v_* 𝒪_V` for a morphism `V ⟶ W` over `Z`.
* `idealPowerQuotientSubschemeIso`: the isomorphism of `𝒪_Z / 𝓘ⁿ 𝒪_Z` with the direct image.
* `idealPowerSubschemeIsoPullback`: the closed subscheme as a fibre product.

## Main results

* `idealPowerQuotientSubschemeIso_naturality`: the compatibility with the maps for `n ≤ m`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02OB, 0EL1
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace DCAG.Cohomology.FormalFunctions

open DCAG.Algebraization

/-! ### Cohomology in degree zero -/

/-- The functor `H⁰(W, -)` is the functor of global sections. -/
def moduleGlobalSectionsRightDerivedZeroIso (W : Scheme.{u}) :
    (AlgebraicGeometry.moduleGlobalSections W).rightDerived 0 ≅
      AlgebraicGeometry.moduleGlobalSections W :=
  (AlgebraicGeometry.moduleGlobalSections W).rightDerivedZeroIsoSelf

/-! ### Direct images of structure sheaves -/

section Comparison

variable {Z : Scheme.{u}}

/-- The value of a composite of homomorphisms on a section. -/
private theorem comp_app_apply {W : Scheme.{u}} {M N K : W.Modules} (f : M ⟶ N) (g : N ⟶ K)
    (U : W.Opens) (x : Γ(M, U)) : (f ≫ g).app U x = g.app U (f.app U x) := rfl

/-- For a morphism `j : V ⟶ W` over `Z` the homomorphism `w_* 𝒪_W ⟶ v_* 𝒪_V`, the inverse image of
functions along `j`. -/
def pushforwardUnitComparison {W V : Scheme.{u}} (j : V ⟶ W) (w : W ⟶ Z) {v : V ⟶ Z}
    (hw : j ≫ w = v) :
    (Scheme.Modules.pushforward w).obj (Scheme.unitModule W) ⟶
      (Scheme.Modules.pushforward v).obj (Scheme.unitModule V) :=
  (Scheme.Modules.pushforward w).map (Scheme.Modules.unitToPushforwardUnit j) ≫
    (Scheme.Modules.pushforwardComp j w).hom.app (Scheme.unitModule V) ≫
      eqToHom (congrArg
        (fun f : V ⟶ Z ↦ (Scheme.Modules.pushforward f).obj (Scheme.unitModule V)) hw)

/-- On global sections the homomorphism `w_* 𝒪_W ⟶ v_* 𝒪_V` is the inverse image of functions. -/
theorem pushforwardUnitComparison_app_top {W V : Scheme.{u}} (j : V ⟶ W) (w : W ⟶ Z)
    {v : V ⟶ Z} (hw : j ≫ w = v)
    (x : Γ((Scheme.Modules.pushforward w).obj (Scheme.unitModule W), (⊤ : Z.Opens))) :
    (pushforwardUnitComparison j w hw).app ⊤ x = j.appTop x := by
  subst hw
  rfl

/-- The homomorphism `𝒪_Z ⟶ w_* 𝒪_W` followed by `w_* 𝒪_W ⟶ v_* 𝒪_V` is `𝒪_Z ⟶ v_* 𝒪_V`. -/
theorem unitToPushforwardUnit_comp_pushforwardUnitComparison {W V : Scheme.{u}}
    (j : V ⟶ W) (w : W ⟶ Z) {v : V ⟶ Z} (hw : j ≫ w = v) :
    Scheme.Modules.unitToPushforwardUnit w ≫ pushforwardUnitComparison j w hw =
      Scheme.Modules.unitToPushforwardUnit v := by
  subst hw
  rw [pushforwardUnitComparison, eqToHom_refl, Category.comp_id, ← Category.assoc]
  exact Scheme.Modules.unitToPushforwardUnit_comp j w

end Comparison

/-! ### The quotient by a power of an ideal sheaf and its closed subscheme -/

section Subscheme

variable {Z : Scheme.{u}} (J : Z.IdealSheafData)

/-- The isomorphism of `𝒪_Z / 𝓘ⁿ 𝒪_Z` with the direct image of the structure sheaf of the closed
subscheme of `𝓘ⁿ`. -/
def idealPowerQuotientSubschemeIso (n : ℕ) :
    idealPowerQuotient J n (Scheme.unitModule Z) ≅
      (Scheme.Modules.pushforward (J ^ n).subschemeι).obj
        (Scheme.unitModule (J ^ n).subscheme) :=
  idealQuotientPushforwardIso J n (Scheme.unitModule Z) (J ^ n).subschemeι
      (Scheme.IdealSheafData.ker_subschemeι _) ≪≫
    (Scheme.Modules.pushforward (J ^ n).subschemeι).mapIso
      (Scheme.Modules.pullbackUnitIso _)

/-- The isomorphism is compatible with the homomorphisms from `𝒪_Z`. -/
theorem cokernel_π_comp_idealPowerQuotientSubschemeIso_hom (n : ℕ) :
    cokernel.π (C := Z.Modules) (idealPowerMultiple J n (Scheme.unitModule Z)).ι ≫
        (idealPowerQuotientSubschemeIso J n).hom =
      Scheme.Modules.unitToPushforwardUnit (J ^ n).subschemeι := by
  rw [idealPowerQuotientSubschemeIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    idealQuotientPushforwardIso_hom, idealQuotientPushforwardMap_π]
  exact Scheme.Modules.pullbackUnitIso_homEquiv (J ^ n).subschemeι

/-- The closed immersion of the subscheme of `𝓘ⁿ` in that of `𝓘ᵐ` for `n ≤ m`. -/
abbrev idealPowerSubschemeInclusion {n m : ℕ} (h : n ≤ m) :
    (J ^ n).subscheme ⟶ (J ^ m).subscheme :=
  Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.pow_le_pow_of_le J h)

/-- The restriction of functions from the closed subscheme of `𝓘ᵐ` to that of `𝓘ⁿ` for `n ≤ m`, as a
homomorphism of modules on `Z`. -/
def idealPowerQuotientSubschemeDrop {n m : ℕ} (h : n ≤ m) :
    (Scheme.Modules.pushforward (J ^ m).subschemeι).obj
        (Scheme.unitModule (J ^ m).subscheme) ⟶
      (Scheme.Modules.pushforward (J ^ n).subschemeι).obj
        (Scheme.unitModule (J ^ n).subscheme) :=
  pushforwardUnitComparison (idealPowerSubschemeInclusion J h) (J ^ m).subschemeι
    (Scheme.IdealSheafData.inclusion_subschemeι _)

/-- On global sections this homomorphism is the restriction of functions. -/
theorem idealPowerQuotientSubschemeDrop_app_top {n m : ℕ} (h : n ≤ m)
    (y : Γ((Scheme.Modules.pushforward (J ^ m).subschemeι).obj
      (Scheme.unitModule (J ^ m).subscheme), (⊤ : Z.Opens))) :
    (idealPowerQuotientSubschemeDrop J h).app ⊤ y =
      (idealPowerSubschemeInclusion J h).appTop y :=
  pushforwardUnitComparison_app_top _ _ _ y

/-- The isomorphisms are compatible with `𝒪_Z / 𝓘ᵐ 𝒪_Z ⟶ 𝒪_Z / 𝓘ⁿ 𝒪_Z` and the restriction of
functions, for `n ≤ m`. -/
theorem idealPowerQuotientSubschemeIso_naturality {n m : ℕ} (h : n ≤ m) :
    idealPowerQuotientDrop J h (Scheme.unitModule Z) ≫
        (idealPowerQuotientSubschemeIso J n).hom =
      (idealPowerQuotientSubschemeIso J m).hom ≫ idealPowerQuotientSubschemeDrop J h := by
  rw [← cancel_epi (cokernel.π (C := Z.Modules)
    (idealPowerMultiple J m (Scheme.unitModule Z)).ι), ← Category.assoc,
    idealPowerQuotientDrop_π, cokernel_π_comp_idealPowerQuotientSubschemeIso_hom,
    ← Category.assoc, cokernel_π_comp_idealPowerQuotientSubschemeIso_hom,
    idealPowerQuotientSubschemeDrop,
    unitToPushforwardUnit_comp_pushforwardUnitComparison]

/-! ### Global sections -/

/-- The isomorphism sends the class of a global function `x` on `Z` to its restriction to the closed
subscheme of `𝓘ⁿ`. -/
theorem idealPowerQuotientSubschemeSectionsIso_hom_app_top_π (n : ℕ) (x : Γ(Z, ⊤)) :
    (idealPowerQuotientSubschemeIso J n).hom.app ⊤
        ((cokernel.π (C := Z.Modules)
          (idealPowerMultiple J n (Scheme.unitModule Z)).ι).app ⊤ x) =
      (J ^ n).subschemeι.appTop x :=
  congrArg (fun φ : Scheme.unitModule Z ⟶ _ ↦ φ.app ⊤ x)
    (cokernel_π_comp_idealPowerQuotientSubschemeIso_hom J n)

/-- On global sections, the isomorphisms are compatible with the projections and the restriction of
functions for `n ≤ m`. -/
theorem idealPowerQuotientSubschemeSectionsIso_hom_app_top_drop {n m : ℕ} (h : n ≤ m)
    (x : Γ(idealPowerQuotient J m (Scheme.unitModule Z), (⊤ : Z.Opens))) :
    (idealPowerQuotientSubschemeIso J n).hom.app ⊤
        ((idealPowerQuotientDrop J h (Scheme.unitModule Z)).app ⊤ x) =
      (idealPowerSubschemeInclusion J h).appTop
        ((idealPowerQuotientSubschemeIso J m).hom.app ⊤ x) := by
  rw [← comp_app_apply, idealPowerQuotientSubschemeIso_naturality, comp_app_apply,
    idealPowerQuotientSubschemeDrop_app_top]

end Subscheme

/-! ### Schemes over an affine base -/

section BaseIdeal

variable (A : Type u) [CommRing A] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of A)) (I : Ideal A)

/-- For the sheaf of ideals of an ideal of an affine base, the isomorphism sends the class of a
global function to its restriction. -/
theorem idealPowerQuotientSectionsIso_hom_app_top_π (n : ℕ) (x : Γ(Z, ⊤)) :
    (idealPowerQuotientSubschemeIso (baseIdealSheaf A I g) n).hom.app ⊤
        ((cokernel.π (C := Z.Modules)
          (idealPowerMultiple (baseIdealSheaf A I g) n
            (Scheme.unitModule Z)).ι).app ⊤ x) =
      (baseIdealSheaf A I g ^ n).subschemeι.appTop x :=
  idealPowerQuotientSubschemeSectionsIso_hom_app_top_π _ n x

/-- The closed subscheme of `(I 𝒪_Z)ⁿ` is `Z ×_{Spec A} Spec (A / Iⁿ)`. -/
def idealPowerSubschemeIsoPullback (n : ℕ) :
    (baseIdealSheaf A I g ^ n).subscheme ≅
      pullback g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))) :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme
      (baseIdealSheaf_pow A I g n).symm) ≪≫
    DCAG.PuncturedSpectrumPicard.baseIdealSubschemeIsoPullback A (I ^ n) g

end BaseIdeal

end DCAG.Cohomology.FormalFunctions
