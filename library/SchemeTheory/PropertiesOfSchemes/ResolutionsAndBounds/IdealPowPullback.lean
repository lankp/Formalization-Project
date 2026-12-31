/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/IdealPowPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealProductTensor

/-!
# Pullback of powers of an ideal sheaf

Let `h : Z ⟶ X` be a morphism of schemes, `I` a quasi-coherent ideal sheaf on `X` and `h⁻¹I` its
inverse image ideal sheaf. The pullback of `Iⁿ` as a module maps onto `(h⁻¹I)ⁿ`.

## Main definitions

* `DCAG.AlgebraicGeometry.IdealPullback.pushforwardSubmodule`: the pushforward of a submodule, as a
  submodule of the pushforward.
* `DCAG.AlgebraicGeometry.IdealPullback.pullbackIdealPow`: the map from the pullback of `Iⁿ` to
  `(h⁻¹I)ⁿ`.
* `DCAG.AlgebraicGeometry.IdealPullback.externalTensorIdealPowMul`: for ideal sheaves on `X` and
  `Y`, the map from the external tensor product of their `n`-th powers to the `n`-th power of the
  product ideal sheaf on the fibre product.

## Main results

* `DCAG.AlgebraicGeometry.IdealPullback.epi_pullbackIdealPow` and
  `DCAG.AlgebraicGeometry.IdealPullback.epi_externalTensorIdealPowMul`: these maps are epimorphisms.

## References

* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealPowerColimit
open DCAG.AlgebraicGeometry.IdealProduct

universe u

noncomputable section

/-- An element of the extension of an ideal `J` along `f` is a finite sum `∑ rⱼ f(aⱼ)` with `aⱼ ∈
J`. -/
theorem Ideal.exists_sum_mul_of_mem_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {J : Ideal R} {x : S} (hx : x ∈ J.map f) :
    ∃ (m : ℕ) (r : Fin m → S) (a : Fin m → R), (∀ j, a j ∈ J) ∧ x = ∑ j, r j * f (a j) := by
  obtain ⟨m, c, g, hsum⟩ := Submodule.mem_span_set'.1 hx
  choose a ha hfa using fun j ↦ (g j).2
  refine ⟨m, c, a, ha, ?_⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hfa j, smul_eq_mul]

namespace DCAG.AlgebraicGeometry.IdealPullback

variable {Z X : Scheme.{u}} (h : Z ⟶ X)

/-! ### The pushforward of a subsheaf of a sheaf of modules -/

/-- The pushforward of a submodule `N` of a module `M` on `Z`, as a submodule of `h_* M`: its
sections over `U` are those of `N` over `h⁻¹ U`. -/
def pushforwardSubmodule {M : Z.Modules} (N : M.Submodule) :
    ((Scheme.Modules.pushforward h).obj M).Submodule where
  obj U := Submodule.mk (N.toSubmodule.obj (op (h ⁻¹ᵁ U.unop))).toAddSubmonoid (by
    intro c x hx
    exact (N.toSubmodule.obj (op (h ⁻¹ᵁ U.unop))).smul_mem _ hx)
  map {U V} f := by
    intro x hx
    exact N.toSubmodule.map ((Opens.map h.base).map f.unop).op hx
  isSheaf := by
    intro U s hs
    change s ∈ N.toSubmodule.obj (op (h ⁻¹ᵁ U.unop))
    refine N.isSheaf s ?_
    rw [Opens.mem_grothendieckTopology] at hs ⊢
    intro p hp
    obtain ⟨V, k, hk, hpV⟩ := hs (h.base p) hp
    exact ⟨h ⁻¹ᵁ V, (Opens.map h.base).map k, hk, hpV⟩

/-! ### The comparison morphism `h^*(Iⁿ) ⟶ (h⁻¹I)ⁿ` -/

/-- The map from the structure sheaf of `X` to the pushforward of that of `Z`, as a morphism of
modules. -/
def structureToPushforward :
    structureModule X ⟶ (Scheme.Modules.pushforward h).obj (structureModule Z) :=
  SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom

/-- The map `structureToPushforward h` on sections is `h.app U`. -/
theorem structureToPushforward_app (U : X.Opens) (a : Γ(X, U)) :
    (structureToPushforward h).app U a = h.app U a := rfl

variable (I : X.IdealSheafData) (n : ℕ)

/-- The composite `Iⁿ ⟶ 𝒪_X ⟶ h_* 𝒪_Z`. -/
def idealPowToPushforwardStructure :
    idealPow I n ⟶ (Scheme.Modules.pushforward h).obj (structureModule Z) :=
  (idealPowerMultiple I n (structureModule X)).ι ≫ structureToPushforward h

/-- The map `Iⁿ ⟶ h_* 𝒪_Z` sends a section `a` to `h.app U a`. -/
theorem idealPowToPushforwardStructure_app (U : X.Opens) (x : Γ(idealPow I n, U)) :
    (idealPowToPushforwardStructure h I n).app U x = h.app U (x.1 : Γ(X, U)) :=
  structureToPushforward_app h U (x.1 : Γ(X, U))

/-- On affine opens, the `n`-th power of the ideal of `h⁻¹I` is the extension of that of `I`. -/
private theorem ideal_comap_pow_eq_map (I : X.IdealSheafData) (n : ℕ) (U : X.affineOpens)
    (W : Z.affineOpens) (hW : W.1 ≤ h ⁻¹ᵁ U.1) :
    (I.comap h).ideal W ^ n = Ideal.map (h.appLE U.1 W.1 hW).hom (I.ideal U ^ n) := by
  rw [Ideal.map_pow, Scheme.IdealSheafData.ideal_comap_of_isAffineOpen I h U W hW]

/-- The map `Iⁿ ⟶ h_* 𝒪_Z` has image in the pushforward of `(h⁻¹I)ⁿ`. -/
theorem app_mem_pushforwardSubmodule (U : X.affineOpens) (x : Γ(idealPow I n, U.1)) :
    (idealPowToPushforwardStructure h I n).app U.1 x ∈
      (pushforwardSubmodule h
        (idealPowerMultiple (I.comap h) n (structureModule Z))).toSubmodule.obj (op U.1) := by
  change h.app U.1 (x.1 : Γ(X, U.1)) ∈
    (idealPowerMultiple (I.comap h) n (structureModule Z)).toSubmodule.obj (op (h ⁻¹ᵁ U.1))
  refine mem_of_forall_affineOpens _ _ fun W hW ↦ ?_
  have key : (h.appLE U.1 W.1 hW) (x.1 : Γ(X, U.1)) ∈
      (idealPowerMultiple (I.comap h) n (structureModule Z)).toSubmodule.obj (op W.1) := by
    refine (obj_idealPow_affineOpen (I.comap h) n W).ge ?_
    exact (ideal_comap_pow_eq_map h I n U W hW).ge
      (Ideal.mem_map_of_mem _ ((obj_idealPow_affineOpen I n U).le x.2))
  exact key

/-- The map `Iⁿ ⟶ h_* (h⁻¹I)ⁿ`. -/
def idealPowToPushforward :
    idealPow I n ⟶ (Scheme.Modules.pushforward h).obj (idealPow (I.comap h) n) :=
  factorThruOfForallAffineOpens
    (pushforwardSubmodule h (idealPowerMultiple (I.comap h) n (structureModule Z)))
    (idealPowToPushforwardStructure h I n) (app_mem_pushforwardSubmodule h I n)

/-- The map `Iⁿ ⟶ h_* (h⁻¹I)ⁿ` sends a section `a` to `h.app U a`. -/
theorem val_idealPowToPushforward_app (U : X.Opens) (x : Γ(idealPow I n, U)) :
    (((idealPowToPushforward h I n).app U x).1 : Γ(structureModule Z, h ⁻¹ᵁ U)) =
      h.app U (x.1 : Γ(X, U)) :=
  (val_factorThruOfForallAffineOpens_app _ _ _ U x).trans
    (idealPowToPushforwardStructure_app h I n U x)

/-- The map from the pullback of `Iⁿ` to `(h⁻¹I)ⁿ`, adjoint to `idealPowToPushforward`. -/
def pullbackIdealPow :
    (Scheme.Modules.pullback h).obj (idealPow I n) ⟶ idealPow (I.comap h) n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm
    (idealPowToPushforward h I n)

/-- The adjoint of `pullbackIdealPow` is `idealPowToPushforward`. -/
theorem unit_comp_pushforward_map_pullbackIdealPow :
    (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app (idealPow I n) ≫
        (Scheme.Modules.pushforward h).map (pullbackIdealPow h I n) =
      idealPowToPushforward h I n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv_unit _ _
    (pullbackIdealPow h I n)).symm.trans (Equiv.apply_symm_apply _ _)

/-- The map `pullbackIdealPow` on the images of sections under the unit of the adjunction. -/
theorem pullbackIdealPow_app_unit (U : X.Opens) (x : Γ(idealPow I n, U)) :
    (pullbackIdealPow h I n).app (h ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app (idealPow I n)).app U x) =
      (idealPowToPushforward h I n).app U x :=
  congr($(unit_comp_pushforward_map_pullbackIdealPow h I n).app U x)

/-- The composite of `pullbackIdealPow` with the inclusion of `(h⁻¹I)ⁿ` in the structure sheaf. -/
def pullbackIdealPowToStructure :
    (Scheme.Modules.pullback h).obj (idealPow I n) ⟶ structureModule Z :=
  pullbackIdealPow h I n ≫ (idealPowerMultiple (I.comap h) n (structureModule Z)).ι

/-- The function underlying the image of a section under `pullbackIdealPow`. -/
theorem val_pullbackIdealPow_app (V : Z.Opens)
    (z : Γ((Scheme.Modules.pullback h).obj (idealPow I n), V)) :
    (((pullbackIdealPow h I n).app V z).1 : Γ(structureModule Z, V)) =
      (pullbackIdealPowToStructure h I n).app V z := rfl

/-- The map `pullbackIdealPowToStructure` sends the image of a section `a` of `Iⁿ` under the unit of
the adjunction to `h.app U a`. -/
theorem pullbackIdealPowToStructure_app_unit (U : X.Opens) (x : Γ(idealPow I n, U)) :
    (pullbackIdealPowToStructure h I n).app (h ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app (idealPow I n)).app U x) =
      h.app U (x.1 : Γ(X, U)) :=
  (congrArg (fun y ↦ (y.1 : Γ(structureModule Z, h ⁻¹ᵁ U)))
      (pullbackIdealPow_app_unit h I n U x)).trans (val_idealPowToPushforward_app h I n U x)

/-- Let `W` be an affine open of `Z` over an affine open `U` of `X`. A section of `(h⁻¹I)ⁿ` over `W`
is a finite sum `∑ rⱼ aⱼ|_W` with sections `aⱼ` of `Iⁿ` over `U`. -/
theorem exists_sum_mul_appLE (U : X.affineOpens) (W : Z.affineOpens) (hWU : W.1 ≤ h ⁻¹ᵁ U.1)
    (y : Γ(Z, W.1))
    (hy : y ∈ (idealPowerMultiple (I.comap h) n (structureModule Z)).toSubmodule.obj (op W.1)) :
    ∃ (m : ℕ) (r : Fin m → Γ(Z, W.1)) (a : Fin m → Γ(X, U.1)),
      (∀ j, a j ∈ (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op U.1)) ∧
        y = ∑ j, r j * (h.appLE U.1 W.1 hWU) (a j) := by
  have hmem : y ∈ Ideal.map (h.appLE U.1 W.1 hWU).hom (I.ideal U ^ n) := by
    rw [← ideal_comap_pow_eq_map h I n U W hWU]
    exact (obj_idealPow_affineOpen (I.comap h) n W).le hy
  obtain ⟨m, r, a, ha, hsum⟩ := Ideal.exists_sum_mul_of_mem_map _ hmem
  exact ⟨m, r, a, fun j ↦ (obj_idealPow_affineOpen I n U).ge (ha j), hsum⟩

/-- The map from the pullback of `Iⁿ` to `(h⁻¹I)ⁿ` is an epimorphism. -/
theorem epi_pullbackIdealPow : Epi (pullbackIdealPow h I n) := by
  have hepi : @Epi (SheafOfModules Z.ringCatSheaf) _ _ _ (pullbackIdealPow h I n) := by
    refine DCAG.SheafOfModules.StalkEpiMono.epi_of_exists_sections _ fun V t p hp ↦ ?_
    obtain ⟨-, ⟨U, hUaff, rfl⟩, hpU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (h.base p)) isOpen_univ
    have hpU' : p ∈ h ⁻¹ᵁ U := hpU
    obtain ⟨-, ⟨W, hWaff, rfl⟩, hpW, hWsub⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open
        (show p ∈ ((V ⊓ h ⁻¹ᵁ U : Z.Opens) : Set Z) from ⟨hp, hpU'⟩) (V ⊓ h ⁻¹ᵁ U).isOpen
    have hWV : W ≤ V := fun q hq ↦ (hWsub hq).1
    have hWU : W ≤ h ⁻¹ᵁ U := fun q hq ↦ (hWsub hq).2
    obtain ⟨m, r, a, ha, hsum⟩ := exists_sum_mul_appLE h I n ⟨U, hUaff⟩ ⟨W, hWaff⟩ hWU
      ((idealPow (I.comap h) n).val.map (homOfLE hWV).op t).1
      ((idealPow (I.comap h) n).val.map (homOfLE hWV).op t).2
    obtain ⟨s, hs⟩ : ∃ s : Fin m → Γ((Scheme.Modules.pullback h).obj (idealPow I n), W),
        ∀ j, (pullbackIdealPowToStructure h I n).app W (s j) = (h.appLE U W hWU) (a j) :=
      ⟨fun j ↦ ((Scheme.Modules.pullback h).obj (idealPow I n)).presheaf.map (homOfLE hWU).op
          (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app (idealPow I n)).app U
            ⟨a j, ha j⟩), fun j ↦
        (app_naturality (pullbackIdealPowToStructure h I n) hWU _).symm.trans
          (congrArg (ConcreteCategory.hom ((structureModule Z).presheaf.map (homOfLE hWU).op))
            (pullbackIdealPowToStructure_app_unit h I n U ⟨a j, ha j⟩))⟩
    refine ⟨W, hWV, hpW, ∑ j, r j • s j, Subtype.ext ?_⟩
    refine (val_pullbackIdealPow_app h I n W _).trans (Eq.trans ?_ hsum.symm)
    refine (map_sum (ConcreteCategory.hom ((pullbackIdealPowToStructure h I n).app W)) _ _).trans ?_
    exact Finset.sum_congr rfl fun j _ ↦
      (Scheme.Modules.Hom.app_smul _ (r j) _).trans (congrArg (r j • ·) (hs j))
  exact ⟨fun g₁ g₂ hg ↦ hepi.left_cancellation g₁ g₂ hg⟩

/-! ### Fibre products -/

variable {Y S : Scheme.{u}}

/-- The map from the external tensor product of the `n`-th powers of ideal sheaves `I` on `X` and
`I'` on `Y` to the `n`-th power of the product of their inverse images on the fibre product. -/
def externalTensorIdealPowMul (f : X ⟶ S) (g : Y ⟶ S)
    (I : X.IdealSheafData) (I' : Y.IdealSheafData) (n : ℕ) :
    externalTensorProduct f g (idealPow I n) (idealPow I' n) ⟶
      idealPow (Scheme.IdealSheafData.externalProduct f g I I') n :=
  idealPowMulOfHom (I.comap (pullback.fst f g)) (I'.comap (pullback.snd f g)) n
    (pullbackIdealPow (pullback.fst f g) I n) (pullbackIdealPow (pullback.snd f g) I' n)

/-- The map `externalTensorIdealPowMul` is an epimorphism. -/
theorem epi_externalTensorIdealPowMul (f : X ⟶ S) (g : Y ⟶ S)
    (I : X.IdealSheafData) (I' : Y.IdealSheafData) (n : ℕ) :
    Epi (externalTensorIdealPowMul f g I I' n) :=
  epi_idealPowMulOfHom _ _ n _ _ (epi_pullbackIdealPow _ _ _) (epi_pullbackIdealPow _ _ _)

end DCAG.AlgebraicGeometry.IdealPullback

end
