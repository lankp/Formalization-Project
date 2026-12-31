/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraComap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.ReesAlgebraSheaf

/-!
# The Rees algebra of an inverse image ideal

Let `f : X ⟶ Y` be a morphism of schemes and `ℐ` an ideal sheaf on `Y`. The pullback of functions
gives morphisms `ℐⁿ ⟶ f_* (ℐ 𝒪_X)ⁿ`, compatible with the products and the unit of the Rees algebras.

## Main definitions

* `DCAG.Blowup.idealPowerKernelComap`: the morphism in degree `n ≥ 0`.
* `DCAG.Blowup.reesPieceComap`: the morphism in every degree, zero in negative ones.

## Main results

* `DCAG.Blowup.reesPieceAmbient_comap`: on functions it is the pullback.
* `DCAG.Blowup.reesPieceComap_mul`
* `DCAG.Blowup.reesPieceComap_one`

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 02O7](https://stacks.math.columbia.edu/tag/02O7)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace DCAG.Blowup

universe u

/-! ### The pullback of functions -/

/-- The restriction to `W` of the pullback of a function on `V` is the pullback of its restriction
to `V₀`. -/
theorem appLE_factor {X Y : Scheme.{u}} (f : X ⟶ Y) {V V₀ : Y.Opens} {W : X.Opens}
    (hV₀ : V₀ ≤ V) (hW : W ≤ f ⁻¹ᵁ V₀) (hWV : W ≤ f ⁻¹ᵁ V) :
    f.app V ≫ X.presheaf.map (homOfLE hWV).op =
      Y.presheaf.map (homOfLE hV₀).op ≫ f.appLE V₀ W hW := by
  rw [← Scheme.Hom.appLE, Scheme.Hom.map_appLE]

/-- Let `W` and `V₀` be affine opens with `W ≤ f⁻¹ V₀` and `V₀ ≤ V`. If the restriction of a
function `a` on `V` to `V₀` lies in `ℐ(V₀)ⁿ`, then that of its pullback to `W` lies in `(ℐ
𝒪_X)(W)ⁿ`. -/
private lemma map_app_mem_ideal_comap_pow {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (n : ℕ) {V : Y.Opens} (V₀ : Y.affineOpens) (W : X.affineOpens) (hV₀ : V₀.1 ≤ V)
    (hW : W.1 ≤ f ⁻¹ᵁ V₀.1) (hWV : W.1 ≤ f ⁻¹ᵁ V) (a : Γ(Y, V))
    (ha : Y.presheaf.map (homOfLE hV₀).op a ∈ I.ideal V₀ ^ n) :
    X.presheaf.map (homOfLE hWV).op ((f.app V) a) ∈ (I.comap f).ideal W ^ n := by
  have h : X.presheaf.map (homOfLE hWV).op ((f.app V) a) =
      (f.appLE V₀.1 W.1 hW) (Y.presheaf.map (homOfLE hV₀).op a) := by
    simpa only [CommRingCat.comp_apply] using
      ConcreteCategory.congr_hom (appLE_factor f hV₀ hW hWV) a
  rw [h, DCAG.IdealSheaf.ideal_comap_appLE I f V₀ W hW, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

/-- If a function on `V` lies in `ℐⁿ` on every affine open, then its pullback restricts to zero on
the closed subscheme of `(ℐ 𝒪_X)ⁿ`. -/
theorem comap_ambient_quotient_eq_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (n : ℕ) (V : Y.Opens) (a : Γ(Y, V))
    (ha : ∀ (V₀ : Y.affineOpens) (h : V₀.1 ≤ V),
      Y.presheaf.map (homOfLE h).op a ∈ I.ideal V₀ ^ n) :
    (((SheafOfModules.unitToPushforwardObjUnit
      ((I.comap f) ^ n).subschemeι.toRingCatSheafHom).val.app (op (f ⁻¹ᵁ V))).hom
        ((f.app V) a)) = 0 := by
  let J := (I.comap f) ^ n
  let q := SheafOfModules.unitToPushforwardObjUnit J.subschemeι.toRingCatSheafHom
  let Q := (SheafOfModules.pushforward J.subschemeι.toRingCatSheafHom).obj
    (SheafOfModules.unit J.subscheme.ringCatSheaf)
  apply TopCat.Presheaf.IsSheaf.section_ext (U := op (f ⁻¹ᵁ V)) Q.isSheaf
  intro z hz
  obtain ⟨-, ⟨V₀, hV₀aff, rfl⟩, hzV₀, hV₀V⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show f.base z ∈ V from hz) V.2
  obtain ⟨-, ⟨W, hWaff, rfl⟩, hzW, hWV₀⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show z ∈ f ⁻¹ᵁ V₀ from hzV₀) (f ⁻¹ᵁ V₀).2
  have hWV : W ≤ f ⁻¹ᵁ V := fun _ hx ↦ hV₀V (hWV₀ hx)
  refine ⟨W, hWV, hzW, ?_⟩
  change ConcreteCategory.hom (Q.val.map (homOfLE hWV).op)
      ((q.val.app (op (f ⁻¹ᵁ V))).hom ((f.app V) a)) =
    ConcreteCategory.hom (Q.val.map (homOfLE hWV).op) 0
  rw [map_zero, ← PresheafOfModules.naturality_apply q.val (homOfLE hWV).op ((f.app V) a)]
  change ((I.comap f ^ n).subschemeι.app W).hom (X.presheaf.map (homOfLE hWV).op _) = 0
  rw [← RingHom.mem_ker,
    Scheme.IdealSheafData.ker_subschemeι_app (I.comap f ^ n) ⟨W, hWaff⟩]
  exact map_app_mem_ideal_comap_pow f I n ⟨V₀, hV₀aff⟩ ⟨W, hWaff⟩ hV₀V hWV₀ hWV a
    (ha ⟨V₀, hV₀aff⟩ hV₀V)

/-! ### The pullback in one degree -/

section Comap

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) (n : ℕ)

/-- The composite `ℐⁿ ⟶ 𝒪_Y ⟶ f_* 𝒪_X ⟶ f_* (𝒪_X ⧸ (ℐ 𝒪_X)ⁿ)` is zero. -/
theorem comap_quotient_eq_zero_hom :
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (I ^ n).subschemeι.toRingCatSheafHom) ≫
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (SheafOfModules.pushforward f.toRingCatSheafHom).map
        (SheafOfModules.unitToPushforwardObjUnit
          ((I.comap f) ^ n).subschemeι.toRingCatSheafHom) = 0 := by
  ext V x
  have ha : ∀ (V₀ : Y.affineOpens) (h : V₀.1 ≤ V.unop),
      Y.presheaf.map (homOfLE h).op (reesPieceAmbient I (n : ℤ) V.unop x) ∈ I.ideal V₀ ^ n := by
    intro V₀ h
    have hmem := reesPieceAmbient_mem_affine I (n : ℤ) (Int.natCast_nonneg n) V₀
      (ConcreteCategory.hom ((reesPiece I (n : ℤ)).val.map (homOfLE h).op) x)
    rw [reesPieceAmbient_restrict I (n : ℤ) V₀.1 V.unop h x] at hmem
    simpa using hmem
  exact comap_ambient_quotient_eq_zero f I n V.unop (reesPieceAmbient I (n : ℤ) V.unop x) ha

/-- The pullback of functions `ℐⁿ ⟶ f_* (ℐ 𝒪_X)ⁿ`. -/
def idealPowerKernelComap :
    idealPowerKernel I n ⟶
      (Scheme.Modules.pushforward f).obj (idealPowerKernel (I.comap f) n) :=
  kernel.lift
      ((Scheme.Modules.pushforward f).map
        (SheafOfModules.unitToPushforwardObjUnit
          ((I.comap f) ^ n).subschemeι.toRingCatSheafHom))
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (I ^ n).subschemeι.toRingCatSheafHom) ≫
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
      (comap_quotient_eq_zero_hom f I n) ≫
    (PreservesKernel.iso (Scheme.Modules.pushforward f)
      (SheafOfModules.unitToPushforwardObjUnit
        ((I.comap f) ^ n).subschemeι.toRingCatSheafHom)).inv

/-- The morphism `idealPowerKernelComap` is compatible with the inclusions in `𝒪_Y` and `f_* 𝒪_X`.
-/
theorem idealPowerKernelComap_ι :
    idealPowerKernelComap f I n ≫
        (Scheme.Modules.pushforward f).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            ((I.comap f) ^ n).subschemeι.toRingCatSheafHom)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit (I ^ n).subschemeι.toRingCatSheafHom) ≫
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  have h := PreservesKernel.iso_inv_ι (Scheme.Modules.pushforward f)
    (SheafOfModules.unitToPushforwardObjUnit ((I.comap f) ^ n).subschemeι.toRingCatSheafHom)
  exact (Category.assoc _ _ _).trans
    ((congrArg (kernel.lift _ _ (comap_quotient_eq_zero_hom f I n) ≫ ·) h).trans
      (kernel.lift_ι _ _ _))

/-- As a map on functions, `idealPowerKernelComap` is the pullback along `f`. -/
theorem idealPowerKernelAmbient_comap (V : Y.Opens)
    (x : (idealPowerKernel I n).val.obj (op V)) :
    idealPowerKernelAmbient (I.comap f) n (f ⁻¹ᵁ V)
        ((idealPowerKernelComap f I n).val.app (op V) x) =
      (f.app V) (idealPowerKernelAmbient I n V x) :=
  congrArg (fun ψ ↦ ConcreteCategory.hom ((SheafOfModules.Hom.val ψ).app (op V)) x)
    (idealPowerKernelComap_ι f I n)

end Comap

/-! ### The pullback of the Rees algebra -/

section Graded

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)

/-- The morphism `ℐⁿ ⟶ f_* (ℐ 𝒪_X)ⁿ` of the parts of degree `n` of the Rees algebras, zero for `n <
0`. -/
def reesPieceComap (n : ℤ) :
    reesPiece I n ⟶
      (SheafOfModules.pushforward f.toRingCatSheafHom).obj (reesPiece (I.comap f) n) :=
  match n with
  | .ofNat k => idealPowerKernelComap f I k
  | .negSucc _ => 0

/-- As a map on functions, `reesPieceComap` is the pullback along `f`. -/
theorem reesPieceAmbient_comap (n : ℤ) (V : Y.Opens)
    (x : (reesPiece I n).val.obj (op V)) :
    reesPieceAmbient (I.comap f) n (f ⁻¹ᵁ V) ((reesPieceComap f I n).val.app (op V) x) =
      (f.app V) (reesPieceAmbient I n V x) := by
  cases n with
  | ofNat k => exact idealPowerKernelAmbient_comap f I k V x
  | negSucc k =>
      change (0 : Γ(X, f ⁻¹ᵁ V)) = (f.app V) (0 : Γ(Y, V))
      rw [map_zero]

/-- The morphisms `reesPieceComap` are multiplicative. -/
theorem reesPieceComap_mul (i j : ℤ) (V : Y.Opens)
    (x : (reesPiece I i).val.obj (op V)) (y : (reesPiece I j).val.obj (op V)) :
    (reesPieceComap f I (i + j)).val.app (op V) ((reesMultiplication I i j).app (op V) x y) =
      (reesMultiplication (I.comap f) i j).app (op (f ⁻¹ᵁ V))
        ((reesPieceComap f I i).val.app (op V) x)
        ((reesPieceComap f I j).val.app (op V) y) := by
  rcases i with n | n <;> rcases j with m | m
  · have hij : (0 : ℤ) ≤ Int.ofNat n + Int.ofNat m :=
      Int.add_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg m)
    refine reesPieceAmbient_injective (I.comap f) _ hij (f ⁻¹ᵁ V) ?_
    refine (reesPieceAmbient_comap f I _ V _).trans ?_
    refine Eq.trans
      (congrArg (fun t ↦ ConcreteCategory.hom (f.app V) t)
        (reesMultiplication_ambient I _ _ V x y)) ?_
    refine Eq.trans (map_mul (ConcreteCategory.hom (f.app V)) _ _) ?_
    refine Eq.trans ?_ (reesMultiplication_ambient (I.comap f) _ _ (f ⁻¹ᵁ V) _ _).symm
    exact congrArg₂ (· * ·) (reesPieceAmbient_comap f I _ V x).symm
      (reesPieceAmbient_comap f I _ V y).symm
  all_goals exact (map_zero _).trans rfl

/-- The morphism `reesPieceComap` maps `1` to `1`. -/
theorem reesPieceComap_one (V : Y.Opens) :
    (reesPieceComap f I 0).val.app (op V) ((reesUnit I).eval (op V)) =
      (reesUnit (I.comap f)).eval (op (f ⁻¹ᵁ V)) := by
  refine reesPieceAmbient_injective (I.comap f) 0 le_rfl (f ⁻¹ᵁ V) ?_
  refine (reesPieceAmbient_comap f I 0 V _).trans ?_
  refine Eq.trans (congrArg (fun t ↦ ConcreteCategory.hom (f.app V) t)
    (reesUnit_ambient I (op V))) ?_
  refine Eq.trans (map_one (ConcreteCategory.hom (f.app V))) ?_
  exact (reesUnit_ambient (I.comap f) (op (f ⁻¹ᵁ V))).symm

end Graded

end DCAG.Blowup

end
