/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Points
public import SchemeTheory.Varieties.FunctionField.AffineChart
import Mathlib.GroupTheory.Perm.Finite
import SchemeTheory.Varieties.InvertibleFunctions.Basic

/-!
# The boundary divisors of a toric variety

Let `Z` be a toric variety over an algebraically closed field with torus $\mathrm{Spec}\,k[M]$.  The
points of codimension one of `Z` outside the torus are fixed by the torus, and at such a point the
order of an element of $k[M]$ is the minimum of the orders of its monomials.

## Main definitions

* `DCAG.Toric.chart`: the torus as an affine open subscheme of the toric variety.

## Main results

* `DCAG.Toric.translate_apply_eq_self`: the points of codimension one outside the torus are
  fixed by the translations.
* `DCAG.Toric.single_div_mem_regularAt`: for a monomial that occurs in `h`, the quotient of
  the monomial by `h` is regular at these points.

## Tags

toric variety, divisor, valuation
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {Z : Over (Spec (.of k))}
  [ModObj (splitTorus k M) Z]

/-- The translation of `Z` by a point of the torus, as an automorphism of the scheme `Z`. -/
noncomputable def translateLeft (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    Z.left ≅ Z.left :=
  (Over.forget _).mapIso (ModObj.translateIso Z p)

theorem translateLeft_hom (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    (translateLeft p).hom = (ModObj.translate Z p).left :=
  rfl

@[simp]
theorem translateLeft_one_apply (x : Z.left) :
    (translateLeft (1 : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M)).hom x = x := by
  exact congrArg (fun f : Z ⟶ Z ↦ f.left x) ModObj.translate_one

theorem translateLeft_mul_apply (p q : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) (x : Z.left) :
    (translateLeft (p * q)).hom x = (translateLeft p).hom ((translateLeft q).hom x) := by
  exact congrArg (fun f : Z ⟶ Z ↦ f.left x) (ModObj.translate_mul p q)

/-- The torus of a toric variety as an affine open subscheme, that is, the open immersion as a
morphism from the spectrum of $k[M]$. -/
noncomputable def chart (i : splitTorus k M ⟶ Z) : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z.left :=
  i.left

variable (i : splitTorus k M ⟶ Z) [IsToricVariety i]

instance isOpenImmersion_chart : IsOpenImmersion (chart i) :=
  IsToricVariety.toIsOpenImmersion

include i in
theorem isLocallyNoetherian_left : IsLocallyNoetherian Z.left := by
  have : LocallyOfFiniteType Z.hom := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian Z.hom

include i in
theorem noetherianSpace_left : TopologicalSpace.NoetherianSpace Z.left := by
  have := isLocallyNoetherian_left i
  have : QuasiCompact Z.hom := inferInstance
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have : IsNoetherian Z.left := {}
  infer_instance

instance nontrivial_of_addMonoidAlgebra :
    Nontrivial (CommRingCat.of (AddMonoidAlgebra k M)) :=
  inferInstanceAs (Nontrivial (AddMonoidAlgebra k M))

/-- The constants are regular everywhere. -/
theorem algebraMap_mem_regularAt (c : k) (x : Z.left) :
    (chart i).toFunctionField (algebraMap k (AddMonoidAlgebra k M) c) ∈ Z.left.regularAt x := by
  have h := congr($(Scheme.Hom.appLE_comp_appSpec_eq (A := .of (AddMonoidAlgebra k M)) (chart i)
    (W := ⊤) le_top Z.hom (Over.w i)) c)
  have : Nonempty (⊤ : Z.left.Opens) := ⟨⟨x, trivial⟩⟩
  refine (congrArg (· ∈ Z.left.regularAt x) (congrArg (chart i).toFunctionField h)).mp ?_
  refine (congrArg (· ∈ Z.left.regularAt x) ((chart i).toFunctionField_appSpec _ _)).mpr ?_
  exact Scheme.germToFunctionField_mem_regularAt (TopologicalSpace.Opens.mem_top x) _

theorem toFunctionField_single_mul_neg (u : M) :
    (chart i).toFunctionField (.single u 1) * (chart i).toFunctionField (.single (-u) 1) = 1 := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, _root_.mul_one,
    ← AddMonoidAlgebra.one_def, map_one]

theorem inv_toFunctionField_single (u : M) :
    ((chart i).toFunctionField (.single u 1))⁻¹ = (chart i).toFunctionField (.single (-u) 1) :=
  inv_eq_of_mul_eq_one_right (toFunctionField_single_mul_neg i u)

/-- On $k[M]$ the translation by the point `t` is the rescaling of the monomials by `t`. -/
theorem functionFieldMap_translate_toFunctionField (t : Multiplicative M →* k)
    (a : AddMonoidAlgebra k M) :
    (translateLeft (torusPoint t)).hom.functionFieldMap ((chart i).toFunctionField a) =
      (chart i).toFunctionField (AddMonoidAlgebra.rescale t a) :=
  (chart i).functionFieldMap_toFunctionField (τ := (translateLeft (torusPoint t)).hom)
    (spec_rescale_comp i t) a

/-- The torus is stable under the translations. -/
theorem translate_mem_opensRange_iff (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M)
    (x : Z.left) : (translateLeft p).hom x ∈ (chart i).opensRange ↔
      x ∈ (chart i).opensRange := by
  have key (q : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) {y : Z.left}
      (hy : y ∈ (chart i).opensRange) : (translateLeft q).hom y ∈ (chart i).opensRange := by
    obtain ⟨t, rfl⟩ := torusPoint_surjective q
    obtain ⟨y, rfl⟩ := hy
    exact ⟨_, congr($(spec_rescale_comp i t) y)⟩
  refine ⟨fun h ↦ ?_, key p⟩
  simpa [← translateLeft_mul_apply] using key p⁻¹ h

variable [Module.Free ℤ M]

/-- Over an algebraically closed field, the points of codimension one of a toric variety outside the
torus are fixed by the translations: they are permuted, and the group of points of the torus is
divisible. -/
theorem translate_apply_eq_self [IsAlgClosed k] {x : Z.left} (hx : x ∉ (chart i).opensRange)
    (h1 : coheight x = 1) (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    (translateLeft p).hom x = x := by
  have := noetherianSpace_left i
  let P : Set Z.left := {x | x ∉ (chart i).opensRange ∧ coheight x = 1}
  have hP : P.Finite := finite_coheight_eq_one_of_notMem (chart i).opensRange
    ⟨_, ⟨Classical.arbitrary _, rfl⟩⟩
  have : Finite P := hP
  let ρ : (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) →* Function.End P :=
    { toFun q y := ⟨(translateLeft q).hom y, (translate_mem_opensRange_iff i q y).not.2 y.2.1,
        (coheight_eq_of_isOpenImmersion (translateLeft q).hom).trans y.2.2⟩
      map_one' := funext fun y ↦ Subtype.ext (translateLeft_one_apply _)
      map_mul' q r := funext fun y ↦ Subtype.ext (translateLeft_mul_apply q r _) }
  let ρ' := ρ.toHomPerm
  obtain ⟨q, rfl⟩ := exists_pow_eq_torusPoint (Nat.card_pos (α := Equiv.Perm P)) p
  have h2 : ρ' (q ^ Nat.card (Equiv.Perm P)) = 1 := by rw [map_pow, pow_card_eq_one']
  exact congrArg Subtype.val (Equiv.congr_fun h2 ⟨x, hx, h1⟩)

/-- Let `x` be a point of codimension one outside the torus, and let `u` be a monomial that occurs
in the element `h` of $k[M]$.  Then the quotient of the monomial by `h` is regular at `x`. -/
theorem single_div_mem_regularAt [IsAlgClosed k] {x : Z.left} (hx : x ∉ (chart i).opensRange)
    (h1 : coheight x = 1) {h : AddMonoidAlgebra k M} {u : M} (hu : u ∈ h.coeff.support) :
    (chart i).toFunctionField (.single u 1) / (chart i).toFunctionField h ∈
      Z.left.regularAt x := by
  have := isLocallyNoetherian_left i
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hu
  have hh' : (chart i).toFunctionField h ≠ 0 :=
    (map_ne_zero_iff _ (chart i).toFunctionField_injective).2 hh
  let V : Submodule k (AddMonoidAlgebra k M) :=
    { carrier := {a | (chart i).toFunctionField a / (chart i).toFunctionField h ∈
        Z.left.regularAt x}
      zero_mem' := by simp
      add_mem' ha hb := by
        rw [Set.mem_ofPred_eq, map_add, add_div]
        exact add_mem ha hb
      smul_mem' c a ha := by
        rw [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, mul_div_assoc]
        exact Subring.mul_mem _ (algebraMap_mem_regularAt i c x) ha }
  refine AddMonoidAlgebra.single_mem_of_forall_rescale_mem (V := V) (fun t a ha ↦ ?_)
    (show (chart i).toFunctionField h / (chart i).toFunctionField h ∈ Z.left.regularAt x from
      (div_self hh').symm ▸ one_mem _) hu
  have hfix := translate_apply_eq_self i hx h1 (torusPoint t)
  have h2 := Scheme.functionFieldMap_mem_regularAt (translateLeft (torusPoint t)).hom (x := x)
    (g := (chart i).toFunctionField a / (chart i).toFunctionField h) (by rw [hfix]; exact ha)
  have h3 := Scheme.functionFieldMap_div_mem_regularAt h1 (translateLeft (torusPoint t)) hfix
    ((chart i).toFunctionField h)
  have h4 := Subring.mul_mem _ h2 h3
  rw [map_div₀, div_mul_div_cancel₀, functionFieldMap_translate_toFunctionField] at h4
  · exact h4
  · simpa using hh'

end DCAG.Toric
