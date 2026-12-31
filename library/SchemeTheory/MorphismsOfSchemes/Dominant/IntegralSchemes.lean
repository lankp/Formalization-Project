/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/IntegralSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute

/-!
# Dominant morphisms of integral schemes

## Main results

* `AlgebraicGeometry.tfae_isDominant_of_isIntegral`: six equivalent conditions for a morphism of
  integral schemes to be dominant.
* `AlgebraicGeometry.genericPoint_eq_of_isDominant`: a dominant morphism takes the generic point to
  the generic point.

## References

* [Stacks Project, Tag 0CC1](https://stacks.math.columbia.edu/tag/0CC1)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- For a point `x` of `X` there are affine opens `U` that contains `x` and `V` that contains `f x`
with `f(U) ⊆ V`. -/
theorem Scheme.Hom.exists_affineOpens_le_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) :
    ∃ (U : X.affineOpens) (V : Y.affineOpens), x ∈ U.1 ∧ f x ∈ V.1 ∧ U.1 ≤ f ⁻¹ᵁ V.1 := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV (V.2.preimage f.continuous)
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxU, hxV, hUV⟩

/-- Let `Y` be integral and `U ≤ f⁻¹V`. If `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` is injective for a point `x` of
`U`, then so is `Γ(Y, V) ⟶ Γ(X, U)`. -/
theorem Scheme.Hom.injective_appLE_of_injective_stalkMap {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsIntegral Y] {U : X.Opens} {V : Y.Opens} (hUV : U ≤ f ⁻¹ᵁ V) {x : X}
    (hxU : x ∈ U) (hx : Function.Injective (f.stalkMap x)) :
    Function.Injective (f.appLE V U hUV) := by
  intro a b hab
  apply germ_injective_of_isIntegral Y (f x) (show f x ∈ V from hUV hxU)
  apply hx
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply,
    ← X.presheaf.germ_res_apply (U := U) (V := f ⁻¹ᵁ V) (homOfLE hUV) x hxU,
    ← X.presheaf.germ_res_apply (U := U) (V := f ⁻¹ᵁ V) (homOfLE hUV) x hxU]
  simpa [Scheme.Hom.appLE] using congrArg (fun z ↦ X.presheaf.germ _ x hxU z) hab

/-- The generic point of an integral scheme lies in every nonempty open. -/
private theorem genericPoint_mem_of_nonempty {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (hU : Nonempty U) : genericPoint X ∈ U :=
  (genericPoint_spec X).mem_open_set_iff U.2 |>.mpr (by simpa using hU)

/-- Let `f : X ⟶ Y` be a morphism of integral schemes and `U ≤ f⁻¹V` nonempty affine opens. If `Γ(Y,
V) ⟶ Γ(X, U)` is injective, then `f` takes the generic point to the generic point. -/
theorem Scheme.Hom.map_genericPoint_of_injective_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] (U : X.affineOpens) (V : Y.affineOpens)
    (hU : Nonempty U.1) (hV : Nonempty V.1) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (hinj : Function.Injective (f.appLE V.1 U.1 hUV)) :
    f (genericPoint X) = genericPoint Y := by
  have hx := genericPoint_mem_of_nonempty hU
  have hy' := genericPoint_mem_of_nonempty hV
  have hp : V.2.primeIdealOf ⟨f (genericPoint X), hUV hx⟩ =
      V.2.primeIdealOf ⟨genericPoint Y, hy'⟩ := by
    rw [V.2.primeIdealOf_genericPoint,
      ← IsAffineOpen.comap_primeIdealOf_appLE V.1 V.2 U.1 U.2 hUV hx,
      U.2.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine,
      genericPoint_eq_bot_of_affine]
    ext a
    change f.appLE V.1 U.1 hUV a ∈ (⊥ : Ideal Γ(X, U.1)) ↔
      a ∈ (⊥ : Ideal Γ(Y, V.1))
    simpa only [Ideal.mem_bot, map_zero] using (hinj.eq_iff (b := 0) (a := a))
  simpa [V.2.fromSpec_primeIdealOf] using congrArg V.2.fromSpec hp

/-- If the image of `f` contains the generic point, then the closure of the image is everything, and
conversely. -/
private theorem isDominant_iff_map_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X]
    [IsIntegral Y] : IsDominant f ↔ f (genericPoint X) = genericPoint Y := by
  rw [isDominant_iff, denseRange_iff_closure_range]
  refine ⟨fun h ↦ ((genericPoint_spec X).image f.continuous).eq
    (by simpa [h] using genericPoint_spec Y), fun h ↦ ?_⟩
  refine (Set.subset_univ _).antisymm ?_
  rw [← (genericPoint_spec Y).def, ← h]
  exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))

/-- A morphism of integral schemes that takes the generic point to the generic point is injective on
functions over nonempty affine opens `U ≤ f⁻¹V`. -/
private theorem injective_appLE_of_map_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X]
    [IsIntegral Y] (h : f (genericPoint X) = genericPoint Y) {U : X.Opens} {V : Y.Opens}
    (hU : Nonempty U) (hUV : U ≤ f ⁻¹ᵁ V) : Function.Injective (f.appLE V U hUV) := by
  let _ : Field (Y.presheaf.stalk (genericPoint Y)) := inferInstanceAs (Field Y.functionField)
  have : Nontrivial (Y.presheaf.stalk (f (genericPoint X))) := h.symm ▸ inferInstance
  have : IsSimpleRing (Y.presheaf.stalk (f (genericPoint X))) := h.symm ▸ inferInstance
  exact f.injective_appLE_of_injective_stalkMap hUV (genericPoint_mem_of_nonempty hU)
    (RingHom.injective _)

/-- A morphism of integral schemes that takes the generic point to the generic point is injective on
stalks. -/
private theorem injective_stalkMap_of_map_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] (h : f (genericPoint X) = genericPoint Y) (x : X) :
    Function.Injective (f.stalkMap x) := by
  obtain ⟨U, V, hxU, hxV, hUV⟩ := f.exists_affineOpens_le_preimage x
  refine V.2.stalkMap_injective f x hxV fun s hs ↦ ?_
  have happ' : f.app V.1 s = 0 :=
    (germ_injective_of_isIntegral X x hxV)
      (by simpa [Scheme.Hom.germ_stalkMap_apply] using hs)
  have happ : f.appLE V.1 U.1 hUV s = 0 := by
    change X.presheaf.map (homOfLE hUV).op (f.app V.1 s) = 0
    rw [happ', map_zero]
  have hs0 : s = 0 :=
    injective_appLE_of_map_genericPoint f h ⟨⟨x, hxU⟩⟩ hUV (by simpa using happ)
  simp [hs0]

/-- For a morphism `f : X ⟶ Y` of integral schemes the following are equivalent ([Stacks, Tag
0CC1]): `f` is dominant; `f` takes the generic point to the generic point; `Γ(Y, V) ⟶ Γ(X, U)` is
injective for some, or for all, nonempty affine opens `U ≤ f⁻¹V`; `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` is injective
for some, or for all, points `x` of `X`. -/
@[stacks 0CC1]
theorem tfae_isDominant_of_isIntegral
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] :
    List.TFAE [
      IsDominant f,
      f (genericPoint X) = genericPoint Y,
      ∃ (U : X.affineOpens) (V : Y.affineOpens)
        (_ : Nonempty U.1) (_ : Nonempty V.1)
        (hUV : U.1 ≤ f ⁻¹ᵁ V.1),
        Function.Injective (f.appLE V.1 U.1 hUV),
      ∀ (U : X.affineOpens) (V : Y.affineOpens)
        (_ : Nonempty U.1) (_ : Nonempty V.1)
        (hUV : U.1 ≤ f ⁻¹ᵁ V.1),
        Function.Injective (f.appLE V.1 U.1 hUV),
      ∃ x : X, Function.Injective (f.stalkMap x),
      ∀ x : X, Function.Injective (f.stalkMap x)] := by
  tfae_have 1 ↔ 2 := isDominant_iff_map_genericPoint f
  tfae_have 2 → 4 := fun h U V hU _ hUV ↦ injective_appLE_of_map_genericPoint f h hU hUV
  tfae_have 4 → 3 := by
    intro h
    obtain ⟨U, V, hxU, hxV, hUV⟩ := f.exists_affineOpens_le_preimage (Classical.arbitrary X)
    exact ⟨U, V, ⟨⟨_, hxU⟩⟩, ⟨⟨_, hxV⟩⟩, hUV, h U V ⟨⟨_, hxU⟩⟩ ⟨⟨_, hxV⟩⟩ hUV⟩
  tfae_have 3 → 2 := fun ⟨U, V, hU, hV, hUV, hinj⟩ ↦
    f.map_genericPoint_of_injective_appLE U V hU hV hUV hinj
  tfae_have 2 → 6 := injective_stalkMap_of_map_genericPoint f
  tfae_have 6 → 5 := fun h ↦ ⟨genericPoint X, h _⟩
  tfae_have 5 → 3 := by
    rintro ⟨x, hx⟩
    obtain ⟨U, V, hxU, hxV, hUV⟩ := f.exists_affineOpens_le_preimage x
    exact ⟨U, V, ⟨⟨x, hxU⟩⟩, ⟨⟨f x, hxV⟩⟩, hUV,
      f.injective_appLE_of_injective_stalkMap hUV hxU hx⟩
  tfae_finish

/-- A dominant morphism of integral schemes takes the generic point to the generic point. -/
theorem genericPoint_eq_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] : f (genericPoint X) = genericPoint Y :=
  (isDominant_iff_map_genericPoint f).mp ‹_›

end AlgebraicGeometry
