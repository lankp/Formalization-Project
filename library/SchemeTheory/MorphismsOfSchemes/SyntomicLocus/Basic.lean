/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SyntomicLocus/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.SyntomicLocus.Algebra

/-!
# Syntomic points of a morphism

## Main definitions

* `AlgebraicGeometry.IsSyntomicAt`: a morphism is syntomic at a point.
* `AlgebraicGeometry.IsCompleteIntersectionFibreAt`: the local ring of the fibre at a point is a
  complete intersection.

## Main results

* `AlgebraicGeometry.isSyntomicAt_iff_isCompleteIntersectionFibreAt`: a flat morphism locally of
  finite presentation is syntomic at `x` if and only if the local ring of its fibre at `x` is a
  complete intersection.

## References

* [Stacks Project, Tag 01UC](https://stacks.math.columbia.edu/tag/01UC)
* [Stacks Project, Tag 01UE](https://stacks.math.columbia.edu/tag/01UE)
-/

@[expose] public section

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A morphism `f : X ⟶ S` is syntomic at `x` if there are affine opens `U` of `X` that contains `x`
and `V` of `S` with `f(U) ⊆ V` such that `Γ(S, V) ⟶ Γ(X, U)` is syntomic ([Stacks, Tag 01UC]). -/
def IsSyntomicAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ V : S.affineOpens, ∃ hUV : U.1 ≤ f ⁻¹ᵁ V.1,
    letI := (f.appLE V.1 U.1 hUV).hom.toAlgebra; Algebra.Syntomic Γ(S, V.1) Γ(X, U.1)

/-- The local ring `κ(f x) ⊗ 𝒪_{X,x}` over `𝒪_{S,f x}` of the fibre of `f` at `x` is a complete
intersection over `κ(f x)`. -/
def IsCompleteIntersectionFibreAt (f : X ⟶ S) (x : X) : Prop :=
  letI := (f.stalkMap x).hom.toAlgebra
  IsCompleteIntersection (ResidueField (S.presheaf.stalk (f x)))
    (ResidueField (S.presheaf.stalk (f x)) ⊗[S.presheaf.stalk (f x)] (X.presheaf.stalk x))

section Chart

variable (f : X ⟶ S) {x : X} {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens}
    (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V) (hx : x ∈ U)

include hV hU hx in
/-- For affine opens `U` over `V`, the prime of `Γ(X, U)` at `x` lies over the prime of `Γ(S, V)` at
`f x`. -/
theorem liesOver_primeIdealOf_appLE :
    letI := (f.appLE V U hUV).hom.toAlgebra
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.LiesOver (hV.primeIdealOf ⟨f x, hUV hx⟩).asIdeal := by
  let := (f.appLE V U hUV).hom.toAlgebra
  exact ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV hx).1).symm⟩

include hV hU hx in
/-- For affine opens `U` over `V`, the condition `IsCompleteIntersectionFibreAt f x` is that of the
ring map `Γ(S, V) ⟶ Γ(X, U)` at the prime of `x`. -/
theorem isCompleteIntersectionFibreAt_iff_chart :
    letI := (f.appLE V U hUV).hom.toAlgebra
    IsCompleteIntersectionFibreAt f x ↔
      IsCompleteIntersection (hV.primeIdealOf ⟨f x, hUV hx⟩).asIdeal.ResidueField
        ((hV.primeIdealOf ⟨f x, hUV hx⟩).asIdeal.Fiber
          (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal)) := by
  let := (f.appLE V U hUV).hom.toAlgebra
  let := S.presheaf.algebra_section_stalk (⟨f x, hUV hx⟩ : V)
  let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have hps : IsLocalization.AtPrime (S.presheaf.stalk (f x))
      (hV.primeIdealOf ⟨f x, hUV hx⟩).asIdeal := hV.isLocalization_stalk ⟨f x, hUV hx⟩
  have hqs : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have hlo := liesOver_primeIdealOf_appLE f hV hU hUV hx
  let : Algebra ↑Γ(S, V) ↑(X.presheaf.stalk x) :=
    ((algebraMap Γ(X, U) (X.presheaf.stalk x)).comp
      (algebraMap Γ(S, V) Γ(X, U))).toAlgebra
  have htow : IsScalarTower ↑Γ(S, V) ↑Γ(X, U) ↑(X.presheaf.stalk x) :=
    .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra ↑(S.presheaf.stalk (f x)) ↑(X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  have htow' : IsScalarTower ↑Γ(S, V) ↑(S.presheaf.stalk (f x)) ↑(X.presheaf.stalk x) := by
    refine .of_algebraMap_eq fun s ↦ ?_
    change X.presheaf.germ U x hx (f.appLE V U hUV s) =
      f.stalkMap x (S.presheaf.germ V (f x) (hUV hx) s)
    rw [Scheme.Hom.germ_stalkMap_apply f V x (hUV hx) s]
    simp [Scheme.Hom.appLE]
  exact DCAG.SyntomicLocus.isCompleteIntersection_closedFibre_iff
    (hV.primeIdealOf ⟨f x, hUV hx⟩).asIdeal (hU.primeIdealOf ⟨x, hx⟩).asIdeal
    (S.presheaf.stalk (f x)) (X.presheaf.stalk x)

include hV hU hx in
/-- Let `U` be an affine open over `V` and `g ∈ Γ(X, U)` with `g x ≠ 0`. If `Γ(S, V) ⟶ Γ(X, U)[1/g]`
is syntomic, then `f` is syntomic at `x`. -/
theorem isSyntomicAt_of_syntomic_localization_away
    (g : Γ(X, U)) (hg : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (hsyn : letI := (f.appLE V U hUV).hom.toAlgebra;
      Algebra.Syntomic Γ(S, V) (Localization.Away g)) :
    IsSyntomicAt f x := by
  let := (f.appLE V U hUV).hom.toAlgebra
  have hsyn' := hsyn
  have hxg : x ∈ X.basicOpen g := by
    let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
    have hqs : IsLocalization.AtPrime (X.presheaf.stalk x)
        (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
    rw [Scheme.mem_basicOpen _ g x hx]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal g).mpr hg
  have hle : X.basicOpen g ≤ f ⁻¹ᵁ V := (X.basicOpen_le g).trans hUV
  have hloc := hU.isLocalization_basicOpen g
  let := (f.appLE V (X.basicOpen g) hle).hom.toAlgebra
  have htow : IsScalarTower ↑Γ(S, V) ↑Γ(X, U) ↑Γ(X, X.basicOpen g) := by
    refine .of_algebraMap_eq fun s ↦ ?_
    change f.appLE V (X.basicOpen g) hle s =
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op (f.appLE V U hUV s)
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact ⟨⟨X.basicOpen g, hU.basicOpen g⟩, hxg, ⟨V, hV⟩, hle,
    DCAG.SyntomicLocus.Algebra.Syntomic.of_algEquiv
      ((IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g)
        Γ(X, X.basicOpen g)).restrictScalars Γ(S, V))⟩

end Chart

/-- A flat morphism locally of finite presentation is syntomic at `x` if and only if the local ring
of its fibre at `x` is a complete intersection ([Stacks, Tag 01UE]). -/
@[ega "IV 19.3.6"]
theorem isSyntomicAt_iff_isCompleteIntersectionFibreAt (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [Flat f] (x : X) :
    IsSyntomicAt f x ↔ IsCompleteIntersectionFibreAt f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨⟨U, hU⟩, hx, ⟨V, hV⟩, hUV, hsyn⟩ := h
    let := (f.appLE V U hUV).hom.toAlgebra
    have hsyn' := hsyn
    have hlo := liesOver_primeIdealOf_appLE f hV hU hUV hx
    rw [isCompleteIntersectionFibreAt_iff_chart f hV hU hUV hx]
    exact IsCompleteIntersection.fiber_congr
      (Ideal.over_def (hU.primeIdealOf ⟨x, hx⟩).asIdeal
        (hV.primeIdealOf ⟨f x, hUV hx⟩).asIdeal).symm
      (Algebra.Syntomic.flat_localization_and_isCompleteIntersection_fiber
        (hU.primeIdealOf ⟨x, hx⟩).asIdeal).2
  · obtain ⟨-, ⟨V, hV, rfl⟩, hfxV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f x)) isOpen_univ
    obtain ⟨-, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      hfxV (V.2.preimage f.continuous)
    rw [isCompleteIntersectionFibreAt_iff_chart f hV hU hUV hxU] at h
    have hfp := f.finitePresentation_appLE hV hU hUV
    have hfl := f.flat_appLE hV hU hUV
    algebraize [(f.appLE V U hUV).hom]
    have hlo := liesOver_primeIdealOf_appLE f hV hU hUV hxU
    obtain ⟨g, hg, hsyn⟩ :=
      (DCAG.SyntomicLocus.exists_notMem_syntomic_iff_isCompleteIntersection_fiber
        (hV.primeIdealOf ⟨f x, hUV hxU⟩).asIdeal (hU.primeIdealOf ⟨x, hxU⟩).asIdeal).mpr h
    exact isSyntomicAt_of_syntomic_localization_away f hV hU hUV hxU g hg hsyn

end AlgebraicGeometry
