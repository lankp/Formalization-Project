/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatGlobalSectionsBaseChange.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Preliminaries.CohomologyOfSheaves.Modules.AlternatingCechModuleFlat
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import SchemeTheory.CohomologyOfSchemes.Perfect.ProperFlatGlobalSections

/-!
# Base change for the derived global sections of a flat quasi-coherent module

Let `φ : A ⟶ A'` be a homomorphism of commutative rings, `f : X ⟶ Spec A` a separated morphism of
schemes, `X' = X ×_{Spec A} Spec A'` with projections `g : X' ⟶ X` and `f' : X' ⟶ Spec A'`, and `F`
a quasi-coherent `𝒪_X`-module flat over `Spec A`. The comparison
`RΓ(X, F) ⊗^L_A A' ⟶ RΓ(X', g^* F)` is an isomorphism in `D(A')` ([Stacks, Tag 07VK] (2)).

## Main results

* `DCAG.AlgebraicGeometry.ProperFlatGlobalSections.top_eq_iSup_preimage`: the inverse image of a
  finite affine cover of `X` with affine finite intersections is such a cover of `X'`.
* `DCAG.AlgebraicGeometry.ProperFlatGlobalSections.isSeparated_of_isPullback`: `f'` is separated
  and `g` is affine, by base change.
* `DCAG.AlgebraicGeometry.ProperFlatGlobalSections.exists_finiteAffineCover_of_isProper`: the
  source of a proper morphism to an affine base has a finite affine cover with affine finite
  intersections.

## References

* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
* [Stacks Project, Tag 07VK](https://stacks.math.columbia.edu/tag/07VK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.ProperFlatGlobalSections

attribute [local instance 10000] HasDerivedCategory.standard

section Cover

/-- The inverse image of a cover is a cover. -/
theorem top_eq_iSup_preimage {X X' : Scheme.{u}} (g : X' ⟶ X) {I : Type u} (U : I → X.Opens)
    (hU : (⊤ : X.Opens) = ⨆ i, U i) :
    (⊤ : X'.Opens) = ⨆ i, g ⁻¹ᵁ U i := by
  rw [show (⨆ i, g ⁻¹ᵁ U i) = g ⁻¹ᵁ (⨆ i, U i) from (Opens.map_iSup _ _).symm, ← hU]
  simp

/-- The base change of a separated morphism is separated. -/
theorem isSeparated_of_isPullback {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} [IsSeparated f] {f' : X' ⟶ Spec (.of A')}
    {g : X' ⟶ X} (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) :
    IsSeparated f' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq ‹IsSeparated f›

/-- A base change of a morphism of affine schemes is an affine morphism. -/
theorem isAffineHom_of_isPullback {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} {f' : X' ⟶ Spec (.of A')}
    {g : X' ⟶ X} (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) :
    IsAffineHom g :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip
    (P := @IsAffineHom) inferInstance

/-- The inverse image of an affine open is affine. -/
theorem isAffineOpen_preimage {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} {f' : X' ⟶ Spec (.of A')}
    {g : X' ⟶ X} (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    {I : Type u} (U : I → X.Opens) (hUaff : ∀ i, IsAffineOpen (U i)) (i : I) :
    IsAffineOpen (g ⁻¹ᵁ U i) :=
  have := isAffineHom_of_isPullback φ hsq
  (hUaff i).preimage g

/-- The finite intersections of the inverse-image cover are affine. The members are affine by
`isAffineOpen_preimage` and `f'` is separated by `isSeparated_of_isPullback`, so [Stacks, Tag 01XL]
in the form `DCAG.Cech.inter_isAffineOpen` applies on `X'`. -/
theorem iInf_preimage_isAffineOpen {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} [IsSeparated f] {f' : X' ⟶ Spec (.of A')}
    {g : X' ⟶ X} (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    {I : Type u} (U : I → X.Opens) (hUaff : ∀ i, IsAffineOpen (U i))
    (r : ℕ) (s : Fin (r + 1) → I) :
    IsAffineOpen (⨅ k, g ⁻¹ᵁ U (s k)) :=
  have := isSeparated_of_isPullback φ hsq
  DCAG.Cech.inter_isAffineOpen f' (fun i ↦ g ⁻¹ᵁ U i)
    (isAffineOpen_preimage φ hsq U hUaff) s

end Cover

section ProperCover

/-- For a proper morphism `X ⟶ Spec A` the scheme `X` has a finite cover by affine opens whose
finite intersections are affine. -/
theorem exists_finiteAffineCover_of_isProper {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] :
    ∃ (I : Type u) (_ : Fintype I) (_ : LinearOrder I) (U : I → X.Opens),
      (⊤ : X.Opens) = ⨆ i, U i ∧ (∀ i, IsAffineOpen (U i)) ∧
        ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, U (s k)) := by
  classical
  have hcompact : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  let C := X.affineOpenCover
  let V := C.openCover.finiteSubcover
  let T : X.AffineOpenCover.{u, u} :=
    { I₀ := V.I₀
      X i := C.X (C.openCover.idx i.1)
      f i := C.f (C.openCover.idx i.1)
      idx := V.idx
      covers := V.covers
      map_prop i := C.map_prop (C.openCover.idx i.1) }
  have hUaff : ∀ i, IsAffineOpen ((T.f i).opensRange) := fun i ↦ isAffineOpen_opensRange (T.f i)
  exact ⟨T.I₀, inferInstance, linearOrderOfSTO WellOrderingRel, fun i ↦ (T.f i).opensRange,
    T.openCover.iSup_opensRange.symm, hUaff,
    fun _ s ↦ DCAG.Cech.inter_isAffineOpen f (fun i ↦ (T.f i).opensRange) hUaff s⟩

end ProperCover

end DCAG.AlgebraicGeometry.ProperFlatGlobalSections
