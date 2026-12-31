/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LeibnizDerivation/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Universal

/-!
# The morphism `Ω_{X/S} ⟶ 𝒞_Δ` over affine opens

Let `f : X ⟶ S` be a morphism of schemes. For an affine open `U` of `X` over an affine open `V` of
`S`, the class of `p₂^♯ b - p₁^♯ b` defines a map from the Kähler differentials of `Γ(S, V) ⟶ Γ(X,
U)` to the sections of the conormal sheaf of the diagonal over `U`. The morphism `Ω_{X/S} ⟶ 𝒞_Δ` is
an isomorphism if all these maps are.

## Main definitions

* `DCAG.LeibnizDerivation.kaehlerToConormal`: the map on an affine open.
* `DCAG.LeibnizDerivation.diagonalConormalIso`: the isomorphism `Ω_{X/S} ≅ 𝒞_Δ` if `toConormal f` is
  one.

## Main results

* `DCAG.LeibnizDerivation.isIso_toConormal_app_iff`: `toConormal f` is an isomorphism over `U` if
  and only if `kaehlerToConormal f V U hUV` is one.
* `DCAG.LeibnizDerivation.isIso_of_isIso_app_basis`: a morphism of modules that is an isomorphism on
  a basis of opens is one.
* `DCAG.LeibnizDerivation.isIso_toConormal_of_forall_isIso_kaehlerToConormal`: the criterion.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.LeibnizDerivation

section Affine

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V)

/-- For `U ≤ f⁻¹V`, the derivation `b ↦ [p₂^♯ b - p₁^♯ b]` of `Γ(X, U)` over `Γ(S, V)` with values
in the sections of the conormal sheaf of the diagonal. -/
noncomputable def conormalDerivation :
    ((DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj (.op U)).Derivation
      (f.appLE V U hUV) :=
  ModuleCat.Derivation.mk (fun b ↦ cls f U b) (cls_add f U) (cls_mul f U)
    (fun a ↦ cls_appLE_eq_zero f V U hUV a)

/-- For `U ≤ f⁻¹V`, the map from the Kähler differentials of `Γ(S, V) ⟶ Γ(X, U)` to the sections of
the conormal sheaf of the diagonal over `U`. -/
noncomputable def kaehlerToConormal :
    CommRingCat.KaehlerDifferential (f.appLE V U hUV) ⟶
      (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj (.op U) :=
  (conormalDerivation f V U hUV).desc

/-- The map `kaehlerToConormal` takes `d b` to the class of `p₂^♯ b - p₁^♯ b`. -/
theorem kaehlerToConormal_d (b : Γ(X, U)) :
    (kaehlerToConormal f V U hUV).hom (CommRingCat.KaehlerDifferential.d b) = cls f U b :=
  (conormalDerivation f V U hUV).desc_d b

/-- The map `kaehlerToConormal` is the map from the Kähler differentials to `Γ(U, Ω_{X/S})` followed
by `toConormal f`. -/
theorem kaehlerToSections_comp_toConormal_app :
    DCAG.AlgebraicGeometry.AffineDifferentials.kaehlerToSections f V U hUV ≫
        (toConormal f).val.app (.op U) =
      kaehlerToConormal f V U hUV := by
  refine CommRingCat.KaehlerDifferential.ext fun b ↦ ?_
  refine Eq.trans (congrArg ((toConormal f).val.app (.op U)).hom
    (DCAG.AlgebraicGeometry.AffineDifferentials.kaehlerToSections_d f V U hUV b)) ?_
  exact (toConormal_d f U b).trans (kaehlerToConormal_d f V U hUV b).symm

/-- For an affine open `U` over an affine open `V`, the morphism `toConormal f` is an isomorphism on
sections over `U` if and only if `kaehlerToConormal f V U hUV` is one. -/
theorem isIso_toConormal_app_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsIso ((toConormal f).val.app (.op U)) ↔ IsIso (kaehlerToConormal f V U hUV) := by
  have hk : IsIso (DCAG.AlgebraicGeometry.AffineDifferentials.kaehlerToSections f V U hUV) :=
    DCAG.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections f hU hUV hV
  rw [← kaehlerToSections_comp_toConormal_app f V U hUV]
  exact ⟨fun h ↦ @IsIso.comp_isIso _ _ _ _ _ _ _ hk h, fun _ ↦ IsIso.of_isIso_comp_left
    (DCAG.AlgebraicGeometry.AffineDifferentials.kaehlerToSections f V U hUV) _⟩

end Affine

/-! ### Isomorphisms on a basis of opens -/

/-- A morphism of modules on a scheme that is an isomorphism on the members of a basis of opens is
an isomorphism. -/
theorem isIso_of_isIso_app_basis {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N)
    {ι : Type*} {B : ι → Y.Opens} (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (h : ∀ i, IsIso (φ.val.app (.op (B i)))) : IsIso φ := by
  rw [← isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf Y)]
  let ψ : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} Y.toTopCat) ⟶
      ⟨N.presheaf, N.isSheaf⟩ := ⟨φ.mapPresheaf⟩
  have hψ : IsIso ψ := by
    refine TopCat.Sheaf.isIso_iff_isIso_basis (B := B) hB fun i ↦ ?_
    refine (ConcreteCategory.isIso_iff_bijective (ψ.hom.app (.op (B i)))).2 ?_
    exact ConcreteCategory.bijective_of_isIso (f := φ.val.app (.op (B i)))
  exact @Functor.map_isIso _ _ _ _ _ _ (TopCat.Sheaf.forget Ab.{u} Y.toTopCat) ψ hψ

section Reduction

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The affine opens of `X` that lie over an affine open of `S` form a basis. -/
theorem isBasis_affineOpens_le_preimage :
    TopologicalSpace.Opens.IsBasis
      (Set.range (fun p : {p : S.Opens × X.Opens //
          IsAffineOpen p.1 ∧ IsAffineOpen p.2 ∧ p.2 ≤ f ⁻¹ᵁ p.1} ↦ p.1.2)) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hx
  have htop : f.base x ∈ (⊤ : S.Opens) := trivial
  obtain ⟨V, hV, hfx, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 S.isBasis_affineOpens htop
  have hx' : x ∈ U ⊓ f ⁻¹ᵁ V := ⟨hx, hfx⟩
  obtain ⟨U', hU', hxU', hU'le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hx'
  exact ⟨U', ⟨⟨⟨V, U'⟩, hV, hU', hU'le.trans inf_le_right⟩, rfl⟩,
    hxU', hU'le.trans inf_le_left⟩

/-- If `kaehlerToConormal` is an isomorphism for all affine opens `U` over affine opens `V`, then
`toConormal f` is an isomorphism. -/
theorem isIso_toConormal_of_forall_isIso_kaehlerToConormal
    (h : ∀ (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V), IsAffineOpen V → IsAffineOpen U →
      IsIso (kaehlerToConormal f V U hUV)) :
    IsIso (toConormal f) := by
  refine isIso_of_isIso_app_basis (toConormal f) (isBasis_affineOpens_le_preimage f) ?_
  rintro ⟨⟨V, U⟩, hV, hU, hUV⟩
  exact (isIso_toConormal_app_iff f V U hUV hU hV).2 (h V U hUV hV hU)

variable [IsIso (toConormal f)]

/-- If `toConormal f` is an isomorphism, the isomorphism `Ω_{X/S} ≅ 𝒞_Δ`. -/
noncomputable def diagonalConormalIso :
    Scheme.Hom.relativeDifferentials f ≅
      DCAG.Conormal.conormalSheaf (pullback.diagonal f) :=
  asIso (toConormal f)

end Reduction

end DCAG.LeibnizDerivation
