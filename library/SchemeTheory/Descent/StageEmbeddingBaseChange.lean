/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/StageEmbeddingBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnGroupoidSchemes.FlatBaseChangeOnIntersection

/-!
# The affine hull of a quasi-compact open under flat base change

Let $p : Z \to Y$ be the base change of a flat morphism $g : T \to S$ of affine schemes along
$Y \to S$, with $Y$ quasi-separated. For a quasi-compact open $U \subseteq Y$ let
$\tau_U : U \to \operatorname{Spec} \Gamma(U, \mathcal{O}_Y)$ be the canonical morphism. The square
formed by $\tau_{p^{-1}U}$, $\tau_U$ and $p$ is Cartesian.

## Main results

* `AlgebraicGeometry.isPullback_toSpecΓ_appLE_of_flat`: this statement.
* `AlgebraicGeometry.isOpenImmersion_toSpecΓ_preimage_of_flat`: if `Y` is ind-quasi-affine, then
  $\tau_{p^{-1}U}$ is an open immersion.
* `AlgebraicGeometry.preimage_specMap_appLE_image_toSpecΓ`: if `Y` is ind-quasi-affine, then the
  formation of the image of an open under $\tau_U$ commutes with the base change.

## References

* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {S T Y Z : Scheme.{u}} [IsAffine S] [IsAffine T]
    {πY : Y ⟶ S} {g : T ⟶ S} {p : Z ⟶ Y} {k : Z ⟶ T}

/-- For `f : X ⟶ A` and an open `U` of `X`, the morphism
`U ⟶ Spec Γ(X, U) ⟶ Spec Γ(A, ⊤)` is `U ⟶ X ⟶ A ⟶ Spec Γ(A, ⊤)`. -/
private theorem toSpecΓ_comp_specMap_appTop_comp_presheaf_map {X A : Scheme.{u}}
    (f : X ⟶ A) (U : X.Opens) :
    U.toSpecΓ ≫ Spec.map (Scheme.Hom.appTop f ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) =
      (U.ι ≫ f) ≫ A.toSpecΓ := by
  rw [Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top,
    Category.assoc, Category.assoc, ← Scheme.toSpecΓ_naturality]

/-- Let `p : Z ⟶ Y` be the base change of a flat morphism `g : T ⟶ S` of affine schemes along
`Y ⟶ S`, with `Y` quasi-separated, and let `U` be a quasi-compact open of `Y`. The square
```
  p⁻¹U ---→ Spec Γ(Z, p⁻¹U)
   |            |
   ↓            ↓
   U   ---→ Spec Γ(Y, U)
```
is Cartesian. -/
theorem isPullback_toSpecΓ_appLE_of_flat (H : IsPullback p k πY g) [Flat g]
    [QuasiSeparatedSpace Y] (U : Y.Opens) (hU : IsCompact (U : Set Y)) :
    IsPullback (p ⁻¹ᵁ U).toSpecΓ (p ∣_ U)
      (Spec.map (p.appLE U (p ⁻¹ᵁ U) le_rfl)) U.toSpecΓ := by
  have hcomm : (p ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (p.appLE U (p ⁻¹ᵁ U) le_rfl) =
      (p ∣_ U) ≫ U.toSpecΓ := by
    rw [Scheme.Opens.toSpecΓ_SpecMap_appLE, Scheme.Hom.resLE_eq_morphismRestrict]
  have tSpec := (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_appLE_of_flat H U hU)).flip
  have sB : IsPullback T.toSpecΓ g (Spec.map (Scheme.Hom.appTop g)) S.toSpecΓ :=
    IsPullback.of_horiz_isIso ⟨(Scheme.toSpecΓ_naturality g).symm⟩
  have sA : IsPullback ((p ⁻¹ᵁ U).ι ≫ k) (p ∣_ U) g (U.ι ≫ πY) :=
    ((isPullback_morphismRestrict p U).paste_vert H).flip
  have s := sA.paste_horiz sB
  rw [← toSpecΓ_comp_specMap_appTop_comp_presheaf_map k (p ⁻¹ᵁ U),
    ← toSpecΓ_comp_specMap_appTop_comp_presheaf_map πY U] at s
  exact IsPullback.of_right s hcomm tSpec

/-- In the situation of `isPullback_toSpecΓ_appLE_of_flat`, if `Y` is ind-quasi-affine, then the
canonical morphism `p⁻¹U ⟶ Spec Γ(Z, p⁻¹U)` is an open immersion. -/
theorem isOpenImmersion_toSpecΓ_preimage_of_flat (H : IsPullback p k πY g) [Flat g]
    [QuasiSeparatedSpace Y] [IsIndQuasiAffine Y] (U : Y.Opens) (hU : IsCompact (U : Set Y)) :
    IsOpenImmersion (p ⁻¹ᵁ U).toSpecΓ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
    (isPullback_toSpecΓ_appLE_of_flat H U hU).flip
    (isOpenImmersion_toSpecΓ_of_isIndQuasiAffine Y U hU)

/-- In the situation of `isPullback_toSpecΓ_appLE_of_flat`, let `Y` be ind-quasi-affine and `W ⊆ Y`
open. The preimage in `Spec Γ(Z, p⁻¹U)` of the image of `W ∩ U` in `Spec Γ(Y, U)` is the image of
`p⁻¹W ∩ p⁻¹U`. -/
theorem preimage_specMap_appLE_image_toSpecΓ (H : IsPullback p k πY g) [Flat g]
    [QuasiSeparatedSpace Y] [IsIndQuasiAffine Y] (U : Y.Opens) (hU : IsCompact (U : Set Y))
    (W : Set Y) (hW : IsOpen W) :
    (Spec.map (p.appLE U (p ⁻¹ᵁ U) le_rfl)).base ⁻¹'
        (U.toSpecΓ.base '' {x : U | (x : Y) ∈ W}) =
      (p ⁻¹ᵁ U).toSpecΓ.base '' {z : ↥(p ⁻¹ᵁ U) | (z : Z) ∈ ⇑p ⁻¹' W} := by
  have h1 : IsOpenImmersion U.toSpecΓ := isOpenImmersion_toSpecΓ_of_isIndQuasiAffine Y U hU
  have h2 : IsOpenImmersion (p ⁻¹ᵁ U).toSpecΓ :=
    isOpenImmersion_toSpecΓ_preimage_of_flat H U hU
  have key := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (isPullback_toSpecΓ_appLE_of_flat H U hU).flip (U.ι ⁻¹ᵁ (⟨W, hW⟩ : Y.Opens))
  have hcoe := TopologicalSpace.Opens.ext_iff.mp key
  simp only [Scheme.Hom.coe_preimage, Scheme.Hom.coe_image] at hcoe
  refine hcoe.symm.trans (congrArg (fun A ↦ (p ⁻¹ᵁ U).toSpecΓ.base '' A) ?_)
  ext z
  have hz : U.ι.base ((p ∣_ U).base z) = p.base ((p ⁻¹ᵁ U).ι.base z) :=
    congrArg (fun m : (p ⁻¹ᵁ U).toScheme ⟶ Y ↦ m.base z) (morphismRestrict_ι p U)
  change U.ι.base ((p ∣_ U).base z) ∈ W ↔ _
  rw [hz]
  exact Iff.rfl

end AlgebraicGeometry
