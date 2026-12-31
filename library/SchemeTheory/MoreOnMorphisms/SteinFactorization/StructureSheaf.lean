/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/StructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Normalization

/-!
# The structure sheaf of the normalization

Let `f : X ⟶ S` be universally closed and quasi-separated, with factorization `X ⟶ S' ⟶ S`, `S' =
f.normalization`.

## Main results

* `DCAG.AlgebraicGeometry.isIntegral_app_of_universallyClosed`: for a universally closed morphism,
  `Γ(X, f⁻¹ U)` is integral over `Γ(S, U)` for `U` affine.
* `DCAG.AlgebraicGeometry.isIso_app_basicOpen`,
  `DCAG.AlgebraicGeometry.isIso_c_of_isIso_app_basicOpen`: criteria for `g_* 𝒪_X = 𝒪_Y`.
* `DCAG.SteinFactorization.isIso_c_toNormalization`: the pushforward of `𝒪_X` to `S'` is `𝒪_{S'}`.

## References

* [Stacks Project, Tag 03GY](https://stacks.math.columbia.edu/tag/03GY)
* [Stacks Project, Tag 03H2](https://stacks.math.columbia.edu/tag/03H2)
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry

/-- For `f : X ⟶ Y` universally closed and `U` an affine open of `Y`, the ring map `Γ(Y, U) ⟶ Γ(X,
f⁻¹ U)` is integral. -/
public theorem isIntegral_app_of_universallyClosed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversallyClosed f] {U : Y.Opens} (hU : IsAffineOpen U) : (f.app U).hom.IsIntegral := by
  have : IsAffine U.toScheme := hU
  have hr : UniversallyClosed (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  have h := isIntegral_appTop_of_universallyClosed (f.resLE U (f ⁻¹ᵁ U) le_rfl)
  rwa [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app,
    CommRingCat.hom_comp, RingHom.isIntegral_respectsIso.cancel_left_isIso,
    CommRingCat.hom_comp, RingHom.isIntegral_respectsIso.cancel_right_isIso] at h

/-- Let `U` be an affine open of `Y` with quasi-compact quasi-separated inverse image under `g : X ⟶
Y`.  If `Γ(Y, U) ⟶ Γ(X, g⁻¹ U)` is an isomorphism, so is the map for each basic open of `U`. -/
public theorem isIso_app_basicOpen {X Y : Scheme.{u}} (g : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hc : IsCompact (g ⁻¹ᵁ U).1) (hqs : IsQuasiSeparated (g ⁻¹ᵁ U).1)
    [IsIso (g.app U)] (r : Γ(Y, U)) : IsIso (g.app (Y.basicOpen r)) := by
  have h₁ := hU.isLocalization_basicOpen r
  have h₂ := isLocalization_basicOpen_of_qcqs hc hqs (g.app U r)
  have hbij : Function.Bijective (g.app U).hom := ConcreteCategory.bijective_of_isIso _
  have key : g.app (Y.basicOpen r) =
      CommRingCat.ofHom (IsLocalization.Away.map Γ(Y, Y.basicOpen r)
        Γ(X, X.basicOpen (g.app U r)) (g.app U).hom r)
        ≫ X.presheaf.map (eqToHom (by simp)).op := by
    ext : 1
    apply IsLocalization.ringHom_ext (.powers r)
    rw [IsLocalization.Away.map, CommRingCat.hom_comp, RingHom.comp_assoc, CommRingCat.hom_ofHom,
      IsLocalization.map_comp, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      ← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← X.presheaf.map_comp]
    simp
  have hb : Function.Bijective (IsLocalization.Away.map Γ(Y, Y.basicOpen r)
      Γ(X, X.basicOpen (g.app U r)) (g.app U).hom r) := by
    refine ⟨?_, ?_⟩
    · rw [IsLocalization.Away.map_injective_iff]
      exact fun a ha ↦ ⟨0, by simpa using hbij.1 (ha.trans (map_zero _).symm)⟩
    · rw [IsLocalization.Away.map_surjective_iff]
      intro a
      obtain ⟨b, hb⟩ := hbij.2 a
      exact ⟨b, 0, by simpa using hb⟩
  have : IsIso (CommRingCat.ofHom (IsLocalization.Away.map Γ(Y, Y.basicOpen r)
      Γ(X, X.basicOpen (g.app U r)) (g.app U).hom r)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hb
  rw [key]
  infer_instance

/-- Let affine opens `V i` cover `Y`.  If the maps on sections of `g : X ⟶ Y` are isomorphisms for
the basic opens of the `V i`, then `g_* 𝒪_X = 𝒪_Y`. -/
public theorem isIso_c_of_isIso_app_basicOpen {X Y : Scheme.{u}} (g : X ⟶ Y) {ι : Type*}
    (V : ι → Y.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (h : ∀ (i : ι) (r : Γ(Y, V i)), IsIso (g.app (Y.basicOpen r))) : IsIso g.c := by
  let B : (Σ i : ι, Γ(Y, V i)) → Y.Opens := fun p ↦ Y.basicOpen p.2
  have hB : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcov ▸ trivial : x ∈ (⨆ i, V i : Y.Opens))
    obtain ⟨r, hr₁, hr₂⟩ := (hV i).exists_basicOpen_le (V := W) ⟨x, hx⟩ hxi
    exact ⟨B ⟨i, r⟩, ⟨⟨i, r⟩, rfl⟩, hr₂, hr₁⟩
  let φ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj X.sheaf := ⟨g.c⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis hB (φ := φ) fun p ↦ h p.1 p.2
  exact (inferInstance : IsIso ((TopCat.Sheaf.forget CommRingCat Y).map φ))

end DCAG.AlgebraicGeometry

namespace DCAG.SteinFactorization

variable {X S : Scheme.{u}} (f : X ⟶ S) [UniversallyClosed f] [QuasiSeparated f]

/-- For `U` an affine open of `S`, the sections of the normalization over `U` are those of `X` over
`U`. -/
public theorem isIso_app_toNormalization {U : S.Opens} (hU : IsAffineOpen U) :
    IsIso (f.toNormalization.app (f.fromNormalization ⁻¹ᵁ U)) := by
  let _ : Algebra ↑Γ(S, U) ↑Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have : Algebra.IsIntegral ↑Γ(S, U) ↑Γ(X, f ⁻¹ᵁ U) := by
    rw [← algebraMap_isIntegral_iff, RingHom.algebraMap_toAlgebra]
    exact DCAG.AlgebraicGeometry.isIntegral_app_of_universallyClosed f hU
  have hval : IsIso (CommRingCat.ofHom
      (Subalgebra.val (integralClosure ↑Γ(S, U) ↑Γ(X, f ⁻¹ᵁ U))).toRingHom) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, (mem_integralClosure_iff _ _).mpr
      (Algebra.IsIntegral.isIntegral x)⟩, rfl⟩⟩
  have key : IsIso (f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ U) (f ⁻¹ᵁ U)
      (by simp [← Scheme.Hom.comp_preimage])) := by
    rw [← f.normalizationObjIso_hom_val hU]
    infer_instance
  rw [Scheme.Hom.app_eq_appLE]
  exact (Scheme.Hom.appLE_congr _ le_rfl rfl (by simp [← Scheme.Hom.comp_preimage])
    fun g ↦ IsIso g).mpr key

/-- The pushforward of `𝒪_X` to the normalization `S'` of `S` in `X` is `𝒪_{S'}`. -/
@[stacks 03GY "pushforward_structure_sheaf"]
public theorem isIso_c_toNormalization : IsIso f.toNormalization.c := by
  refine DCAG.AlgebraicGeometry.isIso_c_of_isIso_app_basicOpen _
    (fun U : S.affineOpens ↦ f.fromNormalization ⁻¹ᵁ U.1)
    (fun U ↦ U.2.preimage f.fromNormalization)
    (f.fromNormalization.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) fun U r ↦ ?_
  have := isIso_app_toNormalization f U.2
  exact DCAG.AlgebraicGeometry.isIso_app_basicOpen _ (U.2.preimage f.fromNormalization)
    (f.toNormalization.isCompact_preimage (f.fromNormalization.isCompact_preimage U.2.isCompact))
    (f.toNormalization.isQuasiSeparated_preimage
      (f.fromNormalization.isQuasiSeparated_preimage U.2.isQuasiSeparated)) r

end DCAG.SteinFactorization
