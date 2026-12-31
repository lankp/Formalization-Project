/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffinePushforwardStalk/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-!
# Stalks of the direct image of the structure sheaf

* `AlgebraicGeometry.IsAffineOpen.mem_primeCompl_iff_mem_basicOpen`: a section of an affine open
  lies outside the prime of a point if and only if its basic open contains the point.
* `AlgebraicGeometry.IsAffineOpen.isLocalization_pushforwardStalk`: for a quasi-compact and
  quasi-separated morphism, the stalk of the direct image as a localization of the sections over the
  preimage of an affine open.

## References

* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- A section over an affine open `U` lies outside the prime of `Γ(X, U)` corresponding to a
point `x ∈ U` exactly when `x` lies in the basic open determined by that section. -/
public theorem IsAffineOpen.mem_primeCompl_iff_mem_basicOpen {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (r : Γ(X, U)) :
    r ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl ↔ x ∈ X.basicOpen r := by
  let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk (⟨x, hx⟩ : U)
  rw [Scheme.mem_basicOpen X r x hx]
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal r).symm

/-- For `f : Y ⟶ X` quasi-compact and quasi-separated, `U` an affine open of `X` and `r ∈ Γ(X, U)`,
the sections of `f_* 𝒪_Y` over `D(r)` are the localization of those over `U` at `r`. -/
private lemma IsAffineOpen.isLocalization_away_pushforward {X Y : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U)) :
    letI : Algebra Γ(Y, f ⁻¹ᵁ U) ((f.base _* Y.presheaf).obj (op (X.basicOpen r))) :=
      ((f.base _* Y.presheaf).map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    IsLocalization.Away (f.app U r) ((f.base _* Y.presheaf).obj (op (X.basicOpen r))) := by
  change letI : Algebra Γ(Y, f ⁻¹ᵁ U) Γ(Y, f ⁻¹ᵁ X.basicOpen r) :=
      (Y.presheaf.map (homOfLE (f.preimage_mono (X.basicOpen_le r))).op).hom.toAlgebra
    IsLocalization.Away (f.app U r) Γ(Y, f ⁻¹ᵁ X.basicOpen r)
  dsimp +instances only
  rw! (castMode := .all) [f.preimage_basicOpen r]
  exact isLocalization_basicOpen_of_qcqs (f.isCompact_preimage hU.isCompact)
    (f.isQuasiSeparated_preimage hU.isQuasiSeparated) (f.app U r)

/-- Every element of the stalk of `f_* 𝒪_Y` at a point `x` of an affine open `U` is a quotient
`b / rⁿ` with `b` a section over `U` and `r` a function on `U` that does not vanish at `x`. -/
private lemma IsAffineOpen.exists_mul_germ_pow_eq_germ {X Y : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (z : (f.base _* Y.presheaf).stalk x) :
    ∃ r : Γ(X, U), x ∈ X.basicOpen r ∧ ∃ (n : ℕ) (b : Γ(Y, f ⁻¹ᵁ U)),
      z * (f.base _* Y.presheaf).germ U x hx (f.app U r ^ n) =
        (f.base _* Y.presheaf).germ U x hx b := by
  let F := f.base _* Y.presheaf
  obtain ⟨W, hxW, s, hs⟩ := F.exists_germ_eq z
  obtain ⟨r, hrW, hxr⟩ := hU.exists_basicOpen_le (⟨x, hxW⟩ : W) hx
  let : Algebra Γ(Y, f ⁻¹ᵁ U) (F.obj (op (X.basicOpen r))) :=
    (F.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
  have := hU.isLocalization_away_pushforward f r
  obtain ⟨⟨b, ⟨-, n, rfl⟩⟩, hb⟩ :=
    IsLocalization.surj (Submonoid.powers (f.app U r)) (F.map (homOfLE hrW).op s)
  refine ⟨r, hxr, n, b, ?_⟩
  have key := congrArg (F.germ (X.basicOpen r) x hxr) hb
  rw [RingHom.algebraMap_toAlgebra] at key
  simp only [map_mul] at key
  rwa [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
    TopCat.Presheaf.germ_res_apply, hs] at key

/-- Two sections of `f_* 𝒪_Y` over an affine open `U` with the same germ at `x` agree after
multiplication by a power of a function on `U` that does not vanish at `x`. -/
private lemma IsAffineOpen.exists_pow_mul_eq_of_germ_eq {X Y : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    {b₁ b₂ : Γ(Y, f ⁻¹ᵁ U)} (h : (f.base _* Y.presheaf).germ U x hx b₁ =
      (f.base _* Y.presheaf).germ U x hx b₂) :
    ∃ r : Γ(X, U), x ∈ X.basicOpen r ∧ ∃ n : ℕ, f.app U r ^ n * b₁ = f.app U r ^ n * b₂ := by
  let F := f.base _* Y.presheaf
  obtain ⟨W, hxW, iU, iV, e⟩ := F.germ_eq x hx hx b₁ b₂ h
  obtain ⟨r, hrW, hxr⟩ := hU.exists_basicOpen_le (⟨x, hxW⟩ : W) hx
  let : Algebra Γ(Y, f ⁻¹ᵁ U) (F.obj (op (X.basicOpen r))) :=
    (F.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
  have := hU.isLocalization_away_pushforward f r
  have e2 := congrArg (F.map (homOfLE hrW).op) e
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp,
    Subsingleton.elim (iU.op ≫ (homOfLE hrW).op) (homOfLE (X.basicOpen_le r)).op,
    Subsingleton.elim (iV.op ≫ (homOfLE hrW).op) (homOfLE (X.basicOpen_le r)).op] at e2
  obtain ⟨⟨-, n, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (f.app U r))
    (S := F.obj (op (X.basicOpen r))) e2
  exact ⟨r, hxr, n, hc⟩

/-- Let `f : Y ⟶ X` be quasi-compact and quasi-separated and `U` an affine open neighbourhood of
`x`. The stalk of `f_* 𝒪_Y` at `x` is the localization of `Γ(Y, f⁻¹(U))` at the image of the
complement of the prime of `x`. -/
public theorem IsAffineOpen.isLocalization_pushforwardStalk {X Y : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    letI : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    letI : Algebra Γ(Y, f ⁻¹ᵁ U) ((f.base _* Y.presheaf).stalk x) :=
      ((f.base _* Y.presheaf).germ U x hx).hom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid Γ(Y, f ⁻¹ᵁ U)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) ((f.base _* Y.presheaf).stalk x) := by
  let : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Algebra Γ(Y, f ⁻¹ᵁ U) ((f.base _* Y.presheaf).stalk x) :=
    ((f.base _* Y.presheaf).germ U x hx).hom.toAlgebra
  have hmem (r : Γ(X, U)) (n : ℕ) (hr : x ∈ X.basicOpen r) :
      (f.app U r) ^ n ∈ Algebra.algebraMapSubmonoid Γ(Y, f ⁻¹ᵁ U)
        (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl :=
    ⟨r ^ n, pow_mem ((hU.mem_primeCompl_iff_mem_basicOpen hx r).mpr hr) n, by
      rw [map_pow]; rfl⟩
  refine ⟨?_, fun z ↦ ?_, fun {b₁ b₂} h ↦ ?_⟩
  · rintro ⟨-, s, hs, rfl⟩
    change IsUnit ((f.base _* Y.presheaf).germ U x hx ((f.app U) s))
    rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.c s]
    exact ((X.mem_basicOpen s x hx).mp
      ((hU.mem_primeCompl_iff_mem_basicOpen hx s).mp hs)).map _
  · obtain ⟨r, hr, n, b, hb⟩ := hU.exists_mul_germ_pow_eq_germ f hx z
    exact ⟨⟨b, ⟨f.app U r ^ n, hmem r n hr⟩⟩, hb⟩
  · obtain ⟨r, hr, n, hn⟩ := hU.exists_pow_mul_eq_of_germ_eq f hx h
    exact ⟨⟨f.app U r ^ n, hmem r n hr⟩, hn⟩
end AlgebraicGeometry

end
