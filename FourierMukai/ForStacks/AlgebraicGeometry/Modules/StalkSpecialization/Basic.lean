/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkSpecialization.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.ArtinRees
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-!
# The specialization maps of the stalks of a module

For a specialization `y ⤳ x` and a quasi-coherent module `F`, the stalk `F_y` is the localization of
`F_x` at the functions which are invertible at `y`.  An element which generates the stalk of a
coherent module at a point comes from generators of the stalks at all points near it.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_smul_eq_specializationMap`,
  `AlgebraicGeometry.Scheme.Modules.exists_smul_eq_zero_of_specializationMap_eq_zero`: the stalk at
  `y` is a localization of the stalk at `x`.
* `AlgebraicGeometry.Scheme.Modules.exists_generator_of_isAffineOpen`: generators spread out.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02OJ.
-/

public section

open CategoryTheory
open Stacks.ModuleSkyscraper Stacks.ModuleStalkSpecialization

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {W : Scheme.{u}}

variable {F G : W.Modules} {y x : W} (h : y ⤳ x)

theorem specializationMap_smul (r : W.presheaf.stalk x) (m : (modulesStalkFunctor W x).obj F) :
    specializationMap F h (r • m) =
      W.presheaf.stalkSpecializes h r • specializationMap F h m :=
  Stacks.ModuleStalkSpecialization.stalkSpecializes_smul F h r m

/-- The specialization map from a point to itself is the identity. -/
@[simp]
theorem specializationMap_rfl (F : W.Modules) (h : x ⤳ x) (m : (modulesStalkFunctor W x).obj F) :
    specializationMap F h m = m :=
  congr($(TopCat.Presheaf.stalkSpecializes_refl F.presheaf x) m)

/-- The specialization maps are natural in the module. -/
theorem specializationMap_map (φ : F ⟶ G) (m : (modulesStalkFunctor W x).obj F) :
    specializationMap G h ((modulesStalkFunctor W x).map φ m) =
      (modulesStalkFunctor W y).map φ (specializationMap F h m) := by
  exact (congr($(TopCat.Presheaf.stalkSpecializes_stalkFunctor_map
    ((Scheme.Modules.toPresheaf W).map φ) h) m)).symm

/-- An element of the stalk at `y` of a quasi-coherent module is a quotient of an element of the
stalk at `x`. -/
theorem exists_smul_eq_specializationMap [F.IsQuasicoherent]
    (s : (modulesStalkFunctor W y).obj F) :
    ∃ (c : W.presheaf.stalk x) (m : (modulesStalkFunctor W x).obj F),
      IsUnit (W.presheaf.stalkSpecializes h c) ∧
        W.presheaf.stalkSpecializes h c • s = specializationMap F h m := by
  let : Algebra (W.presheaf.stalk x) (W.presheaf.stalk y) :=
    (W.presheaf.stalkSpecializes h).hom.toAlgebra
  let := stalkModule F x
  let := stalkSpecializesModule F h
  obtain ⟨⟨m, c⟩, hc⟩ := (isLocalizedModule_atPrime_stalkSpecializes F h).surj s
  exact ⟨c, m, not_not.1 fun hu ↦ c.2 ((IsLocalRing.mem_maximalIdeal _).2 hu), hc⟩

/-- An element of the stalk at `x` of a quasi-coherent module which vanishes at `y` is annihilated
by a function which is invertible at `y`. -/
theorem exists_smul_eq_zero_of_specializationMap_eq_zero [F.IsQuasicoherent]
    {m : (modulesStalkFunctor W x).obj F} (hm : specializationMap F h m = 0) :
    ∃ c : W.presheaf.stalk x, IsUnit (W.presheaf.stalkSpecializes h c) ∧ c • m = 0 := by
  let : Algebra (W.presheaf.stalk x) (W.presheaf.stalk y) :=
    (W.presheaf.stalkSpecializes h).hom.toAlgebra
  let := stalkModule F x
  let := stalkSpecializesModule F h
  have := isLocalizedModule_atPrime_stalkSpecializes F h
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff
    ((IsLocalRing.maximalIdeal (W.presheaf.stalk y)).under (W.presheaf.stalk x)).primeCompl
    (stalkSpecializesₗ F h)).1 hm
  exact ⟨c, not_not.1 fun hu ↦ c.2 ((IsLocalRing.mem_maximalIdeal _).2 hu), hc⟩

section Generators

variable {U : W.Opens} (hU : IsAffineOpen U)
include hU

/-- A function on an affine open which is outside the prime ideal of a point is invertible there. -/
private theorem isUnit_germ {z : W} (hz : z ∈ U) {c : Γ(W, U)}
    (hc : c ∈ (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl) :
    IsUnit (W.presheaf.germ U z hz c) := by
  let : Algebra Γ(W, U) (W.presheaf.stalk z) := (W.presheaf.germ U z hz).hom.toAlgebra
  have : IsLocalization.AtPrime (W.presheaf.stalk z) (hU.primeIdealOf ⟨z, hz⟩).asIdeal :=
    hU.isLocalization_stalk ⟨z, hz⟩
  exact IsLocalization.map_units (W.presheaf.stalk z) ⟨c, hc⟩

/-- If the germ of the section `m` generates the stalk at `η`, then every section is a multiple of
`m` after multiplication with one function which is invertible at `η`. -/
private theorem exists_forall_smul_eq_smul [IsLocallyNoetherian W] [F.IsCoherent] {η : W}
    (hη : η ∈ U) (m : Γ(F, U))
    (hm : Submodule.span (W.presheaf.stalk η)
      {(F.presheaf.germ U η hη m : (modulesStalkFunctor W η).obj F)} = ⊤) :
    ∃ t ∉ (hU.primeIdealOf ⟨η, hη⟩).asIdeal, ∀ n : Γ(F, U), ∃ b : Γ(W, U), t • n = b • m := by
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have : Module.Finite Γ(W, U) Γ(F, U) := moduleFinite_sections F ⟨U, hU⟩
  let p := hU.primeIdealOf ⟨η, hη⟩
  let : Algebra Γ(W, U) (W.presheaf.stalk η) := (W.presheaf.germ U η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (W.presheaf.stalk η) p.asIdeal := hU.isLocalization_stalk ⟨η, hη⟩
  have hN : p ∉ Module.support Γ(W, U) (Γ(F, U) ⧸ Submodule.span Γ(W, U) {m}) := by
    refine Module.notMem_support_iff'.2 fun n ↦ ?_
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    let n' : (modulesStalkFunctor W η).obj F := F.presheaf.germ U η hη n
    let m' : (modulesStalkFunctor W η).obj F := F.presheaf.germ U η hη m
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hm ▸ Submodule.mem_top : n' ∈ _)
    replace hb : b • m' = n' := hb
    obtain ⟨⟨b₀, d⟩, hd⟩ := IsLocalization.surj p.asIdeal.primeCompl b
    replace hd : b * W.presheaf.germ U η hη d.1 = W.presheaf.germ U η hη b₀ := hd
    obtain ⟨e, he, h⟩ := exists_smul_eq_of_germ_eq F hU hη (d.1 • n) (b₀ • m) (by
      refine (germ_smul F hη _ _).trans (Eq.trans ?_ (germ_smul F hη _ _).symm)
      change W.presheaf.germ U η hη d.1 • n' = W.presheaf.germ U η hη b₀ • m'
      rw [← hb, ← hd, smul_smul, mul_comm])
    exact ⟨e * d.1, p.asIdeal.primeCompl.mul_mem he d.2, (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_span_singleton.2
        ⟨e * b₀, (mul_smul ..).trans (h.symm.trans (mul_smul ..).symm)⟩)⟩
  rw [Module.mem_support_iff_of_finite, IsConcreteLE.not_le_iff_exists] at hN
  obtain ⟨t, ht, htp⟩ := hN
  refine ⟨t, htp, fun n ↦ ?_⟩
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1
    (Module.mem_annihilator.1 ht (Submodule.Quotient.mk n)))
  exact ⟨b, hb.symm⟩

/-- If `t • n` is a multiple of `m` for all sections `n`, then the germ of `m` generates the stalks
at the points at which `t` is invertible. -/
private theorem span_germ_eq_top [F.IsQuasicoherent] {z : W} (hz : z ∈ U) {t : Γ(W, U)}
    (htz : IsUnit (W.presheaf.germ U z hz t)) {m : Γ(F, U)}
    (ht : ∀ n : Γ(F, U), ∃ b : Γ(W, U), t • n = b • m) :
    Submodule.span (W.presheaf.stalk z)
      {(F.presheaf.germ U z hz m : (modulesStalkFunctor W z).obj F)} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun (n : (modulesStalkFunctor W z).obj F) ↦
    Submodule.mem_span_singleton.2 ?_
  obtain ⟨n', e, he, hen⟩ := exists_germ_smul_eq_germ F hU hz n
  obtain ⟨b, hb⟩ := ht n'
  obtain ⟨r, hr⟩ := htz
  obtain ⟨q, hq⟩ := isUnit_germ hU hz he
  let gm : (modulesStalkFunctor W z).obj F := F.presheaf.germ U z hz m
  have h1 : (r : W.presheaf.stalk z) • (q : W.presheaf.stalk z) • n =
      W.presheaf.germ U z hz b • gm := by
    rw [hr, hq]
    exact (congrArg _ hen).trans ((germ_smul F hz t n').symm.trans
      ((congrArg _ hb).trans (germ_smul F hz b m)))
  have h2 : ((↑(r * q)⁻¹ : W.presheaf.stalk z) * W.presheaf.germ U z hz b) • gm = n := by
    rw [mul_smul, ← h1, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, mul_assoc,
      inv_mul_cancel, Units.val_one, one_smul]
  exact ⟨_, h2⟩

/-- An element which generates the stalk of a coherent module at a point `η` of an affine open `U`
comes, on a neighbourhood of `η` in `U`, from a generator of the stalk. -/
theorem exists_generator_of_isAffineOpen [IsLocallyNoetherian W] [F.IsCoherent] {η : W}
    (hη : η ∈ U) (s : (modulesStalkFunctor W η).obj F)
    (hs : Submodule.span (W.presheaf.stalk η) {s} = ⊤) :
    ∃ a : Γ(W, U), η ∈ W.basicOpen a ∧ ∀ z ∈ W.basicOpen a, ∀ h : η ⤳ z,
      ∃ g : (modulesStalkFunctor W z).obj F, Submodule.span (W.presheaf.stalk z) {g} = ⊤ ∧
        specializationMap F h g = s := by
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  obtain ⟨m, c, hc, hcm⟩ := exists_germ_smul_eq_germ F hU hη s
  obtain ⟨t, htp, ht⟩ := exists_forall_smul_eq_smul hU hη m (by
    rw [← hcm]
    exact (Submodule.span_singleton_smul_eq (isUnit_germ hU hη hc) s).trans hs)
  refine ⟨c * t, ?_, fun z hz h ↦ ?_⟩
  · rw [W.mem_basicOpen _ _ hη, map_mul]
    exact (isUnit_germ hU hη hc).mul (isUnit_germ hU hη htp)
  have hzU : z ∈ U := W.basicOpen_le _ hz
  rw [W.mem_basicOpen _ _ hzU, map_mul, IsUnit.mul_iff] at hz
  obtain ⟨⟨v, hv⟩, htz⟩ := hz
  let gm : (modulesStalkFunctor W z).obj F := F.presheaf.germ U z hzU m
  refine ⟨(↑v⁻¹ : W.presheaf.stalk z) • gm,
    (Submodule.span_singleton_smul_eq v⁻¹.isUnit gm).trans (span_germ_eq_top hU hzU htz ht), ?_⟩
  have h1 : specializationMap F h gm = W.presheaf.germ U η hη c • s :=
    (germ_stalkSpecializes_apply F hzU h m).trans hcm.symm
  rw [specializationMap_smul, h1, ← ringGerm_stalkSpecializes_apply hzU h, ← hv, smul_smul,
    ← map_mul, Units.inv_mul, map_one, one_smul]

end Generators

end AlgebraicGeometry.Scheme.Modules
