/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/TorsionFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import SchemeTheory.Divisors.Reflexive.Basic

/-!
# Torsion-free modules on an integral scheme

## Main results

* `AlgebraicGeometry.isTorsionFree_iff_forall_stalk`: a quasi-coherent module is torsion free if
  and only if its stalks are.
* `AlgebraicGeometry.isTorsionFree_iff_forall_isAffineOpen`: it is so if and only if its sections
  over affine opens are.
* `AlgebraicGeometry.isTorsionFree_middle_of_shortExact`: an extension of torsion-free modules is
  torsion free.

## References

* [Stacks Project, Tag 0AXW](https://stacks.math.columbia.edu/tag/0AXW)
* [Stacks Project, Tag 0AXS](https://stacks.math.columbia.edu/tag/0AXS)
* [Stacks Project, Tag 0AXX](https://stacks.math.columbia.edu/tag/0AXX)
* [Stacks Project, Tag 0AXU](https://stacks.math.columbia.edu/tag/0AXU)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry

/-- If an element of the local ring kills an element of the stalk of `F`, then near the point they
are germs of sections `a`, `b` with `a • b = 0`. -/
private theorem exists_smul_eq_zero_of_stalk {X : Scheme.{u}} (F : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (m : ↑(F.presheaf.stalk x))
    (hkill :
      letI : Module (X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      r • m = 0) :
    ∃ (W : X.Opens) (hxW : x ∈ W) (a : Γ(X, W)) (b : Γ(F, W)),
      (X.presheaf.germ W x hxW).hom a = r ∧ F.presheaf.germ W x hxW b = m ∧ a • b = 0 := by
  obtain ⟨W₁, hxW₁, a, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨W₂, hxW₂, b, rfl⟩ := F.presheaf.exists_germ_eq m
  let W : X.Opens := W₁ ⊓ W₂
  have hxW : x ∈ W := ⟨hxW₁, hxW₂⟩
  let a₀ : Γ(X, W) := X.presheaf.map (homOfLE inf_le_left).op a
  let b₀ : Γ(F, W) := F.presheaf.map (homOfLE inf_le_right).op b
  have ha₀ := X.presheaf.germ_res_apply (homOfLE (inf_le_left : W ≤ W₁)) x hxW a
  have hb₀ := F.presheaf.germ_res_apply (homOfLE (inf_le_right : W ≤ W₂)) x hxW b
  have hkill₀ : F.presheaf.germ W x hxW (a₀ • b₀) = F.presheaf.germ W x hxW 0 :=
    (PresheafOfModules.germ_smul F.val x W hxW a₀ b₀).trans
      ((congrArg₂ (· • ·) ha₀ hb₀).trans (hkill.trans (map_zero _).symm))
  obtain ⟨W', hxW', i, _, heq⟩ := F.presheaf.germ_eq x hxW hxW (a₀ • b₀) 0 hkill₀
  refine ⟨W', hxW', X.presheaf.map i.op a₀, F.presheaf.map i.op b₀,
    (X.presheaf.germ_res_apply i x hxW' a₀).trans ha₀,
    (F.presheaf.germ_res_apply i x hxW' b₀).trans hb₀, ?_⟩
  rw [← F.map_smul]
  simpa using heq

/-- If a nonzero element of the local ring kills an element of the stalk of `F`, then on an affine
open neighbourhood the latter is the germ of a section killed by a nonzero function. -/
private theorem exists_affine_smul_eq_zero_of_stalk
    {X : Scheme.{u}} [IsIntegral X] (F : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (m : ↑(F.presheaf.stalk x)) (hr : r ≠ 0)
    (hkill :
      letI : Module (X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      r • m = 0) :
    ∃ (V : X.Opens) (hxV : x ∈ V), IsAffineOpen V ∧ ∃ (a : Γ(X, V)) (b : Γ(F, V)),
      a ≠ 0 ∧ a • b = 0 ∧ F.presheaf.germ V x hxV b = m := by
  obtain ⟨W, hxW, a, b, ha, hb, hab⟩ := exists_smul_eq_zero_of_stalk F x r m hkill
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
  have hVW' : V ≤ W := hVW
  have haV := (X.presheaf.germ_res_apply (homOfLE hVW') x hxV a).trans ha
  refine ⟨V, hxV, hV, X.presheaf.map (homOfLE hVW').op a, F.presheaf.map (homOfLE hVW').op b,
    fun hz ↦ hr (by rw [← haV, hz, map_zero]), ?_,
    (F.presheaf.germ_res_apply (homOfLE hVW') x hxV b).trans hb⟩
  rw [← F.map_smul, hab, map_zero]

/-- On an integral scheme, a section killed by a nonzero function is a torsion section. -/
private theorem isTorsionSection_of_smul_eq_zero {X : Scheme.{u}} [IsIntegral X] (F : X.Modules)
    {V : X.Opens} {a : Γ(X, V)} {b : Γ(F, V)} (ha : a ≠ 0) (hab : a • b = 0) :
    IsTorsionSection F b := fun y hy ↦
  ⟨(X.presheaf.germ V y hy).hom a,
    fun hay ↦ ha (germ_injective_of_isIntegral X y hy (by simpa using hay)),
    (PresheafOfModules.germ_smul F.val y V hy a b).symm.trans
      ((congrArg _ hab).trans (map_zero _))⟩

/-- A quasi-coherent module on an integral scheme is torsion free precisely when its
stalk at every point is torsion free over the local ring at that point. -/
@[stacks 0AXW]
theorem isTorsionFree_iff_forall_stalk
    {X : Scheme.{u}} [IsIntegral X] (F : X.Modules) [F.IsQuasicoherent] :
    IsTorsionFree F ↔
      ∀ x : X,
        letI : Module (X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := X.presheaf) F.val x
        Module.IsTorsionFree (X.presheaf.stalk x) ↑(F.presheaf.stalk x) := by
  constructor
  · intro hF x
    let : Module (X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r m hkill ↦
      or_iff_not_imp_left.mpr fun hr ↦ ?_
    obtain ⟨V, hxV, -, aV, bV, haV_ne, hkillV, hbV⟩ :=
      exists_affine_smul_eq_zero_of_stalk F x r m hr hkill
    rw [← hbV, hF _ _ (isTorsionSection_of_smul_eq_zero F haV_ne hkillV), map_zero]
  · refine fun hstalk ↦ (isTorsionFree_iff F).2 fun U s hs ↦
      TopCat.Presheaf.IsSheaf.section_ext (U := Opposite.op U) F.isSheaf fun x hx ↦ ?_
    let : Module (X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    obtain ⟨r, hr, hkill⟩ := hs x hx
    obtain ⟨V, hxV, iVU, iVU', heq⟩ := F.presheaf.germ_eq x hx hx s 0 (by
      simpa using ((Module.isTorsionFree_iff_smul_eq_zero.mp (hstalk x)) r
        (F.presheaf.germ U x hx s) hkill).resolve_left hr)
    refine ⟨V, iVU.le, hxV, ?_⟩
    convert heq using 1 <;> congr 1

private theorem germ_eq_zero_of_affine_sections_torsionFree
    {X : Scheme.{u}} [IsIntegral X] (F : X.Modules) [F.IsQuasicoherent]
    (hF : ∀ V : X.Opens, IsAffineOpen V →
      Module.IsTorsionFree Γ(X, V) Γ(F, V))
    {U : X.Opens} (s : Γ(F, U)) (x : X) (hx : x ∈ U)
    (hs : IsTorsionSection F s) :
    F.presheaf.germ U x hx s = 0 := by
  let : Module (X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  obtain ⟨r, hr, hkill⟩ := hs x hx
  obtain ⟨V, hxV, hV, aV, bV, haV_ne, hmul, hbV⟩ :=
    exists_affine_smul_eq_zero_of_stalk F x r _ hr hkill
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : IsDomain Γ(X, V) := IsIntegral.component_integral V
  have hbVzero : bV = 0 := by
    apply (hF V hV).isSMulRegular ((isRegular_iff_ne_zero).2 haV_ne)
    simpa using hmul
  rw [← hbV, hbVzero, map_zero]

/-- A quasi-coherent module on an integral scheme is torsion free if and only if its
sections on every affine open are torsion free over the ring of functions there. -/
@[stacks 0AXS]
theorem isTorsionFree_iff_forall_isAffineOpen
    {X : Scheme.{u}} [IsIntegral X] (F : X.Modules) [F.IsQuasicoherent] :
    IsTorsionFree F ↔
      ∀ U : X.Opens, IsAffineOpen U → Module.IsTorsionFree Γ(X, U) Γ(F, U) := by
  constructor
  · intro hF U hU
    by_cases hne : Nonempty U
    · have : IsDomain Γ(X, U) := IsIntegral.component_integral U
      refine ⟨fun r hr s t hst ↦ sub_eq_zero.mp (hF _ _ fun x hx ↦ ?_)⟩
      let : Module (X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      exact ⟨(X.presheaf.germ U x hx).hom r,
        fun hrx ↦ (isRegular_iff_ne_zero).mp hr
          (germ_injective_of_isIntegral X x hx (by simpa using hrx)),
        calc
          _ = (F.presheaf.germ U x hx) (r • (s - t)) :=
            (PresheafOfModules.germ_smul F.val x U hx r (s - t)).symm
          _ = 0 := by rw [smul_sub, sub_eq_zero.mpr hst, map_zero]⟩
    · exact ⟨fun r hr s t hst ↦ TopCat.Presheaf.IsSheaf.section_ext (U := Opposite.op U)
        F.isSheaf fun x hx ↦ (hne ⟨⟨x, hx⟩⟩).elim⟩
  · refine fun hF U s hs ↦
      TopCat.Presheaf.IsSheaf.section_ext (U := Opposite.op U) F.isSheaf fun x hx ↦ ?_
    obtain ⟨V, hxV, iVU, iVU', heq⟩ := F.presheaf.germ_eq x hx hx s 0 (by
      simpa using germ_eq_zero_of_affine_sections_torsionFree F hF s x hx hs)
    refine ⟨V, iVU.le, hxV, ?_⟩
    convert heq using 1 <;> congr 1

/-- A short exact extension of torsion-free quasi-coherent modules on an integral
scheme is torsion free. -/
@[stacks 0AXX]
lemma isTorsionFree_middle_of_shortExact {X : Scheme.{u}} [IsIntegral X]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h₁ : IsTorsionFree S.X₁)
    (h₃ : IsTorsionFree S.X₃) :
    IsTorsionFree S.X₂ := by
  refine (isTorsionFree_iff_forall_stalk _).mpr fun x ↦ ?_
  let := DCAG.SheafOfModules.FlatShortExact.stalkModule S.X₁ x
  let := DCAG.SheafOfModules.FlatShortExact.stalkModule S.X₂ x
  let := DCAG.SheafOfModules.FlatShortExact.stalkModule S.X₃ x
  have : Module.IsTorsionFree _ (DCAG.SheafOfModules.FlatShortExact.abStalk S.X₁ x) :=
    (isTorsionFree_iff_forall_stalk S.X₁).mp h₁ x
  have : Module.IsTorsionFree _ (DCAG.SheafOfModules.FlatShortExact.abStalk S.X₃ x) :=
    (isTorsionFree_iff_forall_stalk S.X₃).mp h₃ x
  obtain ⟨f, g, hf, hfg, _⟩ := DCAG.SheafOfModules.FlatShortExact.stalkShortExact S hS x
  change Module.IsTorsionFree (X.presheaf.stalk x) (DCAG.SheafOfModules.FlatShortExact.abStalk
    S.X₂ x)
  exact Module.isTorsionFree_of_injective_of_exact f g hf hfg

end AlgebraicGeometry
