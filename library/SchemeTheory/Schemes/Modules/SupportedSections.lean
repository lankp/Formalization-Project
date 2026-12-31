/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction
public import SchemeTheory.PropertiesOfSchemes.StalkRingComparison

/-!
# Sections supported at a closed point

Let `x` be a closed point of a locally Noetherian scheme `X` and `M` a sheaf of `𝒪_X`-modules. An
element of the stalk of `M` at `x` that is killed by a power of the maximal ideal of `𝒪_{X,x}` is
the germ of a global section of `M` whose germs at all other points are zero.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.PointRing`: the local ring `𝒪_{X,x}` over which AxiomMath's
  stalk functor takes its values, as a commutative ring.
* `AlgebraicGeometry.Scheme.Modules.pointStalk`, `AlgebraicGeometry.Scheme.Modules.pointSkyscraper`,
  `AlgebraicGeometry.Scheme.Modules.pointAdjunction`: AxiomMath's stalk and skyscraper functors and
  their adjunction over this ring.
* `AlgebraicGeometry.Scheme.Modules.pointGerm`: the germ of a section.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_section_germ_eq_of_pow_smul_eq_zero`: the statement
  above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

variable (X : Scheme.{u}) (x : X)

/-- The local ring `𝒪_{X,x}`, as the stalk of the sheaf of rings `X.ringCatSheaf` with its structure
of a commutative ring. -/
def PointRing : Type u := DCAG.StalkRingComparison.stalkCommRingCat X x

instance : CommRing (PointRing X x) :=
  inferInstanceAs (CommRing (DCAG.StalkRingComparison.stalkCommRingCat X x))

instance : IsLocalRing (PointRing X x) :=
  inferInstanceAs (IsLocalRing (ToType (DCAG.StalkRingComparison.stalkRing X x)))

instance [IsLocallyNoetherian X] : IsNoetherianRing (PointRing X x) :=
  inferInstanceAs (IsNoetherianRing (ToType (DCAG.StalkRingComparison.stalkRing X x)))

/-- The stalk functor at `x`, with values in the category of modules over the commutative ring
`𝒪_{X,x}`. -/
def pointStalk : X.Modules ⥤ ModuleCat.{u} (PointRing X x) :=
  SheafOfModules.stalkFunctor X.ringCatSheaf x

/-- The skyscraper functor at `x`, from the category of modules over the commutative ring
`𝒪_{X,x}`. -/
def pointSkyscraper :
    ModuleCat.{u} (PointRing X x) ⥤ X.Modules :=
  SheafOfModules.skyscraperFunctor X.ringCatSheaf x

/-- The stalk functor is left adjoint to the skyscraper functor. -/
def pointAdjunction : pointStalk X x ⊣ pointSkyscraper X x :=
  SheafOfModules.stalkSkyscraperAdjunction X.ringCatSheaf x

variable {X} (M : X.Modules)

/-- The germ at `y` of a section of `M` over `U`. -/
def pointGerm (U : X.Opens) (y : X) (hy : y ∈ U) :
    M.val.presheaf.obj (op U) →+ (pointStalk X y).obj M :=
  (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X) M.val.presheaf U y hy).hom

/-- The germ of the restriction of a section is its germ. -/
theorem pointGerm_map {U V : X.Opens} (h : V ≤ U) (y : X) (hy : y ∈ V)
    (s : M.val.presheaf.obj (op U)) :
    M.pointGerm V y hy (M.val.presheaf.map (homOfLE h).op s) = M.pointGerm U y (h hy) s :=
  TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE h) y hy s

/-- Every element of the stalk of `M` at `x` is the germ of a section of `M` over an open
neighborhood of `x`. -/
theorem exists_pointGerm_eq (m : (pointStalk X x).obj M) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : M.val.presheaf.obj (op U)), M.pointGerm U x hx s = m :=
  TopCat.Presheaf.exists_germ_eq M.val.presheaf m

private theorem exists_map_eq_zero_of_pointGerm_eq_zero {U : X.Opens} (hx : x ∈ U)
    (s : M.val.presheaf.obj (op U)) (h : M.pointGerm U x hx s = 0) :
    ∃ (V : X.Opens) (_ : x ∈ V) (hVU : V ≤ U), M.val.presheaf.map (homOfLE hVU).op s = 0 := by
  obtain ⟨V, hxV, i, j, hij⟩ := TopCat.Presheaf.germ_eq (F := M.val.presheaf) x hx hx s 0
    (h.trans (map_zero _).symm)
  exact ⟨V, hxV, i.le, hij.trans (map_zero _)⟩

/-- The germ at `y` of a function on `U`. -/
def structureGerm (U : X.Opens) (y : X) (hy : y ∈ U) :
    Γ(X, U) →+* PointRing X y :=
  (TopCat.Presheaf.germ (C := RingCat.{u})
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf).obj U y hy).hom

/-- The germ at `y ∈ U` of a function `a` on `U` is a unit of the local ring at `y` if and only if
`y` lies in the open subset `D(a)` where `a` is invertible. -/
theorem isUnit_structureGerm_iff (U : X.Opens) (y : X) (hy : y ∈ U) (a : Γ(X, U)) :
    IsUnit (structureGerm U y hy a) ↔ y ∈ X.basicOpen a := by
  rw [X.mem_basicOpen a y hy, ← DCAG.StalkRingComparison.stalkRingEquiv_germ X y U hy a]
  exact (MulEquiv.isUnit_map (DCAG.StalkRingComparison.stalkRingEquiv X y)).symm

/-- The action of a function on `U` on a section of `M` over `U`. -/
def sectionSmul (U : X.Opens) (a : Γ(X, U)) (s : M.val.presheaf.obj (op U)) :
    M.val.presheaf.obj (op U) :=
  let s' : M.val.obj (op U) := s
  let a' : X.ringCatSheaf.obj.obj (op U) := a
  a' • s'

/-- Taking germs is compatible with the action of functions: `(a s)_y = a_y s_y` for a function `a`
on `U`, a section `s` of `M` over `U` and a point `y ∈ U`. -/
theorem pointGerm_sectionSmul (U : X.Opens) (y : X) (hy : y ∈ U) (a : Γ(X, U))
    (s : M.val.presheaf.obj (op U)) :
    M.pointGerm U y hy (M.sectionSmul U a s) = structureGerm U y hy a • M.pointGerm U y hy s :=
  SheafOfModules.germ_hom_smul X.ringCatSheaf y M.val U hy a s

variable {x}

/-- A section of `M` near a closed point `x`, whose germs at the other points are zero, is the
restriction of a global section whose germs at the other points are zero. -/
private theorem exists_section_germ_eq_of_forall_germ_eq_zero (hx : IsClosed ({x} : Set X))
    {V : X.Opens}
    (hxV : x ∈ V) (s : M.val.presheaf.obj (op V))
    (hs : ∀ (y : X) (hy : y ∈ V), y ≠ x → M.pointGerm V y hy s = 0) :
    ∃ t : M.val.presheaf.obj (op (⊤ : X.Opens)),
      M.pointGerm ⊤ x trivial t = M.pointGerm V x hxV s ∧
        ∀ y : X, y ≠ x → M.pointGerm ⊤ y trivial t = 0 := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.val.presheaf, M.isSheaf⟩
  let W : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hzero (U : X.Opens) (hU : U ≤ V) (hU' : U ≤ W) :
      M.val.presheaf.map (homOfLE hU).op s = 0 :=
    TopCat.Presheaf.section_ext F U _ _ fun y hy ↦ by
      rw [TopCat.Presheaf.germ_res_apply, map_zero]
      exact hs y (hU hy) (hU' hy)
  let U : ULift.{u} Bool → X.Opens := fun i ↦ i.down.rec W V
  let sf : ∀ i, F.1.obj (op (U i)) := fun i ↦ match i with
    | ⟨false⟩ => (0 : M.val.presheaf.obj (op W))
    | ⟨true⟩ => s
  have hsf : TopCat.Presheaf.IsCompatible F.1 U sf := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩
    · rfl
    · exact (map_zero _).trans (hzero _ inf_le_right inf_le_left).symm
    · exact (hzero _ inf_le_left inf_le_right).trans (map_zero _).symm
    · rfl
  have hcov : (⊤ : X.Opens) ≤ iSup U := fun y _ ↦ by
    by_cases hy : y = x
    · exact Opens.mem_iSup.2 ⟨⟨true⟩, hy ▸ hxV⟩
    · exact Opens.mem_iSup.2 ⟨⟨false⟩, hy⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U ⊤ (fun i ↦ homOfLE le_top) hcov sf hsf
  refine ⟨t, ?_, fun y hy ↦ ?_⟩
  · rw [← M.pointGerm_map le_top x hxV t]
    exact congr_arg _ (ht ⟨true⟩)
  · rw [← M.pointGerm_map (V := W) le_top y hy t]
    exact (congr_arg _ (ht ⟨false⟩)).trans (map_zero _)

/-- If the germ at `x` of a section `s` over `U` is killed by the germs of the elements of a
finitely generated ideal `J`, then `J` kills the restriction of `s` to a neighborhood of `x`. -/
private theorem exists_forall_pointGerm_sectionSmul_eq_zero {U : X.Opens} (hxU : x ∈ U)
    (s : M.val.presheaf.obj (op U)) (J : Ideal Γ(X, U)) (hJ : J.FG)
    (h : ∀ a ∈ J, structureGerm U x hxU a • M.pointGerm U x hxU s = 0) :
    ∃ (V : X.Opens) (_ : x ∈ V) (hVU : V ≤ U), ∀ a ∈ J, ∀ (y : X) (hy : y ∈ V),
      structureGerm U y (hVU hy) a • M.pointGerm U y (hVU hy) s = 0 := by
  induction J, hJ using Submodule.fg_induction with
  | singleton b =>
    have hb := h b (Submodule.mem_span_singleton_self b)
    rw [← pointGerm_sectionSmul] at hb
    obtain ⟨V, hxV, hVU, hV⟩ := M.exists_map_eq_zero_of_pointGerm_eq_zero x hxU _ hb
    refine ⟨V, hxV, hVU, fun a ha y hy ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [smul_eq_mul, map_mul, mul_smul, ← pointGerm_sectionSmul, ← pointGerm_map _ hVU y hy, hV,
      map_zero, smul_zero]
  | sup J₁ J₂ _ _ h₁ h₂ =>
    obtain ⟨V₁, hx₁, hV₁, h₁⟩ := h₁ fun a ha ↦ h a (Submodule.mem_sup_left ha)
    obtain ⟨V₂, hx₂, hV₂, h₂⟩ := h₂ fun a ha ↦ h a (Submodule.mem_sup_right ha)
    refine ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, inf_le_left.trans hV₁, fun a ha y hy ↦ ?_⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    rw [map_add, add_smul, h₁ b hb y hy.1, h₂ c hc y hy.2, add_zero]

/-- **An element of the stalk at a closed point that is killed by a power of the maximal ideal is
the germ of a global section whose germs at the other points are zero.** -/
theorem exists_section_germ_eq_of_pow_smul_eq_zero [IsLocallyNoetherian X]
    (hx : IsClosed ({x} : Set X)) (n : ℕ) (m : (pointStalk X x).obj M)
    (hm : ∀ r ∈ IsLocalRing.maximalIdeal (PointRing X x) ^ n, r • m = 0) :
    ∃ t : M.val.presheaf.obj (op (⊤ : X.Opens)), M.pointGerm ⊤ x trivial t = m ∧
      ∀ y : X, y ≠ x → M.pointGerm ⊤ y trivial t = 0 := by
  obtain ⟨U', hxU', s', rfl⟩ := M.exists_pointGerm_eq x m
  obtain ⟨U, hU, hxU, hUU'⟩ := exists_isAffineOpen_mem_and_subset hxU'
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let s := M.val.presheaf.map (homOfLE hUU').op s'
  have hs : M.pointGerm U x hxU s = M.pointGerm U' x hxU' s' := M.pointGerm_map hUU' x hxU s'
  rw [← hs] at hm ⊢
  let J : Ideal Γ(X, U) := (IsLocalRing.maximalIdeal (PointRing X x)).comap (structureGerm U x hxU)
  obtain ⟨V, hxV, hVU, hV⟩ := M.exists_forall_pointGerm_sectionSmul_eq_zero hxU s (J ^ n)
    (IsNoetherian.noetherian _) fun a ha ↦ hm _ (Ideal.le_comap_pow _ n ha)
  have h := M.exists_section_germ_eq_of_forall_germ_eq_zero hx hxV
    (M.val.presheaf.map (homOfLE hVU).op s) fun y hy hyx ↦ by
      obtain ⟨a, ha, hya⟩ := hU.exists_basicOpen_le (V := ⟨{x}ᶜ, hx.isOpen_compl⟩) ⟨y, hyx⟩ (hVU hy)
      have haJ : a ∈ J := by
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          isUnit_structureGerm_iff]
        exact fun hxa ↦ ha hxa rfl
      have h0 := hV _ (Ideal.pow_mem_pow haJ n) y hy
      rw [map_pow, (((isUnit_structureGerm_iff U y (hVU hy) a).2 hya).pow n).smul_eq_zero] at h0
      exact (M.pointGerm_map hVU y hy s).trans h0
  rwa [M.pointGerm_map hVU x hxV s] at h

end Scheme.Modules

end AlgebraicGeometry
