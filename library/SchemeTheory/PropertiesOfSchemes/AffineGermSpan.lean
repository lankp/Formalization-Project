/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AffineGermSpan.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Basic

/-!
# Germs of sections over an affine open span the stalks

## Main results

* `DCAG.AffineGermSpan.span_range_germ_sections_eq_top`: for a quasi-coherent module `F`, an affine
  open `V` and `x ∈ V`, the germs of the sections of `F` over `V` span the stalk `F_x`.
* `DCAG.AffineGermSpan.exists_finite_sections_span_germ`: if `F` is of finite type, then finitely
  many sections over `V` do so for all `x ∈ V`.

## References

* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01AN](https://stacks.math.columbia.edu/tag/01AN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open scoped DCAG.ModuleStalk DCAG.FinGenFromCover

universe u

namespace DCAG.AffineGermSpan

variable {X : Scheme.{u}}

/-- For a quasi-coherent module `F`, an affine open `V` and `x ∈ V`, the germs at `x` of the
sections of `F` over `V` span the stalk `F_x`. -/
theorem span_range_germ_sections_eq_top (F : X.Modules) [F.IsQuasicoherent] {V : X.Opens}
    (hV : IsAffineOpen V) {x : X} (hx : x ∈ V) :
    Submodule.span (R := (TopCat.Presheaf.stalk X.ringCatSheaf.obj x : RingCat))
      (Set.range fun m : Γ(F, V) ↦ (F.presheaf.germ V x hx).hom m) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨W, hxW, u, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := Ab.{u}) F.presheaf y
  obtain ⟨a, haW, hxa⟩ := hV.exists_basicOpen_le (⟨x, hxW⟩ : W) hx
  have hDV : X.basicOpen a ≤ V := X.basicOpen_le a
  let _ := moduleOfLE F hDV
  have _ := isLocalizedModule_restrictₗ F hV a rfl hDV
  obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers a) (restrictₗ F hDV)
    (F.presheaf.map (homOfLE haW).op u)
  replace hm : X.presheaf.map (homOfLE hDV).op (a ^ k) • F.presheaf.map (homOfLE haW).op u =
      F.presheaf.map (homOfLE hDV).op m := hm
  have h := congrArg (F.presheaf.germ (X.basicOpen a) x hxa) hm
  rw [DCAG.ModuleStalk.germ_smul,
    TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hDV) x hxa,
    TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE haW) x hxa,
    TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hDV) x hxa, map_pow] at h
  obtain ⟨v, hv⟩ := ((X.mem_basicOpen a x hx).mp hxa).pow k
  obtain ⟨r, hr⟩ := DCAG.FinGenFromCover.exists_ringStalk_smul_eq F x (↑v⁻¹)
    (F.presheaf.germ V x hx m)
  have hu : F.presheaf.germ W x hxW u =
      (↑v⁻¹ : X.presheaf.stalk x) • F.presheaf.germ V x hx m := by
    rw [← h, ← hv, smul_smul, Units.inv_mul, one_smul]
  exact (hu.trans hr) ▸ Submodule.smul_mem _ r (Submodule.subset_span ⟨m, rfl⟩)

/-- For a quasi-coherent module `F` of finite type and an affine open `V`, there are finitely many
sections of `F` over `V` whose germs span the stalk at every point of `V`. -/
theorem exists_finite_sections_span_germ (F : X.Modules) [F.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u, u, u} F] {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ (I : Type u) (_ : Finite I) (t : I → Γ(F, V)), ∀ (x : X) (hx : x ∈ V),
      Submodule.span (R := (TopCat.Presheaf.stalk X.ringCatSheaf.obj x : RingCat))
        (Set.range fun i ↦ (F.presheaf.germ V x hx).hom (t i)) = ⊤ := by
  have hfin := DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F hV
  obtain ⟨n, s, hs⟩ := @Module.Finite.exists_fin _ _ _ _ _ hfin
  refine ⟨ULift.{u} (Fin n), inferInstance, fun i ↦ s i.down, fun x hx ↦ ?_⟩
  have key : ∀ m : Γ(F, V), (F.presheaf.germ V x hx).hom m ∈
      Submodule.span (R := (TopCat.Presheaf.stalk X.ringCatSheaf.obj x : RingCat))
        (Set.range fun i : ULift.{u} (Fin n) ↦ (F.presheaf.germ V x hx).hom (s i.down)) := by
    intro m
    have hm : m ∈ Submodule.span Γ(X, V) (Set.range s) := by rw [hs]; trivial
    induction hm using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact Submodule.subset_span ⟨⟨j⟩, rfl⟩
    | zero => simp
    | add y z _ _ ihy ihz =>
        rw [map_add]
        exact Submodule.add_mem _ ihy ihz
    | smul r y _ ih =>
        rw [DCAG.FinGenFromCover.ringStalk_germ_smul]
        exact Submodule.smul_mem _ _ ih
  rw [eq_top_iff, ← span_range_germ_sections_eq_top F hV hx, Submodule.span_le]
  rintro - ⟨m, rfl⟩
  exact key m

end DCAG.AffineGermSpan
