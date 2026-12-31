/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafComplexLocality/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Exactness of a complex of sheaves of modules is a local condition

Let `R` be a sheaf of rings on a site. A short complex of sheaves of `R`-modules is exact if every
section of the middle term that the second map kills is locally in the image of the first map.

## Main results

* `exact_of_locallyExact`: a short complex of sheaves of modules is exact if every section of the
  middle term killed by the second map becomes, along the arrows of some covering sieve, a section
  in the image of the first map.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace

universe w v u u'

namespace DCAG.SheafOfModules.ComplexLocality

section Site

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The value of a composite of morphisms of sheaves of modules at a section. -/
lemma comp_val_app_apply {M N P : SheafOfModules.{w} R} (φ : M ⟶ N) (ψ : N ⟶ P) (V : Cᵒᵖ)
    (x : ToType (M.val.obj V)) :
    ψ.val.app V (φ.val.app V x) = (φ ≫ ψ).val.app V x := rfl

/-- The sections of a kernel inject into the sections of the source. -/
lemma injective_kernel_ι_app {M N : SheafOfModules.{w} R} (φ : M ⟶ N) (V : Cᵒᵖ) :
    Function.Injective ((kernel.ι φ).val.app V) := by
  have : Mono (kernel.ι φ).val := (SheafOfModules.forget R).map_mono (kernel.ι φ)
  exact PresheafOfModules.injective_of_mono (kernel.ι φ).val V

/-- A morphism of sheaves of modules kills the sections of its kernel. -/
lemma app_kernel_ι_app {M N : SheafOfModules.{w} R} (φ : M ⟶ N) (V : Cᵒᵖ)
    (y : ToType ((kernel φ).val.obj V)) :
    φ.val.app V ((kernel.ι φ).val.app V y) = 0 := by
  have h0 : (0 : kernel φ ⟶ N).val.app V = 0 := rfl
  rw [comp_val_app_apply, kernel.condition, h0]
  simp

/-- A morphism of sheaves of modules which is locally surjective on the underlying presheaves of
abelian groups is an epimorphism. -/
theorem epi_of_isLocallySurjective {M N : SheafOfModules.{w} R}
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] (φ : M ⟶ N)
    (hφ : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map φ.val)) :
    Epi φ := by
  have h1 : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map φ) := hφ
  have h2 : Epi ((SheafOfModules.toSheaf R).map φ) := Sheaf.epi_of_isLocallySurjective _
  exact (SheafOfModules.toSheaf R).epi_of_epi_map h2

variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A short complex of sheaves of modules is exact if every section of the middle term killed by the
second map becomes, along the arrows of some covering sieve, a section in the image of the first
map. -/
theorem exact_of_locallyExact (S : ShortComplex (SheafOfModules.{w} R))
    (h : ∀ ⦃V : C⦄ (z : ToType (S.X₂.val.obj (op V))), S.g.val.app (op V) z = 0 →
      ∃ T : Sieve V, T ∈ J V ∧ ∀ ⦃W : C⦄ (p : W ⟶ V), T p →
        ∃ x : ToType (S.X₁.val.obj (op W)),
          S.f.val.app (op W) x = S.X₂.val.map p.op z) :
    S.Exact := by
  rw [S.exact_iff_epi_kernel_lift]
  refine epi_of_isLocallySurjective (kernel.lift S.g S.f S.zero) ⟨fun {V} y ↦ ?_⟩
  have key : ∀ (w : ToType ((kernel S.g).val.obj (op V))),
      Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map
        (kernel.lift S.g S.f S.zero).val) w ∈ J V := by
    intro w
    obtain ⟨T, hT, hlift⟩ :=
      h ((kernel.ι S.g).val.app (op V) w) (app_kernel_ι_app S.g (op V) w)
    refine J.superset_covering (fun W p hp ↦ ?_) hT
    obtain ⟨x, hx⟩ := hlift p hp
    have hgoal : (kernel.lift S.g S.f S.zero).val.app (op W) x
        = (kernel S.g).val.map p.op w := by
      refine injective_kernel_ι_app S.g (op W) ?_
      rw [comp_val_app_apply, kernel.lift_ι, hx,
        PresheafOfModules.naturality_apply (kernel.ι S.g).val p.op w]
    exact ⟨x, hgoal⟩
  exact key y

end Site

end DCAG.SheafOfModules.ComplexLocality
