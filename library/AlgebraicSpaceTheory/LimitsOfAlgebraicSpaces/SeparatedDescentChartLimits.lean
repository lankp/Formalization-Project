/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SeparatedDescentChartLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitContainment
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent

/-!
# Descending separatedness along a limit with contained chart limits

The descent of separatedness of Stacks 084T and Stacks 086X, in the generality where the affine
charts of the inverse system have limits in the site
(`AlgebraicGeometry.Space.HasContainedChartLimits`) rather than the index set being smaller than
the cofinality of the cutoff. The index-size forms are
`AlgebraicGeometry.Space.DescentSituation.exists_isAbsolutelySeparated_system_obj` and
`AlgebraicGeometry.Space.DescentSituation.exists_isSeparated_system_app`.

## Main results

* `AlgebraicGeometry.Space.HasContainedChartLimits.of_relocalize`: the condition for the system
  read over `Spec ℤ` gives the condition over `S`.

## References

* [Stacks Project, Tag 084T](https://stacks.math.columbia.edu/tag/084T)
* [Stacks Project, Tag 086X](https://stacks.math.columbia.edu/tag/086X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks of presheaves on the big fppf site times out otherwise
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
private instance hasPullbacks_presheaf_separatedDescentChartLimits :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

private instance (priority := high) hasPullback_presheaf_separatedDescentChartLimits
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Reading the system over `Spec ℤ` -/

section Relocalize

variable {B S hS} (hZ : B.Contains (⊤_ Scheme.{u})) {I : Type u} [Category.{u} I]

/-- **Contained chart limits over `Spec ℤ` give contained chart limits over `S`.** Relocalizing
along `S ⟶ Spec ℤ` keeps the underlying schemes and preserves fibre products, and it carries
representable presheaves to representable presheaves, so a cartesian chart system over `S`
relocalizes to one over `Spec ℤ` with the same diagram of schemes. -/
theorem HasContainedChartLimits.of_relocalize {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hD : HasContainedChartLimits B (⊤_ Scheme.{u}) hZ
      (D ⋙ OverShriek.relocalizePresheafFunctor (integersMap B S hS hZ))) :
    HasContainedChartLimits B S hS D := by
  intro i₀ U₀ f₀ V π b hV hpb
  set g := integersMap B S hS hZ
  set Λ := OverShriek.relocalizePresheafFunctor g
  set e := OverShriek.relocalizeYonedaIso g
  let π' : (V ⋙ Over.map g) ⋙ yoneda ⟶ Over.forget i₀ ⋙ D ⋙ Λ :=
    { app := fun j => e.inv.app (V.obj j) ≫ Λ.map (π.app j)
      naturality := fun j j' t => by
        have h1 := e.inv.naturality (V.map t)
        have h2 := π.naturality t
        dsimp only [Functor.comp_obj, Functor.comp_map] at h1 h2 ⊢
        rw [← Category.assoc, h1, Category.assoc, ← Λ.map_comp, h2, Λ.map_comp,
          Category.assoc] }
  let b' : (V ⋙ Over.map g) ⋙ yoneda ⟶
      (Functor.const (Over i₀)).obj (yoneda.obj ((Over.map g).obj U₀)) :=
    { app := fun j => e.inv.app (V.obj j) ≫ Λ.map (b.app j) ≫ e.hom.app U₀
      naturality := fun j j' t => by
        have h1 := e.inv.naturality (V.map t)
        have h2 := b.naturality t
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
          Functor.const_obj_map] at h1 h2 ⊢
        rw [Category.comp_id] at h2
        rw [Category.comp_id, ← Category.assoc, h1, Category.assoc, ← Λ.map_comp_assoc, h2] }
  have hpb' : ∀ j : Over i₀, IsPullback (π'.app j) (b'.app j) ((D ⋙ Λ).map j.hom)
      (e.inv.app U₀ ≫ Λ.map f₀) := fun j =>
    ((hpb j).map Λ).of_iso (e.app (V.obj j)) (Iso.refl _) (e.app U₀) (Iso.refl _)
      (by simp [π']) (by simp [b']) (by simp) (by simp)
  obtain ⟨c, hc, hcont⟩ := hD i₀ ((Over.map g).obj U₀) (e.inv.app U₀ ≫ Λ.map f₀)
    (V ⋙ Over.map g) π' b' hV hpb'
  exact ⟨c, hc, hcont⟩

end Relocalize

end AlgebraicGeometry.Space

end
