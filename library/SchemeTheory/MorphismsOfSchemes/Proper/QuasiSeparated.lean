/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/QuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Proper.UniversallyClosedPullback

/-!
# Images of quasi-separated schemes

## Main results

* `AlgebraicGeometry.quasiSeparated_of_surjective_universallyClosed`: let `X ⟶ Y` be a surjective
  universally closed morphism over `S`. If `X` is quasi-separated over `S`, then so is `Y`.
* `AlgebraicGeometry.quasiSeparatedSpace_of_surjective_universallyClosed`: the same for
  quasi-separated schemes.

## References

* [Stacks Project, Tag 09MQ](https://stacks.math.columbia.edu/tag/09MQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `X ⟶ Y` be a surjective universally closed morphism over `S`. If `X` is quasi-separated over
`S`, then so is `Y` ([Stacks, Tag 09MQ]). -/
@[stacks 09MQ "quasi_separated_over_s"]
theorem quasiSeparated_of_surjective_universallyClosed {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) [Surjective f.left] [UniversallyClosed f.left] [QuasiSeparated X.hom] :
    QuasiSeparated Y.hom := by
  let c := pullback.map X.hom X.hom Y.hom Y.hom f.left f.left (𝟙 S)
      ((Category.comp_id X.hom).trans f.w.symm)
      ((Category.comp_id X.hom).trans f.w.symm)
  have : UniversallyClosed c := universallyClosed_map_self_pullback X.hom Y.hom f.left f.w.symm
  refine ⟨⟨fun V hVopen hVcompact ↦ ?_⟩⟩
  have hdiag : IsCompact ((pullback.diagonal X.hom).base ⁻¹' (c.base ⁻¹' V)) :=
    QuasiCompact.isCompact_preimage (f := pullback.diagonal X.hom)
      (c.base ⁻¹' V) (c.continuous.isOpen_preimage V hVopen)
      (QuasiCompact.isCompact_preimage (f := c) V hVopen hVcompact)
  have hnat : pullback.diagonal X.hom ≫ c = f.left ≫ pullback.diagonal Y.hom := by
    apply pullback.hom_ext <;>
      simp only [c, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd] <;>
      simp [← Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
  have himage :
      f.left.base '' ((pullback.diagonal X.hom).base ⁻¹' (c.base ⁻¹' V)) =
        (pullback.diagonal Y.hom).base ⁻¹' V := by
    rw [← Set.image_preimage_eq ((pullback.diagonal Y.hom).base ⁻¹' V)
      f.left.surjective]
    congr 1
    ext x
    simp only [Set.mem_preimage]
    rw [show c (pullback.diagonal X.hom x) = pullback.diagonal Y.hom (f.left x) by
      simpa only [Scheme.Hom.comp_apply] using
        (congrArg (fun g : X.left ⟶ pullback Y.hom Y.hom ↦ g x) hnat)]
  rw [← himage]
  exact hdiag.image f.left.continuous

/-- Let `X ⟶ Y` be a surjective universally closed morphism. If `X` is quasi-separated, then so is
`Y` ([Stacks, Tag 09MQ]). -/
@[stacks 09MQ "quasi_separated_scheme"]
lemma quasiSeparatedSpace_of_surjective_universallyClosed
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f] [UniversallyClosed f]
    [QuasiSeparatedSpace X] : QuasiSeparatedSpace Y := by
  let g : (Over.mk (terminal.from X) : Over (⊤_ Scheme)) ⟶
      Over.mk (terminal.from Y) := Over.homMk f (by subsingleton)
  have : Surjective g.left := inferInstanceAs (Surjective f)
  have : UniversallyClosed g.left := inferInstanceAs (UniversallyClosed f)
  have : QuasiSeparated (Over.mk (terminal.from X) : Over (⊤_ Scheme)).hom :=
    (quasiSeparatedSpace_iff_quasiSeparated X).mp inferInstance
  exact (quasiSeparatedSpace_iff_quasiSeparated Y).mpr
    (quasiSeparated_of_surjective_universallyClosed g)

end AlgebraicGeometry
