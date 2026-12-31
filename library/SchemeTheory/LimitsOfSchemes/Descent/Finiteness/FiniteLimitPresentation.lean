/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Finiteness/FiniteLimitPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import SchemeTheory.LimitsOfSchemes.FiniteTypeClosedInFinitePresentation.Glueing

/-!
# A morphism locally of finite type as an inverse limit of morphisms of finite presentation

Let `S` be a quasi-separated scheme and let `f : X ⟶ S` be locally of finite type with `X`
quasi-compact and quasi-separated. Then `X` is the directed inverse limit of a system of schemes of
finite presentation over `S` whose transition morphisms, and whose limit projections, are closed
immersions.

## Main results

* `AlgebraicGeometry.exists_isLimit_finitePresentation_closedImmersion`: the inverse system of
  schemes of finite presentation over `S` with closed-immersion transition maps and closed-immersion
  limit projections.

## References

* [Stacks Project, Tag 09ZQ](https://stacks.math.columbia.edu/tag/09ZQ)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-- If `a ≫ b = c` with `b` and `c` closed immersions, then `a` is a closed immersion. -/
private theorem isClosedImmersion_of_comp_eq {X Y Z : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ Z} (hb : IsClosedImmersion b) (hc : IsClosedImmersion c) (h : a ≫ b = c) :
    IsClosedImmersion a := by
  subst h
  exact IsClosedImmersion.of_comp a b

/-- A quasi-compact and quasi-separated scheme locally of finite type over a quasi-separated base is
a directed inverse limit of schemes of finite presentation over that base, with closed immersions as
the transition maps and as the projections. -/
@[stacks 09ZQ]
theorem exists_isLimit_finitePresentation_closedImmersion {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [CompactSpace X] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S] :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (D : Functor Iᵒᵖ Scheme.{u}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
      (p : (Functor.const Iᵒᵖ).obj X ⟶ D) (_ : IsLimit (Cone.mk X p)),
      p ≫ t = (Functor.const Iᵒᵖ).map f ∧
        (∀ i, FinitePresentation (t.app i) ∧
          CompactSpace (D.obj i) ∧ QuasiSeparatedSpace (D.obj i)) ∧
        (∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsClosedImmersion (D.map g)) ∧
        ∀ i, IsClosedImmersion (p.app i) := by
  obtain ⟨Y, q, c, hq, hc, hcomp, _, _⟩ := exists_qcqs_finitePresentation_isClosedImmersion f
  obtain ⟨_, _, _⟩ := hq
  obtain ⟨I, hpre, hnon, hdir, D, tY, p, hlim, hcompat, hstage⟩ :=
    exists_isLimit_closedImmersion_finitePresentation c
  have hproj (j : Iᵒᵖ) : p.app j ≫ tY.app j = c := by
    simpa using congrArg (fun η ↦ η.app j) hcompat
  refine ⟨I, inferInstance, inferInstance, inferInstance, D,
    tY ≫ (Functor.const Iᵒᵖ).map q, p, hlim, ?_, fun j ↦ ?_,
    fun {j k} g ↦ isClosedImmersion_of_comp_eq (hstage k).1 (hstage j).1 (by simp),
    fun j ↦ isClosedImmersion_of_comp_eq (hstage j).1 hc (hproj j)⟩
  · ext j
    change p.app j ≫ tY.app j ≫ q = f
    rw [← Category.assoc, hproj j, hcomp]
  · obtain ⟨_, _, _⟩ := (hstage j).2
    refine ⟨?_, QuasiCompact.compactSpace_of_compactSpace (Y := Y) (tY.app j),
      quasiSeparatedSpace_of_quasiSeparated (Y := Y) (tY.app j)⟩
    change FinitePresentation (tY.app j ≫ q)
    exact ⟨locallyOfFinitePresentation_comp _ _, quasiCompact_comp _ _, quasiSeparated_comp _ _⟩

end AlgebraicGeometry
