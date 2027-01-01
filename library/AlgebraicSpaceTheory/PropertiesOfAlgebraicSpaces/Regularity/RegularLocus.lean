/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocus.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import Mathlib.AlgebraicGeometry.FunctionField
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoLocal

/-!
# The regular locus along an étale morphism

An algebraic space `X` is regular at the image of a point `q` under an étale morphism `s : U ⟶ X` if
and only if `U` is regular at `q`.  For `s` surjective, the regular locus of `X` is the image of the
regular locus of `U`.

## Main results

* `DCAG.AlgebraicSpace.tfae_mem_regularLocus`, `DCAG.AlgebraicSpace.image_ptsMap_regularLocus`:
  regularity at a point can be tested at one point, or at all points, of an étale chart over it, and
  the regular locus is the image of that of the chart (Remark 3.5).
* `DCAG.AlgebraicSpace.regularLocus_nonempty`: a nonempty reduced algebraic space is regular
  at some point.
* `DCAG.AlgebraicSpace.isOpen_regularLocus_yonedaSpace_iff`: the regular locus of an affine
  scheme is open in the algebraic space it represents if and only if its ring of functions is J-1.

## References

* [Lan26g, Remark 3.5]
* [Stacks Project, Tag 0AH9](https://stacks.math.columbia.edu/tag/0AH9)
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace


attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U X : AlgebraicSpaces B S hS}

/-- A point of `X` lies in the regular locus if and only if `X` is regular at it. -/
theorem mem_regularLocus {p : Pts X} : p ∈ regularLocus X ↔ IsRegularAt B S hS X.1 p :=
  Iff.rfl

/-- Along an étale morphism `s : U ⟶ X`, the algebraic space `X` is regular at `|s|(q)` if and only
if `U` is regular at `q`. -/
theorem ptsMap_mem_regularLocus_iff (s : U ⟶ X) (hs : IsEtale B S hS s.hom) (q : Pts U) :
    ptsMap s q ∈ regularLocus X ↔ q ∈ regularLocus U := by
  refine ⟨fun h T a ha x hx ↦ ?_, fun h ↦ ?_⟩
  · exact h T (a ≫ s.hom) ((isEtale_iff_presheaf_of_yoneda B S hS _).1
      (isEtale_comp B S hS ((isEtale_iff_presheaf_of_yoneda B S hS a).2 ha) hs)) x
        ((congrFun (pointsMap_comp B S hS _ a s.hom) _).trans (congrArg (ptsMap s) hx))
  · obtain ⟨T, a, ha, x, hx, hr⟩ := (isRegularAt_iff_exists_etale_chart B S hS U.1 U.2 q).1 h
    exact (isRegularAt_iff_exists_etale_chart B S hS X.1 X.2 _).2
      ⟨T, a ≫ s.hom, (isEtale_iff_presheaf_of_yoneda B S hS _).1
        (isEtale_comp B S hS ((isEtale_iff_presheaf_of_yoneda B S hS a).2 ha) hs), x,
          (congrFun (pointsMap_comp B S hS _ a s.hom) _).trans (congrArg (ptsMap s) hx), hr⟩

/-- **Remark 3.5** (`rmk:regular_locus_by_presentation`), the points.  Let `s : U ⟶ X` be an étale
surjective morphism.  Then `X` is regular at `p` if and only if `U` is regular at some point over
`p`, equivalently at every point over `p`.

Source statement: Let $X$ be a Noetherian algebraic space.  Suppose $s\colon U \to X$ is an étale
presentation.  Applying [Stacks, Tag 0AH9], $X$ is regular at a point $p\in |X|$ if, and only if,
$U$ is regular at some (equivalently, every) point of $|s|^{-1}(p)$.

The Noetherian hypothesis is not needed, and `U` may be an algebraic space. -/
@[paper Lan26g "rmk:regular_locus_by_presentation" "(points)"]
theorem tfae_mem_regularLocus (s : U ⟶ X) (hs : IsEtale B S hS s.hom)
    (hsurj : Function.Surjective (ptsMap s)) (p : Pts X) :
    [p ∈ regularLocus X, ∃ q, ptsMap s q = p ∧ q ∈ regularLocus U,
      ∀ q, ptsMap s q = p → q ∈ regularLocus U].TFAE := by
  obtain ⟨q₀, rfl⟩ := hsurj p
  tfae_have 1 → 3 := fun h q hq ↦ (ptsMap_mem_regularLocus_iff s hs q).1 (hq ▸ h)
  tfae_have 3 → 2 := fun h ↦ ⟨q₀, rfl, h q₀ rfl⟩
  tfae_have 2 → 1 := fun ⟨q, hq, h⟩ ↦ hq ▸ (ptsMap_mem_regularLocus_iff s hs q).2 h
  tfae_finish

/-- **Remark 3.5** (`rmk:regular_locus_by_presentation`), the image: `|s|(reg(U)) = reg(X)` for an
étale surjective morphism `s : U ⟶ X`.

Source statement: Hence, $|s|(\operatorname{reg}(U))=\operatorname{reg}(X)$. -/
@[paper Lan26g "rmk:regular_locus_by_presentation" "(image)"]
theorem image_ptsMap_regularLocus (s : U ⟶ X) (hs : IsEtale B S hS s.hom)
    (hsurj : Function.Surjective (ptsMap s)) :
    ptsMap s '' regularLocus U = regularLocus X :=
  Set.ext fun p ↦ (exists_congr fun _ ↦ and_comm).trans
    ((tfae_mem_regularLocus s hs hsurj p).out 2 1)

/-- A nonempty reduced scheme is regular at some point: its local ring at the generic point of an
irreducible component is a field. -/
theorem _root_.AlgebraicGeometry.exists_mem_regularLocus (T : Scheme.{u}) [IsReduced T] (t : T) :
    ∃ x, x ∈ AlgebraicGeometry.regularLocus T := by
  let h := isIrreducible_irreducibleComponent (x := t)
  refine ⟨h.genericPoint, ?_⟩
  have hf := isField_stalk_of_closure_mem_irreducibleComponents T h.genericPoint (by
    rw [h.closure_genericPoint isClosed_irreducibleComponent]
    exact irreducibleComponent_mem_irreducibleComponents t)
  let := hf.toField
  exact inferInstanceAs (IsRegularLocalRing (T.presheaf.stalk h.genericPoint))

/-- The algebraic space represented by a scheme is regular at a point if and only if the local ring
of the scheme at this point is regular. -/
theorem mem_regularLocus_yonedaSpace_iff (T : BigFppfOver B S hS)
    (q : Pts (AlgebraicGeometry.yonedaSpace B S hS T)) :
    q ∈ regularLocus (AlgebraicGeometry.yonedaSpace B S hS T) ↔
      schemePointsHomeomorph B S hS T q ∈
        AlgebraicGeometry.regularLocus ((BigFppfOver.toScheme B S hS).obj T) := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  have h : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (𝟙 (yoneda.obj T)) :=
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_of_isIso B S hS _)
  have hx := congrFun (pointsMap_id B S hS (yoneda.obj T)) (x.class B S hS (yoneda.obj T))
  exact ⟨fun hr ↦ hr T (𝟙 _) h x hx,
    fun hr ↦ (isRegularAt_iff_exists_etale_chart B S hS _ (isAlgebraicSpace_yoneda B S hS T) _).2
      ⟨T, 𝟙 _, h, x, hx, hr⟩⟩

/-- The regular locus of the algebraic space represented by an affine scheme is open if and only if
the ring of functions of the scheme is J-1. -/
theorem isOpen_regularLocus_yonedaSpace_iff (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    IsOpen (regularLocus (AlgebraicGeometry.yonedaSpace B S hS T)) ↔
      _root_.IsJ1 Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) := by
  let e := (schemePointsHomeomorph B S hS T).trans
    (Scheme.homeoOfIso ((BigFppfOver.toScheme B S hS).obj T).isoSpec)
  rw [← Scheme.isOpen_regularLocus_spec_iff, ← e.isOpen_preimage]
  refine Eq.to_iff (congrArg IsOpen (Set.ext fun q ↦ ?_))
  exact (mem_regularLocus_yonedaSpace_iff T q).trans
    (isRegularLocalRing_stalk_iff_of_isOpenImmersion
      ((BigFppfOver.toScheme B S hS).obj T).isoSpec.hom _)

/-- A nonempty reduced algebraic space is regular at some point. -/
theorem regularLocus_nonempty [Nonempty (Pts X)]
    (h : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsReduced Y)) :
    (regularLocus X).Nonempty := by
  obtain ⟨T, a, hsurj, het, _⟩ := h
  obtain ⟨w, -⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 T a).1 hsurj
    (Classical.arbitrary _)
  obtain ⟨x, hx⟩ := exists_mem_regularLocus ((BigFppfOver.toScheme B S hS).obj T)
    (schemePointsHomeomorph B S hS T w)
  obtain ⟨q, rfl⟩ := (schemePointsHomeomorph B S hS T).surjective x
  let s : AlgebraicGeometry.yonedaSpace B S hS T ⟶ X := ObjectProperty.homMk a
  exact ⟨ptsMap s q, (ptsMap_mem_regularLocus_iff s
    ((isEtale_iff_presheaf_of_yoneda B S hS a).2 het) q).2
      ((mem_regularLocus_yonedaSpace_iff T q).2 hx)⟩

end DCAG.AlgebraicSpace
